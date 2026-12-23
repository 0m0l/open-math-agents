import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHiereed196b2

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


def rootR : Nat := 0x8000100020000000000000000000000
def rootB : Nat := 0x22a262200000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 ∨ x.val = 89 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 97 ∨ x.val = 109 ∨ x.val = 101 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 115
(br 121
(br 77
(br 78
(br 162
(br 75
(k 6 5 9 0x22c394e23c98c95889c843cc95ca1d309869d46ea042b8e215c404964fd1f86a147290d5ca3e568d09aa4a7521221325919b51e4950910f25c4c8490f7ca3463074c362684a050abd)
(k 8 5 14 0x4366b0915a40c4c89d74368e23dce422e23271261d2811d440c464e20486d7cb588daf8e588c9ce224e4b4b5c9e275f3141e4f92e61a88a1337428849c5165f0c28490926a5e86189a05462055f40c2c86ea052684a14bebf11726a851b23150a635e90315a7d5887112d0e2cf259d2855294115a212bd42821abd42dac965f10b0f2720950acf4089310a51a04f22127ca147299e42a2d1a770e24283cb85261c47d0fb755884b1ba5e8da554690f1f4c51266d5287717a3e98c468bd319b45e828ac41868e8d3895d461f4184fa28a94144ae7545a3c216d62f4c624cf210a5115c21e712890d4266a63051319251f43a944aeb10c24b4a2144d9ba98aa521a144e52b90336a4d1e1d4a51625ec257e67))
(br 132
(k 8 5 12 0x4dc478bf27b3742c042fe02899279b95c47a4e50e2e4e428d0f2ca1632f104b7893d52880ce48088c97c8ca8de2859a8ad8a3d555b8088d286809ad7f0307146a5d6b2d2522c52111e2da4eca33c96af496bc50a1ec4bd1c4ba3481a4d6a4b412f879c45aba6b2484a18ad984a98ccbe9a6d5284897c5fc5d0f0cf2a4ea1d55a17c5fc5f1657080d0d5b8bbc66b0d0508aab1234ee28cf60c21857ea307b469550212e2f5168f116cf3a8971262c55a116750e57a8f1462b64ecfc58bf047b3e8f2721e972b447847d0eba938204b75b4bcbc4694a2f52e2228d1ec3a4b6934785ea045e8be3392c935fc0cda16a932049a8975aa342d66a2867174a95e325)
(br 112
(k 6 5 9 0x5b484a915a970b690846a2c4096e724b4914860622f0125b2f1ca5ec7d2e5f22211b197281b632dd0a38cb942d922c59c91740456dd3110dd0db475282dcdd8b19968a1c643a56a6ec0e428f)
(br 137
(k 8 5 13 0xf142911728676288fc3433b166b390b1338ee2f50f4bcb41e323968e99284297c771cab118a908bf43537968b928625e8ee992af6b225b391ca4054a3c64b71a68c518b0d090ae61b252c682494749728d26ea50bf96d6e221ec2f52e484a3ce57f0114a4b66f111222057e678916288d22e5a87c366a3d0b64e66a235ca42925295351e34328697878e51cb3909393ab493ca45726e29b379c9dc409394dcf6a36783c5027112540a8c3c502272909e2a5102934297c5299d7f19)
(k 8 5 13 0x10f339d44ad4a46a16eb190a58cb942f92b04b0da5b2f86d3ace494c3d1e14b1f4bd291627921e8d3bc348888697ccf9f8f18783b8bd234af711b42c683193c673251722f43595a97808e53c44ae2ef908d295ba968b1c7e6b0110181c441dc3e4b6a526e46b165a234a56e8a52349bc45cb1912ea394796816cbb4397947257351112dae51a51c38d648cc45620f15c96d261e24999c978f1259265b52c951e03666e5b8cc444954618a72c6622576782dc94a0a231f222cf0295b33545e023a6223d4bc17b613c64a4a45292667025b64cf0b9b925486570314aa38f9535ba7294d0c55ecf5e20ea46b96522234f18aae95d95d04afad74d9bc64bf27)))))
(br 90
(br 134
(k 8 5 11 0x14b3f0f952aa32b1231f0f20f28f42a4ca3947a6895a15f2611f22bb63428b67525e95a0a444a0c16c651842d1478a94a3061528794996d1f4f2ba4a6c61acf14583d8d6a52ba53d165f8f8a58787b085ae96c5f0fa154493d8f9a299d7e3c45295424d5a789110d2934296d3e26b0f0be8faf52f1311e7887507896e866ba683e95c92a24a508f4288f4bd1d7a12f2512f2d7c878c9451d0b13152788bf519ec4068617f4f8988525ca50be2b91e8dadc5e6a1a50308f2a65e81a4c25d1a4fe2e5309)
(br 92
(k 7 5 9 0x27e2643c8786b4fc4e7b210938f893c7e564842149b1f05b93cf4ba1e4296569f20288a5d1b05042e4ea590b740792da3d261b4789ba0f12899cda87528dd11f158c37b12b82a22246266e96d3e1c482cac84a0a889e29f1472f84b0972b4288f44a5d1b25)
(k 8 5 13 0x4052ee127e93895a5e49e3e8d4b97c2ba5164a6146afc495d225a12f4592c5df24942d92e296571725a5e85ed8e6a94c7e020be2dc84a28933e66f1f282b0a561f6430107a2943cd660624cc5b0c960a0b69326e1d41e5f28da2c94a2828a6d929e4b65153f4114ae98890b22f0105164b2388d743e9015186d52926a922e28b174451a971298092d14f96ba6223a4dd90c0dc221e38511adcb44281f4855e94a890f69396c043888b3a83aab4bd0ea81d1692246938bd49e8e392943a4b69336c96128f14a2f6020c68523e8d256a792b4063e872f816cda3ec14bd0aa4a68a514e23ea345360a2f4711f66a22482d364aa54790520b6306b4686cc0495c150a5b4f842c04224369a5265288f13fb3a4c27cd63dbe48793e9146c9612112534569274594b94568931274528627e8af946830a874d52c9626f1)))
(br 75
(k 8 5 13 0xdd172e503497e1a215720d216d028521a87a85ba434888576ca3c23c87b76527556adc17e1a0a1c3d1f23f2b3cc357211e89c34ea21b2b4bd0f113233319488f729d5ba4fd1f22c72c349592b374ea8f56ac44060a1848495d5a1ac958771c9f223e879ad6ead78848c7c4ae52f11130e5e2244ae61086c7c436428f95ac5ca8d06b42881878a2a051e0ea1d50a5f2023760aa486ec168a1d54584a3c103091124508180a1285928810d6890d244a160ab96c85f04097e5a6112b8f95b23d0f84cd41f64e16b93c7cd70511748cd21a45f8f83bc4cb91730f22e515024fe5a2b687c266a5f30a15e2bd)
(br 81
(br 114
(k 6 5 10 0x1dc5fcdc466524466f23088cdd125056223e224b6a511e8d7888928223c52962a9a3c3e1b5b10347b8442945868b12951e0ee8510e892c61eb9088c36b62c61e0f65495d9e15c8d0f133a957f13)
(br 130
(k 7 5 12 0x4653f1e30f1e23c54a16e6b42d14295121ba915f82fdba4b5025c9ac894284354b370ae1f4a558b74b9548a6a94bf33ca4a6a4b5131f78cc49b84695d2f479372e444840a46526d429e24bc51ca95897e2b59f378cc244f5722f45ebc6d614af124a4a5ba51440af4ad1021c66a8d9b95d9e2234f0579a9210af19a8d8c4485b29a46a25e215d40af41b4b2ad06d78a34af6b15d33cd21b325a7c2d1f27)
(br 110
(k 7 5 12 0x9b922572fc48823e8a9142848d16270f08526e4de8a570a521502bf89c045481f5b35d2fc6cca43664e14ad914a61439130c2915f83bd1e1f4540885162770c2875c8485c2610791732558887244c34915a5e91a29e93c0e4a4c66a5747c64496b612fa295d1e0cf97d8c2969f0b10a3c8c62b86d4787723c9ccbe1f5b9885068a9b8a92bb3ca2a8e2a4ae2f43c9f34530afe270d)
(k 8 5 12 0x43d5278cc45f90e21cbf33d5c43e4a33e26e9112226475f9ec67a020573db3e6e23e6256d0f054cd5372bb3e26294789630f1b278a1e870553d88543b3c3c9e21a4849b6da425228f92ab4849034790917e2fe3ef10ee2fe0233c3eafde261529092023bbc49ba022fc77789850a1844be07090096726b7889b8cf102bf96bc4c2a517e3b840c4c5c9dcc285869012730d06ca3e032715b868cf938e94dcadc34c3091279b880a32816c93726e809852778a9484884c061a24f0178889afc809dcc2859a8e111ea511a1dccf0aebf4089c91e8117e47cdc23d02b936c2467903b2886afcc217e6122a444099e2951ed9024a057e3b87483b86afc7730a164abd))))
(br 84
(k 7 5 11 0x42c4c448bf3a88f12faca6a878794443d724257f0511e2957e1327987b94a888ccde6244c87945e22fc4d06d2457e4d61f1386b144c962528851e6a21ec24ac57e05186984b187b74989ba1e27925852bc4ee144ae31462a6496a1a6ea951e8b)
(br 108
(k 8 5 13 0x1328f11e789e46ea8449893be4f14c893a658a728992e44ca05ba5147891362cb4808f989884d664e204d725127479e3355e88f3c4102bd5c8f117ab9b58c50c5a6c6657278296c62935414a2c257a294374eabd818c505f404c2bd788094b71ad7a1046952c644dc83051ba795c8ad2f45e893529b48897a4453e222b798b143686d62847c650520b09113424ee30cdd7a4644de024dd293bc4dba810529b5ca2324668b052566d6e897c65090d235b743b913055eae45289f2058a44d355e86d2f45eae60af12da142b532264a5788ad18a0c287a15ba81036ba54af14381457a851e331679114bc628a56e8dda3c2d2b09156925112855ec251e8b)
(k 7 5 10 0x44c82c9c1e572479055fc0c21f055c8b911e3757305938bf0c24ca3e062e4690be5684fc4e52990962b8b721ecf0829f168b724c728d7896c58899234ae55c4691151495cc61a4d4124c2a578d3d0e53c90852d660af12223c4294576ec365731678a2a6491088c9ed64345887144c16565b0c558856cad323a9e51e8b)))))))
(br 112
(br 114
(k 8 5 12 0x2fc4f89f9392e6927e89834a3e4b0b13a1321ad0ec72729d9592709cb1ccf2b45849b1d7e1ed3e12229c934ed0445895a2c9e93b41a7a3e061233708b4ece443851ce69e8f12251a7e171915a2d55223ead25c0fa9f56ad424d6aa90a2ab63e4fe1657948a324e8b0c24b8970f2b5a5821d6b4b858b51328b93c945485aa8aad45c7d1e0f73f24b0b08ba597f13639292b69f1398591349d162730b4793749d3f1928a9c9393d9214e54545c7d3b11)
(br 90
(br 146
(k 8 5 13 0xb907947c2c2e4d227cf31114f293094788f2b46913e7988884a8e7118a7931d1a42c23cda44d1b115c8750935f93e8114a13d26c70672052629c9f46ae47b4b1135393e1724343945096be50f0144cf6137a6d46161ec639731325210e3ca3dd30bae8639ec31cf68d17e29cbe930ad4a4b98b88d2e6269f0be1e47b3752d7c94f8589b92ca797e228f1459e88f3752d44df252434917a2ca62287a59845290b9b92f0d66d28d7211ab9088cdcb64de1622ef995a053e202813143c89f6290b14a8b3a93c5162216e56859851f270ad21cb90e94796e9623c94a031f44d1697)
(k 8 5 12 0x8747c2049d4f84f92745d1ead12740a760209d45c9e2208fa5c8ba3d93012262769a0973aa3dd3095ecd42d2752b7514095b4e8a2c5e521d4ad12e93a043cd14a4c5c2b41aeb75140c4c5a4f33d08197aba4ad1fa2ca602dd14b49c4fe071108d12e8f88d6c848a788d0c88843c44f73774835d6c9b91727040a1e7e17e464de4f118085264ef94865625c1174543847daca1835d06c21022929f4796cb0a2ea72b93c063e5251125c8492e9d31ca4854526ad9b93d13db0c4502639a6272d))
(br 78
(br 110
(k 7 5 12 0x4e68a09fa2cae5b1704fd6e6b1314d0c228d333d122266272d52889cb491946abce66a11eb3d2d5b13f2b139b1927959171fa2c0417eae12427d463dd6d2b1132267badcf41dcc22e70a42c23cc3759ec8453cf61edf223d161ac9596c479328ba99212430328c9596e6f2d528899849748444eb644c9fa9ce66a23e3e69e0c253c9e8f259ec49d3f2b0a59392b1328f81a2e8b19)
(k 8 5 12 0x51d16a9c64b08e21c4810c240a5dd22068f97c3d8f93887b26f097492ccb45112478812f88f4592b2b636871a6c642253f132d9473e48b224caa50974f855c93398087b0f6574e613352b685913458b1a7c8cb1e2255c790c789be4a9c44a78bd16f2da7e27199a88b94f22d1f031238ca3f1107947cb1c660240456d031988cd68a1c49389f89ce44fd320b69f89838a6481a3446a4e27f4f2973781a044792dd31123e23e9e081107372dc4c47d3c1ac77278858cea547e4c9229c9f4bc4beba0a231e2f4f819ed0b2f8a747c53d4f2b18f1345c665ac5))
(k 7 5 11 0x9723c4b9274f86147c2440e12205578c89105fc2602615282275b9cafc8f9a8514c2bf2e493a3e4abd17a216b147830a9444d7e53cdc4fd1493a168f48885a3e42dd0b78c87d44e022020f7038ccb49688d08d81cb632a548b1c22d1ea9))))
(br 92
(br 133
(br 146
(k 7 5 12 0x1273aa529909bc646ea0d4a2f522d9095c85271586cd3c4999e282d947c9e062244f9e43d05fa7c0e969d093a353e09da789f93a34a54790f20a88a7c424daa54380968d3ca3d26b50939d5294c837506a517a916c89586b2b30336a1c89a7d6a4314343913046a14869b54a876786d1321b54b3147b1ca382f4d3271065be6e14a1e57b5113a5297a1e6d739a792d1e1849bc9d3ea3)
(k 8 5 12 0xa5262a8aa447a1460a423052181cf410f3f14a4a67b139089d25229452a8d29a7cf632e51574e91e184bad454614aa92d4358a511e9d3686b4896a4f9583aaa4325ca912a2a3067d44d2b5948c716a548b594d4435c842d4864dd469f898a910e4790a1a4214eecf0da41a3d5251a96630d2564343750d41aa448d2c16b0d235536994a120f146b049fa9629649b051a911e2a314e2948d4794b28d0fa785d0a5248a53add50ea9087a188f2065fa3909a582fa0c0eea9489474f182485324f5e2879fa166214627c814a5b33711a11ed94288f5488f27c4f9ad222a45356a7d07d48b743067f2127e23d4f48cc53d27cae4f05))
(br 149
(br 45
(k 8 5 11 0x1269d6e824d3add3969f1924f010918a5a7c653a3752649c528a525e8a60c643c56b254fc4c12eb78f8c747c4893f63adcbe0396833f5b97e6216a9f8985f2d427b1c63adc16e996381325f67c653a830b5528713e5194e81e2a56388d3e53b1907958adcbe8fa7c3431cb547840ac52e2441cc7c21463c367e11e858fadcbe1629713247c244858690dc4cfd6e5f98891294364b552a3c5a8911835d2156e5163293a784796ea50484fb6110ad95b88f20d029709f2f5b224c3aa9ab772a444fa7a11a9311ea590ad64f05)
(br 53
(k 8 5 11 0x2027ca34528a58089f13f137cc9c9793e27e0225db2bd19e8192f1174fad5f2dd14551e06e514e47d0e51ca8d0427d2e9e47c3a88552a1c7ccc4a389493e974f06d6392944c4a69f4b147949c56b5146842a94e52074519220d3224d8e5044e683034ed3e3247cc75bc3447d0e2d45ad2e9e25c87243310948e24f5ad3d1a36421ceb210639b34f81d163253c9fd2d6e3742de428511a910875aa943c91a102434888d294675aa7c348b74f8b78fa5e4f05)
(k 8 5 12 0x809f28d1b24fd2ebd0934e95215224d3acf81824d9f192d5f2dd19289b944888f5a821d4ab51393a9f29da28c905152b1c72a5c207476795d163392ba2f539a0c0e9e9d8c84786d4ba741a46da8b1c4a494a3e9e1292f8e34f129a7a3ea2b54688f90ab109764a4452b1d6e2dc348ea23d6a8d16a1a46d4188f1e21c4da870b736a0e9aa554c3447852ad50e25c8f21d1a0839fa3f775b8a4a5caca8687122cf8c93f30450d0a2c52e40e8b192428f8839fadc20e7e10646a24759083e924529d50ea998878c3478cfc5ad2c4a56a8d093428bab9696b71b249852c0e8b190870e240d0e41c367e50529a5aa69f05)))
(br 165
(k 8 5 15 0x14f94c348488f21e979de9f251419292e4444e96b2913a5e9ba3bc953f1310f4b8bd43d1e4c487909a8c9491d6cbe20add04fd0e530db185461b2914a4bd6a4e8a50c69d3b847c444889d84cbd2725a793121add2722744ba4d232589a344a61e53e1a43c4253f9197d4f92adc394274ef254f85313b2f8484ba4c9f8d9a6d06223c411b255ac460b271ca376522269f048ad50f2f868a704cc3d4f4f2826784cb753f131ba29ccf27d6a8792894c146394531e5e2229d10ab5212f906d5ad46530d08563825f653b9115397b4f21f1320278a7288d7d3a10f53a1c7ca235f09143929a888712f94d450b090ba438911114a486851754f4f13a9489f53c4d6b25468a7c9484c8c4b8c14fc4d6e574e50b589a0add1ba5e884af4e54b827d7ad93952205f46a5c2fa7d6a05f49a5c295114f68a9f4ec964e6b)
(k 8 5 14 0x25c4363e2f47992a7cb7132068714614582b050e324cf1829f8984bc97cf4ba48e8a4be0a9903e90f42a5d0e123a2c7d2f4cb25ca31c3b8e54fa8d4a24691086d3e3e24a914fa8c9c88fd14be89a5d7a48c88c4c72897c369e39428d3f2589a642269f4188513e8338a944265e28c7192af53b190e5a782154672d3e4a222868e5929b472a0b310e510b051129cc35474f8fa46106f10d992af48f9826cb7626b729a2166225c5b9788cc4cc16e842b1c63871174b627e5f81a74848a2d0df220644ebaa757e22b592825d6a29ef151e1f250f198c7c4054a2dcbe0a8d))))
(br 82
(br 147
(br 78
(k 8 5 12 0xa2cdd1f28a1664acf076314968f036cde124444092c2e9958a19e5d4697c7288192878c96124d5118f945156277b04793d3c6865b928acc960233c7ca7c8082358a9f7cd162611ec52d49a93744e5b711ca1b28f144816288f1c46546d162225a92bc6134b13e4941ba3764ad92f9111bb595351f3781c2c49489c669e1e325207210b649a07192f845e966b07cd14a9c666e5b4f83a8cb030e581a164f0672584b2fa2c366324d60217c3162ed97c96d1f2b)
(br 120
(k 7 5 11 0x2fa26279ca9126a2874d92ad492a0a45d4d395222033513e4784dd1a9f23e9b255a96c9b851cb6270b10b4788f2b4aa20c568b612c2a96d0a8f24a50a7c20cbe1b51e3393550b95222845a5127ca03351f20d6e91128da6c956a21c4799c9aa5b5154cac0facf438933482ab3c82a3d1320b1fbb8b515b1f0c92d50e5f0d6192b516a5d2fb3d1a8b)
(k 8 5 12 0x9f85a8c4599ea90f9444858bf034383b16d3eb51ba1950e19c9ba7e16374bd12508f056e89f8ca449b93ea36c86e880c24be8b05f7c8713e89ec24da872162f87128cd644d371f32b2da7d6a8114f424e54890126e4de4a6d5a8419ca9106541aa46c896a468a8f93c388bd9b8b580880aa58a671ca4f60a2dcda1b436872bd10aad0c2e548840be44de4a6d5a96e561225aacb730e95496a3b122485515486d244a92788488312e6f25519a61618456841c26f655125848699bc2c405ba97aa407536c860a8886d1119b984979d632e5202404ea24b0928a7536ad5168f)))
(br 137
(br 120
(k 8 5 12 0x121243392162243db14a95f9452753f2b10a458775f8b71374fc2d4643d53311452fe561134d21ea9988a2a9a8d42e424dd3106156d1632e5116246772328b23e5f9ed324e445adee215150e471f216224c598afd9242c24d8e1c54647d53510912fe1631c6ca758a5f027d4681214d6b723e8bac9192dc116c735b1415b51234b7518c54ea7c6292631662bfa6cb4a18c513e8da28c509f9ca369618a276969f9192b18a4eafe8e4b4988b5a586795a7c848838cafe9b25)
(br 84
(k 6 5 10 0x36484cb4dd0873165ac718e24c7b22cce4844866f19394ee9d2629590f3d849906672421327533d8e771072b032b143e89e755f9ec3ba2cd30d)
(br 78
(k 8 5 13 0x88c9452e4b090855fcb43d87b96b1463a349ca120ba4f909092a85f2da22622e54683dd2c3d88319c6c9ed114066a11a7b31c244f646ba64b39139266032d628f43b8f631c4fd2cd657c4ae72839a82fe22e521e0d74d9288b9ac245f8bf40925257394189e88bb8c96bef94692307b46c9411b257cd7413c4099d3e43d161d29f3dd2c184f64450d3281063f7c9ac7b46ce58b4505b4f84f926678582da7cf64588b24c908839590f4597462a429908da68bf5164a235ca62986ba48484a5b710e9909c423493958f91ecacc853e4dc4091a7b3bb744d642e542841a1e3148328d3e43c9f1439aa9b6f3dd6c5f86751c2c6e98e126cf126bf081628dd9ba7cb72b0dd30935958e554e1687a2e7319)
(k 8 5 12 0x374859848c98a5186e9451f45b641c49e21e8ab52162351617ee51166d13e1229f116874684fa4616610e94686b5b82fce9aec2c35adc92855187b11a539ac1b4f64591b5d0898887b46843e9745224e26109f388e90d2f94685386b439c492855ac344de321bb19a293716e439b6ba12d80a44369230d9c8611c4859dc5e8ee6b428a5b74809398ccb49c89ba730b67a8c1447ca330f3090f0a2612fa2c4dd0f8c901465ba856c85b222672220f71146984679093891113ef946a156a810910cf0f3584350a8d0369ace267098a148ebf499191358c84ae6b45a59ac4269e29e6ba293729a396ba6114662ce632cf2970f43846a14428850f942a451a6b296245ca4666e4857f0b3b8611b44293595c64185b2c514f9a89aa4b0da5c3d16c7))))
(br 132
(br 146
(k 8 5 13 0x63833b1d7e275070b08b87d2c8cc8c1ec835f878c0d6f3f049a757e3c50b47d0c5b83dc661e11f5b31c833c64613a5748b63d1e164d46b26a4d61f4b19e858968d612d63d76175b87d1c4593e42d9f3726a52eb72fc597c8c8a5d0e7e0bd8cd6c50eb29ad2e1e2a208f3db1c96a36bb5b16520a8d36d2e5e29a9a8ad17b4d15a9ad2c34a16ba0968f0ee47c0d46235035acdc47a7229b039b9069d85d3c3d9e221e6b29af15aa6a206f10dac710d518a18c26d63a967b0c7406a28b4683d91b3718e28cc73d93745ab63221ec715a31ca3ae8a31074d11a41cd63253c5bd1f5981cde1687)
(k 8 5 13 0x50d2306b3649d0854ebc63222e8122e809010b6488a232a7632f19aaf44f8a329c58aa51e6387511a364a34195953451a14a6aa4da23c8503d9b50ec70f6a3aec2e6e29c5198e29cc73dd6e5f0504e88f80cd62e43cb536809f2fbc66a135a7bc44be8610e5f9aa151b170ee5184c535a7bc487a162e0ee9d28c4ea0e5f1905393b351224d551429354ea362f4b3594750c13ef10f12fa34a99a898bc4a9a1c5c25e7136848a34d613e389854645c8f14f41cbc2a9d4ac88397c3d3a2344b274439d553190404b73511aa89b62f4b3d887a9c8ccdd170d))
(br 84
(k 7 5 11 0x1dc11b0b86a1c3962247e0a1d51186a964588281dc8f36ce61a234cf43c661737096c4424e32e52420ca43c8496b16a70547823c972d21ee5415e209ebf23c3291e11e519b517858bf23c2c51f5b95d3c44a5623e1623c519251136a1e1a832164860a2330b20a99478576163d95145d2b2564d6ae8b1ec6f4f0ba1350a0f6459f41c9debe12493162694192c499321627d1443ea0cce30a1e1add)
(br 120
(k 7 5 12 0x11740c6390d1061dd5ac523e8ba352223eb751d3c30891185ca1b29162848830a45f264912c728d1a7b24626b2587d2cad863d4535728c91928b1351a4a8b24bec74688b31d8b2b1199692d458a58429a5162b6828e4f61ec9bc0f165f27e9ba1d8e0c33745c1866e87415470b)
(k 8 5 13 0xe9434468612361a7b08d8688d35a4410b4747891a784367e9cd6c67a068c91924b5b9ccdd0f0b16e4586b2448520b2b12245adc9202dc3486c0e5616d6e910ea538835ba2d1ee529625b1119f198592b11695adc8c8419f41ee225f45b14aea5a49488a328b629bb0b47b64b382652221c8f368cf1ca2c51a6d2650b0d10a8c933059588290f72c6421e5612c309ec40d0e6b488144c3192dc348f9588f98ba350b0d08d07b358c28192d11b4d9ca445b91746a161a4dad86120b0b08d4bcc2a588ca1e170d9b92d08d48c350517e41442be51a7b0f9468f93d90511a458acb14d70d4884586d62c45b34b13781862cb60a2fc679125de735b86c2e4ac7))))))
(br 132
(br 67
(k 8 5 12 0x4bb046092c63c4463854cd426a7554946c952cf60eaa94644bd0fbacd51649c206b72f26a4595924e1737828c712f4b0e2244a346a967b09e12e27c656226b4f1e24d69f6b52d1a8b091478b14592716b96cdd464dd8f0b92ab41c50d42a0626a93a04938a79ac0414e6d40846cd4a299de32519243d1a234a788d92bc66b0da588f21a46a14809014787525ac986aa4478268f138cd53e23d0d5488921aa933d2cf625f0d11a4d49aa361ea2c4c4d6262364e26f27234939270d2a99b93e7e11b2706993cdd9f6b24e468a925f358689391b2513597c366e43c4688d879a6274b4584086967c4c1a6968198e1a4570ad1ecdb039bc9616b5)
(br 72
(br 130
(k 6 5 9 0x9691d0242d265bab4978408e451902639baf45189728e5252c2de1e1ee076578824e6f0363a34498a34087509bc0ea2c72051a10ad905f6ca057b19)
(br 94
(k 8 5 13 0x851030115a25c6b202814289d5ac4c7888525c4ebc4be22f4b1e28b1e28b88f2fc23e466310a8d1e28bd2cf7631172780835a14ad25c3d89f609391d4ae9d89cd44e89d2b51608540a34d61026b06b42a8eea25c4e4c6469eca7a268b2b81850b2d08088553cbe8d8bcd5e30d1168596e0b635a8d02102791468d1464798d3a1ad2f2169392fa2a3e921468d10206a81469ec1d51e23d6e2d451a751a8b14628d1e4e4a7c9c4688b1cd1c49e6a814ec2caf25)
(k 8 5 13 0x29e1959e9311e45adc13585b3c8e5ba04639f23c451c2d4b94a341279aa060210a8132440d262607593be426acf569273c53a8118e27c38a2c67935ad84a61ea70e29fa59ac639ede2103a79ec67ab4972ba364ab51354e8b50c69d16f294094f29e7113a9f2ddf22527515b1c52f350ea3daa59209f40ad49d151409924e44b97c14e5fa7c5c538a34fc4e6a13e495e2b51269da59ac9a827d3c9626a9d2f89a9359c8d69d3b8318d69d2fe967b0274ef0f16a24ca74e93c4e8b5498b53e97e9e1f50f89a2d1b0d)))
(k 8 5 11 0xa93244ba0425d028d25249c3dcd50222c93102970f649a3d9301081a8c4b97d5a28c87a5e260f18996580a8d0a12e81127b2c056a0d6a30976097c9389f24ea39b89724ea378c0427d6a5183ba8c9740c4e6abd0bd8c85f29f1713e28d7b139a887a5c27d7aa313e9aad51a047a352eb51269aa7427c8994549cd53a27c97a528d1134b9134fcd56a6ba58c92345ec645aaa4638bd235462f48d146778b85191aa1cb6273513e22f3d9a91a3e445de3354e85aa35534b3d8cf0b51526994842cbd378cd3c3485491a2dd7a6987c4d170d11e29b35aea8620454b1e5e11ea3938c72168b1463a9ee6f05)))
(br 137
(br 72
(br 134
(k 8 5 13 0x27c27cb61269fa59ac56a424393e7b08b9c929728bd5944a5325ec943dad57e1426b24c2d652814fc2c0ea77394bf4c80eb3134b9487ad592a914647d5ab72a2192bd9685f27e62535259c8bd272f90aea69397cc94a6ad47a2f498be49296a17f7550c36a62174adb4a4dcb291ca5a925908f1a5d34d214d9caf41d69a48531131afd1ecac9040d0d3a988b795be68a8d05b4c89f5e846a1e6b2dc99262b1aa592c51925e83dafc5fa84236a24e53b711e896d2d391524e8c90f946d453935c7c4685b0e26ba88e99691f9ca7eb616ac92f4408b56497a1594ed2ebe63116b72724e592214a37ca368a4b49c9522a56b458a325cd71f29e49893089519eedebf2b89d1530f1522353abf418bd11a11a9d1e9e4893243d87b4690263ce498aa58b35)
(br 114
(k 7 5 10 0x1278ca740ea6908b568c542b1c9d8c869216c121e2a65613f2d85c648793e2169f4990fa3bc6528d12e24de250c3c4cf95c66fa52435c64a5c8c8f99e9396a642158e25c4cc9e8a12e25cfb2d24249e8a650931ad0ac78c84a5328d1215fd343595b4a63e2527b5fcb5e2c9)
(k 8 5 12 0x31cad08cb3c9d08cb3d5b5940c0425db29c8a0a7cbf4eaf46481ecbe45a1e6a2145b9025580845b25e23244a4a4a525540c056a09ace6b74116a6298b9aa042ddb2594a2a02614288b27d8af15ecb42658221c96c2d9e4f86ccac2fa2df24043665a54cd97c84b83d5ad44464ab2d80cd44d4c233db215b358089911a857cd150218c9926a8d03598d322fc40a366b1927208d1564f19a28d915c1568a56a0449d4624ea39ca366af94eb74366822728d2653a4d431d1ab5748a48c718e4eb3db34b1322657b390854688d29a1466114ba393d1a9d6e82fd1a4b5ed15f212b2fa96f912ba28b7a5ca413a9f9389d4a51ab5315e325)))
(br 62
(br 114
(k 8 5 11 0x28c9c8a130b1c4e58f211194e8a2a753e2a4938a93d90f2dbc433e332b0cf42ace49c2d3228c87aa454a2c958a34490f5492c4b46095b5d34a4c152695685fd75833113e25e561e2b545d151b290832a885c3422cce0c31942b1d4243cf12524a68e0ea45c3e630d5490d25222e1ef14bb242b64ea5898d2e8a19f0b26b4b22e5a132468cf54d2c266ba2a4a3678b54fc2ca78cf8595e522d44e59e2d53f0b13e51877458a34ba3411ab528cf645aa61a1c409e7128b3c41a528ca7c273193d90b49a653b11)
(br 134
(k 7 5 12 0x2d422d524091a2a49d9ccd44c485835add3213a992c5532d222272a35edd50a224a911ac723e63ce66a4d52b0bd235125489764cb56b5b1114a45ec856e548931ba879a94b10297126679294fc2c96895a5d92a922228e528d1263750f355a9a42d4ea7c842946b507b1ca74ac97a22c409935f5a93919e4fbe53a719a8a31f2f10714b9117cad51a11f272bd35a8d6f45)
(k 8 5 13 0x33c6388d25d0211b5ba2c0425c4b984309b211a9745d15e29aaf44c8a36793e4b496cd430657451825495e522f418497a2b05022142726722d625f433e565f43c3da8d33450c121e9740cd53a33c4a56a810aa548994b81c5034528d3e9d808b52b61256b35099146cf6c8635a95f4e449a149913e9c90a5510227d0a714ed15f2dd23e5b89f2742751618e996789d4fcb602232c131c9c8458cf3dd16329d081a2810359a29ec9c86b2068a9f4ecd5f216a9f1524fcb5e2c5)))
(br 90
(k 8 5 12 0x2849688d64c342858e08d96b2496cd61a552224a4dda6872ca5119e87c87556cdc87b1c88a066ac1067ca4aecddca1e3214467a2970b2047c8a5c8d1af19289718ee918a4dc40b153e3159f11968a93e42172922a043d88b5493726e9f8589f11b2d62c44a58f60ea715487b2a58ac98689689756d243651613e3e28d3f370612b5f2810f987b1c5463e2361e4ac358c32d1024991b5120842a2c545f29f2a58b0d9a9a472856a1410ac54f9ec8b09756886a7d8a758884fb1442b75f212e854340f135a5ce262ab5920674fd2c6793f2b18a29c932fa2d0209f88a14c724a50c92b94d27c8429a494a1a7164bc51b45)
(k 8 5 14 0x23535085ac5468512e46bc44c4ea21f3534aa45888550c33e234b0a142b1db211b29081a7c65e32513242d6208b46d164242c509850a1631916225c8b4ddf265232a294210b454ca05b227c27e572912ba2a6a814058219e8d21e24d0b0d54b742651614f2fa2e520a7ab68a8b325e21635944413329889214453ec1051b3c8e498cf08556cde2269858678d643d1633e4633d269913796896897a29c55b110d64b942c98c84fa146ea8424ce2ad9a88ca647526256bc41d6729883da8d0f34c35522570d222c109f888c79ac6464a6a3242158f35b69544ad822230dadcc429f1113f3585887a5cd60ca13ed71f29664850b1e6b0f459a46394b4b8c133e5628cf6222991111f9354469f1f43d174546b940f687a7c3591a996098e28a653644291f43dca3948f995b299458f110f4c90f26a8b34c3552c5))))
(br 130
(k 8 5 12 0xa9678cf101568a997d2f1f7882352e854086c9123aa143e97b21478892031f0c66788d4fa04d627c0bf1f4b8930b5299753ef112e678dd4fa045e91226642204894fa3cb72b0895e8a96e899a285f0ba54b3e560752e926cf28b29204a2833e425d2066e2a6568f8c812656bc6d6870937297c4c935568992f64295a3e3e8b11e1d4566da146579ab666e39460dd44f96a27db2810be565352a59e17d3ef10ad81889485168f9589aa06d916a13f3511f036ccde4b0b)
(k 7 5 12 0x2748fa785b2b5e3251e22245ec951e4fcac729257889909da6a368a394729255ea3c6c88150c72a4c47d653a17b4d78b3c3759f2195c0c23e4a11a811f23c45ed842d5f3538fcb433e3216c9f8bc9427cc11ba5b8fcd6564942f5025155347a571916b43846a74be0dd4c97b5347c7d170113a13a5ac95d208f27c4f8617297c1ca5f6791e8b96cade30b))))))))
(br 133
(br 146
(br 78
(br 132
(br 94
(k 8 5 12 0x4dd3315f431121cca346d244da6a27d5e3042fa3c4d94a6736965304578732bc7e8f0d69f29e306c2679987913ec148857a0447d0c3092935afc49d222054a2859e4799c5793549e929f51ce4a494928e86304a1d244cd1e1ce86ffb28c115d47bfe6a306530f09f5789f09f398af9bd0cf626d191b337338890e68d11b336085293748afc1e522af0393c90a46a7d461226d2e236893dc4eab51122e4a32ca343695e0ceb12f9943d84b19c8b0ceb1067234962349bb64be4f3a86709e753688d11b0f11a1b4a32c93314db8acb495cc6436946c1399440654f9cc720be39ad87b172751728d14339bfc1953e28d22398c9e51f47)
(k 8 5 13 0x1b45c9332b6e28f136ff155a78ad8188a96b472b6e2af21e1cccecf11e578f52bc9999cbe2870f454e69f0c1478aecdd43272c17f933287035793326f5715f4307341b053f2915e3fca1abcea2bc609cd3e28443d433d0ada5cb499b1c4dcdd9e18eff15a2fabc5a98c5a8f29f073ab8ad48b3e6a107374cc56cd45a8941cc6ea0d3ec109122dfe50d5e27b6767c0e52810e2147274d8a37a89f14ba3a3c87a6c6388f31ceaf588885122a321e5ab050394a340ce835184fa8c51a0eb61d4a6d2413ea339a0e2a1d4cf11667d255ab115d2bb19478d917ea3aa8673643990aa32d53e21f112664468658890d0d33748e926aaed6c57515c4c668f4d3a8af24f35161a782fd1e51d3ecf331369aabb372970f2069ace59ea5))
(br 122
(br 156
(k 7 5 11 0x17108176d24525da0cb71504ea5ebfc53d2329075172510329d5fe9f768ff1229f5eb043fc1ce876f11b475e86d0be656094351c469cc2453e31d1a5270675059288ca1968ebd76a3c4692ba08398cabd608834b48d15946cadda990a5678318aeaf17e9b19f270cfad89fabc4c5e94a294ed429339ad3ec21da8d06350841cd54a0e73546b3c609da992e211a9ba48795266abdb785e8e546d0e52a3)
(k 8 5 13 0x2f45897b5b0ed96860af44da96d2891da24d8214a58cb47294a8549d46b922a454a3b9427d5f6f3fcc651d0f21e938b3a7ce76f0eaff60a643a88d28ca5d66b62bc46b943d87331bfd12394ed0af7284f9cd82ff4c9731104fb0682234bd1265eb05fee91157492d08d969cca7c55275191509f519d2812228d2f47a4554b11a8aba43683bb96962447522c879fe48c547246a644b48897b5d8793d21f238a93593a8eb62f52b0894f8bf27c8318b4ace78d4c90f07344a3ca5a651b2d768369113aa64a5af4448b4bb532554d5834928329))
(br 127
(br 71
(k 7 5 11 0x10f1e46d12181887ce7123f08d2661a4e5da551db47147265264646ea64f6a504b4d5da14add81a445686d768ed51d7226c9aa445c98d7a07531965320993d93c2c95d4aaf15958893964dd2fcbd4893909e5752a2c266421646d7283abb4436528d1ba45652b121a1648d76a64aa27d4a1da4fb94a3a1b3910d0fc3947edd4cd652273)
(k 8 5 11 0x28a64a3a72488b12658e7717a27359272bf4ca2c99a4248872a655e73035ae52648c418ad49cdd5e3a4b90639babc909cd3e26443d32af1fd5c2952626452b1cee27248ba4c10a4a6b69074abd07779cbb6661222655eabb94728aa52d74488913b8728a541ddc91578ad0753589b3bbb58f39818910da95a92ed162488bd52ba40b22bccd0f24532e5272488914fb04e74316a136e9ae88d0a7469e443ce69972899132ed90860a73290e69f10f39a642661a0ad57a65da512a8ed1dc6ea7c15f03728ed9ca6472a2a22c63b04ea31c8ab75329348874c4422b19a38ed9c8eda1a654a7b))
(br 147
(k 8 5 10 0x12c58afc5e8bf27c2e9414b4dd81a2d3291099366221b26513eb574939444555414e57ee981a94395322a88d1b2b1162554d90d25a2b6065d1354861abd48849a430d07521a9f6cc4572364369356cc45392427494d6c8e948959436561230d9cc0d4a8f1222e5624691724486ce4888e99cd6d4a04b41a945293221abd25a457e43423a643584741a955e0d9ada948aa4458ab42961b39679393a4c1086af5354891121b39529115cd6c8890d9c911122e9b88b960cdd3ea3)
(br 137
(k 8 5 12 0xe5484bf15a235cacf0b574893265ca2b49927ddaaf11a5f92b2b59e09f42a649a89f106e9aca045684c97d3eed57954455820a39cc348a9158cca5021cb214e4c118329468579b29ac357a434e51d23d15f390f63390d174814f881679cc679199490da088697a819686ea8d7e15e7b49c553213299a2a731cb4b17a4cabc35a3274896c55321ac4c9cca346a7dda9117a0e576995322659e2423f4e4488ed279ac4cddac10dd1f9624cdda0fd221632d434c22c50d9ca8d3eb922a748d9456b64545f915578a0ba53f217684f97a748ed4cc849ec56324b45fc848cd748cc54a0ba6563a474c6672a5)
(k 8 5 14 0x139132af033cb1418af76ce42155ee54cd5c10a9957947364819da40e4243caf72a64c1398fc76911469334e5624ce9a222c1948ed5e8a3c34ed14a4cd643a94a1496c9d4795e91a4b28e63059296396ca4cbe1b3112666cbb41367576af438a655e0bd2946cac6070d162e51b311122307418785eb645ec0e660fc8b93636563699cbb4e68f0428e676b9419c3d320fc992660fd06524c68f5882591741a3d4aa3))))))
(br 72
(br 118
(k 8 5 14 0x1469f08916f393285f1324390703287176c9432874f1130505741a871751a3c264e64f8d947a6c4c874a04a13d88b9212392c43a2e832651e4b496c8c11f838bd3c908659c98f4351abc51e2a9c89591b3963bd4a59ca132e54f8396974309b509ec908a6c850a8aa8d5f130a89eabd47919879061ac7293c734e472a5a638d69913ea3031d32733aadcca21e22f314fb051ab928e5b8e99a94f9c8ad0a623d3e6315a28434a34ad2991e870734e4c563a649988f4f83b94e1dd1635995320fac9514cc27d1ae908da8a6a73141a8c0c3a8a14fb944f972265354686b20d5e21c772be1ed2b4ca358f39a192b15a5091ac1266a0b949c9d23a6621dc834c9ec50d33988651074d4cadd26ff)
(br 94
(k 8 5 13 0xf5424609b29ad3c388d22123a9a4709c55e425b2bf1ea1d5ba52c22c265a3d4a31ea1d45f84abe2a790bf4d43c97f416ca2a147197084551e17f1551a6c27e8e7305fabea2a6c0c56a4e17d5f3584cdc11751c55c24e4af2d5ea204bf15b4311e2dc5fa3673030c14696a23447afc82abd0b3584ca45b95b4784c9e4e6908a325619eb7359c97156ca095b8aa8c5191534ca44d4f2544695fb66270d109818e2213431026d1025b9e5b224f4743c1cdb27951ae4448d65a95e3b93951ca65b81d68e12c25d1cae8f1039490944ad57e0968f1e41e51f0909fa8823b7450ce5ea2848908d4f9ae12c10f59490384ad686ff)
(br 70
(k 8 5 13 0x43b04309031ba61848cf93a8c6082fe6acf27d46810e5184c54f9353959e732261ee124c42eb85324e41ae73132724c9cc4d66e875192d4cd4b2929cbd4a3a864d67309878458e13da644d870c24c2a35fb1c3a56a5b89f5189916ae914739898a315a519e44e58e9998c347a84c849b056e7582ae4042d458216e26ca693c85ca99a6886b14849272b4a4b949998a56b04d2394869cac5acd366a49c315ca991caad70bfc7a905206ad848ad50c56c0c56ce54653ca7ae431e12ad60857212c11033b916ad10e21cff4285697f09818b9a594c21a84b1d5a7b5a8f53047aadca198227d0f21503519ac429c226eff86ab5cb29)
(br 86
(k 7 5 10 0x2151706784b3c8a97d32842a06cf5a86515eb586ca452d49968949a4935788f10a81a04aa893348b724e07298488698a690939bc264f0518a868ff8ca72454aca8c4169b03034abcc7a8cd61220610b5940c33cd59f096ca946c99e43486a53158984a62ae57f83661b4d4164e990af212cf314ff1e89b0ca528ba51ce44a59e57c24c2e1)
(br 110
(k 7 5 11 0x232c109f6c89f205462041d5733318e5ca4d830529251b841d6064658e4dd1920a52c6681c25b218f030c287c644266e23d8ed951a944349a4358e0e6938e42162682d448992313e6b5c847d1e4e756094d12624cf549e82757284fcdc11f3739a2698c35b248c93913639474713793b9433d8ee18a824e834715124c329ac4552723afcea05c9d485a8c669ac1091c5413cf654686524ca75a0b95fe99)
(k 8 5 13 0x4145b8af485c2c51c24a45392624cff35d042dd1e09b49c55fe794cb9451851c24d9818bf11ed99588cc85fe42428d0384afd8ea50c70e91c319a3c5447b654a3d4538a39d5730526270871127a8b85fe13e49c5652e95a8b50f6e10437f8751724f9437f9acca1d4d93ca65ca5d16a20493add8a15e5256a8f70853489a6f15364dae51055b84c60ac726b1532212d94ac829b25d1c2215158bd6c17470a8ce6414e1958156b30981cdc8c9150d7031130f22a23b3d464156e364894796a1464c9b48191f095fb1d4b2d0651ff29040e569315932847c0eaf437fd053212782adc39626395059386cc4ca69cb275b9024ad15143a0b95fe99628e95a85396b591069916ae9283392b250dd2242a0bfe5608f96a24990ef419cc0c7490255d1e45d6a2152128315519a54b0d))))))
(br 90
(br 82
(k 8 5 11 0xd91c46cd7c50dfe6c9ec8687b1ddfee90b970915a08869b486c9e624d6128f1fe4455910d93d7c868759babeb63fcaf0cee926e1dd1593a8cd22e4425fe2e48ac36be0eb371ad5f5b1097f95e4dc5cc36be24e67748abc34b9519a68e9f1275c9b2414d924e86d06062d2ac86cd66b656ccf2715e27c8f93c34938930aa7581887a1903384f6ff74cacac8849b51e2246151882a135b638870ea8f07bae87b34d0dff0f)
(br 92
(k 6 5 10 0x57a4c438754dc3c2bd262353ec111a4b5024ce0a10ea78788772830c3424cba21a9357a9c24d0a3844451b5ba58612bc82a36069b3a8869c2610613c93d3e8f03586b40c9d3ea3)
(br 112
(k 7 5 10 0x6b1fe94d741fe7926a7c27d2608daecae520533ba4c93cac26cc29f7fba4388c2234e594a8c8482bd76524a5097fab428dd224e818486109e043a384395ba4c28d25249e12810c2454a7958c5729e4a68f)
(br 127
(k 8 5 11 0x2bcf669043abcd2ad086a2b2908543c255a81049568e92622bd5b293494f50c93a14369164455f5504d95f4d88d1e127510a214d2998c1578aea1457829ab6127509b5085d2aeaca1cf2484196b25d05343ab50a69888628c2870f6af40a7c86898a7c45a6c9389fae9a5d222ca190e85848a727c5688515b03a698e45a6c3953621498a128f4f90956a1e2207160a7c84ab44592b2bf3715b5781a6c4f887576a26088729c55e669f42884a1d5a6994a3421c8b29c2fe429b10a57a7dd226c95ca5ea0a1a3d0a45a6c3b9474dc3c4293657a7e12bd)
(k 8 5 13 0x39440a7c395462b472a8cd229c51902691d2444a3314d30d4f84292b8aa7c52d1ae50bac77a88514f4dc348a340a859e1e436915338670ae6d08e6567a051ead1572af334288d1c4819ba7e12870e931d2b5f8bf222215b2c54f83090cad10a9f1468d20a4ae52f50674992928ebd8ac24468ba116752361b2720a3a8752194b297054987a8858490c728e2a346845c257a3d14624e62236130347a6c94937434f60aa87568ad0ad9bc444a4ba05788ab4d287044e526b032c24968756a054643482a1b311059ec247a8eb2b0f63ab942526b3488acc43286594c250221484a1a6b3a86911e754dab52629a43d2c42a4f051316c9d46c8611e4d9aca04194329d4813087b21a6342ca4204949d2659883c90ead84cdd3e1030d49c40bd44f90f94c257aaf)))))
(br 81
(br 82
(k 8 5 13 0x4250d22a6c9093648e86abc589b22c42eb660a70a3c589318a90d25a67ac445dd315428454b136cdcb98481cd1edd10347bb5b35526222b3710f27429334dc2f55d9bc9db20d28d8484566e3a55786a1449d72575190c2af9bc248485ec24b928b668e9f2328a92d1a4348ca308469853e578acd759f372061855e137439948d67b1e1213693884c9d068f0d233d8e856cab4449058490522b5b22af50e7096390904b23d06855cc3c8b935ad9210ed41a3c90a7d7205fcc4ceed212ad0ad8cc4c386ba11acf9ad6d8e5942c5c31917a4255e4257f039b88989f43a1458a8216283769b61b39)
(br 86
(k 7 5 11 0x25a141a434c369ecf292418674a69e107294f9298788510a9f6c89198f5b10294d3c2065b3767c24638c7848810aa36662849ec3648d388da20438c34d287678b12344a62add0bd96a2a445b32712d185023c8949a51b0947a6c42885828852130543939454414da26a654290596c25021c4a1ca40c27132903374f894c34a4c9c2066e36529a1c257aaf08f2a937938812bb29309cae1)
(k 8 5 13 0x44a64a0ac476a724b62a0e63d90e9910eb167c4c4a532f51320e6b12859e47b844f88f26e2329f43c968721e36572815880f3314f9ea8721e1cdcab94c8b91735513242652185730f0f5678b958b94dadd136408e5438849294dc3d6e1a4999da9f424418c78783cb1d2972bd5621542aa7c72a6c4f92d31c53ca5caaf0dd72a72f54c88f0d220cba4a55ee522e4a4b17292912953a65bb0f5ca1467881479297a88123dc2105909ea08710a7325a0612b98789bc8c7aa4e99a3c454f2938797aa6438a5221e4e11e2c4ca4b2de12854faf47086ec25396787aa14c147882c24424b1a1bd4304bd53e13298787aa147a9c20ca610e61850b2984af4184732732984b053e1cc949ec86a1c9f0cfa189f94bd46391e39b85ca8d)))
(br 96
(br 70
(k 7 5 14 0x6d27cc709f23d0a2429f39c2423c768a3a161f7b4f8ed206e549865099d5cd6791337295a1b65293218c51423a98b0f018a2d299a53e4c90c4cb1c8784cc868f4f93279112359b50e292ed05f628d623cc7a1b949ca8e21dcaa1212628849ca62946429f39bfc28e8f3a88f24253e5642ade0a17c871067376882c844c521829e53eb9)
(br 94
(k 7 5 8 0x6cab64eaf05a4e74976843a84448a1abd0a9f74bfc368ce2152732857ccc94c3d4e1cc7fa1d420caa106533a24479477f8ca854fc244e66626a790e643a844c8894fd243c9434d6661425936ce5fef5)
(k 8 5 13 0xe6850da1fe7376a243980da757f9cd0a41a841fea16e85119dda4c43cb940e55bbfcd2a1368f52e44158e222e5369412b2e576abd0a93081429271cc949fea10d9849339b8ff133b3a7b0994a15ba1cc65172628f533a241cdfea12729b821cca6914790ba432ce5fe8576a7c0eaff26e9483585934abcf50a2b9075a08f2ffa6b94da27c3985f1cceaf506da08d218e852526d4387acac4cdeae539bfc4cd06394ea24f2b0ea1ad0ee54a4da10e6d25218e933abfc4385f41c3d0ab96e9051ea671720b9a1bfdca0875cc3c5cb9696035ae4a3699c9b463939395fe8528e4fa267a8376928b98e7511e6e9b57227c6e9ac9cda4485422868611f210db3928b95fe7376a64428a11b2858487107b99a04424e240ca55e0d287222790f635abdfe1061076f4786d7fa1c464ea23225428810db0538abd26ad)))
(br 99
(br 86
(k 7 5 11 0x21c4d8d952a144586ca94d614a8b2fabc2bc4976818a7b4d95e799684c9ec2bd3214a8f81c44429394d89957bb5b21db392229914b50ca62b311624690a4a4aa2324cd1e2a10aed021c7728a15daa59cbfc50c82c0cda414f22c482a9516204a50b12f95e650a1c0cea589e51e4547f95f030da8f0aaa111e794382bb5b7f9848288f439e51b09)
(br 76
(k 8 5 11 0x98b74ed262851425c8f32128226c436971198b645761a3762a0bf62c848c8cf6ec55c211976a15ff2b2ca8b8678682961b313858a2141b6d2a5085469d41d50aff76ce42672d829156e85891a85375ff0f13626caa44424ccb43023359458fcda2e4eb575783b5622358a730e63b48758843995268508a9cc758694308986d64a614499d642a2acd0ce74976954438dd42ae5fe119073574a6ff3c9744492652551a694252cf26d23203d45865399759e26d5b7fa35c2e5)
(k 7 5 10 0xe51ca8d1b20eb4387a946c87b25a6cd0e1e2bcff08d50bd5ca8508b1cd4a52c98a13434d840d729b22249a849897252d3440c854d9152068550ca5feb70f2428851ea875886e9e4af0849d5026d0537aa144acf2212750872b36a3443e227690f468791b48d70b153621e9c9397aa144e63251dea28f3998c5422f3976b64368819b67256d0587c254a8f)))
(br 87
(br 86
(k 8 5 12 0x29440a32ed1398689bcc4446af0d3ccb494a1f1512912661142499b4d2464a176929253191fea1708388d6870ca2b9ec23d0e2b3293d9b41ed2621a7fd5cd68b4cb942866a4b59e29e53e86930ffa1cd4329c66627aff4a41d68735878831c25e894949ac9491907549aab0312ccc2f5fe94c3cc222c7b159ab8f6830f665049cdcf640d5528686ff14224d4381ca47083091d068f3683acdc25a86bd3cc2424e6a20c5ec268620c7e0d261948769394cd64266966949c4c92624ca3a2c508cb4b3dcc61a264528791944cd6e97110619cbb43c8a530c241e4960aa65212bd34c9d1ed9)
(br 76
(k 8 5 12 0x21a4e450bfdda752520f6bf22246672ed3a8ff87c544f9e45e9ea1ea76ce41a61a3fd3976c84ea3b4ff1da96ccc768ed7fc853e17ab91da3b686ff87a1427d7a2724fcc5dad9076a46ff358ed0e10595c944d6871da28a2c7e0cc29ce615d1651478931b32d2064d86b04f89a4e96452066c91532d3424eb2ed3d8d921a2e5db4304f1ed268b1034343847e73a1881bfc733da84ea1155065a5d1724a6834d1feed1fe29a6d949447f9598686521ea776a850ae5)
(k 8 5 12 0x27c4346d72a842853e878c551d0f369b2a513e39486915485da9f509094647fa1b4321a71529728509f409217687fa7d8a4a487a6c3287fb84f226f0942a7d7a364868bd4ddfe852126c90906b8788c9467a84bfc41a430d42d0c426862566d70909084a1d066d9b8389b61a7b52ba41ca3950a935c8e11093aa0476843e126d40b64848b94264287a144250a3d509369213848ac5c599592d424851157f9ea56d2d84a061ea75e841a33211ea86898a1a12caa7576ce45ec24ad9da213437fc3c8c841d35198a851e56ff9081c319149d4385fe3164e831da7088aaf4e17f966723840e1534ea47aea0c7097e1d57aff849b482893c15062f66a2f505958bd3b412669969da83b0b654a8f)))
(br 108
(k 8 5 13 0x37443532c51321da3c962752651ead0a6c0c7685d2223336a3e6ea50993484d9a61a5fc4c10669082d1d1f375289b43d7a2f52943c2dd033a8832f54a8f56c24348c54e61a394a16785e95a690f26e899508736785f22c675fc346295a314992a85ea828f0f21d9024313e3c9ccd32715a2b622375321324f9cc8f76cc536093589291951ead023cbfa3cdd361442dce7334faf612262691db3306984a0c679114f89f10e4fc9d0217b0917aad2b25e8ad989194accf1596e9da559983321cad15a9b36944368ad84836c164e8347cdd4a0f30d087af4da9b0931dc9e5661e14121e731a51edd41a957285)
(k 8 5 15 0x33c34a3cab8264d24dd5e5313043c3d5a2072910e795883694f5256eb107e4cd6e6b08f3693d5ba6c588514283f36a1d320ed4a55a8d0388db574a4acd250e3749b5b87547ac4918ed438a09dab715b525da87288449b4589da4dadc2fa1eb2992a8b716e932843b48d2886e96727add262146d1bac797442bb44a4d68daca64d2ff13208fa48b746ac44cd69a694f888abcf4dd0939e8ea6da0a65fe1444cd1edd234468552492b29659e675929a6652f515a11a0f26d234a63d8791628d43a6499ab5fe0d2b1264ad4844c9b51ee1)))))))))
(br 136
(br 114
(br 137
(k 8 5 13 0x5691a0fa992ba6c99427e1a24d5ab513e8d3483ead48d2bb4960ca433d8e1eb3516a568a7a3446ab5834d16729253ccf572f8524d2ff16aaf458b5152a32b422d5b1970d76533308d3484fd0c7fd1d8142c84a58d99b88b182873292920d9e4dc9d183212d53f2715a7084cabd822b44c91a574aeabcfac19484c91a574fac104c93e8d1f583217f856ca44cc861a48c27cd99190d908f4132af27ea7194e8c129357183430732b28b4c90e7a843c654aaf15acf6389d142f526e509f4c9116a50a53847dc7a7c9b8f64dd42cf51ce41ad0a4d89487b195b2a90e126ecec74c8a90573d865a6925460e1ae9242bb0d34ad53e2d426ce657e970d4dc4348b52a8c33d4a18ea5aea144989f24c26db2429ecbe29516ad0ab9f652089af9961a3b47d2529b9ecbe18e9bd34596da0d6853294b4dcf77f45a655f2d)
(k 7 5 11 0x13f4a455d4a11699628c735820c8f30abc47a2d5b2d13a28cad0ad999369d9483093f46d258f5d27e16218e735b836a0cfa1528334d0c438b12d55b37948a59946cdb42be5a4b4af6c823d172d5ad6c4a55a116ad5a83aa5a792bdb33793c3422c31507432824e571a4a76462d486a665ad3e4e274a18999154c9a69e18e8d19e9914e8514dcc4e851ad4d21466941853539ae52f5))
(br 122
(br 156
(k 8 5 14 0x23ca98132ed47d4cdb152523b666287233fe1e8514347a5216f274a42dc7aff0fa1cd068f15e47a5357368b917e533b66623c99454ff87aa450a9e2cb230a191cf61e24c43d0e3aa641d532b918a5364e8f368939b4a69f5fec12621725323652c726227a48d735b3b6a649e1a1c22ea0c60c4c8f4a44cc34fa21ea91060f73d64dc429e7a4f57213f2786d6ced42886aa4868734189f8994e8546a8c27c51a3411a8f3688d879d42885f4688d42a64e1918c106760ccc13283a78af27e261326586a8e4e1de529d)
(k 8 5 14 0x13f548af4ec8c938a52e6124e85cc8c47ca44793f23d6f27549b4478bf13acf08d4787d679a61227f232a64feb7274a62aa311e5787fd245cc244e949ae823caf7fd3526c19988d23c2e67e434b92d2ff3baa45c8b947b043d88f434be5cabcda4c58e4fc479da2e61254d833308fa98b98493a0d2930f61fe7b579d48690d47add5212753609b5074707fd358244c42929aaadd4619f234c48aca49e90d53a856a9f2627f98e31d239e8b911e7d11ac710a252853692946a8e124f431e7e91c543a899ad8ff0ff3a9b50a11e525ff273ed75521123e927290b9918c729e624f653671722e429cf6af498b9479247f9136399e0fa5394a2d6ac918e57e7e16ea931c63d2eba22aa329210a5176aa44c8eda4851b3e122a49927eb6d262a9d2da9e95da18548a92d44ca76bb3db8d4cb6ae6470f))
(br 134
(br 90
(k 7 5 10 0x47c849faba1734790bfcae88b968549d68e4b494d2d93131692bcf62bc4d9729bcb496913a5d1d3e4b44f88b96c4d5a14a18d5e47d2c23c9233d172d057d2d4f5d64cc40ee42ba53e11394a7d422341267d9499ec9458872e44da2c5684fa6cada95d26713e2bdb240ca5388572aa4f5ca3ceb27)
(br 108
(k 7 5 10 0xb11f4ce751d21d4f2ad09db6b141ed375682fab49f26ebf62cc44d55a2258a264569327528e4eaf26a9092109962cc4ea4d42fd32c59c92926a4cabc96a6acf56c4c2e846479279392962c49f55039946ab2747a74eab9)
(k 8 5 13 0xad0ad9fca494a62214a551c9c295fe9492914a568ad57627316383da942dd4a9f0f2ad51863b1423546769f4b90b4abaff2ba51ad3318c8a393a955208b31e6aff17250e072902655e5299547274ece4639520af56b1d8a1174715ac70a20da51ad847a8d0618a67cdc5164aa54a33c296ae8318a4e935295469f18ac914618b3114628cf6699b87d1335b27eaead898cf11eb719e47a74af07d2b445952a532a8e4f2d04fbfc898992bc555624c9f4b94187697d3e85127aa827c928f264fa0e75506baaa8f035c9d53a2bc4c95e2653a41628a687b3aa0c9d27ca18cf348a350ced9c9926b13a519fe2149d28e2627c7fa0c1b4d313a68399ed272e476c4c47a4e1b6261d254a74cb4d3a8429734f3b4694cd1d4b21)))
(br 118
(k 7 5 11 0x4dc9faab3915e15ea34f88ccdc53a8c7d93f27f199bb1e72609390a35c95a0c2af2e4eb55139428afa1833cdd8e28d722a7391539ccb51ea56c847a0c5791ea31374795e14a755fb1e2b31051cc50a4cc856093d1b3310d99b8d95cccc594fa52aa721a389d3655b13)
(k 8 5 13 0x10e1350a2a7372e6624926e33c67aa61211ea970ab44f8cf34842a8c67b1d93130a90af2368f035288d0a79c83ad1e072170852c844654a4dc57c4c47c9d5a2953ad99a81533f43a95270995f88756c4c3256a2653915a2b53f130c79c91e31d33194eb865ac511e648a69f55312d32abd3e13faad3447b3c875288f13e31d9e33ce29b0d2418479a4da8701d696690eb5b18e4994b55ceb539babd5a4dc8107bb8b3c2d66e60ca4479163989f30652754e88790a36952af1521b411f5b36a8ca9a99474f66ea5052a2eb642453cc4da27d3d9b844cc54d94ad48488f26d6a2949b2a54610fa5cc451c9d5ead0ea2d2739b92128e94cddc2146ad93a75d315)))))
(br 116
(br 134
(br 72
(k 8 5 11 0x2728513214b5104ca6e9b138a95513af52b2a5326732b1524289941a722a67e16a694e627210894395964856c54a88ea1693fb0869a5a969b2705fa35464dcff11a8526e28627155691523228d2146a6d3a1ac7b0ea4d95d6b2915e296f18b83dabc2155e83958a91525722a5aa7c4f8ad295462b464a94a5ad4f6af898ad2945351aa915294ad5fe45494916c9146478a13490ea50a94396e3c441afd468d1b2294b52b9d64f35)
(br 90
(k 7 5 10 0x1130d2ff1274d91317e8b1ea679592914734c4cf50694288521bfd3ebd10e146f53fcd22531356821c4c26cd29a86994bfcea8d22629a67938358eb271139084999e4e694f86b10c4f8f623c89d04da7513e4789f3499e56a525627dfe224479242257a8b256909d54a23c9aa52890f647924485121ec7194a2d5ec9)
(k 8 5 12 0x4d4a30670cf473aa7411a9d4789ab64bf5b17a26ad95689926aad26a56af49a88aa0d5ac951abc9c969a689b1a6423244e4daae85727c34a3d1b5b2721e3590af81ce5164e423562ada8cdd46a516e1cc51ab59e4f89aa7267ab476aa41a55a1db514fa8d0e27c51ab418d461a642419394a55a8517a8a83cab5b335579390d22349d13acf2be566d1524e433e2a6993a8c4f8a190c8528cd32152c4c30a6e9485ea144189f42a9642214750daad047a1cda0eda9cac47933479082cb212acac3d86d3bd1ceaa5548a54a4588589d54a6d2725b4aa2654a22d37214ebfc324529932b7884190a3acad520ce7fca53a0ed52c54a09da9d14a14a4dd3447883aabb656a9368f122a08d42d0c539cca44f8676486793f398993913f5b41c9d46f5)))
(br 138
(br 78
(k 7 5 11 0x56ceb271479185ad1e4e898e48c891958910a3a386348a963d93a6428f135293f49c28ce73784ac44fe9252656465494ae26ed08160939132408c149a46264e5eb291264f64e2431916141cf45748156e4e94cdeaa1264f9634d0734f51f2327b274868e44caa8f29122694a6c44d0636ac65606758c642049f6290623c4799c399628336d5c24efa24eda44e4615e934da45210a7cdca793f1333a8e72e1)
(br 86
(k 7 5 11 0x264a516a51a1c49883649da24532af10e2631724e8319f1351884d5c8ba8d5e24467a8c4c86d5089949abe6e8101ed5e914c89929592f10be5290f09176a1c76a655e48cb1051a1e460cea314a912d66f358486922e528cf116835196b350a3349621062ca45334d93a3c147372a69ba0c49a64266a2c9578b508151abc2dd064ca464e27c67a8cb516a9b16a20546af16e4ca462729)
(k 8 5 12 0x2a470c8423d2249c2c633132fd52a522626c9b93748a4dc210ef11161d68e8f52ad44d4c93858a22e8f2a54a15170d6c70cdcf15a83254628d02a52d49b3d11e579e29484889164abd8a09b26e9395b8470847a4d5ec95a91744ca3a324649ca8d024aca9cc450881a328fa38a340cf66ee1095dcc5f8a35783ac251f479b937297472424dcade34d529b45f6628985fcc54a60845cc55e5242a5072b1175189914b17578af0a541a4451d06a3b0cc51e2a4195229f06548abc24cc148cc66eed)))
(br 122
(k 8 5 14 0x52c3d2729a48eb65cc235e227f434cc52d534ea660ce8151d26ca28e9b235ece42a54628d7a28c51af64e1439193ebd12227d468d78cd41db235183691746a8e120a34fbb5823b55128c5a85196a8d4e69a76d24a59518ba9c3b68e3b54f6147842a94ad96e5343d368a70f62cb0f45d6d1aa913376b04aea4e4594eb57f8c9264b50994cd0a5a8b5a69745aa82132c99e91731499a69b4648a39a851b267a24447caca314eb5a6a35e331064a257a49c4acd2ff23d1a296aba7455d02bd16a27d468d1225389129d465317a2353e27a9f0a34fa356a6978840a741d47b4ea4417e854697a2353aa314e7329)
(br 118
(k 8 5 12 0x52966a628c52a9c5c6a73742abc2be7208742a966ed90ad578af2a6a31321e50d221d42feda55077204eaa5136914e8959b50f13d429474ad4b511221579bcf54b3954bfc57a82958a392b2d34752a0ca70653994622ea52655f5398846935509cc4ac9f89a628508549a4447883a38132731f8f74789abc214c54191a26522256510991ee8e8c8a0d4ca6d1d9195a0c5b8469ee8f1352aa44e44c9550a4e54744d2b52a75ff21)
(k 8 5 13 0x43d2310f579c255dfe8310a7090f7fa9cab9c337055788a926457b2662192b52748ca9a5054aa97f8b52745a93aff70c84998ad6c9391b29cab522464c9136488ff60a36420af6cce464c849b8f1252fb2471390c9c4a5e29082250a29f213adb58222644d3f215abfc608ff24e8f5a85095f3328e722252111a1b337339d43fd12af0309cd1a52a8c7893793847c9e8eb50a3366323651393a724846cab7194dd13a3a153e2bc33a8c2fa3c24e8f11e8b6c84fc9d435192757cdc49d5eff56c257b35)))))
(br 96
(br 122
(k 8 5 11 0x12724e15e78c9c87d0e574124f090ff768671ca3c4cf49a08a981cea6dd76d265650423e8ebd0e5a0a6451823d6b475ec9c3c4c7a4cae9b1510a3c478c5e8611778a7448a4ea391750e1ebd84cd41da654c8ff4f84cbb69223c1cc7d4cbc55d2a25451eed418750ff95a4c23d0e48dfe9f10f1cd1e7fa65ba54427eb63751f27112a8bb4a3a962934716e9128e4e99a6cc42dca6c5532256a0c55da21e892b735043a6b0f40bc4a114627c5150c9c3fe1e508a195c557b39)
(br 130
(k 8 5 11 0x4ccad15b191ba376829493f081a8e7547b744ad1e8d8c8f13b4489214794b4f8baa1e1edd10e21e1e484a7cad0f47890a96734fa3662b903a8e6b79889bccc9b95f5d8cc242b656566621269f2b25f8d99a86e6e1273712656cac9582f9b4f15688ccdd3e4ccc55e4ad330a9cad53212962a4429534790cc43a91a4ac4685f48a7ca32e89f23d2624298bec49a9e2a4e72b5bc9d723744f8850754fa45ba3ed2127a2e4eb1946d1c788914688b96a20cda8f49ab6134d)
(br 118
(k 6 5 9 0x919ac4c4c88d3d93e28f357296d17b652ca2a58a5944fb16a62653972d3656ff2925049aa8c4ca44a489fa3867132739b899132a49269f95d5e262066315)
(br 138
(k 7 5 10 0x15aa12aeb50d624cfae513e10c737f93784b744253a6e8dd8b827e27094e652811fe079899fe2266748d347f913949f5ca48c4fca49189f10ae594bfdba9910f7f8690a3569f6264a49f1478ca52ff6e847ab4912269aa8e9ca847d81a6934da3ad612bd)
(k 8 5 14 0x27d1a4cd3709d285233914648abc518a32a6af94848cdce60d62fa34a1a453a9f15e11a9f29a5f39844ce69f4cc3aabd0a2aea787848aa67511a205229d9cc64a189d13b390a34093b0f09d87bfe32f15ecd4a68a6d1e9e245fe21eb91fe07b7fa7e2758e99ba8ffa3d350a245330bd1535787bfe6a43caba9ab515a3fc429193aa3e8e43c739eaf612dd2260655c8b9525fe2e5f63147f9e626112b9151b687989bfcdb4d1fe214c78987fc4e6a8d9094f1ff2b0b527cd7131729ab7493cf427c9ed5e2719139898af8c87d994f10acbfc48972899acca6da6913232b99e89ec4dba9909b94d5769290cadfe05f2453915aaed5d0eff10a519fe535229f89a3652e5)))))
(br 91
(br 166
(br 72
(k 8 5 14 0x17f1317b3514a465139ac242f5559f8ad51e2629489af6131508b7f839c4d4611995bfc5c9745c8b9479fe9941bb4364ea272ad049ce55aa97f8549db211fead8992b2320eabf54d1c11942a658a18e42a654b391136289c9b54b212274b988751fead28c568795eb664f0d2429487690a49c8490943106ad94c35fe4844ca5290beca7890a668f0d93b949484ae2a994193948c3e8a5b94ea5f87fb951a0a995d454b34ca6e62a4ed10d9ca12752f44b69278a668e1094a51a3f2521948d549d478a5a27d469998bd439a66236424549ac66127a9190c7958ed524b9a38b93b69f21988d929ef11ca2248311f5b549b30d1b2194ea1d5ea46ae64f05)
(br 114
(k 7 5 9 0x1390d226e1a51c84519532910d6c8a9cacf12430d52849cac21ad947aa573270990855ca4c26c419a4d652a2e420d3430f224d0a2949939cac266b293a2ca986bfc1ec34a151e26cff45899132ff368589727f8852367f2b163296384c89946d9d46f5)
(br 108
(k 7 5 10 0x993a8f12650aed31415a613a89942b740733c50719768a3c65baa52562b61ce56858692b52c9c2f44fd0b059588ca94869da7527e622430514a4652b82a0c05f39a6e1a82827a4d5275a7ae4568479d54a31c1cc8342ae63309)
(br 84
(k 8 5 13 0x2830d21a8d0ed86afc23d5a415bb090ea469e210386a125f9f8899ec49c42cf4ce1a5461d4da83112226aaf15f905034c34dd4cc8690d98925628347a94418ed26705498ed25747063a4e5641c167e2430524e3686139a0d1eb90ad97d989d61a465da2425746d3ac3463a3213d41aca8529642ed95899a2c3a8ed4266a4662a6956bfc1b51e2fcce4fca3253574288f14a2250a6d0b93698e75a38990e66d252a31da49d294c99c7f8ff4a493a536936929639d6721cc2fcfd4f0f62e4b22533f3388f106234ea85399b42344c46534a4dfe47b1e56f5)
(k 7 5 10 0x3d41f5eabd21aa51ea1b444d123d509131a3c4caef152a0c2133110a4a51af5b38f155c8a873429722e498a95e34713178afe2656c08978a94b9ad9ac428f52270d3e842912f152afe4e9f1059581e4eb21a3894a2a757a91515b43848376433121a849eb390dd4d8dd84ab6de23410b2b4dbd67e56c265da14a6d7a84c8e2ed90cac428d61e43c50a8d3d884a2b6745ab5fec7)))))
(br 156
(k 8 5 13 0x7a857656f56390d2e4f572b2449dca7a8e518ef518f1386d0445452b666218f2b7a839916c97f8f5a0bb45c8b96c9ca848e509b98bb62a24e98972d912b7fb1c768ff63a461a08b9e9da5caa4768a92e446942549cc8b95b1deb7122a2266cb143fe32aca961a2423661b2715908b576574186bfdca147191063588aa8e9e11e8329ce6295724acc55942e4858ca2b474dcc44ae421f463a96324662a43490b96b2ff7686b22c5ca8c86889a8e5b41053a3d52235460faa3a094c868739692d51bb5ea991b218e93c0cfa364ff44d2244d4f1fe89b1e2a0c7a190329e419f656ff03e9278197493a9e7586ae5ca2050d1d46386b5194f72a3422c459d5323e8a9244a34694deb290a722b4f8484fc9e1a3c43c4f621a8d35a7e262e5132271507d4fc9c44d3f297a90d09186c9c264918683c5230d5fc4db2bd)
(br 148
(k 7 5 9 0x10ab9212a31fe364a989a0aad22642513429132269f51af4365093a9315189f25ac72564260a426aad942895ae434a0b092129abfd52dd0c97f89b4788506942bc41cc899a50a9f51896afc518b93994c398dd5f88d959a552f50a92152621a7326719478399590c7399a4aa8f1469f7a81062a5bb5139bd43484c9cd8e17275106ad48c35fee5)
(k 8 5 13 0x10d54cc472c66cac9262ed2623d5314da27410da2632b8685c898a26ed48b645c9caa98c898bd613710c739476c4e420a544e5add0e69f9fe43c63a15463fd52ed27ae58c82a27354bfd2d0c927e2721126479136c88f5486b2954609f76a146cb145492da3a94e73186828c8378cc43994976843cd67890f39a8e832d7aa64122f121a9f8988ccb41cc6b96a1478cd6127a855667194849ac2451c4db2bd0dd909e2564f13755207354cb5ea3c61229f332825c5416ccac26e1f2d043131b79cd1e4c5362df19a7c857305))))
(br 86
(br 156
(br 134
(k 8 5 12 0x3b58a2bccf52a2ac71da133475789945485528c56c846bb44ca95221da3255ec50855758ea51db159b97c8b99e534b143959062925226cbb48ab255e8328e2645ea14862f55e324a512938af54626445a1c5e8f2265034399c94abc428a51e4be295068f48c9cad9715366e4dc57d0e5226a8d2644ca741ed0a295060ca8b38abd2204c9ee8f1927e2b28daacac0eb29a18a5075bbd56567163bfc33db22358e5187524c9a8bd6c9ec19359ab97d5e2347f95ebd488ff1322457aaf18e53cbd51b3c4c89928caa5366212667b244c69a990f2bd5788d2643fceebd48dc47a15ed91fe7715e4f90c7f92d10a3666a7b57a2c57843abe6a3254327e634b10e1279acb57a2f44d50621cf3514f81f66abd67a8eb713)
(k 8 5 13 0x295b228c9112261122519b2a50a551a7e26f1067a05461854b0915e28c51ca6273513a117186b220424503135e9932d78b14132a5898c744e5219ea506d22ca3478934eb8632e50d92be9fb1eb628c48abc328be21d5e42bc50626c9f936c71b2246a6af9b842a56294e2c708d548a91dce22466e43099ab8852a50e091389ecee43c26506914788d31c54e1e1329141a3e562466e8b7fbb49487d6388758935528a52c529142c77f81f4ca41a2c26d233753c45d1e15e473258e11747a0d473176847b1c9692244d46bd0ff5e89f87e53c4ec4ea6a331d634d147578b17f8a32c8a314753a78c753df61022eb1951d4ca3b1e273529e21ca6122831226589ca61315))
(k 8 5 14 0x4de7e4fde3291ba10edd2189b93721bb5e319041abc62a744a55e26d3a478834dc8f1369d266af30b9632e103955e3959f3715e3949aaa59f338c8a8b74a8b942be96488e510251ad42d55f4b34c344cbc6521c29d26a72a449a992a906994c3434858a149d8ca7c52834ca61a28c99132c92a28ca94a6a333778abe5b13035a942454ac711e43e6aa916221ec721e8f52b65ba15f5d13347a15da32458cb457b64a8ca41b27b5784c9943d9db3727ccfa88c996c4c96864cb54628c76abdb2838684a5baa389b0488ca8541abd26a921f2d829051daff2fea4851a947fa15068f0a8932a5296c98684cb265a09952d446cd2dda4ae0aaf78cc49a8a915257cde0a4d4b50d64ccea1ae5aaf8981d4f6ff2b24a494b1dfe8713a28cd92750a9f117325059886390f51a9451c16320d2a92b2d994a3dbb09))
(br 122
(k 8 5 14 0x13506b22b242928327e6a70a7413e5fc4c9aa474348893d3c2a9722fe474340af4878879ecc613e20d7f431275fd3cd61069f39a3423491dfc1ad023d8a12bc4d9e0f29d0cf898a798d4dc25e84f9728513ae114e14f89a92cf4ea04a49e28691318c899cd9222d3170a34898a191af6e23d24613285252bd5c842ae5f65310d2460ce8b93a759e2865d0a9c3cba8ac8c1955d93ab22be474d4c92314244d8e7d10648e2a9d7089948c44cee0ca2fc652698d5e1dd72856491309abc4c91cc9c9889193b84418c75f8b94f8831ac9b12331678f54a10e19435afd3f2717e21cbf50c8c6489b21e470f4689a9ac4f8793384d3ec342bb0fa990f109a9a762b235ed6c638812e68621ca790f318a8bf087b0bec5c89ba4a2a264b9a1c3e46ed)
(br 134
(k 7 5 11 0x20c64a4294b9429d324dcc442846d6c5789141a866a02fee26155522850c9adcd57b270bf33c48af66a192cf728b122a143439aa0423592e513e5c91548af44689f2e48aa457a27b88e53241233564af4939ca4b57a25a9aaf6a29f05ec9e6a72b3eb71317a9088f4fd5319e2c50ea8d0c53633372e420d168ad6e6212215ba89169b03938bd083a8b3e26a5)
(k 8 5 12 0xa709d5ca9422d3ae10ad996a73509164902575532b77522e122bb5b424ae8d94f55122ea7195284eabca7ca66b130a7c659e9491320c9f5890315e20cfa44c3ea7f3767c654a0da8129c5f96b0a13ed4e3217e9dadc4d7a1075b07d40d061f4a796d9fb3c933714e29e6ebd14e5aca3db66e1f4b129e9e9d17e53c8b8c89f5e8a127d3a2fc4fa76431370c54326322742fb3d2e95b53c20e7acf3687b1726b3e91a11eaf14a46a6d3b19709154a42140aa8942cb532c908aa32574c90ea513aad89d0e14ec66fa2c470a948ca36a29f29e29e9d2d73726e7b8c9370d74f8ab3e26e52ee5889914aaf08552bc4a729e27d4ab9052d3d0e3258e4fca55cbee62ed)))))))))
(br 149
(br 91
(br 84
(br 130
(k 8 5 12 0x13fa7c649085d24285acdf420eb21073152839107315c8b97ac349f97d51e9e126857aca4174e61da732070d43dca1b4a0a336baebfc6e9ea2165222486dac48a6643606737f9ec988d9ac91610727529ea4b480a1af5126e1638b1c84398972f842a4ccf3f2324861b4f0794b8891123f3983ea5ccf1f5c88b2e46d6053d089a0c9c9fabb0d0da31ebb1910346844a9431e068d1c8c7217fd344c5217a92170a5220d1f0f238a3d720db0d1ba368b994c8494c54242f5869215ca269e3d4b1ca43aa9e6c84fe536390ae4be2ba0bf638ccfd0f262a68c72121e40642524469225713d8e7b21e90a2dff2f)
(br 134
(k 8 5 15 0x1172f0ff97b243fe5e46489c868eed041b966259627410f59789ebfca0ba4484af2f45a642fe2615ba8cd407541b1c3aaca639cdda850859fa62e57f824c833abb5721a498b244c5926d11e1b47341b1dea2423691e8352876afc2b4ea0eaad2350a4c5caff08da38c998bd420d12a53d92f3d444cf5769134548352a2452962366b33545d341d57e9c94f3b5224bc9ccd443c72e505f29d1ab287b0a7a897b3da45cb3f053b2481ce4469db514882b60739263513dd0dfe29ce512646885419d44869e9cbed7214f3f47c6388d4895110628b1e9a1cc46ae6862274727e8babbb47283fccb51b982fd1c48a5e7e19442ae47ba19a4a5a724e5217f8a39636d27eff2fcbdeb29)
(k 8 5 14 0x272ff949c255087a9dfe8508b7fa945c8b9538ff9a87b22c9952c64a0894a35224b479709355064e2649acbe1e4a494ae632e51298781ee7e9ac3c5950a1c454d168352c841f5512b4b689363d7429e9b654283e923399a845d754b197f8a6d442144bc669b212e42e9fe2466b2989bb42427d4b87fa651a4a4948ed90860c849a8994688b29499ae88d1d494d3d2f699cbfe2627276bfc42931a18c93b6722728b2693d7487fa6a7b63972750769d5fe9987bd42654a1328b7a820cfa8b7084ca940cb2f52b86c212f3abd51311e375064fd2f25f4f3db858e2334d272dd1ba1ba97768651134f0d22154b64cfe9a06527a9c3eb745b4ca2b97e5ef507d7292f6eb865315)))
(br 99
(br 130
(k 8 5 13 0x10a990aca169e2163e9b3d43e94a4846d11536b9532e113242899869822942153622ed610a9b49a6642ff10652cf21d4d926447a6ce6267712673d27e6cc342ec84295b251d631942ae43b58a5b5012e4ea3146518a8d8f85ccfe1a0837fa4c754293f0e1216b64c5731fa58c54344668a1d441d9e42ff819198aa4452906498b920691106854784f0fa8fa781268d1269190c0c8c92227a15fe3b433a150323e2169ed90ea62867488a142c84264ab154dcbc23d260c5ac8b949a34316b23149381a441c52656542850b949b05fe173217a86e92d488ddaec85c325)
(br 112
(k 7 5 10 0x917fc4c47d3225a899258ca66424647aa427d20640d032d48b144ca42dd12d09952a5b3909923e9b3ec6602e5162045cfcfb192254a2023ea3c3ea3e2667e737284d84b52cb4419427d4888147c7293f6eca41127d4dcbcdb15)
(br 148
(k 7 5 12 0x8ad2487b742653643491085aca6d5a2644ca6ca7ab61f1321a488c124a24a8d3aa444d845ab4e24f4ad4193992a15da555451427d132c16e8991b44961e1ce1b5d09915a4c9f61b3972bfc43d821ccd94d88cb046c8692651942a6dba4349c87308249a16ba1d4837da64398414650a9b72ae44291311336ce40ce4b36a15360b4d1672ff041a443aa16730d1263ec5542f5)
(br 76
(k 7 5 11 0x3b4235da5f0499d61a8ab74458ed434be365baa50504fb01465ca14772c65da3949f9f61d53643d4d9894b4e69f41091215372f86ae426c26d8b4187c4c394f21255897d0a4644063286a141ba6942bb434b95261cc6e97c568931ce1a76a443a8476287317c9176c843684996d0a0be7508dae95ce6e54d8912943a9cc5288939a14489ca2029121ae59c95c0eb3948876a250a2b33912325728fd16ff)
(k 8 5 11 0xb910d44d0af52b4428b92b44655a8576a6c368339847f9b50a4653323e81a1a731b2434e66d478892028f45a940b2909190613e93d35ce602a57f81b61a8aa951f478fc6e8913d941c189abb4294f6f50ce2444f49846b15d313928a0bd4a0b746e8ff81bb44bc49bfdda89d364226c4dab44585d1fe8ba08ad1ca394d9a0d34a205945ce5baa5809313a4498ed4585b0da98ae5372f10a325227d89b0a19cbd5ca0f29b24d73410a5106b9a088d9a941173694c497a63394882e68eed6cdc456856972ed4d8e51b54a234a548d361a4e4978a19aa6c528a514a9b97bd43e93587c4e2a75)))))
(br 96
(br 92
(k 8 5 11 0x4649104bc3e4214f4be535d8ca642260d6650b675a6a6424b13ae8652041c4d68d4bca632dd05b368dd9287fc4e9af508d0926b15192bfe264bc19e827513e0d68d106651f44f99e7209138a347f9133967a7d4bca61eed07e5389f25d020937696c6e9e417d3e6708220d322534376841a65ba733a93f0f29312e3fd2626693b8b740e65b4c82e92e1f3d428831cc9f07320c968910f4bad66b0b652d221fe6b02da44e25f4ba4d1b05)
(br 127
(k 8 5 13 0x10a9f0e6997ca34232e913e42be69b3507d2274d4cbd421490a365248490d3481ca4a6a1e6b4cb940cb4d2591a0c325069428509ed7e3e9944a68a8d13e122c54b825e434da9d06262443d91e2528f1acb68526a0d285ac899133393ea5e1eed089538e91ea4121f4926a749eb651019a863429843b64a20335494c21cc94d7692894b88527c89892cce4211f50c843e924be97358ed11e1f4a79d52f0f1223a66b192daf4a284e52e7d87897046d652f13928991266d0814b8fb0f7a92907544ce64ba34a2a529980835a5c9aa4a1868a738cb74409274282f8bd3ca5c819ec8c8469c4269d52e1d4499b41268da6c86065b488bd0e54854e5d11ac524b290ea515ba122a73689aa028d62c64a68506437fb58c63748535a644064e29eba5042fcda4c51b4d90a24e705)
(k 7 5 11 0x5ea7c0c6404ea975ea3c5e905a2bec7697a5f81d4ce652f6525a48d17b29204f60d6bd2fc3d90f4b94d3753545433afce7291f23762a813ec4c2642f49691878998a8758287b10a4c9229f132918919acfb154048fc14e643d3509187a2abd25f0540915122359018aa7c80c7c8a89920253a44b68f0a78aa06a6f5)))
(br 108
(br 92
(k 8 5 12 0x24b0512582a0421b25949ca6d0ed0e29cb9652374484bea7cbc47d1976d360a7d089769134050d0ca8192889292408f2a2945978891e643610c6329032582af429a758287320c630ba2d9f44149b2d9d5da4646d0e697a4b050974960a7907587a0215e1a26c8789b979360a5b5ea4443dba29a752c43aa07297294f14e1ac630ea5b4daf45e8e5595318c89b102976eca61a4cc9797b4511e43dba375063754f9788cb769b7123e23d1f93cf60a85)
(k 8 5 11 0x1190dd94c3c728e50f2368ea284e54297eb6394318eaa1264856ec341db211f30f47a942f521a2896a6b1f0dd4c8994886ea154b4512d8f896c7d4b5380838d348097a52c84264a5908a514b5903ea0d4a8fa6d160a204399034f2031f20215a5e97e9e8f24a5e92524b214c8a6c7ca5d3df23166a851250af2d24a795e8ad2722725ba9af66a1014dcb45ed645f8734f9590af815a57b2518b4d82a461b27135868911f6523747caf42f66b0d0913dca4e627a969195e9ba8b07d5e9196e8244e72576ca4628854965214bb8a4431697259ac361e1d445a64868f943532c50ea4b50d489164caf41d4e619d162524b61abd48c957f13))
(br 72
(br 148
(k 6 5 10 0x8d45453c344352e27f0d81bfc869fe434186b24368629b4925bfd2e40c50e1a4369b3153b2425d191364bc3dda106a7027a0699499f429d328509b988ff819d61ab920a40dc209b9fa5c86c0dfead)
(k 8 5 13 0x265350edacc1447e020eaa78658fa660b4d20687c9487a06829051ea993e810692c65c261569da38496c3c429c293c044c897a6c56a6324266028aa0b272022662ae1b0a3c4be324bd923b47912e98a4ec9a68a190a20d2f4149d3217c97c642feb2a6c9e0b0d2025254112f0f8283254f312a341868434ed4c96c98a7f0319227f214ca165e099b99495ce031f11a24e32a660b21242648734d84ca9c4b933019f9214049397d62d8480a6c4ca16b30da681e61b4d3848785911e2d4b893126ad458ed2068b1013a9cd369992bfc1d69a26c4b8eb4d76876c641da7d49a5c53e1a2334f97bec9b4c8970eda78ed7f816cbf3f97a4c3e94e26a14398733184d40429e7e932790d3c8a593c73329d60ab9))
(br 75
(k 8 5 14 0x484a2a1b4d233052422b68a5361a50ca1ac653311322661e11ac909e9b69a978850bf2f41a661a242990b4b7533151630d94bd4868c96292520a711d56215329c348fc15322468d20a24c18cab3d86a66d215a0eb6927a1ac933a86958d05322b43e8c6990b1a8dee530d15a4a53249c5893294c36f70536886a642668b0504f47cbc5046b2c4a09cd3253e5325878c920aa12024e49fc365282ac4828169d4829acfa92925404bd9a6a29990bfc87887c14f25ed4325a993688ca1e9cbb49085b38c149c80948c466436a72f2f90d7f96d263fc1b69e7fcbc96845809ff3935a64fa0ff4a5630d07fa667a264610ce9690638ac4db2106d29e6b4cc3d0ab9)
(k 8 5 11 0x1052d8992ba3c11dbb312720d2b10fa75232a74784869a69868ac8759ca028f93a94928a59c915106acc369a0aba161a126858aac65223c376531509b47c3c1951f0d4cbd44157e484750fa36841ce632a5115908da9924e828a298632ad47840e32ad94b84375212530d1272f21a70894c3ebb255888d414ac88d94a6c82b855a242e120255529214bc9c95128a86ce602552061e44d87358a34a68e6858090d28a4dce5bb5914f8784dd3c4ddac9386c9532ff)))))))
(br 96
(br 70
(br 92
(k 7 5 11 0x24ef9065929251fe6b4e9173a92551425e4a7194b745444c62e2a61e752a3459484fc5c97897ac893898938bd464aed024ceb279083ac644bbfc3a92e3fb590124f3d22490a32754787fa5c49a3c4fc9e4a26498cfc418639d64287aa65e3e4359124b3fc3fcd70f11212eff35a1c418871e5123e52143c39a0443a4eb5358ff1ff1f1fea994cb69f069278711a487bc5123a8711e4f92da3e8705)
(br 127
(br 130
(k 7 5 12 0x129284244ea23e031915980840a5e630f10f16d1e48494849ca482394b82f8992d8d6974884bc64792a44bb148912262899448549d58e7b2066b43cbc134dd98965112316b27113254c064226ec510e4ba064997c808b62a4da4046d4390119522758cd34788694be4294881899c09ac628bf4ca46320c52866b48c9c50d2f0f12ea78298c54b92c7ba39470d2934294763c86b325)
(k 8 5 12 0x2a280c845352e24de243d52a1ca4a297a50d37948489d41d5237515da684042fa75334db589f17a910bd93d450fa1d1632dd12f09fdd65e9990889db497b94a1d1487d5652ed0873e62623cdd8c89bc042da7187bb4a8a72a1b76520ea7489d78c644496a4bcd610fa8a5c47a869f2dc057b3509793d8e1ac4e632534f83a97c2f8652796c299ad2e12935c0c5f09ebf3d887a7c27a462983517c949ba712d8dd1ac6317cca094bd40a5c1015ea5c3098a5b87a3cd23b43dc4cac92227d32404a6d151e12926485a2be44bc057a264972869f6ec64e65946eca53512f76a6a37494927a6d141c69e918cd0ca889106d5e9ce33010be49d3e14c716290f44889284ad3d850e1f7f12fb597ca898e2b4e34f35d650f25))
(k 6 5 8 0x40a5c23e871ba82a7d373989f4094c4d6a63c50e137bda453e5f90f04f405229f1014f96eae0ed44c3c394a939afcf713)))
(br 94
(br 147
(k 7 5 11 0x9710a9f0ff4b93e6313e8704cc7dfe0751b632ff4387fc655e3fc0758c925fe874f9ac2749621c4e92e7e204978f8634dc9d4f84d50e5f27231a7dea6709f3c881578f9164104f58a98c2fa020bf1726a7fc0522af0472aab4ea4951513e71448911393a4eaf54e8f53a5f68f)
(k 8 5 14 0x49487903052521022da164a4960aff10f828479f62a21c48abc5791539a7c2453e578af27c9d9e9ee261129f10113af11e3052da3c448f210b43578d687226829cdfe11e828811f50111ea7c947890540d0c20b7f14f2f4b9053c4414e3011f51e5b7f92f5142251e0cf334e90339034939408533c8f5fe971395393af17ac3d1513e57839a7caf9ec4cc7351ba828ea0a1a0496a722a6b1f275a98757d88109f3a9cc25c579ce8b4f1b21f62b578992926a23d22164a198d2e751024ba74245354e89127c3e95e973a96c3a891808910ea4e9c47e2044e53e18d2e911224f90e71a184392131a5e5e6b08154543a284095e9125e596730f1795de87459a9012026b82d4dff19))
(br 76
(k 8 5 13 0x121829058ad34a79ca7c82ecf60a39515416a645543319ac7c9e29382bcba17497ca4ea43c97ca4c67d7287b17e41482d4dfe93a44202a99ccd687042a0224f253a9274060aff26272ca4d6af03abfc57b94f6252af2e42ceb99294f49e8a1d43ac1502ffa1882925b4bfc92a72b99798dbb1920a7a876a2b1320af59e92943cf52524163e4161eff7289322af57daa4274d61cb4d1570f6bf3ebe4ed8993121e98d04ed087878671cd3e7d873081428e69f0ed39a3cb7537a81da534f9cc398fa970e6729254e94d3ea3c989ca7c9da0e54290f1312319a68486a6ed829ac3e87d729edfec5)
(br 79
(k 8 5 13 0x22a7cab450ea65c87f9255cca5020ea1d6bb4382b743762e2328bab44ec55f22d4366b212cce075489ae86dd82c9c2756a4545cc65ba49c3c64e49cb91ed3ab57c8449743c64e0b92ec9e7ab511949cea4650a3fd1910aa58cf27928428ba732e41d632ffa1b760a16c9e9ec82905a2bd48994387bfdda630e92053a3c4465139493549df2af1193c6527cbfd5a26aad12956840ab47ca766b131372b5f3278a9332e48cbfc25e6a8aa05ba2535326ea084bca5ba8715387bfc879257fd0dda0dd3b697430815fe86af24a23e3224c4ce3e56a5e86ff05d9e86b0ff3ed222e502756e943286af56c9e0a7115a2b49d8b89ea15372b45649e95a8578845eb2ad40abc49d5a4e88cd3499ab64aff7c90f24aff0bf092dfe8a4866e67a0856a932578c4dda0f91fe752055ead1ea16c78a0d3757a244ba460ac5)
(k 8 5 13 0x44d6b0115f15042b94a226aff2e5ba7122a7289d2bab96ec642e5caa91ba2bc2155e2fd3b15042ae64a8ab76321d27ac4c789bb159aa045c9020d727137938f1578917f9c55a13a17e9d8cc4c2453a13a47d356b278abe48aa2640cff10e3d97e7fcd4e22261d642ff0eab906eb1e2af554bb42e50a5f85c9e34d2e88536857bc48f0f157c566a48403ac850add57ae4a2bfc568f1287337fcd436a7a122f956c9ce205d42903215fe0e281038a155e755cb7428a9ba4a8157891145578914b9c5fead8c88f0f65f0ed7f85d5cc849f9fe20c579eece3d4ff97b1c7fab43b64250d215c85c8717fbb58e7523263898b1c9ebc5ea21c5f0af8cd0c1c4967b7f9b55305)))))
(br 116
(br 112
(k 8 5 14 0x56b1462cb41eb57272b0a3e5b1712d4897a12252b16072103f899132469922644c3ac0d3321232273254686740e5a9162b1c3fe26a90ce45c81d14819398cb165a06793f2d1ec4dea9d0af13a5ea3e5a4a423e5af98b833b1cae952ff09bb14f69f89ad41f91e45cda1061b47b9b995520daa508347c5c3696109a93cd5232d135968914d932c762827c7549d1c0f69310e65578db2907b2bd2628454cb4ae98a2455e5d0be6d43b1c5ce6e14b4738897cdd214a64a05392a4c9baa44c67aa524b2136a3d6a1ec4ccfc4dcbc4a4c744cce1c53619516574930be33a04f622c516aa44d8e5541b3c22e7b9692607e91122a29ec3d926c741abc908731d6aa1225b2f82668e670cf3d1632d388a918f1724e54a2c24465aa89963955068f28e8ba5228e674a49eab717b085b58a7d3b15)
(br 122
(br 84
(k 7 5 10 0x3143c62a4be1a43c4e65f0daca9487a2a43cc796829d461ab111a89817cf648a3442a5ea51fe31e727586cd42349a8987b41846d4539247217f84c9d429a34ff4b8930ea2730d21f493da3409e8d3a8ce0ea5f3da0d8e23446a6a21ea8a36c654515a3887a369254d2d45d152ca0d1eed)
(k 8 5 12 0x9b21b3514d25a4d64b14a4a26bd192a1887d0d3221a5f2992547a344f8d62268ac9d9243ca0c9d3252886d0c243274c855e2f5b4a502f15e83d9029112d878f12962b5b08bc55924548ad6d4a83078902851f91709f64cb4f71362abc3a89b2c58a26c1179abc4aa21b2936841d0c325163f1072f42a851ac7286478aa25cff25b136288ad3489bfc3fe270d5289f10e611e2a51fe89a24434ce47c9d7a49492a2f0f0bd92a26ff2a215cbe9687b89c34c725a8790f92a3c9290d44ea32946ad46393e25b0fa48a78ed7fc3e4a15e19d2e25ecf0f4d8295434ca5b41226bd628a292d8bd064e9d))
(br 82
(br 138
(k 6 5 9 0x8690b3509942c644cafc9a83898a9193c5c8984399c35c5e4e1b449e9af122e92a270d4dad48c8cf3145799e938982fe8a45e7af993a748795e6793d98886cd64ea9)
(k 8 5 12 0x388235074d81c843c456b64a91e219f136caf63335091226d926e315fea98c89b2269d27a4f4bea98cf89aa642ed18a316324be1e1454e96a16a419c55f4145e4e1b2af1593b5b28123233cce9d09d4f95e2d493a7682f18990f11a9309ba689cc8c8d09f5ec9e32bf09f3883dc64164f74362abca6a260f74387ad5ff2522e9291e5463249c50e8a20c9aa24aaf10789ac9a12fa1a2e5544a448ba14e221415e7150672ff04854542d4c8d7fc643a925a1a9a4951924af18b891233457cc9d3a4f48ba34215fe09f3895146bfe4b4315e544af429e33510e21c7cab2859293f2fc8b887275e29f3389d1d50347c9d6a0874686545a0c484f65cd0e7528e466b29ac9c578ae9450f10ecf33935574af3dc4d530d))
(br 127
(br 90
(k 7 5 11 0x135143a289d7c8f921f29468a8c3c9388713a711d537451599792356686695ec944888510a752269b07b1d66a579274da7df221c8918f43648478759a98c0825f2250a0af2544cea9b09f2889f13687a19c57a2432f10e5304bda43aa6ca62a4f631c48a6ce2570949ecaa14c3d8972995d220be568e29b31cd3750ea649b51b0d)
(k 8 5 13 0x2f464935469215eb144a44a502859c8bf3c43192e458634d92144913494d6855e8f93242fe42bd62abc10e8d08594a467213613649a329990a144d9359c89b15b39a192691768485368d2320f6bf90a658ac7010a5947c6424e8f8cafc94a1f43a292524448ce44f8918cd0dda4dd590ea9117e3d8931b51f4528a7ca9a498bd1325ed16b3270f91235541929252919285e9e56929a5a4e215491c8a0c428af4db1b25a2d0e1a11a0b24653f4323290a45321024789f4288f2155e214814dd157b2562a74819625944cb1c87863b16a359272910c54c89948c85da2c421c4852299768b1b2a14a882150e8d48cd61aa9))
(br 137
(k 8 5 12 0x2a4b58ba1c969530f15a2b5f224c2a4938aab532315922329d26d7aaf29e2b48d12c8709d4689d62a7ccf4889d2f45e9f28aa143657b3510a21442cd57a24445a159217b353e48b15a3e53a15b35489ad02c55788793e2b4bd57c644f84fa5b1757b16ae3f1262a493a652226ca90c79ac54ed0d2b54391918a3b5522a49d4dac61e1457c85b8c98a9d09d26c4eb15f2b54f8c52a48c8a95689d2a5da4d4ed62a459e6711a1966a13546c3552234a0aa61e31478a6a10ec962ad53e3149b12d465da4db649b8a0bb49b86aa59e15cbd2d449893569455ec648aaa45693a15a815e92d64b14969522a61a15b5910a5492337628c9126655a8850e2b516a9b5ecd55e7b)
(br 87
(k 8 5 11 0x4cbe4a089910b197cd14133253e5261f29993c544284990e8f9a833d0335a2834a0c9b1199488545cc99acc44d66e24c872ba9947c9e2aad21a23e4e10d93c95364d5272753e4341c62a4561b350969268f8a88f0799acdc117599a9c61b2764ad42629f22e2a1063da74455025153a9f7c80fe2e8311715b0f78902972929b8f1988ada2a7c1e220d1e43e931796a4592c529292892c64968f9a4a4b171930d47827494a064a7dc6450cc250d3a2832d6492d25297c95030f08513b4128281ac87b4b4ada39194dc30943a59c5922b45696b699ac368abd)
(k 7 5 13 0x129233352321198aab58eed22ab510da288d5a91510dacad62e0d92d51e468a967c345ac566a0f15ac5ca38ad9ac569246451d3b151358abc43388d0b6cf47c34e2504a6c54a0a6af10469553a28eac8aef9297355ac364a21b2502dc953a9304ba3d6ac909b1023a88f51d334586839a649b09ba3a3e2a23c4dc54358ea9b8af0d5abe410e64cb44b902c5102ad8a84f99c25d928f11ead86cd52327)))))))
(br 86
(br 112
(k 8 5 12 0x37492a5af90ff929678194396a73191038ca5b05103949030ff93c950e4950520682d551e4e46511a82bfc1b6021ed3258a3d160c507b529851e40e531957b9445dba0d647a4f4525a93c7e0223c80c9c8094593c5e0a20b1f26b17978f91f32744d0592ad481a5e23c9a98a9f9c92d4c93504fc4e6a2273562ce45acb5f24e49acb42443289f06541abecf43a289795458ce66add20615f0123e9ace52647d32e58ca743fc3dc7dca3fc8fb94418cf47e87351b893bfc96c5e0aa9)
(br 127
(br 156
(k 8 5 13 0xf2768ed7893b0f1297285668b01494265224ebb61e106c72ee94a6c929da4953a3e4bd429251ca48da65210ea67186d0c13b5913b4d0c92d299ac969a69b42f6024ea461b271f22a70f868ed11b0d6393344dca0ed94849be492a055e7110f58a6d3a2345791b291262358e8707986af523350c2868bd17a818086b2c58e035a158eed788b11f54d0fa994e852892a94818088d76a1c14d80abcd6bd0a5a692576a65231926a4d632728e511b358690f1069ac34438c7264fa48c65daa9)
(k 8 5 14 0x9ac3c17e1a4a6bab5062c367e4d42a60b3126a2a60b4927f2987b948790d10facc066a03ac352f0162d149a89ab7487bb632868610a56ea1f01093b394287c1441a030d10d81b1c58932768b1264c5808589330186a768a434dd0ea828a99a8a99490507586b2529a2c056a294990a2d36030d13d548a90da858090d5790147c58c3d2f0523e25e1b2972898c3c43e9319202a48af2355387c15e34321a295298088cc0d8e404b13b44053637633294e882d641b4a2abc57a7d36404aec351b2914393be56a2b2b112743eb29912f4914f87a872972893c65051492933f76c8c8c83151b192330122659c7b8ca4d2210a50d8f1952d3487a0210aed11e3da368a5754753c8792223493a2a3e322d22643d90a4ba368b19a1ca5e325))
(br 137
(br 146
(k 8 5 11 0x8d33c4ea7c7895914a7cbc463cd4e218e3e5e253cb25b0a545887289ad8aaf10e878870a54590f23129a2929a782bca5369357843d3c14a3c6fec55793f231fd5c244c56789b4f852936f109b91c3ca3a4e1229318e4a56a8738b3cbe1da9126c27536b105292e3211936496a54db1d0f12623246652c71f294ad50ecfa799c2d50e126d91270d2b22069d949e22949d2ac647c8d952b155e3c54f16a9f21a3c496956324b58aafbd89f13517b232f8d92babd367b)
(k 8 5 12 0x2322766a9733c438c745822ea6bd3c4459563226a8090a8b08148d4f2d90e6b62abc1ae661e2af2da7c21e2e879232f481159918a994a2c248a9314ae35a1c869523951978a4d5e39421d5e456471915e8b807aa557be6a631c9d10f0f27e46c51fd5c2c4a5868a5455f2516524cd59266b12524a5235314ac79a854c8c8ccd44dca61e2648b93335a753e31c4f9f449a4424d3a27452c36b213e9d2a9525f12231cd618b5341886d65274f6799c315e23153a1f29d1b227d8af1067d3d8b0d8b86e9b24dd5213ad9628bd2745ea042895d36af13a9f91945153150cf81d465222acf072c068b292b65090f32848d3cae29e576c86c95d530d0f9ac8a2a1e813e59e4fa766a7b))
(br 147
(k 8 5 11 0x3658a10a912bea70d25aa28b8a754508f57b6423d5e202af5ea461b3513e578f910252b3ca9a7cce43458ca9e461a830f986a6b0147c5c9e82449fbfa0c5a51e2bd9f018688f9e33d0558f9e32d09141891122d92d6030d7c82befe831453a88715f4724c0413e7cc056a8123e4c4a157bc4b49f23a854924629f29116d068f82d0c5a8b124c5a882dade28716b3f2f90d1029106740ad450d064da759e3c47c90578ad4a54f9053c424d3221c991f23c60a9386dfc2154a132f182d0d5e3648a8856c9a4aca442d62a15eb52949186d1c1e56a2bc9b6ccd45e94a2d429abc3e56a14c9ad3d5e1d48d4b92e9610aa516216af9a7a4c78a9e10abd4895e2c54b432dc5c628a5788915ac151f25)
(br 152
(k 8 5 12 0x6910686a8625e6ea1d171915317e32315e2d920a4bd8a43445edb192f817ca19649c91d2245881a448543c65bac710f9188ac165e103291054559ec73c69243487c8c31dda3b6931722a82905a28a2c142d68f1520a51ced8a95c82d2652264d94d61b2f2f82d62a6790329102918ed454be465050a997c559ec76ea6c376323c48ad248cb762e4348ba1ac57c82d502c50cf728e531dbb190c915226c5b2bca5bb1510a4d5524d4994d864aa5070d0b54989924d523763218e8362c165e41443de23246ccd464aa61a1e2c51e2a982a0c4c8439ed4a948a982b7686af)
(k 8 5 12 0x1494045e8dd8084ec3c4ea061b3921e52c33e6b0f808c921f3526a5364b4f868f113e75292205e30f82d0c78878a4e1a1e4f18a833eb30d9a81edb2566aa96c344091591bc57a2872543c24a7b87bc49a926265e3159492943c94af45651e4b90fa4a521328124de34382a6c9cab25661a404d91b2f15288abc49ca5ead84bd17599b93992c357a4548b88f8ac044ba867894345e730d64b148a9159b86389948b762e33c28992550cf869babd9a83aa4c91b3c91af46e88e8ba9480d6491880a0432861214d24da4d1f299289ca0a0d72981d9c3754a376a617a7923c2dd4e6b0f0cf8292992935275296ed3e8719))))))
(br 146
(br 76
(br 112
(k 6 5 9 0x8cc54829378acb44b64e4164222e90d162a6d093bfd2227c51646738ab746791a464f26e818a5d234e721829890438dcdacf3148ba2622e6d1bb762ac725a22d1a0f6ff8981bb1c4dcc733cbe2ae5)
(br 147
(k 8 5 12 0x5ea3d5e2948f4ed1417e93868535c68aa4a441e4a186b6414d226c8911194e88ada5226b366d619c78ae5274d09d1cd734045e8e54053a8f1ba7289f0aa8f4ecde320e67c8f90dd45dae8eb0a744fbc6274113e46824e1b4314a8f5789f29eaf13e6719e4f848a7ca7abe86454974796d3a2869f23c4f98c9311e49abca50814f8c649824e1b4357893529adb3170c64689f2029117a10136a3d4b2110152bc55e2049f17aaf1e251cf106b40927695661a9116157a95b3052b28289db48af0831ad3abf8c88d0a68eaaca45baaf0975361ae529821b0121c9352abc22d4d86b94464b2a0872a1ab1ac8b145a751eff)
(br 127
(k 8 5 13 0x3b6468d17a4e5ba4f41752f21f439e91c4886b42af421b439cb7536252bd2a2dd1221226b429bab98cabc374ed4d8ed468dd3b48c90d3b53703103394888289176a6c43b14214ed97a4c868514649176848bb51a40c39a067923285629ee4214346943448b949bb5e2c71ea788dd4085a6522d383acce44a6728d8689492936a72dd2026e96d564aa374a70e68190327cb7434bc7b48a349087557890a348509ca46870335ae63250c81a94a0c3452a1e46c041ed8e2334d80c858a9d11625cc64844a5ac7b80891bb5410329ed8e4b8d229c97489410b6d46836b28240e536938c36862730d534a08f13687b42a4cae831eb70d9cd644498e2351e43c46a3c4a50447a36022442d9b43da15275109147848a3e1b434d901286ed09bd461a4dc4bda6435913a29c50d2243842d44c69786d058ae5)
(br 122
(k 6 5 9 0xf14bd0520a570f12b85d47873282f1458791b4bd29a4a4da9312212667bc4b9429743c52f828811e32387d0d5e9b)
(br 137
(k 8 5 12 0xc71da918c7488cf96b948686733db233d8e0af78c8dca43cbf24640842b9526af094a1add3955e7b1ba3b5b25c891c3dca67a8a6c2953a19e46a75ba728579cc5794f4b9c44e95e6b5c915274bf1f276d3de213b1743cbf1ba1d57251c9d72abc5f9ba3b4dd31d1a27c40abc4f8dd579ad7229f29728feae1269d1261c53a1e29d76ae433e8e33c276bab4977abd3e52e5338dd1bacf14933c24dbaaf94b9451de233ce52bca54a5ba3950a9d3dc644f9021f2a54e881294e51f2d98689c843b3e836b0cf72c8d8ec5)
(k 8 5 12 0x3c491b94a899e97c348a91524d0a1266d7291521a815ea6c4e97a22a9d295ba2f48ab743da759e2746e83ac0d3b2972c64868b18790d5790d12278c8d1a24c818c8972469d1e224e1aaf1234ea3427d3a2f40e29149b755f1935840491122716788549941234eac70da6e97a28abd3616b7292f0d43c78c14489ba8294343dda8d126504a8a43032f882b1eca4155f1915e2892e25c43dcaaf22e87a74b212e9d4690312972a5c3b52e252e55790c31a0a4a5ca858c9ac28e82dac42a4d8e24c5157a6e9eb9))))))
(br 112
(k 7 5 9 0x4a5628b0916284665a9122a127278c9b54a203390c727123172421745b489613cc557aaf18a097c662aaf52822536c50cf8aa94da2427946b1c9e85b59d2d7c8f9040be4b745938c51b45ca4e4f82849ceabd17a14ebd40ca62ab5)
(br 82
(br 108
(k 5 5 7 0x4142160a58a6c8b9418cd1410abd26e6d8295114d9bc163207382cf45b2c62f27)
(k 8 5 14 0x82915969051d44e4ca878692c9c8acce68a3c66a1070d06982c8486a2a1f30db8a44408898296e4e711e24564e21b45486b24d517516723c5f2c517a0db4d308a69b442af68a24c2f461259268593c641b632233050ea6d22e20a5b33bc487830a146d86d157224278944224851b61e8d7ab1c868f9628199b4ed3e4a6a2ef10712d90d58d1445ce63c5471cce212c2d95d361da235f27122e0fce2730da3385b2ba6e8b435c91725ea3a6dea0b9909359cc344d921137395ec3dfe0bd7ca070d1231507348c5e4e45c8bbe411787bb69eb915b9c9013b69a4e438ae57aff048d1d7a8b8bd06da3d6e02535e3278ca74278ea389ea4564e23527ac89d20b2f20a5b19e41482bc4e28d1e23c5053882c95cea21a75075aea1d1736a6c43438c14b7275c90d21a751e23d8a288b9395cea9b235f2b5))
(br 92
(br 77
(k 7 5 12 0x24c58b94415ea85069258ea43c750b625a15b2bd07a99cf9206364eaed4984b096671cc4b45d579018c98d7a21b2740c40db25b0b2434c6971d4731ea7958a744483895c631cc466021e61e5b4e8f527278bb424de28cc158e8d0404ba79828a8a9f0d21af929e17e4e0beaf86c14ea1e4a49d53e40481aa30d3e416ce23cc151ab5)
(k 8 5 13 0x42962e50f21e55ebd1f21cdda5890d0bd2c61ad917a4bd630f288bd3ca743a89f82ad47694f162499feed4e89d1022bd0a970818e6b14e8d93c9c57b1910a3c92140c809db194e89d638851e42c9d42160a7121b515aa342061a1feed2d53e10f1b30da7903399fe9d5889d3646ca157a15ebd2d60a2143fdda9d0ff428d94144ea14e2bd8c8932d472881d04ff4eac4409192044ebfcc6bd02eb657a27c57ab6815ac164e5343cb1cb28e281901272ed8c8a6bfe4e9d0a5aa3298681e53f2782ad51a5b))
(br 122
(k 7 5 9 0xbd1335e9e28ba748a8b5828b122a81414b613f0513ab12ac9c22444a42915e8164da1e4ba931febd5a849bb41ed121d4b2bd1293a8f2b14ea6c4e8a2ca56a3c52f1a43b5365a97a3d878c70b221d125a4c73cad60a8d)
(br 127
(k 8 5 12 0x36825d6480d350b2118a25e3212e759c90d12e42c84404973ace49622c3c90e4b0816296c6393a457aaf0f21d4436529758b9446480af6422c42caf43b652434369657a9b0c58782caf5018c8b68a18c9ca8a43e1b291f23a93394a7cb12a89496c90a069c8aa9458cd1e4ebd48a744d4bd8689f17a9182905202914488d2f448862c86070511a1c44b98c38c357a17a9b18c5524e4ce436982a26b22a2a2a9f0f08dae959a8c365231446a0446a5caca6e1548129a75b4c9df2b5)
(k 8 5 12 0x22a456329d14e3a8364c70d4086283aa7448a1632f918a8b88bd46b25668f0d25af40ea4bac5ca2c4369192046d42af5b24841b6333716245d1a454868e68e1e4f91155896d2745117588f9469553a1e5370a3a4cdb0d03c96d1a5510d5e91711a8ad1c937cd156a41545274274e2409612c89d2068a0c54644a85174216028134af55e2744152d1f30d5a8550aa4b4ea7c297171b34180844ad442b65218287cc6515243059b86ca8ef9a29210692e24391751e8671258d921c5d31abc1e6b2349051c902c586af52327)))))))
(br 138
(k 7 5 9 0x4a4bd0ed19e76b753615c3e89b6ec655e2530d15e4db1c64a0b2154cc4948c92758a27464a621e6430d121499ba1d48564ca552f50da375171221bb4580abd3a31c1959ea9137548831d58e7d0c7b685f18f5d29e31eba7d8ca7642e1)
(br 114
(k 7 5 10 0x7fc3c7f9397a8a53fcdda28a94a61f011c23868a162ff87c143d4535fec54294d2027aa347fb152f212824a6060f70343d5e14e871224398e2069120281a14d6ff6290f192488c99cbd5530d1294287d1da9121442abcaa575c319)
(br 122
(k 6 5 9 0x27a6e8932fa1490b8452c4bbfd8a4e52170a74a4862c3e62192324da05746db5230d21a26d8b0f9c88b275290752b28b4696d566a6ff2b22c4a798c3642a9)
(k 8 5 13 0x6c8d95284ec3e8a47c47e72a5272e10e19c857a2e9b42d160213f7fce44044eb1c8093aa57faa632dd10a6c88ca757223281a4426e1e908838ca141733911a858ca743154d908a518e8d8caa5feed18e5288cd9441a94a38c7529d6423640cf6eb652142d9431c9b908754f44fc43a0e436554a941ed524db166218e122a9bb6333917254c3a9168d548c7276332123231c9b90828a1d534f552a521e18e7b2830f0c726d527590b15fe24ced3647f8ed639b33911a43d726c8bd57a1440dfe25c8193a755784ebfd1a1db31173213645eabd374313643c639229d7fb168b0d21e40c854d9c21da5311a853858e234e11c2468e148c0c19d722e45cac632852064050a40d7aaf9083ad0db223493106a50a590b845049b87898d3cb49374d2c65a536632635390bfd5305)))))))))
(br 125
(br 151
(br 87
(br 134
(k 8 5 10 0xa94c438972892323d55256c528cfada167283297010a9a591906d7aaa51ec91275e8c91934526c66273193da8c6c8c5a2884aa65217a4d529a5c9c648c5408c9192553ad160207564aa4a684badc9c2235362d1432553094190910284a0c6287b5e88110284ca5268b17a52888b64b98851fce68a4a4adcd45288716a8b64dce127538ab4a78e56494d52d260fac97a8b9a522e43ca45eb390b694c05364e45c9ca858c888ce41eceac94a43769ea5c9c9c8750eac9122e52fbd55299)
(br 140
(k 6 5 10 0x244ea8513221dcb5b0ad3ab844997b090c5968859890584a04418e5385091da75478ad426a69d105202e54c50b2920a0715ec1536414828c24e89d3ab950ab9)
(br 136
(k 7 5 10 0x5283ac255b0511210aa4ae5ea2d60223c2b9c44ca530156a6c808329b55a1d5da253390c294b25eaa9121369018295d25b015a8549093ac155a28a1025d9cbd53ae106cd154a3d44b88311642ab6b3454084e5068113941a953ac5)
(k 8 5 13 0xb58a5809456e84ca6cc518ac976849b0437582830a6a664e70b9426d73a2c060b2110520c4eb7451ae6aa514429515a95329173216482a652ed9c939215351da4c60a7aa6aa91929c94920ae180882cc4f510149a6ca2cd6fa491015e856d544f6d2a5c060a20c5a952c97a85caa5db5113225825b754514580c14e241501265363d4dd16a82ab5c275478a52749689d908b594a4476ce4908b594b242e5524057ac10a2ca5361d493648e15145ca8b0580a64bf171294094a38493a95ba08142af470a945eb0602384285c3454b410b375ecd45e94a968938293a41480a055994c9d5a29471043d15276eab59309))))
(br 92
(br 81
(k 7 5 9 0x67528c9294ae374b1162bda8c9c4b8991e4ce066a510a4088580af51e9b03099d52139769863211972d24848e1416424b6233720210667548970a54c5da618cdf492404b5192dd0854099232612f50e180a32e50b18cbb6a287)
(br 75
(k 7 5 11 0x4eac44163285119429248c952414a91cb192f9053b50146b048c8f53764e49c46443527279c90d8097d3a21a9348c48472e112642c641b6023b6335172a6420dea11a89828913d41072984b7488bb582484414ca5a49e08693d269948827a6461909f448a1428290ac61a10a618c9b5cab7)
(k 8 5 14 0xb52a4709d4384ea9d0ea4892c4e952504c125d3c275332706554875608855b84ce7221582212a9183338c8755b92e9e93a4c1844ca74be09960a3e4e8316a294b516a85549328710a528a56c93a253015aa6c262856089967899182b7418c95049109116b01396061cab74650a2d460a64b122216286ce45ea14e58ca769e5f13a5bc9d1e10ad92d5365b05ad1d1a235521da75394e118228e634ea6446aa4648961ca858c83ac16238b2f8892349d1196082d9753a99938b711a2369621ab7549d472931548828b7869d51a415318ca143b4e51cac1266858c885395524343e90ac1084ca5054290d0eceaa95bd3c46a0a275321d4c10c142bd48690530642e55bc9d262a41d51ac118224d522a97c4e89360c9ccf4184490142aa449a650e4f)))
(br 132
(br 78
(k 7 5 11 0x3894acf48486c646ea7256b848c8889d59e3d56233c8c99c6ea8b3952935488dd7092c2b5c223458860a3522752f456b84ee24c70a943e8e14054a8b1ea468bd1c926529d51f270ad808bd1624994a2c480af6fa490fa4054a8b0b1869ea6e9d51e10a750573aab4389228b67a6c13c5a9edea1494da4ef57485ebd58214a490dd7a897295b275428a9c4529434dd9ca025f)
(br 134
(k 6 5 8 0xc954a32871625e836dad4a0c28764a3c3a8755a8cf1d43aa1c548a343a0e3211b3508d3a88d1d602b51163a8753687556d068f93ab40da5f242484be24424506f547ca552b7)
(br 64
(k 7 5 9 0x18d1111143cdc295ba7ae246e83f5e9444050e11e9b21cda4dd628517a6e8dd10abd4884d50abd80b64939458285f20b277ab042f89708d56c466a0a156c0c4f55a757093d4b44052d5ed246ea5a9eca64eb5)
(k 8 5 12 0x25a56c146ec845a8bd749825f0ad5a8c91bb5151a1c3045091aa3182756e8c114660c9c54d2ead829397a8e114624c38a355a9708d24d8256c9d6a20a5b5eaa91ba5eb048886ea1d92a3082aa487093829bb2742ab4cb2915a469015289307d26d6a2a4a341a342a4a33291948a9428d4b5162256c43d4d06ad82875064aa4da152c94694d9e875246925f14a32527294da28c6492958aa4fa09e4c4c26d28d1a837a8f5304a31825a9d45b92756c1421c8d1d55a5bb847a87a88d42a1d46c916e1c24951a95ba225190ae4d4c7272322df27319363756e2d54a75103518d94d893b649e9d5baad14a2dd0a16e529d67a28cb79688710b379ac0451b257a8f))))
(br 122
(k 8 5 11 0x4a4ada74a9a534b17ac13749698251a0c4a55228e8ac914654e422a4485532948a8f052a63a4c1a28e155c4e89b276934513b2929662aa6548ad9294d97d3a759c8b52a43e89ca526d2d4be8f6486089085f99a3d5228b472a617d0b394ed3c4a6725f5528741c44938a32a592728a311651a1d279c9390daa912e2444a50a6d54adc6492923e724452d07542ce53a049a5ecb2172a64368c50daa99c85493948a5d6e10e48ce4e54cd6cbe2dc42a44215329d09147921132912f824a650ea926272a5a10ea9152a3147279cd6d070d)
(br 112
(k 7 5 10 0x8ca4440a1c6e9212460a8f24e2b44c97c88a4211291486a68f82aa44b62e6489eab425e8a4a5371f808ad0ea8f8287b0ea8f27ac525256cb622b50a9829210b756c665240452ec214692112a94385ba5e43051324892e122a5106ad30c651ee522e4d45f47e021d32d26ab7b1452a6ae58c8ad1022b51622c9746b16229d)
(br 147
(k 8 5 12 0xbd6c96a750992f4ea2b60add105568d9162a96e9292356a16294b768248c4e85462f612cdac5a89986d2d7b012322644e96a8f2f61a514dd0993ac36722426ca66025f1ca17a515356ec5e022f52912d94b96322146c9322dc99908993668a8f2aa554bd5b8e58cca60a2dc4656f052645a899628535cab73ab24728b72145ac044e96a8f1ca1950a29ee55b97ee612eb71328f25aaac06972912643942192754c8715b85718c24d0a2b89754adcbe8d86a447286ec5e02396322d7211b345828912dc5b875809b4992422744bada0e1a4046cc14729178089982d1420d524cc34bea5)
(k 7 5 11 0xb540c649b272a146e921868932c858c144cc3516a90e95a99e394914866a21ae55b8e510b0d8c91113d82890c15ba8f0c95a96e0db390ea1d642992228d2228cd74bf0d54d3c728e586874ad4a3468e522290c140f711ae8999092122f590f7119c9cb0d54a1c223452228ca3db20a94897c2d6234b8288f52c94a4452ce44d4bf3786917243050a6a3d179cc35ba9b)))))))
(br 136
(br 78
(br 112
(k 7 5 10 0x15e47ca447ae4409d2ad1469b899d2e8a9f1060e6815789f08305b40a7e5ae9272484516969f96a64ce4e4748739bcb4468af4191627e7f451d24c87493745bbab4f6c5135a2819c8f2e6474523e3d94747d1f393a9212533914608b47d1e4625e2f45419291454091e205473528a4bc7d3ef5)
(k 8 5 12 0x315b31725a4d5b3370d980a3222e81041df5027b628ec52a324da8c2341f4be23d06a511e2728faa9d5da264a3a941275742a0c4fe4226cce4dd1e758681b2754dbb44284c9b51a26f213ac368ab90cf14d5289ba29d48ca7c14729a2ab5da2e42e6522fc94c041ee5275b6a6c4c9213a8339d57251d4aa90a33c9b228ecf3e8d92e32dad87529f3907539b668b35868ad18c33c993e88b3a54a670fa2b4a5578811327d2953e7b62c4c4b8679d41d6461d4a5bd8b12958ea91022059e52e53358ac2444c9b18d26266c5678a3ca55f23e4355332b153233c498994baa48d23e5c87b89a6c5f8b91b44d85f36aa64623e67473a87b23c8b97c899233a8991328f4b848e7e5f2468fa3aa43a50219e671ed4a4cc25ccb394cb1418e5f3d91e1ed028d418971468d0e90b6992f9330b62896a813db153ef5))
(br 90
(k 8 5 14 0x51ca46795b2d25a15533d0ead63864c551f0912d80ae44788f49bd49ba1a4c49888b3e9d498a962628c86a4dea24ca35c901206404bf15aaf86972932625ca7d3615a7b09eb90a38984fc4e4226e899ee630d0814fbd51b5f1294dc4065b333884695f5b1371f11a579152348ad2d37379894908f9484d093429498a9f48d4f9921272d1365712d38abd5b378484dabd0128a29f2d09f1f4ea448bf158752949b57d2cf70d89cd44b89bc348a8f6814f874a5c9b10a25a69869029f898455029f7ab141263a4c29f968a927c25d5a12645ab4cb2d9492912d81c24a2a6aa325212703848a31e60202fe532da59853e7b4097227c80cb447d524060612d36aa59e48c1d3374fa032d30df48b0f62971f279d51ee1)
(br 98
(k 7 5 11 0xd927b392421955227a9f6088715b356ccdc54869428999eb1c429b214b391b33790c342429f20233d5ac742867ab55215aaf1015fa65b32d22a2673927d824861a20c3691f4d9533963bd4e103a6b29b429397a84d916bf13d8fa95b2204730b78fa5c204694f8ed12e7d0ca44c833e9cd32f56093912e10a3a994454c21ed0a814fab422c4386145b655a242439b4458ad3289f2487ad93da955f45)
(br 86
(k 7 5 12 0x54b04948af3c847a4d532d18e4de7a31d620a907154db69f3311e6089b42847a4c38b3d533794870cdc9e893369c63f091b24d8a915337578c1252d91834589bb496a6e15f1713625aaf54cde624d43c96f2d07b5787533d36d90f64b496cd59ea989c344d8c70c743aa48fadc4098e0a967b1ca39ba6e1252c45cb54529f170799b9469b11e1d48748d3163aa55f15)
(br 82
(k 8 5 16 0x2dc9b2c46491e16cb74f90d26c86add128513916e80c568a26e6e27c8b869844689ba029b202b78a898931afce423e679cadd09368224b750a327a86776ce476a032d19219d352dd1211740e1a76ce4eb4116d1123ac36724e5ea7b2725b9eb1542b1c4150d4290d10d9c91e3220a6d70abca288f31c51ae5da4245c8464be1ccce8523e8f3a92311f3727cb6ed4db642bd0640457a0e0a7692d0af41c14ca1d43d5920fcea7319c769318a9dc1f933338753ba248d1da3d59246a1c2350e4051210e3b9ea6d3b4ea7b6390116e8308d9cbd451bb5722c501454f520220e2b2d0f541bb480adc2c50680880c1470c8c80c7ea64152d20b099ba2d1e2d3312620b12fa0e5b1728e1934b19f4798c4c829139682bd072d98cde1aa9)
(br 122
(k 8 5 12 0x579b427219d72c18fadc91899a38c743491d5672a91322125b9329f1c241933395188111f53608ed14789c344c9921db2319c8b8ed99ac5068f549f44ccc95192313f1322651a642bceab94d83269b390b93ac841b5021b58ead8755cc7c2e6262e4bf51c8d6e24c9fc8c999239f9232669347836c8c98ccceb4710d4c9294344356f5d12686d54eb3918e4a4639d4da3eb25528511e428b70ea4e4419868a855089f13e64c245f8b74f8a11f50739519334fc479239fa0c4c58e94b252111e53c51936520832dc7b3a9723d3b58e4a4bf86ce5528d)
(k 7 5 10 0xf253c5ba2423ce61cd3e7560847a0c5ba245ba627554ae42e44791290cdd52e10c147a7e2dc818a91d66e8f0a99acfd063053f090ea28cda6c88ba64436726ccdd0a33c3068a7516ea39829f8988c93e485429b2a55e4148fadca90734f8c754a3447c6d4d89f024e3e9f33add8224c8fadd13549d572ed)))))))
(br 116
(br 138
(k 8 5 13 0x1064785b4d8a38ca745199ead09d4f82ca764e7a863ab44794628e4e44d094da75621b444d27a3a7451d36b552d3449d4a49d5a2b44dcc68f5a98ec90ad9892d15a2b53b27a692764c5c4b44e43aa933f23d53237a8914b6262dc9b45e62ed034ac42455e81629131175784f99e7309157a062685768a324464abc2149b2459e1ecc957b1c54891126af41a3c4891e26d4625a4dc4d271071757a055a11eb528ea98549d5099bcf445d5ead52cd4a393626451d42c115e50a3244ca3902a14da15da27c26e8e4fc9c2469ac95a8a38bdd1e92f51da33e8e19f47afc4c51e271908ca45320ea40a453e4dc930eb474784fac45793e8151c9d3a2bc2dd1e1432757a0c1ed5e16a7b28d365bc4d5b29)
(br 132
(k 6 5 10 0x8d15abd29a27562127a4a7d7af5112708cf29419f1363a35ea2b52315a8124628e9f15a8189d1451c39b645291a2c50aa32bd3e48c1853f27364af56cdd7b35)
(br 140
(k 6 5 9 0xa6a7d47075a287542856c4db33513a638d915e6d31c91a768a4d45bc9c49e8a4b53ae14183667214f3dabe8a2dd8f3589b14528752952231d39428c7ad93309cc5db2a54182b5b329282a3a7626ed)
(k 8 5 12 0x5ab86532d09b98bb426ea215594cd426d35136c776cc40935aca426d2e9d96a6ae19087b0a393afc7093593a3c47b2494951989219a89d16a4093b494f929649344e8c12c69d9089d2628f5a8ed1db2d14a76cc42a94b0f68d63cd44fd2e16a69a4ca5224a5925f08f4698213b5711f53282306924d4519a51a4d446d25db63909575465a837ac5c4e89d13b474d8091a5a6d42d99a850b641ee969113a4f8ad284f651a6c27d22b7a288d0b74b88ba1592bd4b49885099e8a2a66a18a5bd4c274cf374f848abd92ed9094511b3504bd053a9f28270ce467953468c71c29d40cb41468d4887b13ea34289f1464dd156a28e9b14633d37454eca5eb13))))
(br 156
(br 91
(k 8 5 12 0x5ccc41424cb7429aed5cc669e998c718ec522add1ba31e4231e5af5097a7851dae430d8987a92172ae45754d729bb4593d043863228ae18f90d07550884d653626c7adc63ec789820603451463a83aa4454b26b70d93cd447e2631c31ceb09528c76291949c8c98e9b2324f9018fae5ca42489909529731f22a1525f0eaa584a3dba28c3aa9a2a49b8aa3c20d468f8c984ae5ea049aa5731f1362c41f532754b884c9d528f70c8c5bd3d26e460709edbb098f8dd58d031bb0915f9089f5195f2b5230d9389f28a13315608c14f9452663edd0ea31d1a47ca3a2bd62729)
(br 81
(br 112
(k 5 5 7 0x4eabd4b092424842be4627d239ac653ae51292753ef5)
(k 8 5 13 0xc9135439371372984ac414d91a662613e27e52b184a7427d1a24f2945d9221c9b10e9f58889d048ad1c8c91594a0427d622851b354ec342e91558915648992aa5564f092265884ec4d331591886a1285203450b14dc565209f1935b064a450f6b86c9c8a88757846a753f139ab743255e3244fac421c7d638c9a2cd42368aa8ca62628f1911eb132572e5094a1b2710286a75322a454a1c94a6a8509ac4d0a896482657e50d1484831c9e1b3514f4fd068687b1434589ca51af51ba2632324719578a2c5c8bc349f93f15f17a79414c5cb195c923246a9435eaed1319985fc848fd7c86a26a923e57d1fa2a27191eb27a082657e9b15f27099b389fa1e12275ca2e5db199192321a31c8b89a3447c89b968a49e1a51226868dd1ba2bd1661a2a1e6a172ed053d73197685ccc52722627e4f6b22644e627b869262ea5))
(br 96
(k 6 5 9 0x8c9138a9157a8dd1722e642e503eb16271518af5a6a642655e49c75848998a8b91215ca4c6e95299235cb290c5122a2ae62e48e2aed)
(br 112
(k 6 5 8 0x27c23c9aa75bb1711e4b9355495b4e93526ae5a2c7c2bc9daa8651269da284f88a57d16530908105d9ad753a04930c044d85d9aa75cb19)
(k 8 5 13 0x72c6445dba9b0516531f13a9f26a8b9ca8f8089914a9f14a295228f86c9c4690e49c9aa449ad6cce274813d8a6b14a2cd62a0489526763820ccec762c0426c83638c91372913648cd5bb152a69481fd3c6ca8e7b9ac359e0991d472cccce9d4fc4c5482c50ec726e9a152c7295ba1d52711a456a2c710e1bb55469153aaa65221c4e8676393f130c7a788793c366b0923226e2a202c52031952854863aa62b09649197690d4544050d6290d8ca9423e1ac909b98bb62e1c48b232849ec4cd178ca3c2862e93c34a2923848898fe1ac921aed11e4258e52e1a22a8f22693c34aa751da2762629f458ba4e22f0daca066a3241d61323043d8e1b27052e8b13b3945a78ed1632ba85360eb09549ec3762e0c2a98490926e58e070d93a3e52af)))))
(br 96
(k 8 5 14 0x5bc54486264858af522a8cb9423d6e15e4ec8e32bd1033964224cb78abb4728b98284fe4709213151124268e23d27054f97a39505115728a3c25ba22493049c85725d82a7c7a9218288928e2a9908f8a81ba8f919d612bd3184ea6509127058c9050ed2027d899ea996291926f0528c6e85f9472972c4c45c4f83aa4e4f2113fb5c660ab928e12147c8cea2e42e526750b949c660b0946825caeed2530110a47c80a3d7b0904ba8e6576905848bd1cb2993a444890948ca2c9d1ef50ea729ea0fa27ceb2976842c84ae88590ccc1351a2428d44846a24eb2782ae56f4d)
(k 8 5 12 0x8d1231f1da455ea25c89bd52265115a393e0fa18cbf44a7e4f0d2121ea63898184c67d105319e64e145849f4829e4a297a9107e202972da163eb904cc9e425144bb84a50993aa444bc063e24448e92f58a89740c2c747a48f50ea9193c56522644d923298694505d938791d4a0a163f051230d5cb944d9211ee662e48aa6484ccd1e44c6e9ca294f584846cc54b489842e436ac60a80891122f589a1453e1215ac989c563ec7))))))
(br 137
(br 61
(br 78
(br 112
(k 7 5 11 0x135584205426722a7c9494de322336fada7c465ca4d43292972c659e21335135848f4848ff05b2df5b30cd6bb194f833c4fd6df23fc48946398ccd42884fcd632e51358c87ca6a5b4fb1672ad27225a3d7a84a6969f129a7a97398aba433d018193940c8c92d4653ead242ff6289f4e44f824ce42063e9f7f8f5ea28c81bfc2269b1f15233e06147392a66aad24652d1994d75cb11)
(br 154
(br 136
(k 8 5 13 0x4dbfc4dc945169658c2b4b52fd2d365484f51519a69197cabc4093653a34969398683ecb5371e8729f6320569e62e3d6427521a7aa041cc39c84ea2d4f515b1eb4b9c8e641408ec869ea7ca8e8acf0ff1ff391ea84a155e1d4893e8e52269621b5b21228e392068b4b1ca394b5a59f4733888c9457ca142dae2516b73928a1f3453ed2d8a9f0e218a46d6d12434364bf012128c93962a7e2e10d9c9c490aa4eaa5)
(k 8 5 12 0xbd17aaf33ce50dd8a94f86dc41e57a484e519d9e4fd148b80ea457a5bd3e2348aa045e9436f67c64468a52369a284a71599187948abcb78770f29124a7d7a4347297a3954253edf1967d6c294ed9082bc9fa3a676b398d915ee51ca8c8e576c850a3e42f54a94c66ba2f45eabccf39486dc472c645eade2bc5ea461a122cf2f6335b9cc94137252f89e3642fad4409f2711b2a95787cb14465f2409c43963220612425f2314f91f2a39c9f53e0ca365434b4344090f76c648cbe484909ad9220aea34d848be484d6c524af6c89b24652eda5c941c448d2c4d9235b7c90d4644895c184aea31c47cb15033967ab415275278769ba4f468124ea7aa457a112f5538a58629c5027322a17d0213d155aa453ec1))
(br 136
(k 8 5 13 0x529eb3916aad15b250712853614a7ac044c912e5468a511a4f54c7c2951a294ad548729f4a515252a350a4dbfc2051a0817fc046cb94e6202a1c7c7291980bfd4aa71ca3946e8c86c8d9768757a96a5f15a574d817e66e5424f5548750ea2b64b4b464195caa94c9390ca84c0d1931417d06a952abca28a926d192321cd37253a854a1441b1462bd67228aa5c94a906542b148c96a28552629f46c86d144ae15d469b5692915e4dc94ada9aa28a95155bb3ccc3e9361f5523149b92d2c5158a4d94552e4a26e522529b8cd1c4856d76a8a8c9334655b3772b3c8483a9068a132e52d4fa2054a1f4a511fa2b967214a81398769f6324e4ad05d2055e3d4b608199abc4c9f6b6851021468a1327cd14fa52d2d8a9f)
(br 146
(k 8 5 15 0x39440a7c15b1f4c97a0993c93c3cd1d3e2d456b759e9110281856a0449b753221ee95eabc20d5ea394749a947489167848ca61e28f297289107cc8cff3950f51c9e43d4a7729e868d0714f840ab428945a5a7cbd5787288167a64bd4893311b4b2654ac513246a12528933b4992664268691109a1a669f0af15f09918a309952b7683393948489f0c23b62add425223fc9f5289129509314328ed295ba5557d1ed63b49928a2f58a0caa309f51a64aa854244f9151ac7708156b3c40cae33ce54b49e394c6990ee8d6ea129107151941879452875da3874dc46ed0672a5adc647494a43d462d4369b23e56aad16abd5783b43b6daa12fd2c730d928319252ad04d40855569cb432ba8d9e9b)
(k 8 5 12 0x1372bb3c4f87ac8d7a21a7aaf471a0867b75f3431ba5354a4548aa457a195674f88ad059f190af91886843d7aa596d047c82bb748d4c8a53d57b23a188ad34a129a9f123132a56ed06335b062d6602788dd8c90d18a33d373d7c899c65da16a9124648ceaaf19e57aa415d5e15ca167a6e5246491b143768b290cf4d89922a7d62be672ad212265ba54846d34ed1bb15489ea1322660273538b51cc4c8991946ea462b191f2c54fb04b5a32454504eda3c844fa9a505db199b8a0c842468e8cbb66613ea50c57cc54528a193f235ebd67248c5ece4a189b5e8f53b4548bd4dd6e830f969190b54888799e9146d2c4542d55b45a785799eada18cf1ea2f56aafa5a6e52e9)))))
(br 84
(br 148
(k 7 5 14 0x2b41a549729b23b55b1125a215423fd6a39496b6496909508ff5aab6229b28e234696e8a3d35da0c99897e1f4116375797e659992d0993e995b2e51da1d57ef510d72a06b58886d43c46926dd0654ca1ee56090f142af05157bc44c91622dc215481a2c85579955b4b)
(br 134
(k 8 5 12 0x264cf40c528cf9ad6c8b8c998a5a424849b2751313a99f0f9a8c919e0cf51a36b7359cab424d9231852d05354e4ea51ca5cc456c7e9ab729a3b41de8ebda96829693911aad4b66ae91b29c93d0a352cfa0fa5293ca3366b7398f8d90c911222d7e679d6d747909010b5a5b946284cd2dcad919e4d48b2b8b718a6534ab65a0e526c4d9b4d957939272a167939a3d6c6c8870ea892487296a395b2695fd2e6311)
(k 8 5 12 0x3a48886d74b1426a8d6094b0a32369b4788b9467982dd11a728917492139622ed16a8c9ca264c93862a18315a0909242c111a3855ae99a83155b2d15a70a6a23430ab65ae588994195c211b3d06552d75ea23443c9e8b24dba374e520272a358211af5748e521f3d10e4e5c33526a62c641d5164cc555a4f4a683c9b6721354f6bf4790bd45354a3855a2b672044d76d35b98b962226f5110f60c5428e997485298347a6c85daff1ca96896a968225aad6488ad1c7291ac112d7aadc629154cab69a2bd0f056a14a5a6adc9bb05daf1)))
(br 90
(br 136
(k 8 5 13 0xad3890370d2ca595a29c45ab50372959116ad96cdc709372158a0cf96c0c9a852afd1a27d8b458086b23442b144fa0640e6ee156a047c84db14405f264a368a29b479093315a56c3cd15ca8d26c22c74d6e66e1ae898c94a1824e9ae1b0936e581bfc075578a71ad0e9fa582bc87528814fd2c21c40abd3e2d2af52cd4e232456cbe3e8a73c912224a314abf1d852c05035f1921ac1854aff439b51a4046127c4f88930924a288d5fa8c1d4be18418537a59253eaf4d864a344094d194a5be50a9f0af3e50a46a6d8b0d)
(k 8 5 14 0x22a8105ed06b70f087789c2e525a8692d425c23fc4d94b26d8b0d7c9090579934580a12811f2ff25a3666225ac51093ba350a1d52d1927cb1430c3cb488724d92afa5c366a27c819942068a489c467a34579fe78a6e5218a4251b0d0814f86b33c78a0687468ff23537290afa6cc5a582361b4b9a8871e29b136c5a18ff19ec51fe67a368ef91027fb864aad1023c57a3e424502bd115409015e9c66a26a4d47f92d5af96288121c43a8d1ac110a578af15e9fa58e124c8aa941271564abc7082da158a18a85a5a7e6e21e9b11562b24bd252928f587a35e214a48d2c8a848abe962949f1221248b64abce335057d0d2627c5eabe6a27c4997aafa38894a49497b47146a587a6c3a9e24a61e8d868e111b291294688d11b33a3c9450446d1e4a26e530d15ba390d56cd5fee9))
(br 96
(br 70
(k 7 5 11 0x24444535508be870fa2133548afca68ad245423b4489214450ee5062a1dca1dcbf48c9532ff092a8d0ef10e656873488ad132ed1dadd7f872a8c7298a915fd144883aa1c3693116a64496060d7254d45a910ed9896dfe78d6c878912d8318bf2fa4444a64e74b)
(k 8 5 14 0x5f9fe9939448af47c9321aca086b3749f51a7315102202a79bcd57a5517e2055e37440be4a08919b8909bb6fa1bb53e202891129f13e915e9c43d4ed4289110a48bfcea24448a7c42bc57ab70f11e3172223c52176a24769e2535fe851ca914f8ff3949b88528b110517fc95caed1da408409f66f3d4cb1448857a142c6c542c5d3e0fa245dac54c89922a915e876cc44555a4e46e95b35b18dd099a164a989358abb6e218a76a245b85162a66262c52da1476a469a9f03eb958a997f81850ac508babe4aed1eab710abd17a9978d6c808ad245da3744f922bd065949e2ad9283b53f29728650a14288532bb448b7443d4210a734f922bd17a17a893285eabd02719a8769d49f0edb4a446e97a811da27d7af121e48848a857a285bb295b85162e45d123c49248a7c195da0ce7d122ed408f90bf3eab3119ba658b4b))
(br 114
(br 136
(k 7 5 11 0x9926262c3486a964c836c94968c99aa32a50992f86121b4b92ab4e22963fd0a214348faff2970d44a7d8a04c9f4929085736a8536af0ad2fe322658a14d1335d0c2ad99bfdc2294ed0eda5ca41b6970d15b18b4b43d14498509850e40d451954eff2fd1a8b132468cf4d834a068901fb3ed6739b89b9492514514f438fa345291f11aad9284cbb44c8993e91a8950a6e1aa3)
(k 8 5 13 0xe70d15ef10a5d25da2bc2be862167aed78c8c6292615ef1a189329a57d0dda2348b70bfc2155e4688d4d8af26c48a369729067d1d35469c226c564d942c3457bc48f89f08f95e862167aed78c8c578af4dca5321b34509b5793ef114a46cd44f87157a1b5b9ca8c26d324e423457a6de226c4e4af01454c57fa669a19e6ccc42bde3192322bd3d4c84cb6424532f1a38489a44585548a65ff257688d1339294a4e5162348748bfe6a116ff7082ba6443a34e126c468af26c21e4a8788745a35e20fa70a2caf32d2e52ad))
(br 108
(k 8 5 12 0x1224d839a44eae9039afc3ec3d0a4a4878c27548adc1d522039c961e850e6754da64436721028683ad2e52855b85790d48c94102850e64a61b390a1c35db0f92a6d32dd1122bd364c83e6730d0855bcd60233caf3a90d2143896c48cb75b042afd46b71ba8ca8e3b519949354b49ac3c5f8a33cd1e1b2548af44295e222af2de962dc33d5d768a29b2b89106594a22af12652ca5da703351465783e6723aa84ae9b1265091648ade1a2e28689932af428e5257bb424df24645bc7dda851295b820d22b7768af26d332578ab46e91f5b9364e45ba445bc7caf408b75048bce44dc944c6325b91743d4792bb5e2a508b21d4a2031f4c8e948911099889f4bd408ad15a48a7abd11756856c5e4aa578935444911220f29156af4a384050e8588a661ac5)
(br 81
(br 120
(k 7 5 10 0x20464adc7d19287a3429a94a15224a4489369909b2461e8d92bb429d0a48c5fca5ea24448a7e9a1237ac3c30a7dd214e2bcd63e54586a144893627d4391bd423f0d4290128623603237ad6e72bd064abcca4683b87730a1536ad096a4a57579255f917216322044f9956e125bda1e874690f11780afd36a5)
(br 138
(k 7 5 11 0x859a89f9183eaf492bb68f6b1da9883763299272bd918dd17ebd4e68217ebd15ae99aa04678a727c3eb3e32205c219ead74cdc15f5ba390f0cfb5ce6821435b139a789fa685fc968ebd5b825abd29eb7393a66b0d0bf2b53729)
(br 66
(k 7 5 14 0x29c1dcb2374f52688d0cf7cb743b91aad0dd2b6868b8196f3399a89b74af4c2234dd808e927cc91357488d92a45da81074cd49ac046530846902616ecdc808af56888c043bab537290511f4489ad7a1dc56d7a2fd4b010c24ca441dcc2ad4d830a1ca74690f21ea727d6f0d)
(k 8 5 12 0xbd3743b5325521b252028685ed1672f51369ba1aa5145285ba21a3293f6b5e84e5930d3742044e66b0d30af44d82b937359b91109b30cd61aad969e40c2879c8737a93920c30a34948e11068d92b754210ec921a7a830ab7396495b87a34b09d251457c8c7ac049aa1b5b9c89b92a057a17aaf0da0e2572ab3c3688d29f2567c0c8687d3286529eadc366a2f50d0af4dca64a6156857c350322e8911a4d84daf50226c9cb766e21c9b10f43a361a6152c245e8bd11aed4b55a9ca063a474ca4528ed3e64a74d142b4469237aaf68a212bdadce44d89491b2567c0d020dd5285b1ba1c4455eafc24aed2289aa6deacfa2dace611ae90ad389362fd1b2504fc945f8fa81b59cc49537031025b8469857e2653e494a19842f53629513412024485ecb4c335adce61a91))))
(br 86
(k 8 5 12 0x879152659e651323a87d2b89f244c21b430a466eff12214a6142bc42d8617892914d7fce5ba06178d34c98490d2642952d8094b86a44498ea4a64a4dd0d52c242da1e4a64af1a182dd150f0a521e2bb261a21ac932c24439e48a867be4792ba466a710851e43cbc46e43c35a1e272e911930c3ca24d467c34f28108594842ca61e28522f12f836922a12ba6c52cda7888bbc445e320a2e9286c9a593999a144088ba05e25b4f8f10a27917a6d4d878a2e5b2723caf450c8cba66a768465d3359bb3d22c5)
(k 8 5 12 0xa505748b74f11e21ac165da554288abfd29122636ec647f8da27c28c3c3697e757682ba1a911fe39a14244ae6d6e8769457a9b08148894a6536067a466a14291a598c0c29f245429b768ed04fd2c48cd61a71528f1099969644cc642a94a1c53f3510278a6d7a12530a429f20478a424da2445de2a51923265a51492bfdda9162ba428b5b42890a7c9487590a653613e9b7694a22c3fd2125a3fcfa494fa158b11)))))))))
(br 77
(br 91
(br 108
(k 7 5 10 0x49c614e72521a63d6c434514c8bd3744a6970d3ace43c878af50aad1322658a1cdda4b57a9104ccb6020fa975e84c95a794890d15a7920341125202814baf4868855e9421e49490d5e9433992a44bf1f10a4a58e314c618ac73c46ec8cce24676848bb69663246ad99c3f0f0ce3b42faf4e619d16264c52224461a21a67459d67211186b144350a4353540af6022643c4be48c4739af522bf)
(k 8 5 12 0x87bb47f9234058a569441c55b29286568a1bfc4b69e4b45052340d6e725f48a1ebd14a11a574881eb4178d0d4511a4554a0ae6b5ed6e02374868faa51e24a57a28f0d44c0415d7a915f80f99e1ea310a84a2a2644251a1e452b750a759c83c55792935969e48aa155a25a5666ac548836d048d101428910694c4c6c53c99c4c87aa147aa34ea1e6024555a1c21ce6ac515aa125a8d4897e3e2e44b29f4d1bb230512fd6c910851e63eab87a9ba47a1c04459455353948d5712978a2a566734f2fab5fe1ba35d0ca1943359a422b31b8a534b18a48cea37444c8d32133150a2ad9499e1ec7))
(br 81
(br 181
(k 8 5 11 0x2f45050e282f54c94114421e468d5ece5110e54c8970ef355e8f4123257295aed122117391db157288b2057aaf0788f1a0a24ce26424a5144911394914688d0d91f28488b4792a457a732bafc5e8d61b52721a8914293a2a50e023d52729f1548a048697a889121eabd4684de465164a8d728ed0f94ea044088192af431e6a729257ca3522732b88124a5115a39445562ad249e445486d04da8888d0aa691b55a143157295d0ecf)
(br 173
(k 8 5 14 0x5ea5c5e9153c8a8d04da8717a2e4c7c345aa1a8943c3c33afc15a8124e5469f0d21e569256390f12536d061a5143b3c10b31a3886d643d6b32da0867a1c67a34bd22a17e3ba757b491ea5442c8fa915eabe6a102f51ea4cabc214f5409da98c3dd22745e99e2f45eabc9a8bd57b3e72910b10b14ebb486af6830f16225d1a2349d9ab964a3d4275ea2356b0108d4eb9622630963baa237487bb49aa4abd488ed43c3a50ecf2bd5a184f90ce264f94d4338aea59c8bf504468854ca464add24a1e467c6672e50bf528a544c558e0809258c98e72bd08b5299c2f61e7729a5788d5f892a04e56795d3a395250bd0eda8c950f0f1ca4288cce57aaf5c81cb253b88aa948d2ba644baf41dd321dd7b0f10a5eabde323)
(k 6 5 8 0xcf07aa647ab3e8248cafabc045f85fa35da12e919a85f8af4ca444297f579194f4dc2b94a57d5e22e505ec965288925455da1f244440c64f28767835af4af02c6a27922a5743b3e46ad)))
(br 51
(k 8 5 12 0x932fc9f13947d8e14580c7d0e498c54fd0417c3ca7d2224c878bfa3c544557e87b744e5f2c50e18f88a96e52e56386398c1e5231f079919265f127a3afdb2093429476291f72b1c63916a91261e5418f8214c6c55fb66229909d5887893b39529394983aa644e94a4b1da10d52d3c963b6523b64687878a3a8aadc353ee918e78a2a06942878b64a2a51163b53ab1259252752610c4ea4c4e50e24a5716e462f2469a863c8e4b151da1e532918f85abc61e18a3ac4442892c54d2f93c53ead)
(br 161
(br 21
(k 8 5 12 0x2d4971fe77152578ff33c174d6af7a88d62ce45786ca5a69678f92d67ace5ff0115d0c73ace5fee50af3fdca31c57b6442886b3db218e6cb755f390c72be470f0469b4ee48c932bdfee592a64a88870a08f54b98e9d92dae7231c548e613af51eb0d63ce59e05abfcee4c47fd050e4b16a2a5da2d57a4392f2387ba43e840a4cd61a4879624696d2e33c3a8f2a9071a2ad4135fe971e21fe88dac679e246a158e43d6a43c36bfd2e6b4384b9528726abd02369f454b854a1d8eff02229ad3d528763b3c394ed0a22da64849b2bd3e862bc4494a267a7502af2b82d95c4baf42f6470f0f21d30d548a93a48d63b3c2f48d4b878a72572358e10a8724c2368a4b5abfceead)
(k 8 5 12 0xaf0e69f17e3d467c36722be020d2b54fd0424dca31c7a88d729b6723d48cc045aa7e8aff0571e45b7f99e092734f8f10aecf122bf6c9211fe2347786ce440c732b98a9143c0ae77678a6bc4499ddfee5638730e6214d94a5ba15c9f5ece43c5da39c3c2d8891426b0e72324dfee5578a917ed90a5868857ace43158e2a5fe28a7d57c04214e69f15f5785727caf1c82855f257fb9622992a209d2d9dca2a5e722a41ac7a9de72c76787708d86ce476932af0856393a15d8a204af76b3d2225c266821b2bd3b6461ea5e9db23a59de1e2f4429cc3b87786ad53ee9))
(k 7 5 10 0x5f126232dd9cabc57c3c4585f638931268557b940a93ab1cbe1015aabd263947aa024c5caff438c536457842c85fee512d72c9533111294384697c3d58f397fa1ee9050aa4ae879112527faa494ad47fa525ae6e5ec729db0f91a2cbe2949c89c8c542cb707114a44a523232332f8991e22967251234aeff6385f05b3e902570144c2812f9372baf422b673e9295ecd645484a2a812ba4d5ead)))))
(br 69
(br 91
(k 8 5 14 0x1151e288b64e118e7d2448a9b27092371141638c7ad85188c048688ad6c48d2d8e42622c91922f5e2424f19988694b410489cecf235169622b230ce369b30d122f11223e84c92312d4b412889146b1eb7391223c4a5a092d9988114af131e4a2f42f65a3d4bd9cd4c14b2d9cb64a3939a98916cc3452932c724a19d2220c2a68523e514c9ad4af1ad8a51331507d46a4408ebd6e87d18ea528b643d5321b25152bc6962446e89eaf4d276d2c29c970d0ea4ca52a917a94a4621b4b9c94126456ca64af127c3c4897a448628a39c9f41cd7a916c8dd192ed1ea653c43d50a46864d2cfa45441bd4eb0d54afc3b453dea8d19280af4d22944c94a2955a570dd4c8428f57894456e728d528fd8e4cd311ea4bc044ccfa45522ad21a7693556ba4909eb110512248690a7527933244ae2b48fc3499b7415e3e26646f5b5ce552ff)
(br 81
(k 7 5 10 0x34a1c3eaf494834cd6224d672a710ea987d46c3c455321dd7a22b232f64a3e82f4c2817091a11950672bd23496bf05e8a556a4a48c2f5036b9c95e4e0af4721e39622374454aebd09aaf4ab5b9cd4c428ed2f50217a76a04da1845ece4aa438912b44e5ba99102424da37456c94aaa52bc8e32af)
(br 51
(k 8 5 15 0x63afc384c58f870c8d7f392470f05f948e191b941236b93a524655352c6c870a46a663dae6a2452321b351c2a2d2c9185162a86a1c244c743cb5239ad6e3e54d2315262d2e1e0bf19024e528797e3224e6a711e25ab1421f19315329110f6389ab1d8aa53864aad272394588ed0e21c54a9463b9430b24960db534985295b629537ace4a9b95254c858a1c2a50a4b0e17290d628a925b53ad896ab6e58cd64708a563c955a434b512632b944c93c2d68256cd44093a1944e9f4a5569014e4908656c93c909212fd4d32c51ca3953a18a9d56b846c98a5a887266823282746552b6449ad49ea98f87d18a3f0eb41152c915270a657f1115352893a5852c543865b111c329052a14812b75328a93bfcd55a15ac70d649ad5921e287064cb54ba0b14a7d5e1ee9)
(br 171
(k 8 5 13 0x579d42bceb3915f0f12346652385fe6392957b94295ca14a4f5484657e4f498c5142549925f4382fd3a6cc0431dfe10b1957b943a870bfc42abdcb254cc443a8b510a2958aaf64854abc2156a3aa1e1ee925223424a14ed2335312987c8c9486562b64b50ff8c87d76aa4be56d6b2728abfd8e0ca214eaa5264499c4195b2c510f649da25b0d888265cb1194aa55ead21e18ebf6289d4e67a14ba3a44274bf91b1d1a11b291c2ff2bc385fec7728bf0a531dcb1913ac5062b1d0a2fd3a2fdb21c2ff31c31e4aaf72a6622234a50f563bfc5e8a562abc4358e3155ec918a56c62c8d0f0f7490d1c21ad4221f0d2a6ff46b942368a2361eb524a17e2ac70da164ea1023aa64e21022c98ea562abd5a3f)
(k 8 5 13 0x8d0d92749ebf1c22a8af5fce41dd4ba0a4611a3fceebfa3a443c4af91846b85fee51ca6484eb963229cc9628691cc9d0f54ea9c29d6a72a32ff4686c9a5390e19c9b244c0442b248f8aca72e17fb9533111194e8a51fe8d48862ad49ba7270a32ff23210278cb53317a40cdd8aaf64ba45a8ff1f2f116b3d92a5a0c73e5231fa8843cb4918529229bc8e7231c2961b3988c7c4388ad358e3c491a4502af6293713b110fa264e20b25b1c502af17a324aa214275ba7495992954da22b3948bfe3249422277998490ef339cb948105f4c8b13ba75c223481122d90fa8aa746397a18f3948c7c5285aa447140abe6aad)))))
(br 165
(br 53
(br 91
(k 6 5 11 0x4c9264348fab44a4fa5cc3d2ed904991a813c43eca46e894c24dd3d4eb1f9c84688d425bab94f897046c95da25deab91da456527d87b04c7)
(br 51
(k 8 5 13 0x1f43c55a48b053ef91d2a512e48c52c94e9a28f53958299097439261ca7c9da56c7d3e1721db2515b2948b941231f3b53e9d4c86485156b1c4fa7474ad54a22456a4c56a1c4456a5c84889149a7d3a7509f6087d4ea0424b4524a9172849c7c3a8a29f4ea645a89d1d2b5a2a964e1934118ecf048a7d6ae918e56d4f10f498a8a548ab40914e8874097d3ec19a9c48689d4c848bc4c709c9db35569830f0a52668acf4387d18274a2a910b53050e25c4e8815ac44fa274408eae91dac14897d3ec504fa75d22755a31c48b3e06e1)
(br 31
(k 8 5 13 0x85578852d522e91e2489494e8ed5061e13f237289ca1c9d16aa712572872abc72a7d3a99888a713a5aa7dd22bc992442056a4ea7d5a21c9d29c538b54fba443ab42b50e53840d140ea5b40b0445502b54f8c115b0d10ec748860a9c16a9160a7d3b6b9a9c427d3a12d4ea7dd21029d21d5ae114e173438f878c8c3b523a1ca481848c9e9129c2792339a7dda24aa712539a7e229d4c887a1c869237887cd3529638a1a1ec743a44278b6424b5a474318e8748ad55a3b4a71251e9da9f0ee25a9d12992bc53eb515a87b1dd224a4e5231f0b92d8b95a8b926a4f1354ec05229f16a3766218e4a43d5d828d)
(k 8 5 15 0x36ab49943b141c6820968d53872a469357857a4d9e1264f364cf2bc4b8932790d5788d67a4428a9186a7c292ed1daf191c3c5c8af78878c8c91a3652e509f2792e5789d23ee539c4532126c915e3158ecf052c364a3b6470f18a5150f4b4a2ca53a4356a9f74871094a469729a394ed94a4d228d1422e52e12e53c8d330f17a37526af0811229d1f2b91ba374a25aca4e2073a283b49e9d204394e67194a4437492bb522b94682d50246d158a9f608712347a87ad36027294a2d47131592af1015a8b55288750b3c3999e57886d061e25caf11b297284a59ee50e66792957c96229918e1323150225d0aaf6492387ba4468f5808937291118ef51ba5e933010fa1f494b6532e557891a361ec1057a5c6633c16c6eaf49891c3c5ad8ecf0976289712ec51e2199569eaf43ab45743))))
(br 51
(k 7 5 11 0x2d460a643b4e9528e52b64e0ad2a9f4a59aa742b4753889931a44a08f1102c57497222a8170840a156a1da81608c5394628c54eba44493a6288142b05229f1d24085ca145c9029d5883847e0c5a0c46a71f1727294162c3d320ed1658a811024113a3e5822764eb909d4489d40b853e9713a4299e3b4cf448c1182194be970cf48ab4e22752517c5a93ae913a24ab540ab5c293)
(k 8 5 12 0x294ee3252f4111a49a9c29526bf0a5498971da25d7b2387ba41caaf3889d25caf5e894a5c4bc3d1ac10ee2444892e4f0a712e4f91c3cbf318e110d3964aaf0fa1c52264afd269914e2fc5fa042fcc6990c187a34ee5044c93c918c14366b0f04ea645eb0502af4b84c982972b44c4c172afc609321d4a5182dd24a3eb948686ead38abd2629c708ad57a4eae2b13a48844a45d2608c13c4e21cb4342840887b95129913b350e94e93260911708850993a53a374e560a34ca21430a445894328a8acd4e14ea04e29f3984e95e8798c195eb23246192b942c4446846a450a2d4e2e90fa4351a13b2338ab43e8ad396462050d2c413a815790d48a7e6a13e9d272445ca992b5c228a0e14e88986ba6de1cebe9f2222e456c35231f46dad2e3f)))
(br 91
(k 8 5 11 0x14a54d330f21ea71ea788a999e1e5084f17339539152f44f0dd5c99d3ec11c27fb1c8790f4047d9989ea6442bd498887a364aed5c88d266bd1123250a1b51af51921b51a76886a157ab9789391da5eae5b29714a14b234c8b92944c94b1512ebd80840af485648891327d07d46c04428968f96e92d5ea1572c91f84e6a6991234ca5c14152a24850fb15af8f52462165a53e73534c8fe1e2e486af420572c107d295031511a5c8224924b45125a83b0d34bd52bc53ea3)
(br 81
(br 70
(k 7 5 11 0xa691778a445450d5e8ae9713948a9c4bc3c938435d2a50f9a28f963a4672cf1274e52213948b3d17a289114a0f5233926a4d6721bb392968af91394889130c943a43a5397aa4452a24c23f4e893be445d22273311d2afc9df22464b7f1394888184c7e1a14d92be492c5c2f5225925a929257ca2f0909192c7de29f)
(k 8 5 14 0x22499048a9512af135a7b3c4b57a48df22475109991be67228a8aad2f90914ecd64a9f15e6785ece452c942650645c993ea753f192222f45ea055e15d9e246bd2227d2243e92348a4a219dd3e1bac9076a14ee4b8fa0c998bb4a7942e510a3b53add57a644e89d3c8993ea7c13a911f53e454489f44e62a92a04808b964a155ebd8c891272c916a2453a9f102202855789f3e87907957a4b0d1429d48af66a63080af4494dd4c886acea5448ad17ac94095d5e10292d3c2258e4c8b51f502671ca4895d9e27425d0992c342d4764b49714a5ece686455024ecd41119696f9293942632b90b2f113d9c788f1144971f4f9c425af548a2a2d4bd5c93312274cb49a8ef2707e4b56fb39f339273154e89ace4e908952b1d9ee1))
(br 51
(k 8 5 11 0x21c245829f0f1488cf74a947290e51ca548df29919e2850e27456b053e2144950ec713ae9528c113e9d21e43a15331912240887972974383a5225b10e3b4811f27692d83334f82bbc472ae42b43b64ae578972910ae5c91122339123274653e9d4c8c71d2b513a5aa7c4ea0d4a71063b3ea621e994b892d045a922cf13226aad3b52221ec1a997b868a56397d0e16a7d11721a44489e24e8f1282510fab51f2288b6c14097d3ec5)
(br 161
(br 76
(k 8 5 13 0xbd37453831c95ba9112e48c76c64aa851ba25c85628574685129c4fb150210aaf1da374ed57ae47693914e3752e633a9454ce02ff15b042167a2465a44501a2893a03170ad8f90157c461ad91c25393e43c8f922709dc1f4ed23eff9993931a469f2782e4f54963f110fa15c56ff4b836672808ac1fe974295414a86c95ba7157a741ea76a350a1da14eed12ef546a15fe12260a341da8d48992a717a7f992978f831a1442a9d5ef108fa5c3b8e10ae978f95e4f96e464f50d07751de22674928b23a689170c95fe07d8fa5c38abc578a58fa749c89f25caf92bfe22e5)
(k 8 5 13 0x21c7f942c90e5649231fea70c95aa1d4a7119ec512e3954e294e57fa340af9ca950e4e53e15ef508d52a1c5e91a97428af14a8704e96d1a9f046a950e4ba1433d8e3143357857af487a352e16a434f85efe16aa5244ff14a43d1af120448cff9c87587a745aa1e17aaf0b29d9c9742f5fe2348787a154ee90ed448ed535221d5024e89712f4d12e7d12e2054d2185a92e2753f353b4ea9110f3949d3b872bfc7f98d2e3fca1438ad1a234a71e297142539334bbfc2babc4895e9993a9f0fa1f5fe57a8e3fc9d808ad7ac115e27431d9e8d3b85ac34608d9868ff34af45e9fe8d4b8ff2bc46a144643e53563a350aa121e2f63e7fa5d0e19438abc1c2814f86146ad421d1a2668750a143a502314fa16dc29d1ca678c518e8d40d0e10fa89da396028d3ba447ead))
(k 8 5 13 0xc91ca8513264a442bca2872725c8ad14a9d408f199a7c5a8c22bd4e0b54096d3e2d4ad31d222bc9139457915224912da7d3b351923950a32499a729948845582454c28124ab50999191257e669d13510dd2204ed60a453e4cc14492ad5024331d0ec5030a1d6a10ead18ee94884f96c16d3ead13ee94eb843a54a29cda3947893974a7cb61728727d824444f89f5eb042765a13b2d4fba56a4d481860a7cb7252663265ae913e60ce5224e49126ac1056c95fe8763a343a62e2e4b529e4615e5bd3f2313e53e666309f60848cb69f4e98e8d8c82bc9f9998c22a305e3414e4b242c8d8a11152abc264c6a7091ce461578c55a872994a13145c9173fd8e8d42a1c5757)))))))))
(br 129
(br 77
(br 146
(br 114
(k 7 5 10 0x76c8c48d634124621ab1a0adc23cff3c90d52458b666216a932345a9e447ac4d3112222224c646a3222b54789709388ad5fe8715e17f3f1e211e5fcdd1b5127e16a7b88d0e624fca8cdc3b96e2be234308d9bdedff291418885b5c9274792314388a46a1579232461113695d42af093a082be46938aa45fe99)
(br 86
(k 8 5 13 0x16e888a58bd6c206222a34b94cc48289d21cbd918aba4cb724640bc6530902158ea513a933389d22ec73dd3c8096a4093b2f1b22945a9d62e489178a85ba22793d845cdda1ad5261f2789512cd6c5ac46461b2a51b3111b2bd0695ba448896a9393882a4c52bc424e9f27146788f68889d2d5272914a2d52616f4da4cbc3ca9256d0e5ec8e128f0373583aa3c811ed7a244514da510d21a45d3d88f454eab549abc358ee2d50e21c918f95a812a0a590ba612c4db851d89f93794899514a591bc49d061948c57cad4a21a4949b484cbc14d1eaf498b115e1dd2e6d15e2352e910874bad4424ee2448f57a4cb2876579ee86ff)
(k 8 5 12 0xff0ff7cad450bb41db0562adc86a525b8415312ba8cb75f83d9d491addfe8d040afd461174792c35d15724145b97e4e1295f94fa192cb77faf41ad095e8910ed8a9647fcfe820a384afc5668a4cabc4c8ed1db6d638578968f1ec5c54147c653a3748c9da9916ebd48bfe4645c4256f3f212bf21a9884ec8e128f07b5e93205d4892c4ea4c98a64eaafa5ce447937a088d9787511a25f4349a3d6a286129a19d56a935797b27e2bc5acfe235b051a962e56d4388922a085aa868f5057a4b2222828f5aa4e4e13929b374797ea50874784eaa33757af450e9a0ea9d5888d15f435ecbc23d1a09747a356a0d6a3246b55eca61301)))
(br 151
(k 8 5 13 0x12213ae11b2bd56d14235232115b1513218f091fe514912be2f4356915a5cc42d4a2a2ac7111454beadbd8c59888b8eaed0ed489c686e918a949110b9908b988a3494a126e82599caf5cd0c948a92be425945cd16233713188d2c5ca53393a83db14468a536c24ff17aaf10e579c484911af9151ed8a5f5685a92e5f07b5e9321265b17aa19484c97d1b37105498bd2645e9328f908af08f2d91a7108f5bae6534348c342661a15b111ba995792d2220b547d1c3ca04b31570862e2b230f6af1c246a52ad8490d121588eadd297412446ea82930c5709ec374bd3d828b115ac34dd49abe8701)
(br 136
(k 8 5 14 0x9fa622dc9f9ec8fadc346c8d96289097c274b59f91f153b5d21522c5b229e935c82dcbe578d914ab54792eb72714d3668a3fca1abe433786828a46cdc23caf3fc9727adc3672750a9769312be2a09d9fcb4a2a7f230b591a7ea7947204ffadcc4be4dc9b91a5f26f2d41632594ff16e364b52945bd145b96aff25c9c3d929ab8a32d51e1327b579715145488b94ad5ff3786ab4abaf62366207b9b90f319694329e1b34338dec50c478ea4a475a6dec973708f2bc1b60a468755bbfc975b9388d28621c2a6da756cc9c21e4e4fc7329e8f1c29d2f847c9c5293b4138d145faae11abfbdca45f95e0c23a8a346cc50b378cb948691e233371ca995789d15ab525b5b1ca9691710244cde2a8f05ac566e4cabdc25042dd8a314b51cc343a95b132af2fc7257499a0b964f01)
(br 116
(k 7 5 12 0xc512d0f996ad4af8b9312be2aad0bdc85da253318a9d44fe2a247472528b8ff91ab67a4fc91d2e6243486d1c8bd2e9e129a39d48b8e1918a3cb69ead0ea6293f56923a5cc6924552d15a0f68d27ead98c5c5b88b9fe5bc647ccb45ac34972722a314ed988bd18e7522a4ca457e3b5ff23ad97c1c2934e9233857a05f869454a48c91d2c2d4ed2b70d2f8b5424adc9d1f473a91521ab53b52271)
(k 8 5 11 0x294578bf52c642b91e282bf52a7f150e1808bd132575f87295c47af55f2317a868bd8a8af8c9193d89d2a47f8b715048a3dff27a68709e3011ec244be0ea8f5eabc54a2a534478ee54b7632ff9188acc4709234a613012530da5919129bd9272718e3760212731a7c5c3a834a1481358239ad262842846f19263173dabc2f487a6857ca42d4ea21e52718681ed5f370973a8a9829c43590e2bd263db7632ffa1ab4404ad21ae552e521e2ad2b71518e84c06463fc25a8f56bc43fd1f0d9381cb233fe325052786d6e7221b29232ff10d5f8973fd1e122e549c9e86b7)))))
(br 69
(br 165
(k 7 5 9 0x1d243622a9111869b2c51234fce6b72220a547c5497c35222f42f65f0d24a67c44326228299f3162abc3c5053a511545522fc4797e735bc2419213a64cb58b112464be63157485aab4a2896a3d45adc4602e1)
(br 173
(br 147
(k 8 5 13 0x38478a8ae505fa34e1a2b7470ba413ab5d15bb4d12d74a4af912256892a3dbaff101518a5274579d415f239ba8dba7485885ed651eff92c24749624c8b126474af51e1234d5bc34488a98c862a442951e2ddff4d10978d564b0517e2951e0a386ab467b155e4150d54852a3ca4bfc7f8ff4387fdfc674c8bf5b8992b2a52c51f457290111b0d0ff46dfc80a6e2be1aa30ea202a952a3d6a2c433d8a33ca916a8f2fa9480b853b11)
(k 8 5 12 0x3a47fa1b11222869117fc54a09d2424809014eb86232d28284848a7457e228d2ddff251fe09d70c0456847abd8a3fd6f2588815edd9cd04a089d708c53955f113c6333328231622185472821b31988cfcbe2723a496a1b11549152c58b4f47851a4b410ea1d4dd3d9c4a69475e892be5113db149c9115487b24a1eca7889d58b31578acc151184811172a1ebe7b222a914a488990853aaf43d9b430a451e2b4869d474a4552155472b456d5c1ed1a914ec65ff371113c59e4642f57e6797c878484ec448f708a53c49bd14a2b841c345309453a94d07510a7d8cd1454c266ead0569baa533c4c97a71a284e57a56d158b250e5a28a927224a75a2b166f11578e115227448aa5bb192dce90376822bc915ece4b7ab632162e55bc95ff23))
(k 8 5 10 0x10d20b250e94964eaf24616f259f888cfe4f0924a3a456c45052021c50188d1e3244492a233f16e495e3238493348c4e64688c0474872b3e224444645ac06232d9fd15c22b43964a04caa62b1916b259fc8dff67232465c22227fab64a4b449c547f98b25282828c984c365e20a78c64325d30d0ad1d2913c63216ac920a91869c486b7497919a0961232dd9c9111414ca45ca2132f21a4f5e2aac149f919a2acb1156c964f4f)))
(br 61
(br 173
(br 127
(k 8 5 14 0x1c224553371c22358274c8c2460a54842a9430ab44298a6e9245290a8a9ba629b43a54a1d532a9132a395ac109922a5b428550a536d1cea56a7411b4d3093a215d217b82a3582919b94d0e19c8a53869b1509d548ea26582dd91c645783aa953a2bc4ca743b4a2143579434e95682759c93331cb716a1858e8d13a304b54696e5116a2d49d09938abe225142357784cce9b4356850a3462888abe86997288110ea688d4ccc4568596ec642aa8da6c242b6125ac152325)
(br 112
(k 7 5 10 0x16b311464c55e2bd3b1928a729418a820d3a03f4ea8e6eaf91ce428cc78cadc8c83158e2755b1713f8bc665a263170b543c8e2ae91522032d4c56a28c4cabc20317368e95aa3e8a10e5497c5aa3c51875369012032d5a889629ca1d46156abe6e22a96c040ed5e968ad74862abd2d80d142b69e45441a049957cdd3b11)
(k 8 5 12 0x15980c945a4e9968b529416a741d5324eab64b110f21b5ca1d57a0d63aa655a1b436887309954a494e51e2a51d522246e520272c94454654c94ac724a7c92552b753a1ca6046ecde8339282e90e520532147412031715a9c9954b252ac648c9239c8ed0f9273615ea3e4a455d210220d4a9d88b1436474a463245d8a434e95486caa478adc5a9057893e7e314b50c58b9ca5a96c3696e21e4ac74786ece43959f431156e99252872cdd0d88aa424592434c752b155f3120a21d1e45d5e6491725a91af4c924b0519229aaf45c51c154a718c911137435d288a9488b2552122cf20a2a482a951e4b15220b4f8c8a93e84668e99d3ccfbd97c2d51e86892c151715a52a3ccf63a1d1b09)))
(br 165
(k 8 5 13 0x16a74c44869d423e2e2d44cb943093a3cab623251d21d57a3e4a52f53a434e90f32548b1418494d461a7281b4c797c55ba122c96290d0c95ac444448acbc4791b256387557b1418f11a18c782adc21b2f07586c466e6eaa54b3111115b05579116484393c448ea8f09e4451e244e69d20a74a222b4caaf5281d56a870b1a449e43cbc808dd2b5824bd4f1e43aa1d6a8f5451a1931511a2d54ae920a60b74649510af64d0e530d5488f11f675bc244566248d5a4444e98a13a444af47ab4c95acb4a792f9885365ea525218b2d40a443689162836a4d6ac99bc55d228b151672873d8bab496894b94ea25a949b489252a90c5578af36a7462b1c4e894d8d1eb5b384555e8128aad9bc4602e1)
(br 167
(k 7 5 9 0x1210c52b6232d145888e18aa42454ff2134916a638f9a4cb55b3d063b146eaa65e02b65ac954cbe130d0e19c8ad4e488cfe5b190c53fe5e23262c5e72232789c476b152f2222365f0916a274ee315559794363bfd5b25)
(k 8 5 13 0xa22b4e52c941495ba282dd4945eba4aa203171252953b1162ccc1259997d9e222cf3994710599aa55f090a3505111ba918dd50632564729649e92da2c06224f5d2af998a087388c044e9d213b1996d167ee1139928384a98ac64569cb259fbfc8b92d88911748564f148c5c7295b11928e90f13b64b170e94ec458a2035f1ba48c1492901428ad6e856b759f178c92524b1120a15b2514a64c350f2f0dd4165e2222b50152cbd0e8f08ba44889d4569954a465922b42b4caa5828a541552af8485165edd1ca2bd7d96c4490863b246295b1196ba428c19f1139a74166222b4c53762eafa2c65c218e1a54f0d464274b52124cabc439390da6552b1d5a1a42158d4cc45ca1cab715a2b56f0929b19084b1c872385b2be9c9ca4f3ba34849022128cd355a08d60d560a0548c95ff43))))
(br 165
(k 8 5 12 0x15b0d0c95ac4412d2363b140bec71ca9147adc3948f9292588824e4b0d07525c8f2589d25c4b8be93afc451a4442fa5f0d5bae420aa52fc4049152a3c9640492afd2627456a5c80a3c4b8f947a4d5146856c345f8a54e4e7252224153912e47ab64b675bc2491a2a48d5a13a4b9371cc96a6e5f47c441327d4b8811025f47ab602444628795acb423c47a4d6a24c2451e23d27374ec55d2e1075122568ea4749891434e90e9528934ec44963c511072cbd330d5c911414bf10d56b24438a74e8e94442b65e82c955ea5848c93a443522ad2028287586880c95234c880c4582b922229e52304c95f89721e5ea8c251a324ad222e918e4bd2357cc58a4542bc4bdca3954e8aa762228a910af49a755b01222514c50c93cad65a14b3925f318aba5c26b)
(br 145
(k 7 5 10 0x24ea329a5e85e954a393a7424a914182b63291439113c546cf091538c124e991194cbc4438fed604ba28812b852c94ab1914e584b922a819cb8546af0c5928568ad57d146087d9ca46321d222b3960c645697a2658a27243b049746c9492dfca613a3f21eaeff)
(br 37
(k 8 5 14 0x28c3fd8221cce51af421cce24b1743546a51d23fd39304e95e8c9101a1982bd4893a10e67528850cf2b90aa551c644e8bf15aaf528670ce5f0ce2d4be914388ba86a514b270a515e4ecf096878ab68b17528855e88913a36a04aeaf519c4305fe4e90522ec92f52213a2228bba55e8352b144e522394917f93a056a1e5a9125c25e869d74881089528b545502af51b8484882cfe328b874ad4c7528609dcc74e8a645d468d)
(k 7 5 11 0x1092230120a438e918b11222b957c649f92e2025cc44555d31757836abc46a148b90d88ab431d5ee943cb480852c466610a99294729393968a7112e40482a450e8d5c8874644450e8d849114e41326988b945dd512b51a3143490ee588ccdff250c1888a55f82b64a496329d1322644ca4632c17f8ff0b943456ba6227fa648d4b8449222bb3d462b477182305ba3b94c509222e488c34c12f99d0f27)))))))
(br 77
(br 146
(br 132
(br 86
(k 8 5 14 0x234eb4718e0752da75636f16205b58a74b53ac542d51a16aff16cea9718e0b69d588ff0b13aa743da8eba13a20546cf02dac53a5a9d62a4a43fd16754be2c0eb43889392d5c20c28d07ba19d58e22dfe33c9d3fcd64fd240d2775888aac44996a9b91563c44508b63656e58ca4ea2944a546b1438b57082058e2c5194e96c94894a051e43a8d9e0d6a35e9b423cd22522466a816794b24dc213580a868104a2750acf1115a9152da4cea22c25a3c8c8ea815eabc458615189724d0ef1)
(br 94
(k 7 5 11 0xb93a428aa394756d35879451e9d0449d51eb504eae61e4e42fd3a6b102b948a8c7f88918c7b4e894ae56e14b87a8e8911a5f88d5c819964a29d479432e258d6c2e46b42c045f88f2044a80c5408f4094e6e2fe8a5643b8cf37adce5466d10228622c9685c8887d744894b5ad1c811283496c7b03d214d24b4486301e97e963d92d3a4543da741ed3a0d30135a14516865140de029d8c85926b0f28a0546af)
(k 8 5 12 0x12d1c226f0136a8c529111e2a5368588a57890194a8d1af5222528e12944d968b91263aa14479fe4d5d2970d64fe1e12e51cd602f146ad49494a5788a91638529a59d56a43c508f27503a986522157252b656e29494c3c46a4546dd02454617e47a8eb68d0a2a49018aac4809634d318af046a468745949351353c5468d1470f67857a1e7b0675894388ba4456ba0bec7143aee1e8e464678f4a53991933c28a1eb14585ad6c80a534325e25d6b35a5a3cea9d)))
(br 127
(k 8 5 12 0x9a8e57089d2dd6c5c93256c99ae97b510a2af45c9b55b578ad18abd03b5325b57ce5221222bd33390a580b14528a29850a5792e1ac4694a6145ab5e22b5450dd3b448dc4ea12e8f5ece53b190ed94a821d27b9f878dfc2f52e2ddee860bd4bd0c72d0417a8f3b88f16a10b5772a1cbe8b04eba4ea2bc7698d3225caea757a5badc3c4882d85b40af55e17b5b4b95b14a58c042da4d3a14a8b16c384ea975a86287552b1c285c22728b58b956e40480a2c498936e9014657a5b1197695b8785fcf4c580b1c9f88b9c9411e60227e5b49b95324fc9fa5c408912c4ae2f55e17d371d8f94fc5ed5c529334d80a2d5b15)
(br 112
(k 8 5 12 0x25a11ebda2a444b95ab5028cdabd232ad4b522234ad2aa31c46a8ebb3f091bbc7dca0a551ae44692956c7d6b01094ab44bcb41e6024a55b5d5a91f0795a95a2d48fa358e4a43ca3cadae9844688d5088d11b5d23e51d8f4b4c9cc4691e94a5dcb1127253652284464672c68f3715e639d44c8997285b9b522c51391434763a943e51e51e52b5b68f911e3a54ab516ebd17a8bce44e4b56e857a8c5798a8f5ea468b15)
(br 122
(k 8 5 13 0xe52d4ac9b4535224b5392fd46991471715d1729f5a88d147469cc3ca744e82d57f4b46ca5cb110b19696a1ca995b45a9da2d57aadd0e8a2644ca149684c889b6cb44c97b39ada8c428ea58b944686152ad57251456447a5e5f431465149ca8d7aaf1463b55ba2a6b494ec3c59d1e1d345272ed2c53a51c55e8e9d2d65221e48a52a35bc5433d5ba592d4fc96abb4352e3e13fb692923e4fadd0a991324fa962a21440a74146a14688f4ecd61ef1)
(k 8 5 12 0x27c3993f1102f6925b22e27692a311748a65da14a1ad1aed78c3c216221daa322ead40856c547288f4dd5b1149842bb40f12dbb502ad4f93943c6ca8456e2e850456b6ed87839c5476c3d0add1473685c5da7587b941231776a2222f5b8aab53229252571a1c3ca49ba2fe33155eabc516b631c4a51ab515d19f4b16b294694b56bc61e4b4a1c3cb2d74264b9578af4b8ab97343aed6c6295a2b5b25247b2928f287292ee8facec77286397259e53435ad2e2331)))))
(br 136
(br 114
(k 7 5 11 0x27f432720c23ca76bb1947ca4cc4a684ead45f8bfa58f68d0b1d2dc31f24f19a494d1c35d28663ab4a19437ad5c579638f84e9adea7b80ca409daed5e921320ea794ed76861eeb60f6abd0c528ea0b6ad628e107152b3d3b5b8c82dce10f216b311d9ee97490f63853b5b8fd144f8ad13f199388d2db4715e518b554ab5c25144687bb3d6e6337)
(k 8 5 11 0x21f430e19e93b5b15b70c041d2b54844ece5c24e490b8452c4e9ccf643dd3452f863a2f3124f0196b147485198e7b4b48cb6662ed0e615ab71526293ae18f92d07552a753713d5293a0ea9d4dec6e180c545496a2d4ed2f8b515d5a95d8f9f6020abd0eb70f1daaf13eb5a288a8b54fd249cc06521212ea144f50109987a250aa312652aa42361e4fad57224c22c76ca68e23c47ca45b2f83987933d1d7275047a958a28c56686b1a483d94656e2e8d146cfa288d12f1733d730f049d24f21630f548b14e57294c053af5))
(br 116
(k 8 5 11 0x17e9d2d43d65a4b4152f5bd91e870f13e4d44ead65a13ebf0d5eb091ea27ef63d6b7151da13ae18a84bc3ca395ae115aff9e9092134b9889892d52deb0f027d7af17ac241da9d3c4a5ca5eb15a48244b6c5272ed16a96c5c33d3a4b44b682f598c3c78a5a17a9d09d2057a29662f17ac244b53a78863afc93966322d5453c4f511e638b6e19ec56b65f2127090f4d57a48539152a1c3dda2a4ed0e1b38a5ada744f87570cf62a71)
(br 86
(k 8 5 13 0x1fe94a144e5f31714a07557ce6aa0c2e115e6c88130af68a3fcaabe4516872998c244b5c28787cd0c4eb844baf6131f2865348788d72cd42f67a18ee58fa2dfe0dd9ccd4948a8ad66a96c7dc228611ae15acb446847a357b3584c0429494b943153a26f3972b860225c40abc50c70ce68add848971bac7212488245459b891294308eea4d1446cd6b7396e878a949176a2dff1927a4247fd6e3231e3e26edd2024d63214a2bd7b192ca53091199b876c64b204b9d4998c964a4c3eb6ff9c8ff43c639577fc6455d017f8b10af8ccd4f905b57af613370ea515325e82c69a534ea4dd7b5d84c7e5f15)
(br 91
(k 8 5 13 0x5cc24848f152c046c8d980909212d9a4814a6184d0c7fc6448c7de3350918c85e95ba6bc4e149c70cb602c520256e1e43c52c044c61275639292525c94b094045157a80c65b2dd0bd48840af48d808bd878ae91a2465a991320d6bd57672f1172272bd273295fc245e8225e2674cc3d46f51012b66348870985190c21d4e1adc0438602c50e14cb758e1eb291e30f1015e8f1405eb1f51c5412270a3c3d6ba2ba9912ee196c7e020853d60275159a08f596a42998783863212e5fb84588f54c8e196c7eb7012527a8b13849fa64589322c49945d6dff159c84ba52f5139adbfc575fe1624cd24244997fd6dea122ff8fc569ae5)
(k 8 5 13 0x27f396e8f58fc045150a8082fa1422dfea97ac3c23dfe2f55d9b87a9fe795485498aaea42e11018fbfd8f1510a7a87ac9d7a2f4dd09d5e9bb371331f8a8409222450af917a5854a17a772924ca12b9adbd61e424e124e214a4d86121628f21293a766abd24e4b612dd15e2f53a15e639647ccddc214d9bcd6131521e8f8b138484af53a48572f58089a82ba345299c528a2a3523196e88715e469ba5caf5eb0923e47e6a38452c25ba15e9d1726b7291f7ac04202b129452af6120ba2f6421f30140cddc2385eb150e18c8e11228d294488f14694af51eaa48af13a8f9a87cd143bbd423de3354888fd14a29b447bc4cebd848ed17a3e662dd0b94399e202f12e532525095e878d9edaf5878ed232bd14a08f579657b0926a17ea515ebd8cb843853af58ad6e72a3))))))
(br 69
(br 127
(br 173
(br 91
(k 7 5 10 0x2f43c51527a9cd9d4a26b3922a2b66a294919c8a52dd9c7ec721e8c90f7a8a49844cc3c3e95a918aaa4496a21f4a59c858c961e24441a945250f245524e54a750835289154b842989e429415886ece4a0a1f0135a662ae5)
(k 8 5 13 0xbd4240da515297b19036c04915e89ec048aad54ae10a98c854e03397a90f7291929b1f0a0a7a9d13abd8c8e54f463a329d70c0421e9d11941bb4aaa98a876c3c4e5ca374505514e4dae58ab843a93d1229d162bd80c664a991da4f5ca2a4548c9a6a6b0117a4d463cf4aa26553198a8e10236ab27152e1848a98ab74938e57088ab748d9ac044544eb768a2bd0117a4c93add368b11e2816389911a4d4aadd10e45532ed2f523199c84e4b546c244554a2bcb1438c74c84cabc4ca44e229ac746c6418632202612d612e192ab45664a54829463952919cbb44eaf6322b47090f4690f5ec9612e9))
(k 8 5 12 0x9a9594fcd30105ed362a4559222b571618aa660229228b154c935514a2c555b538fcbc14eed8c8ed9bba42930f17a2d4d3090b772d04455daab96f3fb38f10ad84a34ab8ad2d2ab94a9d80c666f2509eaa4428ad6386ed2673015b9399293903855b019fc9612404abd042455a3a5533f09d468ed909153b411abd92c24454a956b7523398c8e905a8914cab62aa91015394a2f45ec053a09ed4e03152ba14a48a7603254c854bb5d25a4612924ed1429602294c24e9b42a69a309014ea455b199b8bd20217b012a62a22a29b0172b864a9909d08ad2672918c925125396673970ab4568929baa6a9414d5a2a2996e8fd8e4248aa45522a2994e44f4e12665f1572ade3f6b))
(br 112
(br 143
(k 6 5 9 0xc74e5251cb11155515ba928c924aad01ed3b4547b947388ddc548a93951a2a66240456d4a6ec54a918ee54c9112234b2055a87)
(br 173
(k 8 5 12 0xc72744e93963b942a56a2a66a296721025acb42d48fa9cd55a1d41d55e8f2742949da2b76324e4e90612fab4096755e94a17c3a94aafa2a3c1843aa3dbac792c24848ad4056a3144b59249e0215f253aad43284cc9430ab68ae54790125a7287ad752d93cbc7288f93b3d3b111d25164a3a57e2030904ca5e0361978264be9d2fc648529322d67a59446024f49eba45293b4d8ca3e4e2d45f142c74393925f192127c8f9a2c948c8b5389014c83d57aa39c9018887cd164a8110197852a8c9992b1d5f15)
(k 8 5 12 0x12524b1524f110b517b450b563cfe4a2a4c52d493b96236b18e9c93913a4e5bb191129c828d7a5a9a652464b563c96121392032d4eb144043aca55211f014ebd412f2d11ef54049fab4be4a4809012b64b4b11e9757ad44e480d2d1e1eaa94645485aabe622a4d34b9489c92d29739b6c044b6ba4c453a5c958ee588863cfc1d2c79e874b1e4b4b18e2649499e8f9293f20c63a32c97497c49553ab863c04949091a51e31d3325a5abe2b67)))
(br 132
(br 94
(k 7 5 11 0x26b0119ef551d6c7acbc9b95ae9137568ad8a89390e19f530cf43d16b6a39c8f12b5d207557a1443c54e90be4890e06b51a155f2516259c2598b4055a75578771469107392c053b6b23c64538f14390f748f156a342fd1f6ca4eb7)
(k 8 5 14 0xa907358c644dd9e40562122e93ac9c74925162328afb3d3424e8f3aa7449c33b3d3a558c820cfaa3549275ba948fa2274836b24444faa98a8948e92f8c7202f143a364ab515b32672748a508fa69627d25210a754ec444eba55216b2949c7b0889d53a33d0f78ba42fe4e3c50ea346887aa5275bbd42bcada9a876492718e870cf9390f6b46857953a2c654a21c2ce4747a73199284ce52a90c7a6a95275bb744bd4a494c74bd1a2140c32536a955e5140c72fc951a9124a4053764abe521e258c94a91e2a49bb1911a0a35895f258c857a14548c936c565e0f18ab2457a04d909e31e2ab1b5cdc4558e40d6d0e2d48f24ea512e548d928b2927a1c19492cd4c99b84089aaaa650ca879ba4ce254abceaad))
(k 8 5 12 0x17e878a588c941cd7a06eaf57f5b928ad314628ad72cde231918a47c4bcb7315f2495e35b5289b94562c647298a5b829b3772a3d522dc54b1696a588cc4275ca2bb371ba58d6e7227a72823c48a75325980cbcad89d02e96532ad9b84ca3c2765f190872f8b50a92ca651e67cdd4ae98a8994dc96a6f012320a94cc56022a50105aaa51ee59ba96232716e1e28d3150e13a0b59ecc44c89dadcb5d2c525e0592fa6478d6dd2a92de1e27464ba449d3a8f821d6b4d74b1424e9d9789d3b5d2a91222fe4eb78a85a946bf16a2d472931a69328fa988523caca9c99a2842a045fa02994eb1423c929cdcab70d2106a57693217e7349c404e62926517f532fa653a49c2fd9d1f106ed0edbda3f4b94aa622f5))))
(br 61
(br 165
(br 112
(k 8 5 11 0x809e488a124922a9115e48aa424c9e16d8a4943cc443c9231557ad40e588c7d6a2231f5485ea3c568b588d0d5e1228887156abc8483eb962256aa4498ad40ad4d32905fa4c56a0415b25888918a9252b61d612ad27a3d6a075568569d57a5751752c942f484ab64a812722043a8c28f5684c830a3d5b2588d0d5f45057a732548897a9472a660213d1272d80ad44054a11b254cb96224bc9fd9c88a4a2bdca8912f92d744e64a8fd162ac711f8a8979394255f015687513f63d9d5b22b2f0b5a4a524bd2972bd456c7e22425152872f11156a3dd29d)
(br 122
(k 7 5 11 0x609115ab14488931854a16a618890f2dc30c4592a913229c8fadc1cd154cb15823156a222c557d14398af9a96e16abf2623aadd532914e5b84cb055e11257a7f091523050e2a55f0fa18b70bd60a1e3ef10244be8891180b1535b188fb1487a3e73538a518a5d03cc058a5b1118f97c60a864463e3a49ad161e734792514a4068e62c455e9d)
(k 8 5 12 0xad2654972c442fe2a2048ba9622c524a548b726a74c954a2045a8b73168a2bab3c958ea588cc447d523c454c7c2350e6c94357c955a102ad4b4438ad3a52538cd48f8932032996aa417d2617cb6408a50ea78a1e4a8d5a8b713164aa47c91a1ccc15bd14536622de4a2a5258f8bf11e6c97e6d15a54abe87296e83ebc43049157c94e9087a3e91398366cf2547d82b71224388f9cd425aa357a087c455e252af56c94478a557b74478e68d11a3754aa910211a9111a73608bd15a5f17aa518273094ab4e2af92cd53b09)))
(br 173
(br 112
(k 8 5 13 0xad45c9295a8ba5b010928da48ab55f0911172925284a5849096396a1255698e14ac751c251130d743746e9cb0117a564914cd5b0926f1157872a32991023963284a958e2fc569095eabc29612c751ce4265fe4449110e6d284494a74796d6a244a512d729254f5ba9920229489264b7115782e96ea51221dcda996385a97a24b17a2abc2955ec751c544555e14b0923f112c64486d578cb159b8aea72dd1bb090993a94715638ad15b354241e4ea2ba20ec29c9556f157faa45692d7492f15b090f5b0a1311ae856c05091cb115492d2b439535518ad3a8ad7fc64529355ec247291fa2c4672244208412a9d46b1012847c8c73e65b3957a8ca6a128fc442c65547ba62a9d)
(br 127
(br 76
(k 7 5 9 0xf51cb4d18a236a3250ed3c64a494f53a4928e580d451a0eb0154c3c6e90192864aa58a18eed1db259c874b149e9394eb768b1927a3057e214b1a44550c797cf4fa2fc4898f2f29a72b058a09d164aa631da4eaba3b54d5693c9b87997ded5315)
(k 8 5 11 0x3b484a328d1158f9094be32ad1458ca12e90a16095115f093950a31e2b251da1daa94684e632ed748912d263a32232ed549d43e62ac556d8c4e89d6e8af26291768dd1baf95b86eaa491232e9648ad16add286ed1ba8a9da465d2c9101578a1abcc7568a974a950e454ad112c70af7696ec10ad3898ab514a6085b76a448c90f768e952a74748ad648e91831576aa4eb7115d9a8a52a6a213a91296722a4528a563d744689d2958e58d2224448ab5db390c111a9d6e8e913add9ad163216a63ab4a514add84856c64628c724463922c5568c72a56ea518e628b5548549a4915bb262b4d))
(k 8 5 12 0x889154458b2524a13226502c124a265babf8a8c5396231921e1ca3968b1988846a1492bc4122dd2ddf2495e30f1ca5a8872d68a5b98a0c33754c454b3115a888c124a74ad4204e2ad9a87514663a1c29e6e50d0196ad4428ea18e7543824632af09163a1d46dd6482b50f152b2dd0ad929396e915272dd8c92d1469d0c248ab66a711394444eba62a6eaa54a0ea5f14663a1c43de22a65ab51822a4549f48ba949614636cdc9c982928eac743b751a146a71d44e5229d24a10ec13b8a715e9d518a33a45f11e8718220546af9a98c51881274bf4886123d0e8d5ec24468b722e9f12d822449f17a4b518bd222c5578bd1414f62ac525a576221d2751954aa91395e89ac7d1a23f1562d153a1d2c52dca18b780ac71f0c9548bd5bc3c6497a8b98a54abde2f5)))
(br 112
(k 8 5 14 0x1940b6a536c0414530d0cb69122a245156ea64a29373691562c442066e4dd1e4b424ce325369370c2175033948ab446922538448fc48912bf9b8730ad929eaaf0dd5f8bd4555f3740a8c929394066e534998f88d2660c221d46af84a94808758aa65ba1330113980a2a9162b1c2b32526a96cbe02079b0a3c80b1eba28c536231f0c75287d478e948891444a3408a3aecde2ab50732d41e532c70a3aec66021cc57cdc928b513325aeb1e2224492a3ec724b378ab944dd6a112ff7a9ca454a76e8e90dd8abfc849019e853b762b892a9151fef507d5b8c788c06ba424368c28f212ff56aa47f880c4439cfc74bfc7a3a63211e7316f8c84be232d2bb3980abc515ba84bfe8615e28aaf56b7472c444f65e4e5ba245d31514d748ad9a857a8c9aab5bb199b88abfc7a94d8a86b72c44bb8e54cab63e9d)
(br 127
(k 8 5 11 0x3e4245922dcad54c546e8ad122dd64c248495a1b53a55d0a2a46b48c6450ce9648e9145da3a431c62a32549d55ac90ad9c94315aa924632edb8a1c2358208d54b2454a956e304144c54fa74af3593915247d4363a4b091925b8c954c544255e4254a3b4af48c655b4d29a31446d464a13af11225695113a48ce64aed0235233992820a749cd0e8add2421228d60856d753d54b16321252da753d18e494429e53ac509d194aa39465629f4569ba3d472954ca0ea6d3caa62a99)
(k 8 5 12 0xc54646ea6a273193e8c51cb1988cdc2154a4695e31caf3a838942a518e51a350e112a914a1e25f09178a1d1b255a84fceac72223c59297c7ca69d2146c915e5750e15eada6a96322baa529a21d5ac954cde2a0e68726e4de660c2ad2a55f4d092a34eaf90af08557ab47e142a34384696ec73ab25ba28c750a547a7423cea1cc4fa8cb3c553a5506128c44a04d939adc488735081868abf519252453a8d5ec249ca2a5b96923f331da551322d5935d5492f20249202133118f91524460c06cec54e88d0e62d50e62c468a4fc80a4a09128d0f01a1c7de2f5)))))
(br 165
(br 53
(br 87
(k 7 5 10 0x12926220292af4569c612c11026091198b142988156b84889c22b4bd265e25142f5e2c10814f90e305ea3c51198b16ae24aa71c2b997d6c7a94928af140460bd61e1bb291e240af49a94d2cf29928b52532570ab61215ae12525cbd42159e43cad4088b8a7a49c53a3857215a2b56a7194c962343)
(k 8 5 12 0x2dc7090929d732f06ccfe4b6721270817a9f92c247a9b3115b89fc443053a5f880b04e908123582dd4fc2478872cc5728486ebe535b7c3e867317e25e120bda4c24c5bf829e53091725447128b4984a7c3a54984926bfa18172d988adc3389f4090f5cd6cbe314306136b1720c12f6532584adc2e45fb862230411a9f6092d74af6134339ddc2524ebd622374f5848910ea978c51cb294f9de022fc809154c9115ca5c4d582748e98a8a52e6224459e9fadc9c2122659e8525db225c4bab56a3b4a2c244bc3d8212f3842665e5f4bae6b6444374ad48c2416b093d52e426a28d15a405225ab863e87))
(br 143
(k 6 5 9 0xc139484911728a71e287a45ea3049cbd62a22b09a8adc8888125c29e228f14eb77ab144681bc453222ae55b95ae1)
(br 161
(k 8 5 12 0x25c5c8711734984a7c9483d57af1848f52522757af1b7a3c304749ba9fb787ac44929eb099f96f1ca122c52654b3108d928b2c95bb0908f4e847a754af58782953e9fc4411e6d928d90d95eb05bb09bb9cc3a42751edd16ef5848b53942767e47bd623270ed4c46098af5878224d240af470a94244a75e8dd38b049a94d1032992824d1f2570ab61215d968ea97b849482653ae15cbd4528e54c849a055a11ea562887a94a2a6420526ad38c9622af)
(k 8 5 12 0x5cadc1d20ea4ec266b7f3896e671272990f5b8578f59384cc05c32f4e8b7424708f593c4572971323066a9390918f3517327979dc2d49d70857b7452c4449dbb09988969731111a2248d60c2426b09568b927b7d88b860208d84af4bf8e11015a9cab99790fbb97c4488bb141c4c244b854a036c0512e10f9a2b157aaf92a3c468a6aae5ac7346af58210147ad42951e5dd1a0af47ca57a2bc2be529356cd42e5b2182dd4e4e6b792892cd45064ac516a2b66a182dd5bc24728a562c466213a8d3a421280a3d7ac10f12989914a60c5464c448a87d272338897c9c9830147b148a915488e525225e2a9139ade0be93172979faddeb67))))
(br 81
(k 8 5 11 0x8d4ebd44653eb91d24292f171397a88d1f4a2aa28cc7c46afe12bd2221e32d14b25848bd17a7d2145e99242602810b549612719a872c44568b9649153c54a4d5155ec2415c8b9554a4c892af50217b1553d16323d5452e45ea740b7c66ce834e8f5212bd40ce4143397a91914a5ec968a3747cc05194ec55c2af1d2425190f12de6b015e8678e14e8bd5cc25ba2f5112ddea2031120250a74af1098c891295d288a7e2b27)
(br 45
(k 8 5 11 0x88cc474c2448906cf43c4648d12ee14e8b7262855ccbc264919c91f5391933812ee55cc7d6f7704c888a645eadd72972f99e2b4418bee908d5cadd3f271570fd0620c27d06a5788911e2a288ca8a3f8a88aa623f62a7d022e476d3440af5824542cc648895729e3217e4e7109d4489153b8532af080af50a464bd4688d2f42163284a75d2314b7072a5c849229f46d342453e13eb78a87d11a4b89f3ba4632bd60813f514e5cb250c5182b77a88d16f3d8087293b410f12be86ed92c3c92992314122bd60c9602245453b46ec96731909f5793960872b851918ac10e54badcfa2744ece53d30448a4e6087f2f12eb780c5532ff)
(k 8 5 13 0x5eb055ef10973a88124e915e89f25d1a21e9774880c6532ff04c91ac17f95e087a351556887a35824cbfcb94bcbc5e8995c84fa7425d32b93899c4e8b709f5fa5e9d9389927c80a5e4fa75fe1275ca6450ad493a74ce22ae119296a1e871d2889015c93f2716e25f1910a4956f153683b5332587bfd2e14a7ab14a28d980c6413ae1a185ea7d830909f3090a25c4ca15722143652e994ec455e2b0e1172878f888c9d7e3843864b097f893ae43150a3f578bf172af080af66affab8bd1da8483862284a9deaaf12e15b097084c97a5f20277938a757a746053a3052e4961e30460cd4202bd4bc9612ff0ed609272bc2f64a1c35d7aa5d32b997887bc4b930449572092af63f017fa5d6f33)))))))))))))
(br 121
(br 107
(br 90
(br 79
(br 136
(k 7 5 13 0x5ad5b23e5cd0c4b49ac7eb73f48c92a7e4a4a4a53458f93d5163649414a5b285371f0839ea6a2ee83a9c6e324349ec6e5a5148dcb646610653f810e5b37859372324666e5b4353625b370bafd1018ca92141a49ed7e3f48ccd44f6b32d41a475d8da148f8e15c8b917a1243eae63e6b26b5b102384fd3a86930cde36970d91fe6e4d8d9163a0c143e972fd0a1a9cb63727)
(br 150
(k 7 5 10 0x509f438a14428b4c6e4e6905f4287e96cf6bd1193096b52e523f63646493a57094eb843891a948948a490b4b93c0637230fd0d9a0c0493a34564d94064f058d879226929fc3a4b68d4e8e921620c2d8fea085b4895e4f05949749484197cd98092513a30a020c31b92942e18c93f19441d0b19136a5ca61aa5)
(br 134
(k 8 5 12 0xff0ea27ae913d3ac66b2a503dc25020c2d454ae98d8a6a365f9d633350f19a8a51c4409052b4b67f26ea22bf053c81ff4138d44fd5c93514a46a747fa0a4f53752d443d97e4b8bf07958e376b2e4b6564388f38529d0a758c9510ae612a253cae531f11a1d3359b8309ec0e3377493d8ca941fe0aff428fd056ea282a0e5b958b48e9a890637354b8e91833d151608308926b388e42a2857493d27a858ca9696bd)
(br 126
(k 7 5 9 0x49e82918caf41499ec6e3e05b93893c653a915ed642f49d84cd43a87546d2e464c211a5b2f48c984ae232a141bfc1c46b2b83da5f1b24f2ba487f07f2dc9c975082dc642352225c388bf3784d250a81)
(br 130
(k 8 5 14 0x8fc9c6c8752f449e7b1f17ad924c6c34bc441919576922b81ad2e7d5c86c84dcf4d27d7887d0bd8dc9c8f895857b09a44b9d4fa5e9c43c4b69b13c8c4650a0eb192090623f2914d93a52d9235e21f446c7d72a527e42e4e284a9c7cd91493650a20c429065b939263652c53c9c8708d2bf3d93c7d7252c3fa6c4f6b21fd290fe94d2e922941fd0b3d6ccd44185b364d63fc9de25d0fe26a8c9fd5a424970fef19e88d1438ca144907d8cae44d95c54e7a1f6a2f18f8348ae7f5ebfc15a753f8ad3882d8d27f5083f9ec5f9ac3887f9e87b0d27f5685905d405226b4696e3e1e2690d27f24e46c34c94ff3d12e2a9f5b281)
(k 7 5 10 0xa19fc3091b7fa143f8ff9e969468971d33d70c644b88d0ea7f1ed3a215ff090fe424468ff4b358613d9232327f7fc042e907425022370b1ff09216789743c65225d2770ab54223438ae456a6b2911b949724a4a508d5c9439496d3b018f85cc24788be426c23c4ba812162067a42c7f1e2814ea95b22261fc4de97198087b84a749e94b49d137492380c6c4266e05b3884dcdcff5d2bbfd7b25))))))
(br 94
(br 75
(k 7 5 11 0xd240cbc338ff0869d4a4a06032f2dc6c7090d34875468810fa40b844469225ae94ea34be112348309a502675f83e830a14da8d12544d0a0c28d2f846a1516697f92c112853686b11fa08ff0d69197a241b65611f4bcd75f869491ae36852484243ac34d2890ff2a30d25b0957cd2853285057e5b0869865e3fc6d0263)
(br 77
(k 6 5 9 0xf61ee4610b378693c214c61f4888c2712b842cf618d0b0d025a34e29d2788d95d0b57430a14cebf14a4e89d2027f9840ea717f8711ee224b41ff0548c94bb030859741760a698dc9cae7f)
(br 69
(k 7 5 12 0x13a4f12524b5f192e90e94e9253f4ca5d1074e93e9651c9b901496975f819fc40ebe1949a0f32f5389d524b65f0366be9d2f874a12a77f92c2f9198688099e5e4361617c40c9c3dc254246411b278cbf410233c96969bc253acf1225060224444c04b62243f5125b9b88119e5d07f4b66e1235f2129d92c0d4257)
(k 8 5 11 0x8ccbd0b1234ea342330d8388146c4f08dafe16674491f538a5c2cfd0c240cae915088117421b032274baf97c44844bf474b84c26715d42e6e2245fa585f9193d3a7b11faf9fe11f2f9ed02448a29ff1923240c1c436a254502895291106393cd4fd1053fcd2570fd40cf681182819fe91508809ed0b1b20be7b2e92d21b358c8528fc2454a7b9292b21a8d883976333514a424d983c947b4b0ca38838867d64f7192f85f112a59687b0ff9bc243fe424660e9127a46616a592c0c175351fa8da44b610246cb6fd67c9d3a7f))))
(br 82
(br 150
(k 8 5 12 0xa142c0ff292da17030548a738a348b6388717f0b328cf054a2cd226ecf85995b31112295895b252963c148d843a4a45a165e0fe5d24a8d0ce5387f2f4ec042a422d5311a98a9153259790b116692221f4d2611069288b26f0b88aa4ce4bc358fc41a9c4895f4697c42d5954c942a6693f830d4c27a363f51388495366d31c22e22aca24226b256622a915f2faa226e53c467b1942c348087f8286cc053a1fc44a7a698687121c34a9626c2698e713fc34126329dae87f237111130124a13649494d226c46afe222351b2dc34c207f648591168980b1c22c49448538be618cc350a24653c7c418e113b1faf97ca78859a4a1b1ebe41c4dd8f5f2d9fe067b)
(br 134
(k 8 5 12 0x2fc5cc8429e6e4dcea4867b1910b8c90b9083ac649bc865e2327ba2d6441dd2ac85fd445f951acbc6368ccd4949299f90106920a2769a5f9bc64748613888c9c6d3294689b05b9581fe37899bc64f633caf9ec9e84397f378c85fcde535d28f2185c0c3088c9b50a9f8789c49a9378ca142fcd6459a6a615f2f90e711015c8618ca151a22c1fcdc26eb75f97903097d6ebe5b08d44a37372563c636bf3dc7c07bafc7c42ebf219e9459a9210a941cd454a4b5f9f88d4848c830c651a1ecbf85c0c46833c6e1690aa66f11)
(br 146
(k 8 5 14 0xac87fc66530347c18652d927e232ff31e87110fe137296c8ff8885f44426e0a88cfeee3c6ca6920e2871f82cbc4a4e9818810ba4be97296ca230b13626c853d9218583fa8c50ef67b18e21e6f0b819058f83fa6c40cbc40c2c9791b4461685102889edb2216b91fee90a940dfe1fc6b0d67b78d9410b81ba6ba20c7f2867b78ca48c8fe05f34bc516216b943b64bb4d1fe366321366db185d2e6ca2235b2071b20a74a323fd1f2fe36490918ca22c72069486c91d42813d849db31947e5e2d22e4afb1cba33c564bb5d949d3032431185cf44fd4394a0250c2fa8c9ea45d22be7f8592f3c63e17c4d6032f42db29d1fe07fa1838d0d3b197895f2460a404639c42fa0e3fd4378850de34d2974538a449b94d9f8a5cde324de16a1976523c422d4e1ad0eb91368dca63e4a44fd8e4fdfe2473f94d74308a75cd16228d)
(k 8 5 12 0x11b3dc44750875c8697886ad9078ca4909474ae5303366da1e3211278f9371c6db2926878b646ca224da69b42e5b250e4247e7e40c8c93647e7f5d9488b4ac88a3e5f23e7f98e7fa9885040d76233522250e06710672224f8fa6cf64a45c8b92250b1f10e4db665e2144ae4250e53030670cf29678fed9859f42335d9489bc65295363e22447d1994d76228d085a1632085a58858592310aa2cdcf7198187b0f621442a054e6d8f8b915142c6c14f1942d4c4da4e116a7af829d0a8136cbc2f8428fe6d409edb229c8d8a78fd748f8a3a2a3447c1250345119aec6d0a1ff1b819ee233d))))
(br 100
(br 150
(k 7 5 12 0x81c341a61b4b28214657be98f2b0a92b90a1c33d34a2c2241e5c3032154622c89539ec518859fe9628d4b268b61c46916d1622257e7a691465b2f81fc2d9ec868b72b3084a54186a365f2528b81a8c3f906406a21746945aa4ae02e9fc9aa8aa457c7b3f84f97a9d8e8d)
(k 8 5 11 0x3486910289121489769a53493975119ea9c9aa4e10319819190f6870692f9fd0aa311b7f9022040d68738c7e5e4fc7f0ff8cc0c5c9ff1107fd44a88ff5d3e8ff568204db1b1fe7b1f34a5c25e4210e8d22c8da5e6e0973ec6c29d728d93845aa45cc444688d0f6a325e228309724502030c665e975cd250a1465b08c90a8d12f2da052e46e6f4926a458f75f8fbf44841c452d1b4d3ac666e5145493489958711d48d2825066f1919f0b9491b23303085cde06a7038a2cea21c8b3eaa44587f924ea2e51a9788803dd7d1a5f5196c464fe3d89a9a517371fa8c907466822be7e9d48a1d49b92f8d8ad90c640e2f19fcd4d25041fc6c389161fcfc9aa220fcfb4546a5e3f0d))
(br 103
(k 8 5 13 0x3fc3e92b8184942a8c7888507f8cc0dfe4bc2dc6433c2cbaa11134deb640c7ea16364643ea1485c2543111164dcf62861622ca121645aa4d23fc436061b33578a8ca1a7e4643fa15fe0fa7f78a860a8707b1061ecfe42bfd424346ca373710b9b90946e0aa1889d441692253058191949c524ce41a2c49db35108588a070d282464553d86cc148188b43c64a0c9cd32521210a8b88bf54642c107279a9e2d94e842e064de4e7d07d49e573d10e2172b544fead12b6ca162b4d215a544d305ac8bf10e29693d64fead2524d4fe9d84c95428112b86842552f12124947f51a06922a42a4d246d4b0fea948bc485c2454a03411465497e9293f2574794c341fe9224b231e249e525d1064a64a8151c160613b09105b68d2406524e9765a8d)
(k 7 5 10 0x1ee6eff1361ee473f07fc4432a5d5aa112e80c7c42c978892f4aca0bfc3aa5d42fd2324460652ea225c97c2c285038cd2c9792f8595e520ba6b2858f2d2469384a67f2324e9fcde120a35fc8c409729749e8a2e5018f9250a94f48d97e6f117e8bf42c1fe062fe4653c5fba6231b111ae85f81952c70be17ce90be17e8f192e90991a765a8d))))))
(br 130
(br 66
(br 108
(k 8 5 12 0x7b24a1fcf64fd3454e320c7196382897cfa18c3d9b47cb1c4f8f60f66d8cc6e7aa107d3f93d1f43e9ed3e1fc4f9252369f3fd35e24650b1f5728310b4c92b42d624949bc644d8b1a2a5d020feb1638a505ba1c84a88f60b69b4fc8c3f93626d3226f5952c7de2494992da9e93727aa712325a8820b3e821373d13e67cd49290b4c996b2a10fe143355649b943194fa0e36ed12526e5f4c82f9ed4e1f43ec8d3e1fc3fbe43187f117533489397c3f96d628101fa4e960d649e3f2b31ae52ebd02d974a9c25021ec9f12629d02975e92731c4fc6c4bc9f526372b25eac8653e9422052f1f4c81032f4baf572fd)
(br 99
(k 8 5 11 0x27f2129264c6c3e54a1071b4c8f146c8d8bf4991b3fcb48dc4593351f25687f26450a945f856a865eb1053a669254c9917e2855b4958cae4260c644859248662484408c6a13f81de8e49a648194725681cc65aa55fc2c4dc49cbc0f6a30fea1a4cad921fe7b1063d8a10f6bf2a9d49597e934cbf4889237c8b18c8359fb2507b5396319b7858c6412326bfd113da657e21b510f6a70f6545250be7958d244c4a558a46f9969255245c8b13d848e8b2b7fa9c529fd268d)
(br 96
(k 7 5 10 0x12e93212205f2349fc848849f2105225b498888eb093e4fe8d1fe4045f0bf11a28ea990f93f8f925f192f8409950d1fd4e3e4499e44ac4686d3fcdcbe4bc7f53a067a25c3887f1c6a2654482a31946bfe02bd)
(k 8 5 15 0x24c3fa7c0be995048da7cc64b44fc6cfe4dbb41fd3e1b5328d0f94251a32499132897e85f458ad324465621ecb1649b4225fa99958a715b490bf35924f90fe33c912694e515da0d6266b31fa8bf49e93e5f9252fc64cf4b136c250214f191322f8a78cc7c4188d4c8790fea5ac8b12944ae628d7ccb4294994d8b18cc861a2947b25a27e4632492a663e4ac95c8c5f851125124ace22fcff1f52cd45f847cf6bf528a548d9e9b13e0fe27cb72b52c9c848133451236b0fe3e5f3582597d4e0d6f9424fe8d7883c4b72b10e1ac4bc9a5f4cbf57211f3597c4b9fc9788f97c8ccbc8d5288d465623f0b11f85547d4e194c95251f2f82651b471fa895f8bf3f9ec34901648a50d35914ac9788469ec2497c3e951349fe92cf1195887f225e220cfd4c8b10f6ada4a7e36a3))))
(br 75
(k 8 5 12 0x246489fa991fa244286568dbf532126991427f26de22332f11938a7c2063e996c9f4969228d87124e8dac4ca3fc790ea349fc4ad1b8f9c5822643e90e4cbe4498fe9f78ab43c8fd18d7217c9796c4bdfa8b4088b11f45a0532126911fc3f9e426c9a89044a66031b232498693f849934f228a4d4484de4229e327916bfc3fc5f3189618c694485f2be1ae6a2cb217f9a4fe6513f0bf1f2685f26e5e34a0582bd2124b499369454b5224085ccac1f25b56e568dc7c91a37112a2195093e66e1ac20cacbe80af4222fd35847cbd1ddfa4f32a65822b42a31f4b6462b6a4a5a5b959351ff5115b494b6369f0330e5221dcda1b422cee98bb65a1ac369124b81a65e28d)
(br 108
(k 8 5 10 0xfeb1264a10490e4fe132a14dbc42649e7508924d4e11f8d93c42d025f4c89598c7124626f1148e4f1b4faf47c91f51891146f9938474dc9baee5d23ef9125a591b143bbc948e7b3f9431749b24a48cfaf90911fcba9f13e46c393f9ecb626c1da36d4cf67f07b3f88b1fcfa0fef99ec0c368752e86d10b36c94ff275091911b9394b1ee320bacf85a4433e168b2064f88da165d0fb4b3295b46c7c93f25789fd06a5)
(br 96
(k 8 5 12 0xfd09b9065ccf60691077349b4107035fb1c40cf11a4be2fd12a30fe1e27f9fd42132ff0697f9fc4d66f271512d8808be5b5187fc04fef18f9231fc9ba024dc9e229f11a06550c9c284ca0b72938bc4fe13447de35b24e285e249ceb373cab43f8328da7f8d82f9ee0610d4890d44a7c48d324f89f448913fd6c3fe8620493d7e821027f9e88910327a2a9c44831a253e27d261b43491b1dc9cff373c832d2c545ff230da891362325f27e964ae065b0ff4f9012165063737939fd1abd)
(br 99
(k 7 5 10 0x244a5a6420d22265e27d10e508a15890b2168709e4892d1fa4f3c9ec78a2d32ad01c47f27cb42527cd163226ebf85c0d2249448df33578a9424dfa09992d2491be65a294529326d12d4c9e44885894f2f10e7f96d2c9e1fc4f63294932252a596a449189351e162fd4717f0b95c260614a1fe6e95c9440d2b7fc8de28d)
(k 8 5 12 0x4ac46e5a911116794a4ac795893ead25614a5f2032d489371331113e5b0caa17e9112532d84a343f8d246d6207b35c64359c52207f649626516240c2426e873f8870b27f58919679e41ec8767a455a2224c95c2b92967929528990652fa968a91093a06524a4444f67f58c251b032464f8911c45fa6d3213f450ca9484fd161b3528a76a243d85149a7b5f8879b9fc2fd364c48d9ecf93fc0c439294f8897c8cf3e444a7e4e1225f0b69f13e893887b06b5fbe53621c24a249f0e2f92521ec9b369a4ff2d5289f26c528a549ebe21c949f2a527e6e7f5683ca7ca894f94a942f8545f244a953e5b0894a4fe4a59f0305d3d8a497cb60d2a4a1325264daa107b5ac2466b3713114e79a884897e8b234c87f0fe692a23fbe48952c7d1af1))))))
(br 126
(br 100
(k 8 5 12 0x2329912d9c9265084be8a6d0ea794ca3452cee07f4698542ad08888897e7b8d8559aa2422345258b2c84aa754c92b1124dc43cbd21309744dd0e7d50a144b9018f896c241c4818fa4415cd646d13509270be2dc342c942818f9566a424185231f06b5fa13113287b1dc4688d939944b815e5a8d204c335569131f20fd231f19e438cfa0a2c899131031fad9ec246ca2fc154d7196383f945024bd732b25e1fe920becf4c8cf12f308fc1f8ca524a1a09542fa451a25e830ff371499a86520c1fd26e255244f71b42a8c9b911424bd9851a44446c6c4590910b3fcdd265049ca4495a969bc251a659a949137909190a19bc84faad11a4bcc73b90b33d2642442656c74388dcdc43906a11dcfb5507f5690b4bd2b6392b08b2451b1f8691f8dcd4ea135bcc2c264fac723e21e5623516ff0493b47548c6d0aa9)
(br 95
(br 66
(k 7 5 10 0xa12162759e0aa95a169d4fbb4107131e48d93176c6449507094e92554a348c91a4986b42ebebd0a324e563fd3644424d3546656c73d8318eb0d1594f9269d1113d926c785941125a0bfc63c4417c2f8eb214e87528c9b9469d6783fceac73dcd63699)
(k 8 5 12 0x10b36b1ca110b4caa44ac85844c4cb6ed1f31f4f83a9843ea5ccf24a49632ed4984b26a6b1354b90b26b1b3291b8f9dc8592b26af94ba4d329d054c9431e4b2d8586112e713052607f858a33dcd5192124e84cc2d8e7fc95423e470d349689b4b87b1dc7fb18995443dcdca151cd63e0e31f1524bdec5487e1eccaa38883bc94a692528682ff1521224ed2ca49329723e67aa4ee265433507f609193084c9952e55553118da343a85d4f9260ff1911332cb48483ba6683250999295b8dcd442484cb6164266a61a5836a126b2126511a3f9567205f3c88d47cd68da652ebd))
(br 140
(br 70
(k 8 5 13 0x1371172b0ea2a54242bb442902f924a2750a678a5a74a4a5ccf498ff554969fe92881126b9aaa757a049cad3a4bae4549d46394b5ca57250ff488992464a8576cbc4e89d3a90a1269d6789cd14489d4279ec212972065e4ddfe1e4b9afa1425c9bc24cac15ed347f8a99292f46c7fa643fd234942842bfc3fa7d4216fa2a4a9d5e85144fcae4e20caacc50a57d314ba747fb0467aa527410ed5c88ba284c93d4b879aac6c98aa4ea13263d149eae50b11)
(k 8 5 12 0x12f099549d44f93226492a7dda27db209f358c2f949a749784f5da1f29d2fcbc3a89d3dbfd321844f46c17526f904f49f1b4ea653e8508b979521d5fe4ad414e8489d440a1488b053e4943d98e854c893d542a88124e4e9d5ea8495813a5f9b89d5cd2e5e2048992f9bbb43a85ccbdda6b1da20450972eda4cac428fa13a8376c6d3e49476a3e9d1027f89f888ff4063e750eaa10359d65e2832b7fa4c0971f358f924c76a7c3593e554ea1532126a72e41269d0933fd3a9932d145ca8217c1dd72994ec942e32f5c95f3e49f25e4f9f212caa994ea141fe4b0ab2f56922104ca22c24e5e6d1377fa824dc53d565e414e9d40aa3312b52c672597a057a97))
(br 80
(k 8 5 12 0x47d211f2365db31237411c22a54185898d06362f6ca7510231ced4ca145e89f20521a09394242f53a2658f6509f4c92b76b6617250fe4f8e113ef9958d90ca7fa64bd4584ed2cf60eaa927449d1a6ca7c328574eaf6120996c97c5257a7f0fe1fdb29f8584c89946c7c0ce9998cbc3fa62488ad1312ea15b29f8dcd44f9c23b4549f28d9891b23651c9ca99a91b25c3ea3624d36a93a8753fc9f42c447c8f99786cc2cba27f1313e5e8d949c266a768a98883daf4848411f43e848483359b9fc3f8fa4b97cca934e8494ba8d2658e13f4105e933378f93f3509f1b34b132973289942bb44fc46372d)
(k 7 5 9 0x11b25e27c27e6b099585ebe48d45895a64a98683b65e9925e2a47e8d0ed4ca7e366521276844ebf4126b2f0808bf5345c7d324049bbe47d0b620c998dbb53e0b28d09f9b8f9928bd868af8e28d27e274b09f9a90da0cad269d)))))
(br 118
(br 120
(br 137
(k 8 5 12 0x22c4a481499fc4a55a1171f4c845c7d468d1234c87f264f61fc8fa8d3e22c8c9ec5c8913f87f22a4c9f4e92d27f1f0a11d91996a7c8c8975c87f5487f296b915a9732a4d1b252862fd5f8c87b116892d89288d45d0e3e1ec3d9fc8d4988c88da2cb54612d419a48d5491f0ad1ee8e7f6ca9445949126d913f3dd0cfe4dd2b17f2d17e095d1cfea3529a41fdfe5f9ec9b9061fc3fa8cf64f41029d3893d3fd3418d3d49c8cb69f8c92b093a0cb5251269697e1267f419a5524f4548a9a48a92a2c919254d265a152ff52e332314b8c89ec66aea4d1c122976492554d051a85)
(k 8 5 12 0x1398fa2c548971254e96e4622c27d0b6b9ba6ca4848c7e7229aa5496432b05f9a85b9893d2635750821632494909c446838d4d3e999aa5e3f1b050cd6920a112e8d9ad2652145a4caca4841a668b2d91820d9e2e63e8b26253d499a8930a99a89d98b3e474b8c80fed90ff459fa2c5487759cb626a9d4f84998e9a9fca9163498a996a928d9fd2c529521b2a525a8da2cae4b070699592b6389ba355216c3894f2b1354cb1ca92482d97ea346423533350d2235331b2f8b90f69e8a9a8854d466b2b499250934d8add151b5f09f58e3627495a354e09146cfc48d3e4a10aa72574545cd63f0d))
(br 84
(br 146
(k 7 5 10 0x2934b2425cc2c4994a7f3fc8d897a66321ff192332f56972264934ea5c3aa5a24422dfe8767856bfc9d49a845889d5294b13b0b418992c485a94485fe6942afc7fa5644e4650889cac428998cbfc48dc2c72e69242c7f8775cd24ada371f9c852a7488911a7b1e5a8d)
(k 8 5 13 0x47c5652395c1c5099228d1f4688d52c4c8f842b244ba2c276ca22e6e13b65a0cac19f419bc6e2644c4eafe172112126b1f3a89bcac9bc7d7f0d09b46e4626e63a944de4263a157f111b211a773651613a9312739228b94a4348b967c6c8da1a20d735117267b641251f3f8a142d1f908cf6ccd4ea0924dcfec712245bfc7fa849ba6a1d463cbe969c91b26f0d26e48dfec7a8a3426e1a26dfe28c7ebf088c361624c49b64c7436962c43ea9a9a98e36834284ea26852529592b8986728e7f9bafc8588dce62226e42e9e9d6ca0d4b1908fa2c124ee7d276262367d1269d11b51228832c44c91a3ea7488907a8b1d0a24422d0a8d0920ef0b0ff2b63afd4b2d))
(br 108
(k 8 5 11 0x752c427e1624a4dd3e45c2e722167f0fe92ac422827c4cf6cf0aa98a0e9fa5a7427e361fc7b8583f8f70b29b4b1e94f14f4e9ec9ea51130934ec2c8d96242d274f3f96f1f43ba0e9d4fa1408e918c9354dc3e8afac4caad2161ec9f256a519c94fe07552e6a7f10e4594b3fc2c528a59fcf64660f29153678759a83fa943fa7e171b30830cdc3fa17212164dd254f50224a810be8f98c40a36217539b9fd624c4814fc650aa125a1fca0c8c4ecb66a83a224bc3e913117534093a49572bd102276624ad72b117288a7e3297)
(br 78
(k 8 5 13 0x11f23f292268f90747e4a1328d24a9b86afc25c33d1f46c960e26e7b50c83cd417cb61377fa2e871f0714f87f0ff37458859fc9a96cbe12b7f9ae4a9313e9aa16831264689f1c2812ab1f1354369693b4a5e3224a5b4ac418a2af64a49657070ae1354287f5ecacbe26d1f92c344c64a0a58ca4a7f5ec2d7f39070c4c4c91b137255888fc6d3f194b847c498fe27d0b6517b258ccac4990a9192586a6c5054728f7b5ec2d7e1f458a1446448d064a9b0b142c4c418fe162675fc2d4321119418994664a26f1b1256793f4b24a0fa3fc6656bf24a429c2a1141748918c95d1d26194a348c8b126474a328daf845106464712a96d3e978988995f98d2c4288598cdc1deb24f81e8a742d7cfe830858c8853fa84127373f947908928fe41d1ef617b19a5afe172d)
(k 8 5 13 0xb110d5fa94436320a8a366b1b41e5a4b4c91930d9c864a331f132234cb2d4ba44888a4c1d11a284b95b9acb41865b190830fa52ce633118d81f6229a91f90c661a8507f0a59ca34612322328d928934c4c985cb5223fc931329686349636b120e889312620be7b53a642fa4a1172f2aeff2ca944960e53e632d8ca341a6a2929253f95125a891119691a52e1739125839659594b8589342e4242c4ace32596c654a0be4465a8d12719065a394b4845664a44cb4f6495270b4cafc958993e838a6e9ad5d221330b9684cc64a48a3a657f0b90b250ac7)))))
(br 94
(br 108
(k 6 5 10 0x103351029b1369b8b94f895a7b3725614949d2c6342ae65e15a690824fa7452ebe3484da930997a066b190c657cfe26d3b2d)
(br 96
(k 8 5 12 0x16d2b10a7101ecbe9d25642a967fa2cdc2165624c2fd166e11fa2a654e97035d2d220e25f1ac750751ca4483a1a9d2d87f93caf97c27696489d4fe4250109bd9c2923b2d9d6120b6ff80a7e4613e978a73a89b9b9491d5ff091364ec044e88d3f8fa46d024289d3291b2026bb38a4c251b017d3b094053e97d2ceb194b849ceb6d12e3fc6441e964b895a5dfe25e4626c3d87f2ba743392e15cfe659bc254335)
(br 150
(k 7 5 12 0x47c2f8214be7f9b85928a7112325212852972f4d4b6931254f8f928f2584a37230a770883c266a20e913a426e5ea3a470992a848ca6a224b605b2fa1440636859c48d94525a34ee495013e52604b4693c2b99d36294216824261615eba4ac2461a84c2e8e933fafc4053e16c46a7e464948506d2aa64964948508b2fa26e11fd2697)
(br 154
(k 7 5 10 0x3d974971324967209948d2c1332b2fafc46932970abcacbe25d4f398cc340ab4b48d224b89105b3889146d2d7e13255136bf90c044081fd03074288541e4627d2112fa5a47074b9230610ce2f9d66e83c95421fc4fa420d68d83a157f09)
(k 8 5 11 0x8fa42163210f9338eb6d9ba6c8d91390c2c5c824e972f8491f1322dcac24d2216cca2d75f428ff4ccde8a1332b10a338930752b9fcbf375f87f28e24c58a14eb2117229cb990d541271f5c87ccad4e5344dd7c22cbe234ca999bd152f192167492f24e19d375984874a02849710b739afa3419ee9067508514bc24da9b918910e28483fc2657431418688d243032570d748489fd457c8919b6129b0da40ca529e52c352251ce9908338679b9b6130b5f84d88526d035fd1448616a520ea0a8e1ae460714dc0c3f8a53892b35d2d7e26c7f4bbe44dc9790c0451d039b97e25e7b1fe0e52c46c0c33cfe4bd366707f818961fd0240d427b36c263325)))))
(br 134
(br 82
(br 120
(k 8 5 13 0x5fcb45465b1f23e9688fcb6329d0d26380be855f9842fe56c707f20cf69d8c83908345d45521014591aa964824e56bf29695937b285fcae5a7f7cd1c27d12464be4642a6631b0b65f88d63caea2263130a94493aa8cac9089fc942a4fe8b89d95260fea9297194fc33c418da7f54ddc4d849297653248096cfe7b09d9b8a59ad375487f8c8549127f262cf8d9192a48919f5195a36074d09d26ebf1374f8a37c89f1451a5b9582653a5f11a23553518d85f9522344dd1af94ecad2617e4dcb653c9f13e5b2debf358b8db4545f36ba3cac45a7227ccfacc6e5a28c8b11627d468d11607ea326eb627c42d8e373728a2564298ca91fafc1c48d4f8a7a347e11a9f3583f0e2a2a7d123e44fd1b6324b4f4e96e3f35)
(br 95
(k 8 5 11 0x9b1353083d9851a912423a51a11b39aa87f26c499693551d2b20c1ecff378ca1411a7b042cef4b3dcb43f86d257294686b85c0d224b44b4f735139aa849d2c9a8a65b0b2342a3478d87b9587b2c4af9fc3f9f66f1942b1c9c8934d89b8c7486ab03858f9094c0dd228d1f9291f7cce51a26b1b12624d332b13140e36830673a8fa42c81c6d0607f42a4c4a51b032fcde32061428924c97c4cc942966585935958831dc44936672649e136a312bb6cd52530be65a9d125468ce4042798c3e842cc4c6674d892a6c4dc442764b0312524a9b348694286c448e94291f112499598cfe11a96c6c51e171323e4c88dcb4db253b836a0625b4752e4a216fb0b2ae9a896cd6a226a34cb511a3c6d06a9)
(k 8 5 13 0x1c42365f5891b3f89f40cdc51ea215138ae672c712f3881fd2d4e1f28512d979b66e40c0b6714f9291a4be6151a441c4ee1f27129f0307e960fe2fa4c2f8710fe5fafa166e52c6d1d2174e99b9728b25e2460ef92da7431c77428519fc459467d9baa41fc4c50ab18d899133392725b24c13f1b25e9a88b85ce41fc3dd36364bd5985c86ae1325f22c24be65a850fe0ff4b9b858d3e37034e86713a3bc6c4e8259dd0a4f3fc12d9b94452d274f8589bd351118e367f54a0c17287308493e411b5f9c8da5f0c21393097d1b032963f87b06ba59de5a0ff3781b1d2203b9751a33e170306b4192d216933f93112621cfb3716242d2683be924439373390b4c88323e870d685a4eba751fe57e261fc339f66e41a2d52c9)))
(br 86
(k 7 5 9 0x19e4b69622c7554cd451851a7ebe8529a4b4932166a40e23452568d849a75624446915245a4d3223711274465354ea6411a4b329194eac65a97016cfe465269f7cbc43c42f87f194d5464d4f14b8949fc458858d27f9ba4c4991324d17352329492b4d61252e262ba4b9fc8b10e939b9d552c9)
(br 70
(k 8 5 12 0x11b4ac7528a256a5c9612137290bf2baba4c2124dc969a0bf2b27325a089b26f0b94c0c4d68a2733548c7c7c87fa0cbe204ff264f628c5b1d44ae8af94f88b1732b1029ac6c132a77f92b26e3ba666b458f88483cd068aff0a34287fd068a991022fe5620e8ecf81848d148b0fe4d830a453e750ea123391824b883abc266a3e4849fd0a40c369722147c99f373fcac95c7e8a5f49c6447e8228f3147df25346795f8f94b2e49149d064a05595be426e5f95a4c46c9953d231f9abc43e426683252a83cd05221f24c9236d1412f9f22c64b31a38a788b1dc3ba26da550b6919a849451be6624668b4728b350f920e85c942f92e85a3ac496163190d69714142ba417e6e8b10b4250a1c4919abe44ad2f8490b7c8791e291a0c95272d)
(k 8 5 13 0x991622644c97493162122774ccb65f4b26a17c53e967f498909d60626a9909922e5f2104124d627f42c2c13e27c7796cd5324b4819d5631b12b7c91b8f83fcac8dc7c95be44adfe8f9d56240cb2c8447c93b29b5322973508ccad26b123e0db658ca6a9996a5c3a84da4c85a7df20ba750fa95aa492824c85104fe5d96c2c406062c70324d1f126409364a9b58885095d94ea1065592aa4245060ee429765a1473bc95270b4c87ca04429d47c98285a7c4b6162167754a666abf0fe4963e08126e939a83fa4e5b2b26202a96d0a28c930aa5d96cac95ab6b1c7e6a9f7c9254641271948cd532f1))))
(k 8 5 13 0x10910995a372d14a2956284b1ca92129690963894a8c51b85532312d8880ae7f93c2d231b20feb10fe934e92f08541d4a7f63cb5f231d2d0752043fac53b4b0d9949c2162d94449aa23270cf88aa4ae14711384444ff3f8a33d9290fe9d49ac4db372520ae9b4e92f136cf5198f2384a8448c0b6b136c246cc4428c8b84a2227c9fcae462a4d98cca51b3281fd2683ac426c964ad2625a554f932f94e854c25fe9712789881848d94f46cd2e4603b9551a9727495a8e522864fc8c49850cf6ff818a950e3e17ca1c7c9f6cca5321ec969ac7c94b40e527f0fe7c91f94a8c26c2d9fe524f91326d277cb654af1)))))))
(br 112
(br 95
(br 84
(k 8 5 12 0x1011d351222a51061fc95b1cff18f553a8898753ec456afd11a1dc7b7f88fadc23543311632d8d89708346cfab711b44a94478611fe3ba245a9d54a7b1fe3fd1352cf6146284f7138da3622e52264e48f8f852cb42943acd5ff1f9088d26ea514ac78889b4dd2b41c4d8f626caf1394bb45a9015b865113406a32d3b9353f426b017f8fe7b0ff2b1229696a4d5fb1b8fb747284d9b5ba3fc3f922e50d2dd5b83b87b76b753218f130369ecef1f030cb5db11528774a48f90b769290b5a5c2e234f2524063e42c84cb51f2524a56a63c469e4b07728c769ee5229637131512c61a52f1f44532958990f4809a6361ca769dc76a22c73dbfd1b25)
(br 90
(br 75
(k 6 5 8 0x11313f2923c23e2e1c626811ac58cea1d5fe0eaff11f91a227f9a51a9b1023a8889d4ff2b88ca84408bd3ac4c47e32ff4f92624c88a6d130bd4dbfd1b1b)
(br 165
(k 7 5 11 0xf91ca7b06d8c94d0373fc94c21f46d244a691992984f76524a186360f6814893548c83c951ebd07d4a4f61d4838fa6147830c951b1102fc64da488713f885b1cd64044983da04be17417d266d92c646ea0292be4c32d0e21f40e32530af6361026745c4088195ddcbe19ca49844466a928c2651260d26730a06269f0fe3d8f91193e47f8d9ed2622214a7b9ec9502a1)
(br 174
(k 8 5 12 0xff2222f4da8d085c647f4787f9687511e7f88a947f8a5968ff2533f88a7c368f905b24c64fa4647f46836892c65117fa6cf21fe7b0fa7f974d29313e10274a8c44d029f3484093e8d03ea7c3e95e369b5e844e5a1ee8a1ee5225b4f44e368d07b0f68d8ca944654a227293fc8d91ea346a6c899fe22694cb67e13d89cb6369f8883fd639194f50e269b092a34409ee264b4a4a5b258ccac21913638a7dee530b1d27c8ae2d88cd5d111258ca344b6330b22692be54a25b134ac7e913a6cdc3fd1e434fc6d2661)
(k 7 5 9 0x13619c4796cf6a512544e9a3fd199e91b3fdfa9f081519132353e3a43e87d4f8573dc6d36bd1fe6391e14d85c95d25342ecd5257c8639ec4d491cf637717e86b09ba3a3c4787cb74b71b25647d16329321644c34c2e52216934783da6c28cba8d1f2469130bf5f3da948991952a7c2e9133e4b6938d88d24c92a7c4f9270b3e427e265ec05032d))))
(k 8 5 15 0x4951a76a0425a91528325233da458a1f29126a55132dd11a28e9aad2bd22685cb522c52b849602913b5023d02128192af53609996b741fe4a89af6369711a0ed2124b92a228d11a13e2dc8d405353488d9ccb5231b628f90fa36a3c84a0424b13409dd1152831602910590b3393d8c54451a5725a1d34584885c254a25b09085cb612a592a057a610aaa8656217391e4932122aa864a42d0911b1104d89a161b438a354a2264b1343d2469611ea5077227014c9e4859018da46732d6285884e62e6d4cbf5dac7113368d2127190938c87b8888dc4446c4e727f5294208f3ec443ca3431d1aa15187d31d2d3f40f68d529fa18e8da4d078c896c669661488931f4389137e9d47f824dfa479f6368d093224899f44d8ce75226658d88d91b3cc95fea10ff4d92525b1324a26d12fd8dac52ee5)))
(br 99
(br 90
(k 8 5 13 0x48c8d88f2ec6491a360a9908ce7f89835d947f8fe83087478ff4995bf420f2b42e6e4ad0b257193086d235375488ca3c7ea7a469fe962163d91a6111e234873faa6932507f8c8fd498fd092c2ca59adfa8754a845291b8c91b9190b2789d11a9f891c1d1ee513f3d8419fe26fd0124db1952843a3e161ec1acf23a4c2a746c96960d67f0eb01021c7e7ba5827e7ba5937849b69a26e439fd1b2554c4403f2fcde324de1244491c654f0307ca1e164450b0ff13358499113fa3488885be5269d0fe1fe2688a96ba0f69b91e5f11e5391146d264451b3da5607946a74a13e6334f0e21eeea4045f3685d50a1e0621c1fd2620c44617374399d510d7292261ec6b43c05532d)
(br 80
(k 6 5 11 0x750fe1fc3d9c9532508d2f935899529d02231b5ba0c8b2f89f9fe3fc4c3fa0f1125e1fc9bc2c4983fc4eae6d9e8934ec64888899fc1fe26fd3e93508322d632342c8593b1913b112f8f672e5)
(br 100
(k 7 5 9 0xea9344c20ea99a896849bf62e48607454690711e43a4c1fd524dd2b90c0ceaed23224229e329908b4ca36722163f485c64da8f1fd2624c0ee5f8cc2c35a7f139688920e750da22e5aa50c283817ebf0b0ff89c6e72134838f28f0f73fa5a3622e5)
(k 8 5 12 0x1214b452d269687fa4e6a9d092cb4f24d52f09e819f5321fc8d9dc3d88d97c12cd2b796c0d2211f391653e69e7fc0c81903ae90347a5f2d4eb144884b637111267d4c82ba4d3ae512b81a7e4adfe17c4ca44a59093f88883a5a88aa64a42484c0c4e53b11113889254fd2f84cb58a1fe930ff49d149c889ce5322264b54c95fa3fc4c93990c1c349497fc4c1ee7f117293913229e5f9cc0c1ec45e9f3981a4481c2448a23252064bd320be79478979649d1033ba454a0fe47c0d02266232d22223c93528a548892a4e42314934c452c465aed045a66720c54c9a51396844d37a5894cb6374f8888f49b96328d))))
(k 8 5 13 0x445fab91115c8c51da9124afd8dd3c25d0212f1312e5f2221bb257ed3e367f17a3148daf6322f5ba9f03eab4ae348a53f91140d462823fc0d2218a2072b206b92b92640d4699049bf5038d9038fa0e12996c0e32916483f9033e90348c6d4209ba0cb4ff0ad4a64711247070ed8d883c8682116ff09176d04ea121a0c6c489c4909fab93e8fd9185f2929140e5b1f11e15a83c9d3e28a4d9414451f5b0fab98fc652ee508fbf5ca49c72ca480856c7e271b968ed3fc1cb4f2271f96c6d423fc4fcea23e6b530d223d1b3e88dcd4eaed0524af1f7e91f23efd29283c44fae5648a50ff25242484fa528a14852d92c4c1425c8b99591b589b64a1728da4ccafd04bc7cfa52c05baa9)))
(br 82
(br 99
(br 108
(k 7 5 11 0x49492c143f9074d58a22e7f41c4795f52c9fabf5d2f90f0b76cc45687f92c4c414d24b49ba4626e7f81bb45690f24687d2c8ba1f5b3dc9662496265b12244d160f18ca2c789ad0e0ca78a1cfe41c85c4c2b627197285b9b60aa1)
(br 114
(br 137
(k 8 5 12 0x193312163c4d23c4ff21099958438ff2b56842c85309f44ac678ff0730ab66a52c569a50b9ec64234699087f0fea5a350b789290ba8d11b2b1fc16e56bf8ca4c5f885a1e6e11b239084a51b2b2974327f0b7885a91b4f0771f91b2368d49afe335721642e7226f1b216cf030db51abf8ca464fc9fc344d69e1b59ea119e9fad44290749afc9f8935fa369711028533539a835a8c35a1c1e291192853587d12bbbafd26698c8870ee2d42454277a5b3e160713692915b1948d2c88a528ca148cce434a7ef14688cc1c2244d636855091b5fce422cbfa68bf94bc4ff2d)
(k 7 5 13 0x3c486a1642c8387d10e5d5acbe32930d24dd7e535e28392f06d8c88f46a9d2641c64c14ac8324bf2ba388797c3446c67a2ece414bf9591b0bf959fc91a1e87ad88d9fc2a65f568852b66a619b86d2154f195094710f2146c41d0a4490d9ca3441de243672b721f199682fe36acd9c464a9a3697371192361e4648ca8443e321eebe8d8da9e233125e20ab2a8656ff))
(k 8 5 14 0x7721e44483c3e8a7125621d6ea91250938cce52257c2e623194e90749482ca4968872b4b24b496d445225e4b53856e2f4f2fc650b310c28e31b0772dd6e321c4a191b57ea28513a4950a5b41442a3614e6d95c8d2616c4989cd6cf618a7b95c8e06ff08d4e436c960608b1168f1269a22d326927e40c3ba2d1e10330aa74b3f9ec478519a5032f896cfd0f0b11222d725683da2445ae64a5b52942a34678b94788bd6d2b2f88552ec60f647c5c94d2c94cae9e5b9888b123819ec35927190549ee472b7fbc444519a5a160da991118c87785a744a51a4ad3756e3227a889ee16852f90311a444f74b081cb442ce4db0b9283887135a4c42923ab9edfebf)))
(br 95
(br 84
(k 8 5 12 0x13a88c948d8292c5361a48189d88d6c2234b8790d95a374f41b9481878a371f1e245c9703b1881a0c275631b1258690db28a8c354d78c2c4788d588c27ba787d21a8d9fc0ce3c4d67baba15034db7427446d3511929371370386c244c5298d9293d93a20c2c4f71b1063d88bd5d37211dc8da029499e216634ea165a08d3f88511a3f93cf71b8f89b1e21d4789127f869ec3d92986c7c869292528978cb486a36262691131b3d8eb11728f14dc4d83fbc4f7211364ad4b3dca494a6e252f13dc7c9487b90929aec444e8ee1fc87a76bb2d76c4c4d8b11da89123a6a6b633d931396361ac632a22734d0696ecd6c65345446148b76367b8f887c6c0f74392a6e4d636e98881b4ef1b1115b8993b9ac86ff)
(br 78
(br 132
(k 6 5 9 0x233594448c8a6c666f0d1378197a256ff046d36066d3c68644438a358a1c4851028199c8191162cde1725)
(br 127
(k 7 5 11 0x90a063962249919588889c53e83063389629b0895e83f0c6308b285469ac0ab1942898a6a777892b0e53c4e335222c51222e824485a9af41c5bb1f959258dc653e4a41f5269b0857692140d1192c65625b)
(br 152
(k 8 5 11 0x1ac7f1922e46c7f250cb1125621492d2c42cad1a2464dd132dd2c89cae3228c494d68507d33ac53627f7b147110992f8ee4847f49c0c3b90a2331324895c6431a64be2664b2d85bb444d3e1129f9a8b13f9554d840d1125a0c13e221ad0b0f0b24661a40d463a4878948fd46594297d1ae505b96a06194858fa6178889c2c3e6325b1199c92578c7c3e6321de17035185b1e31f28694a3247d037ca174f3388598442c85a8a76a06322175d9492442dda21e95a7c51a3431a1e90c2e32594292d1e29abe42460628d3d96c2d32dd)
(k 8 5 12 0x1f21324f13f2b8c96c7f10a3c4853fd1c4683c4558c96d3e2643e4e27f2862569f8ca365b49d5c3e66b1f1435887f9490b4c8b107140a7c8583f9c64a930452d8b1909dc49451cad3e20490d6616858ccb49488d51e321368dc852913e27cbbcf653192429491b2363293ab92926b1b8f929272236ba9b11a2349f8c937abc6e22e5125a590b10aa3dbe4247d2d7892d14396c853213743948bd21e9288d72d2c51e6e28f2babc8413f2b2d86716e8612525a5cb632ed))))
(br 90
(k 8 5 13 0x853c43a97a20ea62a7370d22452b5e9fca8a4a93788750ea3fd341e25f3faf4ac8518be854d4c32d40c6424e8a9a8a2af51f92be4498869250a26c349fcae861aba4ca1c7de32912d12daec46325348f8ff2929711868932434d13650cba8fca5e2e507f7896327a85d1e6e2f436a3cf19292524a2337795a2f5924a0f7199bd349292b20eaf3586c2411a4197e361268518d3610a830ca8d9061ba2ea4c21526494d9a437536418ea3c4c29f2d93d4a4a3889dec848dd8c86ec66bb2bb2a4c49919b1c7c2428942c448895d0c2f10dd8fcac94a22719a892a4c428ea3c526dd8c96cf6ff)
(br 81
(br 132
(k 5 5 9 0x4688d9ec0c26e859a88110b3792af478895bc48d46517040caeaf3542a070d)
(br 137
(k 7 5 11 0x17a5f3d8249ec779c9841fcf61323f9261a0632be618c89994cb5028511a43c1863226e528142bb44650a2342527f3484dcb5128586b9405d449ecfe1ec1fcf6616e89b23226e8b2b11995937317691907f7ca428cd14464ff371f20e27b3fce57a45c6e8ed5bca63e03ba150319137290124fb1998bb41a506c50e218d0220440ca4923b5594a4d210245e324923645e32694a5367f09229b3176a265af1)
(k 8 5 12 0x10d8cb7522444958adcb3910d76846c944687785b752223c3fa6d7711e8d72c0c46c466375b2364d906892069bca5ca21b2b0e923d29246894da17252068c97dda1027f10ba6a522529986885a6d026b21a4344121aed8ca52616ea1487a1a1368ccadda0fe4dcac94c3dba0f98c98b2b29f1b165349f29b05dcd32b2f881264776ec2e5a09b2fcac9bd94f91ba9b8ed3748c99f5da7c2e0626c45eb72523681b763ef1)))
(k 7 5 10 0x8cc348ccb42488d869840c282d3d1e2dc8929682c6446ca61a8508f9190d5dd073f84a632835b92946c0c186da464b7868b2c65baf127a94894a361a12d3f9ec94c65e31313d948f14f4dd9a8835b886ca46491b34a142534335c0d1aff)))))
(br 91
(br 108
(br 120
(k 8 5 12 0x10b14d9fc9448d161ba6942d1413d0a47d778d84399443aa4465428520e8c90546e4a42c3e7fa5943466463e49f13ea320a7c903136f63748fcd63623236a3e968526aa78dd105a1c96967f2d88520a839fc8292583a325b0a34f919a7c6d0b41c9c488fe1fcd64f83f8ad1b507250d29f88385cb58a5351f594466970705748f419734f8cc2dda46c2bf4f8d9fc29e69458949a5254285b296873fc3c27e670ce1ac8e4f42893a14419fc23cfe393488f22c2fa8c8711e7f32c2dbb31106518833f8919f2854d87f3e51651423906216333111652d0652e8b29768195174715d287656eca448e3e0cb4b20cfe1ac489fd5af9928a59fc3f9162047f04f91a2cca4a45f4fd066911641c2e5b13)
(br 110
(k 8 5 13 0x11b32a0c4b45cc8e2611f82a03450b95893f1993887309f4af88082dac632cf0419ae569f93a0423c959f469216614e632a2894c64129a7d2cd2f942e624647ca4652c7caca5e8fe1e611f29f93e268b12924f053e8b946c5c8ca8b1168f41aa482a3248487ca4f98991354c27c2ca2be66242c87852e530f3488343e1719107055c8672530b1459482dcae4ef9053d164f0108597e9e17d5f9389b2530f89c650210ca747a14769064d4a7c2c21506f91963616ca947854a0c90a527c87d4594f418a93e4cb1b25a3e6be0d70f4285f2526507af9a5a06263e4286375f092c2d1e1193294f4f8da0e4e7f)
(k 8 5 12 0x153311528729623cb93b49a90b0992d3c5c87fa58ed204b945896ca4f98dc4c4ad1b9388b3288b0919387f22e8a8f11349e231b6292d4a55327d272369a91b4d6b64f88dc464e8f051cf4bab9728a911622d7253c16c9ec6e9e8f42cc414e852a6362a5731376c6441c853e93e21495a530ba788509136c0c4fa17190fe17d3d8186d2e45ccf50b2b848b941c3f94510ab92fcac4f9293f9191627f1221f27d4296cbf4b93c1424a4161642d227f14e13ea79e93d2166d3fa065213eed4148124440dda25aed24919053cae97059382c696ed899fe36a1)))
(br 84
(k 8 5 13 0x43e1a7f88c91986b9489bb6221fc8dbfe063c4788671a5621e27f93b965a831fe888f10fe35bfc49c82bfcd68372821c9f1124a949039f91b1ad0f9cbfc1ae4294a228f8691ae5b1376a3409f0f11995a7253e527f899392362c94334ca5fe19c11b298d9fcac89a3fc471fe869e28d949ae6223c809db1b0d647c2c49c0cb5f2ae92a0cfe46c6587c4c8788cc4eaf4f4584918527479a65a46c3586932a2c4587f9463f35c8e3edd)
(br 114
(k 8 5 12 0xda1fe6135a3433d0f988b9434588d32d046c6d4f112224ba7853de27f0fead9392b7fa0c1730f989fe10f34cc65a1643aac4919a63edd2066e894c64f11e31f3591121e6e84ae32469a61a21f19375728527e46c0c42835a14434be8d14f8da0cd2f198a8c1c439348348e28f22cc214dad95b9ac6cfe0852f8ff38a1c26a8525a5b2f9fd1a1e246e1a4ac4fc6eda53c648584f94f198dc9cff5084a453c66570d21f1b236468a5c1c53e367f34bc40965f34c0c4a50a237291e26981bfc749058190b3c65a4aca72367f8cc9d0691)
(k 7 5 11 0x1032069129e4b626243054661a851030d29132a3481a3e47c41cb62646d1322e8d89f89cb50312542905afc7e62f1206233034682047f9aaf5e2e90bd7c9318692b0c3195c88da524921eb99094d42c1fc6198be43e52924c34358859ac85986329490f49df281968a3a8b290d7310308d685116939fe729aaf485a4e29f1942c85a7e272d11622cfe55c56eaf0f0a2c4eb72335c7de2dd))))
(br 120
(br 133
(k 7 5 11 0x4ddbb190bd9a848b965a1358293f96a0e56364085aa8fedd6cca428494b7494a57733f8b0aa32b284d32d9bc9c5ec246c81350e50854a1e9b2d13251a960d283a6c0c27f772665a46e52244492666a0d6911293f8d2850854889122cd283a6b65bb31)
(br 70
(k 8 5 12 0x41cff1018db7454bb4536621534d4d656153318dc343fcb5a883fe329d26e21a9d989747fa120b9a6a6b2b86a14be42527212939ac8ca6c9b8ff49cba8bb2a4ca110aa6a469389d0b7278c92750c5352395d1642242ed0714e9cb4d9c8a9232e59487f2a43e86b1925f9ca8c59486d36b6152696e974478d6144be1526b4385cd0c6eaa4ee859889d13aa9252286ff5491b51bb64b0311232464ce54d0ba1524d42c9dcb2d)
(br 79
(k 6 5 9 0xd917a4953b090851b29d8794b35828e1b1921e5631494a6a5f26a2145ca74bf0d8d9373125a92871494d6496564d6028484b66e838a14d521958a6cb64ad9828e51cb2d3765327)
(k 8 5 14 0x1191073fc9c9389ac9e0ead9ac2f9192327fa585d13586a14d94185f04884796c64be8329e4d64e2450d2e89ac350a7f2dcac216624e5352032714f86cc4fe21b4f3bc6c49c93c844d90d2fcb442cc4459313f92d24f312fd7e0a23c49d2c51a0d1b10f314be8ba388b1166504b479174b2964b6362367f4d91c55c92d3e62464ff2ceabcc48098b4b959211b3259f90725a24b076cd2e4e5b0a31196c9fe5b9592d17cc545a0e9a41453506e51522371949662ed232808d987b746ea0e84cb65217c7f9fc4c5161756aa112751af44669e106544ff0593b64406564269e40494c650993cb6a60dd3fe6292c3c418ef23106495094286cc9cfe42441909284ff2735d2c26ec52f85ca521de6f07a78485ca7f10f6e9daa97f8a6c1c3fb764e8b0851fc4264e5ba691924e87b765228c284be284ee8b2128591a6eca69))))
(br 108
(br 110
(k 7 5 12 0x25e8520a47c642160a0b654974107478199e334f121768a5a37354a446e9b03047b1f4b46cad9a850cff4b29681a0e9b0b8ccc40b18dd363220c9aa060221c2ea444388723a1427d0214681489373f94b42d7c9590ba5a0e0b2710a4395f20cfe20c1fddb1b10a204fe9b033c6573232ce418a94cca4d22745c8a3091cad07254e88394c656210650c56d466e2a47f1dc910feada5c661713)
(br 90
(k 8 5 12 0x29e5493e85c441032ec641f6332ba7c1492836a5725a58850874fa0e6a29b2f40e322144de9b190439b6964dcbd21a5b2585c248487f8892115194c149bcb6164bc27ab925a4169b372d9745ca6f1b8c8811022e90759d1e5b46e02404a996c4785b5c89f80d2c3f8909fe0e23c7f36cdc9a88f238fe25b0929b19a7a0e562e44dcba0db2f4796c828834fcac4fc6c968831fe6e2e65f0b92c9c0ff2b9a92d9488ca4c40919948938d99c28e4a44485409fcd20fe5ecd4a185ca1697251064a48124a9d3f943223371468143cb61713)
(k 7 5 10 0x4ea121ae267f24b0b24e9493529a5365727478a5c2c85a449a929818914ae4e8f7284394b83cc4125489fe971376c64429350854b66f0b2529fa5a4b66b2b1034787f3ec66122a65896c51a04489463fc2c428949fe174b93c144f87d24a67458ed25327163133f84a63246e4f2f0cf0b24e49ced94858d6481ca440e5eed569fc84a2cca49c1b67a853b502a1)))
(br 110
(br 84
(k 7 5 9 0x6994bfc1dc8d86cc49888da35fe25634bfc22ebf0d05cd2e4a1fd1b13b2a4c2331b938ff3f89cbfcee20b1923731a5855e333949c3fd213b9333191c0c09ba6c6c21e17378c8b142c43a1759869019387d21c928655c6be7f126245324e9de272d)
(k 8 5 12 0x18480c9c2172740af42064e0be8da2c0c82851216992632986896c2d1e2532d40a143e886cac26c93314290d4660611b0310a47c840b7033f841c0d1f194890323610a466066924c348f1038c841c0d1f27083143abca61aff45b9410346a873921e96ca489c85da5353512610a4941ca442eb20be714688d16ca2c852611b392172181ae44c6169986854e730f1022292f92a0c99099899dc0712dc4d3e23d1a930e20ff479c892c9d0b083388ee8da692742eb3038ca74329035c89328685a02852032794848c9c939a44f9160713fa4449cd28bafaf4898699291e3fc24a969a6274b2ea4c3f8e285c0e32b5))
(k 8 5 15 0xbd11a64a14a2a4e1ff19869214249346a7487aa48190a89843c0c40a0a96a1442c4d1a272a5a224dca5c4e5b1920e46dfe4b6264850d2532d8789c9c489cb6328d4e80d686ce44d42bfc96c4d52ed13a2749690d5088f64906562849d03ba151bafc342148191e9164881a3c9d4697eb62530f15a47cb44b5118db2486a866e0d288a2c4de0a1fe228523294c0c466562332b0d24b45c3452e1e16c8d206918ca7506485193a48c91981a449d20688882cb51123440e32b52f88ccb48cc0d114185a8912d492444e31920b2b8d8b520688c653b6d20a46d199685aa7464942e988cde4e43c5094364c444289b9b82af439ba2e530d0ed262b29254210620e530548e072b7f84ec84b532446c644e4fe86a84859420a986a8d924dc85a74ff5ac449a8fa508895a8c92d4a92162d49e3b86cb626e5)))))))
(br 92
(br 91
(br 114
(br 66
(k 7 5 11 0x85c642d91b43c8385b7481a1a46d1f8c887c6425e3f0d35887c3455e1add3a84f61655e1f191fe49a5c8d84d9d61e16d473fe1add94a6443cd628ca71366b2e88fcc453e960eb0d9fcac3e89720e7a46db3272284c9072920f2785c14879321d4184758cd4c8a5356521f3d28c879471934851cac4f4a38cca420ceb2785b247e895bf592262fd25228e624c4f28fc361e4a44a5212dbfc81cc498bf60ab1)
(br 62
(k 8 5 11 0x48a4c418914bd944bc844ba062ca9749c3443d526e881c64465269721e12f1f86b75332911f948910c3311fa978cbb41d416c9e934882fa0f0d1414a61a435ff0323243519948d20d3214c529a983ca4c6ba0c7d2ec909fa591b243414b89482796e4e9122ca193e05b1e4af2b9fa5eca2a49fa5c8da7c489523b435843d15da71126994bd063e24647c9396d2f4528a8b12e0839ea652251d050b81824d048fa369f094a0d534f083548fd4bc9db305)
(k 7 5 11 0x36442c93a6305589e4458692528b8fa6422d035190f4d87ec3c7fc0c91945a0887bf6c31f4b91f12e8fc641764a14f928bb418fbc44b8c22690d81b25220ff21a7f9acae0b2dd58a2c2822fa5d626924a538b14b843c3593034c9b420b0321e43dba9b45841b0433850e0aff818dd348ff49a2d3229cd918242cba86c0c86852c9e5f85a3e4a41fe5b4cc3606c948887a0d5275)))
(br 110
(br 66
(k 8 5 11 0xf9242bd1419e8bf1f24293098c3df261071268ff4b91f51429f2bb2c353254443c9346d14539577f8a8d5ecb0d9481c4be8d48c24d2e13d4b96e831f82b042267f9ac1ac93ae9a487c66524860aa910522895be4c20d74126278be47e2462ae6b1866294be40fa61a7c2e1e0bd86a0a450c278be430c2cbea314534a1643c5b3a85068b1321e06da7c9617195e94514fa5a0429d1e5d2565c44db3e365163e4524a9588393c2e0ad9)
(k 8 5 12 0x117192832511f358aa45c9392a34928f20c265408b1123588c2fd3e858bf42b69798c149a0c3215ea8c1e52e41482c84ea10214135a5d1a504ed4ac4c92f1b32d1443dda750810d6a19268d4bc163ec12421fe6b828fd3284a4d21b50f76c9490c163ea90fd3e8a308b8fa5cfd3286512efd23e2830b47aa4226973688a25c67d04ca7ea064a10f4da27253b4ea4ac08b32c7d2e812962325f2831f4b9f49588ca2e960ae7d54d3c3384fa044ad067d5187d5488f994206567d4bc9e0ad9))
(k 8 5 12 0x42d05146498930baa70929751e5151982cad0624e4f23e17e464660b2b4bac427e4a1ac8b0912fa8c244be04d46cb69193a7e0a23e7910793a3e85a15e215c851024f86906ba0c7c9f9191387c94484fa1363e97142cac3c50a409079586ba5c9e822248fa4e7d4fc152ebd04163ef1458649c52223f05448a0c7cc90fd8c9921b3194b88f825cd2c194c3e8a6529e40e6294a3e4ac54c7dfa52c2a69f2b0878fa5db3053e8c120a2268b87aa449b24ea46d1724c369268b9318289326c8b91735d6e8b1f1e224af13688348b1c1364888dd152f1f8783ac0c498a2c7c8fca4e29782b048891f878932932907549d3e0a3fc7f9267508cbf5266b1e247e1e6992aa51aed)))
(br 103
(br 118
(k 7 5 10 0xdd272415e24151e9b1056ea2c819257e92578b1c9889f0e2939288b0711d5269b139226d992c65ba1fe8b06ccae7244d1113e38b66971929e45bf506116772327523220f392274b92d948d9392370d2fc0d1a9d09b23a0a499295241226b438ff46cef2523d1aa9)
(k 8 5 15 0x23cbb4d27c42d0627c8b22645c2cea9d88ad42969596ce20ba799e85d0d6673e853e5e9325622d0e7d5483887d93a4434a141753e795ec1427e0a08558a7506fd21e4a5fe235323e4ea0857cbf43e48a484eb0d4644a65e234f99587ebe6261321c49995c4c14f418ef13a5c9426626758cd952628a929c43fcda24c92bfc7fc9cb624c3c5222b7192dbfc9e8d10b3fe4a49412c8ba3a47458cac492849a342668e2342fa0d2719a2be60642c1368108f36a441168348d629d9289d0714ec4e8b1909fa764afd1362042dc9c47a6d2242c16cea6909e93d0c1d6362568d93cd29342c15b22260837ea4d3af95a8358f2850676c885484d2930939490b479250db0d414909391b61b2942a3552dd))
(k 8 5 12 0x24d0a14f8c8c623d268541bf4127497e84ea1495a3647a4e321fe484fa937883f53ad91317ec156242c859fb131323ec647e90e1d5328520e4390b3f49e10afd1f43ad251e9364b94888fd588a9829392361c5b20e2a5b664a9d2229908da3cff4ea4e3242c937881f5cb1921a85c0c45885a44ea936490b1e2a70f17f9328b2a4a88ea8d8c99490b2a60a10e3b93a16de29992c0c46c876094b41c83c3c42d1f3124a87d3d3a54c442788ca751e122274ba274b6244276ca5d29e472b0a982a331b7fa4d1aed)))
(br 127
(br 110
(br 91
(br 84
(k 7 5 9 0x918aa2868363246498fd43d0a8b13f7e8a111622a14932b1fa3f8a0c35ca10e23cba23c8b4142830a343b6362298c4d6365725d427d13521f25b190d49e563b4a6b942c682576632521e3c4abbb4ff358d848d9e85394419fc53d3f94c3d1669)
(k 8 5 13 0x8fa34a08bd46a6c1b63656e8a4d45164e9ac657a25325509a44694154539509354a61e126415313ed26364e5050589568a5153986cac4c83096cfb1b8f88d10d4c9a41f6461f636932463e90d34c7d16e512e4c91f508792648ca3e973e91f2630d34849bf4126fd4bdec468fe1330d13361092a14b9411cb290998689912603453496e563f446a4c2f7163f542970c24292e0e549a9f3178945809a63623421e82469b48caf44c91b2266134834ca46b87a141a54243d7a9720a5e8d21a450a5cfa20abd4081e28d9aa0a933c82368d053e36f14065261348ec1ae52464c2814296d36c1))
(br 103
(br 84
(k 8 5 11 0x1ec3da4a6d1daa102ec14fe9320a4c887bb498aaf1b1da7f3da144c88d46dca1ecfd13f98c3e0a09d236ed3b9ed0a1dc469fc2d6468b8182b9ed427d135465034c87f11915cee4ac773f9ac48d328b46898c4c9c9139aa631b1512d52681c64818c22150376c94f6910a112622d430d127199b8772152b0ee3f60a8b9191922c76962491252d4f61ed16a101fe527b24a161e872024c529869e2436ea43c43d2b9889924e530d7296a2c487ca446d0fa4d760a2523d8b545a845f89fc8d1627e77236473fc0c9392746ed21631b2868b87d264a69)
(k 7 5 11 0xb1125468c942a8446dfa50d0386a644c8931924ca15fa46c26c8d91a36851932782a448d9439481e28d91c6446a9e4d6331b1da8684ac8aed1228d8cd952608594bc49493586ce5421fc1c48b2668b1924e3b67228a4e69a8d8ca46069d2365097a3c4789421427f42d5e52b5))
(br 72
(k 7 5 11 0x9d25c4291f9ca9224c979aa344ad1f8cc143f480a168a2a47888d81a764a46c4048dbf4ea54d2446d3a1fb5123678a74ca3f51b25ceb1f9a81ed1b3aa34236a303119214329318c90b1f0af03a8aa60a991fa4351a10a3dd9482d446154b2442849a16324042b897b489f49c656abd)
(k 8 5 13 0x42c653506b8caf458b9494a6a1b50310a9f25d1ac1078cd43ac653eb5042c3d1a0da9758846e0a46e4a6d11ba4c3d32a90fd0ea42c64c64696a2329910a8fa072b1fa3f5631b03a9c5620e27ed144e63f354c96d3a26b1909d133518c83aa65fb1f10a544264db452d4e2468c91358fa65fb2b04c97b538c8136a6997e824cd6fd46c6d2e1fa8d0fd8289ad261e991fa87ac5527d099368794e96a26423d629d2d6064657a24c49e4d03141ab9265ec6d0a1e242af52e2728ca749920a0794664ab14e96a931195aaf44c830af42f96a933485acac754fa14b69b))))
(br 114
(br 52
(br 75
(k 7 5 11 0x54b243887d8da7c4d9da36ac42a31f0d6a9c6d3e0712b9ac88c6d928d11b91887c942834992c8c46c6eb6136a125227e4589badc3e4b1121e94c368627a285931b10620d2224aa136aaa091a2a7e5714190a85930d95888b249ebc43885b0fa26b26221c52186d6c445921b49a484aa50d2178d2476942a0842bb4358359fd528d7888d91c963eb7)
(br 69
(k 6 5 9 0x13d44423647252623c5252dd3c91846c961f4316782903285072b10f21b574290d415422845160b6b88cdc50878a3532c724a54841c45923b52929e3b63f1b78876c9446c448692588d3e1eb7)
(k 8 5 14 0x2ba242fa14b69b0879845d46826f1376a1a5b42a7c508bf2561d48d8dd252626d0e10f35c44469e25f3c8127495f9e25b2432b2530d4290f1e2a13fadc5089b2b4a4d36b22351b3c5260839ebc449d0f56a36523c43c69a8d13d78c0c40ddaa19289bc9e0a0ed78878a161e5b2472b1e213d78c7e421430f1061e5361db5f49bc64b1b5b84151b1b20a5b08546a7c6489b82cf49588296d370d5fa448f8792d8446b64f3d93d23e88cd4f18d846d1a9315a49e22a167ad411af150886a64f61ec89a4c49a7a89a163620a99071428b1a4a4c415e2a195b1c5f8935a888a6e1e11b252fc163255f9eec6324bf24b0f0a08ee8d7688d2dc46afe9a918d8bf10e5fcac3b8915f88d2dd071b2189b2634f13628657371118985aca49bcae1a4441ee82b51daf19291c46e6244e521ec9b46e4b0f10d3c5062531b87adcfea9)))
(br 62
(br 136
(k 6 5 8 0x2a4971162a4addcd2ec915257e724155da483da7e6e26f7338afc26c4fd574dca66e2b6b78fc345166211a4fa6e6f13)
(br 100
(k 7 5 11 0x21c4c60a24441d5c359361b0307f4883cd24ba22633438873da148688d1167b899dc16f03488390f7133b835cac8da06830f71342a6416ce2252714689920a141a2a7f2b86c0c98842c86829c835c6c55a490528b0d389490911b4aa5726c7d6e970f647c5ba5c3d8871ed0b31829492dc5ba5d27282a48835256f1b12e214975bc7c3d93946c4e4213297256266062652f41153311168f87b44ce61aa1)
(k 8 5 13 0x9b2dc5bc343a89b0eaa95f9032a646224a90a981ca61a25ca111650aa41c4509d553415b89b16a3c9131f4fc142a606508a11434143844e92851070313654a84f61530521f5312211b81cac4bc7d521072b50d056e2fcf14e489a6a25d5a276725908b25d423c626894989713abf4fbb444e722a5390a99ba1f497e85092e8927286aa5da2d420e62a91522a56e224a995d260a0c5a49e4478fd1068fc356ea9a0891adc5950d829e29319e7719eb50b71dc89a4d5a5918289206107035baa6528d05f8289091a63c169228305819030b61d46b2fa5c16c25e527182c8e3e1298183896e3e63c144188925d430f868fd24678b1e2699)))
(br 72
(br 100
(k 7 5 10 0x49c1ee374d02a50b1ba6a345160625e3eed0b79ea8a24f3d8d8459d42de7abf8fc144ba4e47c3b542575b842e15450299357e1dd4f4d46c8412ebf8f88d05b4ba8426e46a5d7f1f13d5fc4e42fd26e1212da5d6e4f495a62a90755ba5d420832834595ade070d)
(k 8 5 12 0x11b26c9ea1e21b415fadca48da2a42a542575b8fd13da0a5254ade3e152571369f868930f7031522932b498bf1e63e10d819e432aa682b7044afe3e9f2ec144f8b62dd0647d2e081bc492a6aa13db3d12085a0c94495e220c509d682b754bb4909e220b492a276c95523f505086c16621e27f41692a91c84363e436063f4c5a49e4237250f1928f68567822cfe1fcea655baa6821e3130a982c34868a93c62629b131370d42d5c49c8290ab7568829138790543d6e7f54d244b89720a91ab43faa56f1f095c6d9e0974d94595c7c4193f82c34a6a8aa4c6d6f0394a3454a3e1ad0a153258191b4b8a921a46d06153254f425c8d1964afda4a161e46d1340c53c7c9aa6e89a3f2127a4a45a4859e93b4181c95e20ea85283030a2d06570d1260db3d4d84bd25fb1f31e0a99))
(br 77
(k 8 5 12 0x2648293241499105889fcf621f11589e43a82f9ec879d4589393acc53a2c4932d8870ed36a6516a10993c88685d988869e53e5b42843d6279458a12142b9d4388573687ea1f5907986d0ceab14badc548a94284289f3ccc62224c3da1449c0dda0933ca75620573aa843685f3aac52e1d40ba3aa156e2d476a74165828549d041750a1e56a9f0ea1d4479e53ab12dafc8791f1d28524d7e24c49a75da2223f46d4986d42afc444850a6a2a4d7e9d8d843526b7274b58184d0594450f2694342add2e1ac99111879341fa4f4286d2141b4ae9950b3d1629e8b1d2444713ca4c1d5d20b275105a49e49a43c990ea97928e92724b8c125ef74538d0c1e33149b3cb68d)
(k 7 5 12 0x469423250a54a4647d2f6340c5085261f2554885639ec1923c944a94b88d04390c151f1327b1faa9428b53c4436822b81e56e4d58c146b4997b50835a46a909786847d2e6d82ade072b23e919238981de27230854455250cded610550cdcb5c8e568b)))))
(br 118
(br 84
(br 52
(k 8 5 13 0x4de264dc95bc69211a67afe528684791d3720c47afcaba92ada36322b73f15b3711341cac7888f2fef64fcb5cdd2bb6d2487895afe830d11e4592f16ea8cac8b46c66ca8523e2569bafc838cb149f849b3e6e17e9bc0e5219e50c6c33e072917e5394d29b0314ea1b6c865623497a6f210ad9ba82176a2a18c826e6f218f87f31c97845dae6f212431f27e10c45d4e432ba4c144ae9221f491363dd5d7e2572320d263c48fc6478a2d2b23f1b5bcd44ac41d0d4946a4222ca18788d9fc8da3e551418d8d61b506857882391b14f8d91de291c0c9584d45d2446cf64ad37568a495d16a16784dc0c159a1d26b70f08d1ee822f75b137132868e1ee6e234388874995c857f25)
(k 8 5 14 0x2844b9036383dc16432b0973a90a8b142484164fe1ae0622cee8d8298a29c3d97487a466b0269ad9ea1428829c4c50899ed9e85ac90441841b1d1a4b80ef2548d1a24a90c0d06c73d8c747c1d46b9094f63c0e5643c4290346b3d165515a0a27b429160cf3da14975fa6ca698a23e8d9350a1415bc0d061d52e1d48fcd41ec7898d0a0f6573a916cf5084a6324ad194e431e1b41b2a1450440e529bd461b051162a32b49937aba3f350a3c86ca47c87d967246c50a0631d0acf041c6cdab7a08850229b6574107b2b916a107b22d1b828a0b1e4703a8c951a911358981ad17131363dafc22ce226c7b5f88b41d250a237052ca25c8382c8442841cad3713794d460b0d8182ba2c6b0992191a2342de6b394bafe3e23217513a8b3c47e6a15e560ae6b4badd427d))
(br 78
(k 7 5 11 0x10f3c443672789c42feae242718fcd44f93247e72fd25e4b85fd5d0a24c5fa64972a76f90957016e6a7babb3de22fc4b91f789de73190a2ca51a878938c88d9ca0604c96cfa594cb192861ed4246d27257890324a4963281a358e910ae21ee90e92f87b1dc9e9346887a1443d0a2b241a0c85420e2b10852f87d1c6f628b2516224d1b218193c3e91314243d1342b3e823a44e503255896d7e9b)
(br 96
(k 7 5 10 0x94a869b26b1b0a0a631f1332b4b85f13181a248189147ce32946c145150a5153112f298fbc44988790321e569946b1c498770d27b4c89326449a3418a573e96d362432b20a47c65359368d1214d828682b72644c8d68d959f52e47c35cac7b12624c9935862a64f67d1135ba1e236422dc46c860643d2e1e29f2da6d0abf)
(k 8 5 13 0x10a3ec7c4c97b19092c86332b10a9b0ad4f50a4d44d57a852463208d45c4e7e0d216d228d22434869a289b4483497cd68511a4d4ca2373d4288d2163248d4e3eb70496726d4c811a7b4cbc6061e26d07d7eac52621c6911958a9c0be835885f8c93c4b64f20c4ac9e465575897cf62dc8191653a344994f19232f1348c90459dc9a2c495c5cbe8d04b469170f43a650a56c4651b1b24c316561eca76483b8a735abe4709395917314f723468f148c6495f4164b1b145919e23160b2b41c0d22c7))))
(k 8 5 12 0x9d4f450d368d1371112e10b0325647d6d06648908c194a861e0ee759b83ac945f9292262fa861ecf132914e92b26c40d4ec95ac345889929aa9928f12a458c24544c94de3205b4dc8c548246368d4fc666b574282a563258189d17ea911b4fad622c511a21e21f0992a849192112392c269a8d21a38838d1448cd62c4db0992afd3a4d5820be2d9d49a89f2d9c56a10b21232a1adc12f239ab04224309125b4d83a84d984be854bad4d2bd))))
(br 132
(br 108
(k 8 5 13 0x8f25c12f0f136a15b84f92e33d370f889d4195265b88324d233a88f4bbe45096e143036389193aa112b47a5d36b10cf4ea2252c42adc42a5c2056ea17c8791194192e750ea43b1c939369d08ca0d1e43a1562fd08f1220b6693e51947a0d6ec50da23c949a55a2741031385911534fb2796ad412b41a3d621b5190814b64e07ba6a06327d5a89598eb762c1442a322049d8790321442a7d6a0fa87a3c43ea625b2511934a1426d1622f3534a1e7547a5d6ebd)
(k 8 5 12 0x4b4a10834de3296835a5b0d5a8f118e33d0b4916e4d8a48f163adcd32d62a345a8b518e8d6289693ac518a5ad1537111464b90a2572d26e1b58e8d628c516596a1e2750f3ac3536b112f4b85fd1492ad51e56c9a90242842d1d354696b2d0429436516a3b24a81a395b44c830f869254bca3c3c11e6d92c8c87c3449d1943d2392a84499023150b4286108530b1440a8a6d92afd3a50c9584098b1796842ad446a5e6a56d2b9197c62c4de2bd))
(br 137
(br 72
(br 118
(k 8 5 13 0x4da5c4599454854a2e1f0d042a85124d55225c47e6aa124820db34b22cca2149aaa592214a91419a8ae26a6541b663220c973643ea4a0ff5342aa65b1b026d2f3d90851c3d1f2869b9490b1fc57d2f3d9693f52c96a1e4ba6eca25c4ba142b4ca8ba288fcc441cb58a51d0d11a5052e9b1b23151a2b4ca8b92bc44e890a75422757a1192d894d1432cd546810394f7539ac6e5a12d2a71b9ac644d543296c85080d6994693ccb2d0e58c9425e925132dd2623fa84929253d85b4ca365a9d06924a1ec9e9d8c93520405527cd4f69d092875279ed3b196e89d07f4ec946150b66963246296f2d0d2314f650b941431b4a48da8e5a1ba696c99421e5a505b2814292d2829b9ba2841ed425796c6d52cf)
(br 94
(k 6 5 8 0x1de1b3924af90f98d88116c82b507f24d0a29af9127195abc41c5254d4ae24b19408815ab3c18b2d78878a6d2e26a0c23dcd449e4b1940b759ed9)
(br 114
(k 8 5 12 0x2b93b1926c4d8fd4b40a99fe36a97ed2446d262844e98e9325a31c9d4993e9654c659e26c63849e8b2115231d2719a48931268505b24d5b1996b3e528d1fa969b23743ba5a8d8d8d94e885c644b51a856388520cf10d21f52d46c3c42e322a442df40ae5b2ecb51acf94a649a85098435a16324d44b4ef0b9f8509a442878a2c1f4ef7da491b96a361e08d42d0a08da5a4e32c72165151a132c709963afa8d24f3d8c849c6dfb490224d285638a911a9329a17ea62a4ae7b8dcb59e1c47705738a4ca692e498938da342a490a9a25b199492636184a98692d29aa9789ed7ec9)
(k 8 5 12 0x1295bab496ad492827cd210a6943cd4519e2c996b14041d6c459fd6ef17c852e6af9204274f920506cf7e87ea658ad912e47c9d4693125c5ad5d1f7c91f0a087b9ac6e3e750ca274973a823cf50a2169d9a89d7ca4d3207b2368b1f11a1dcfd3da148faa5920a98ccac13319132f949a74216618c8a9a368ccd5321028526b1964cb452c40d9ca9328b2d6cea1d60215c46c7a75404858ea809194ea066a4e53d0b60ce49d06372511b3d8993b85be729d0ef1bad8811d41ed3a633fcd44da8649493a053b457cb659edd))))
(br 77
(br 95
(k 8 5 12 0x2744fca4990ea4296a46cf109f2da049d2d6ae9310a23620493273414ec95624948507b42a8d332d061428f110230a154609378c648c8accad21465e27d5aaf425d822655228444a14428854c5124d444b14aec112558875544aea98684cca44992e2644f9332942b05024444b4baa110246a144b4a992ac442897ac89721632bd08dae95d1c440a425ed21afa1632934e85ea5c5493b2505b60952c50fe274c29e834af52e12e4a5826913226653454089d164a292f3d132a398a15e2ed0a8ca5e210b314e8549a45088dc45527b1294ea359e2224a5e28525224e368d2524a494c36ba78ad53e0ea7f292968ea4452938a5c3191a4a4a13f87f49a7562e5)
(br 103
(k 8 5 12 0x12d162e50ad2766a275cad910e040c965a572d8ed0b71921abd21e316465741ddd28576cb53a8d12d12996cd55a54821e5f42c3421e5f2ac953a6c86ca6aa30ea4965a9d24a1f5250f6753faa40505b3352f9042049b96e835f4ea15da27c3687b3ec44549462a62257137889373b5530d12358890d95da1623dcdd2388a75caa11ca4a476a847287d2dac43e9292050a999687ca1a40a157a0b67f03ace4fe2827ca156e0ea7f9a89a9fcaf1b0aa3e8751255e8eb273f8bd0f94c8f98dc940f92dd15332942a05b24d4b11264d4b196c341fcee57548ed08d918f91fcb69310a8792626aa19edda1dc7f589251fb3525285409410da77102570ae1c672429fcead924626b194a48cc9c854093728c8576cb53add)
(k 7 5 13 0x91a3e5f0bd6e88d23e1f868ab97add8dc3c8698a225da1028521a4e66a2050abd6eb041da978f8ed3741ba4f42c3e3617c94c3d02d90c1468d9568971026ca2d7a25c6c942dd1f22852ead9285e9324c497282d942d4f2f93e2af2987b746c88e28aa7ca61e5052eed428ad11f10f0f51a358af1)))
(br 62
(br 114
(k 8 5 12 0xf10c195a5c9d04f127115aa7c4691b1427b54b240b71925b3f2f91b878f12370f94834a1c850be21e1e9964b1c968c74992d525321dc518ee3918e9321651a5a1dc932749e54a66321dc9321426632a11fa284fd8d92d86aa5921318cd2c8d93a86a148691b8ca5aa97685a9461dd528d13a1dd529901ee6f0b96c34549456c842a64234f6a996bb65228c9914b3d9294e6169d0f646d3a1ed52bf236c9126276160f213c75349953e4a52d1264ed2c43aa4f6b5216152754e83f9532d8693127c4e66a28d527b8da8622cf)
(br 118
(k 8 5 12 0xfd3044f9269d1b20ab2d0ab294eb3c374a13f86743c3fa845162236942bf6089ac64969456cb7496a844d519858932c4b6bf4ed2c96a8a1328326a6eb3e362370f16e22616bf86843c62afd3265608991328328495899a2995b213249cc44c89328c51e5650c86330b132258fd3db3d3a850276430ba384ca74aa28e8a2324c53ea362bc413d0d16e3d9111ee8ebf1428687b4eb3c1ed9e1432186d950a3c58a274a4d1c969518691f8dadc949fa1ac21e7b505431b96b3e6aa9152235265e8a12f4a8a5b35143190994ebf46087134d2cb63648b14b608991b34ba29943588f9ad8223f3554c3460a2217e5a878304a92497a329ac8b2835b8fc6d6e97)
(k 8 5 12 0x26506b71e2132b762828c9d3f953115acb421d321474f13acf13a13a7f42ac410acf4e8b296f4118f234cc3d06123429234c891a156f655092efd0205faa121abd2364061a434505431b8fb043f91b8787f50835c34a0c6e3ea99a899242bd09912e4cc6e3e2730d5eb044e432a8d623f532d9a2849a64f9132364d22f5f2464a69a417a6b4cd14931b13213d522f45e85f4c9ad470d4289908d1358dc7d32c104298d7a11a7caf4c2a30fe2152e1267b4fad44c83dc6e3e5a90aa904089638d15624d51f2153210b19132750fd51532f949a757e27454c343e4994ea4c8690d256f9127195aaf450932284c246c26602bd4284666a812653a055949848caf56a3240ca98d950a9954cb480859e729d132857e82f50aa32727e8fd4081c4f64b24c817ca7446d0a99a2b659edd)))
(br 99
(k 7 5 9 0x1254b61ea127e18aa39b92633cd72b0fe2d478b16463149691aa187a2c21ef92c4995088310a2666aa11064d4f9508f978c955a2658ad91626492626f0b1117e888cde16b110ac95089319e33e6f0b0c52c61e8b4c8f119e9ba1e85146429234456225a8564a8433c67cde1618b0f45a651ae5)
(k 8 5 12 0x22c87d2c18345a0bb42650a1f2972c434a8a76a65b247ca323e9960b7456945132c56c85090b42cb4429fac10659a8f99488fa1458a2e8ad96ea04285ba4b90f4294b094d2d0a8fb75821ba29edd3fd2c509170f0ed3a843ddadd42925530d0f9508375f2a13f821652ed6081651a929fd5206b43e3e27b743481ae1e6976aa4315256cab4a5a7e1533f9684b92c4bdae3e8d4587f364365434f27ec585bc43b4c232622374e5508e537458c8c445ca1332d6ec2c5093526b2d1bb0b32a1e7b428494c2dd08551ab410b9486542d02856ea64568f61da7526ead3f9253e43dbb4359da8142a85b21b250b752511ae52564b5ba0d32b1470b5092d87c35522171115b290699493788c342848ca172996b747c94210aa328652119232836e892be5430b40b656acf)))))
(br 147
(br 72
(br 103
(br 110
(k 8 5 12 0x918b55ebc44f5024c9926c81757ab51b2758085b28a08da2d05072b81c6492892a7b4f8c8a5a045aa8b37808d91b275235fa2346494546c652b12d64bf69a3666a52c928204b63947892a851621440b65fb4f13246a03377cc6c3e44c9029abc5062b2f11923e5e3651e22cf4b6ccd6623f44c902266c29d0f940c6e4a0ba9f22c5b42ebc5f227c3e4c6bd02d5f37996a04b210aa9469fc5e92d0ad2cc942865ab57c9a66f0b040a368a5088d88395d160608d56c0dca40d5226f351d4652b21e66a369528f0a19ad0a10b2551a05b305)
(k 7 5 13 0x96b144dd42203355e9fa16e9182d974a19c426a8cf2bd82b6452c27b0b9684ec9606f14c84192625a8cc8d3224c49bc50a2334f1654c60ef15bd0416e42a86164b49d1324b4b2d24fef183cd459e0729468838991332b85cb485c8446e0719126fd648d9282a5cac8194f36637190c9a98d9a582b6066cc6e325f1194a55a8327a41cd28d85b11aad508a16ccde0ae5))
(k 8 5 12 0x8dd3416e371778be478b148c91926d021192927962cb480cd5e2bd1028f942919530eaa9a3e32fd02e91e838d82b96c8314f2da6a85847a65071b0839b69af16290123e42de216c53c36a3cb71b929e44048c97d1e215e2975ec1413f0749464c658ae908f0ea23cb60eafd8da5c8391b8f94ef14c88fc64a08c2918fd28b298cc6c4f85ae6a7f4585063e506365f2be8d9fe064b616f14692b3c48d91b8cc0c16d2e29d4947c91c6636fd20e4ac1fe5b0741c2d92324a7c6c81850cf4d98dc6427c8f57c6ca5e3e48656324d92432b0d98dc66da7103aa7c6ca3e96a711b8c9030bad94792b42c8594e5d25246e328d3fa0e0ae5))
(k 8 5 13 0x62b042031b628a7d05232b5421412faf52903ec141d4bf455e9254b55a8f4bb6460820ab1a0c7d2e22c92a5c21542498d88d0fa25a8dc44d225a3ca34919d5629747b943655a1468d056be50ad96284b897a2a350b12f057292d314415194288c86980a152ed95ebc4859e24a50b4ac5191920aa32dd3cbe464f1040d8e46c14f8b11625b364415b23657a45c6cc16869747b744ad1e6ca020b64eb951a1254eaf43fa0ad91374660a22c4de227f2b8214eb114eb95422149a98a485cb0b15226e4de02856cc15e22474106cd16832b29a4d49e3668216f41a7bf46c8ea534919021d6bad97ec6478878a8c8e28c8b1527e88126a15ed6f9ae842be6527f1021b516699bc2c7285d5497a11e409fc1f45b5dd0224a813f88f0d68142af4518a1a050aa126e1f562a96cc15bacf))
(br 95
(k 8 5 13 0x2352d11a4c9e2235822148d4e97c234998d9e240cf154888a053b250b721a8d08a1e28942a849c90278855214be99519291e2c50f18b8a4a06565f07618a5742e1b376082da044285b33ceb6d08981919ada1737129286858a5d244c953aed0f1a49254e9111f43b5e2244be8513a93152b182750b418d82ba744ea14b67567834bc482a441d6562066992a36215e2a15b887888cde1a8510d3c60a914f8a0bf451c4488a6f2923c9588197d1b9b90f46e4b0d0931d59e9d468339d45f0ea8f0eaa90fe3c879508a124cbe1e449a06292864a9d58b944b872ac5522642832558a74b622e85a5a9d08dc35ca82b05260faa908f4e96c1f43ea3d3a0faa93495c829623a83ec14752ba640fa574e90560a4e061e4e51fc6122ef10f194876984528107967a74a91260c642d6ea31d4921e21ec82c2e56a340a650add)
(br 103
(k 8 5 13 0x3e4d90754e85bb1562e510d54c142744453a857684e66f111392733788c6c9c85b2374f25a95a1e5fad90f92888c6e6f0d72a846293906947a15da4b48c91986bb53a3a48c894c661a26a9d87d745361b3972a34185f206b96a0532728f92168f6c8858938dbe53a2dca110b22cead928c3e4931debe3e52d2ba742744ea35ca4f08f20546205421b225a817cd7d3a17c249acd94ca16ba0a39ec8dbe53b0f0f24b47ca854656451a5af93b53b0d9c8e506cbf66a2530d42a64486922a2a18693f08f42d46530554b7416f41119a1cd5ca27e9bca4469b2285cb356e89aa74c50a176b94265da26476b94be2a439637416ea161a12d4ac242d934a1e8b16f1b42b74c58592b12395b960af1)
(br 110
(k 7 5 11 0x21a7958b9472b041630f7294642d82610a6b0495a8e1a5346cbe6373918224dcaf10408ea96c35179f858b6421d42468a13adb61e9721614d278931d6831b06cd06375f040c365685cfcbe21a5b3653e16c8d93d1e4a427d5e1e85)
(k 8 5 12 0x42b9442874d75ca40c948191f051fa40c81ca44fc35da0ce7d2c427cfa5721e929030ea852fc35caa10ae57e3e74836c34e96092346412581c7e472923c1e45898a506be5fad894c3e4b0d72a3486a1e46c07e528dd263e40c82cad171174468a8690382cfc1d45892d6cab51e8d90520b2b0e582ca51ba4c7cbe2531f079348ae1e56215b0f6ca3c8192a5c5082448f27e2e24b4f8d89713f058fbb50a1a4215da40a44829f279628793b44f4f20db294c9dad925d5a47c749126d11e45cd2498a3508851426d28221e1ea31dc941a44150fa49e5ca4d0d23c91b1058f836b162e22ec52b75f8d96d8222f3f1231f4b87945c4b5221e6363162f4f5197d1af1))))))))))))
(br 103
(br 141
(br 110
(br 72
(br 124
(br 154
(k 7 5 12 0x12508f5fbfc2b6aab1cc470cdd2d0c9899133c66e28f37b78fd3e945969321fa2a9f4eaaf05d264478e626d32759889928e95a043f4ea399383b0febf09d2a89d3a9ec7e87598a72272a893d5a3989b648291349d1a2d48293c8d56a8497858dc2fd0a3c94636cc4e962fc1d5b3139c9e293)
(br 146
(k 8 5 12 0x514aaa574917ea29c33904e4eae12d87fa757f7113a58d46ab857bf493ce42d9035fa75fe214e14647f8ff7ea3270dbd2644cff465db4111324c4cde2ff08b4c8ad498953a1c43fede4725b1976885cc45ac31d8d03276cd344e4733a93944db202748e7b338d95fd8c98d55020af7ea727507ba18a1198995fa75fe63c508a14d91351d05db5f28682842b6626415430856cc4c8e4152b1265ea7249db313a5a6e2745ea8c4e8ffaba657f47)
(k 8 5 12 0x2a2185e26ccc43246198a4f2d11349d03569632af519887fc3c3a8854088515b4b49cc5fa15e29aad81b841a48b975273149e5ab51fe3f43a94ba8ad41263244b2fa88b5172af3a9b28598d54429fa2be330513a1029da5a4e2f41c4ae6111a365032707b9cc0c4be061c48d2064f0511938902655182aa7451a048caf51e0e2ed206ff24c81a4ea34c88d093abe5a6109922e8d98bb423e86284af2a893abe72ff0a3aba047ea6e2d4b65ea4d0b45)))
(br 154
(k 8 5 14 0x1c246aa4c91923847fc655a9311a3a83aa3c2728d91ab5fe2c67f9ed25708e124e8d1c246ab5422c6e117eff19c7f8ff8cab527491f64d8fdbb937939412843dbb6272d105257152331351af41d5924644b63249cbd5a1e4a55191551489af449456c64b6ed27256e4aa59053f5f62a44b4b32f9bb8435a261d5fac93dabc8a8b1bf5c22fc9cc65fe45519137313fc466832524a7fbc48ca6216dfe3fc7ed064b49498fd26e22e87150ea8c8ff4662b4924e117430712f9f62aa31fa1c4f7250f68c89b9887b262ed21e1edff19c0bc55e4949ba263c438a2d5f155e88ab85272831396a648ca7210b8ca94768399d5fa999881ccea28337728b1cdd02fd07323e6e2c737a8c164e296554c454d0456c6626d9)
(br 130
(k 8 5 11 0xd92a44991afd12ba48d9b8842e2a495fb499ea14a4a322b456a4c958c9a49ee2a524649c43d95b1981893069a4b250a10a932357345151548545931507b56aa55e06d9eaa490cac8aa7b198183dabc568a8cbe8b031cc2ea0228f37494a794224d5a1ec91d6e4a6da8aa692e122a40464d450a40c80a1481cad5e52446c05ca40440e333d24a95d04b983dc96075108aa14d24f480aa2854692b29ea8c94f74954bfca899228b19119a2cad7a13d8cb942148d54d460649464a141012bc668aa50b9429d45dd533f901429a55e28325282509d41cd461747547a944793651a05b327)
(br 118
(k 8 5 12 0xaacc44b5521464b626a9528236be8508d42c0c38442b255e1ec42b260739a2c8470898d0db222f69127215489c887c4cffa8d1c3fe1e70c5cf61317fd5c1327791c0d1a2a41ec926ca14ff0a32a4da2a55e11cffa18d911b39226a3afc0e8325147898a0c4cff9583668f131399ea56ff52c649c903239432f45b8b9250655791e7f3847d926a9a091709b5c973285c32b978b9096a65c32b25b130c957856d7e8731272132af4e6629592b4b6261475f0759c851ce6825ba7c66a715)
(br 112
(k 8 5 12 0x24e9e857e4aaf9c822c7ba1abca4a4e8aff0773265b0b2424e67a9689eab56a0559cd7c47c8e8b0327215481ce67a24f5306b2fcbe5a40c49a32ad081a964e49d5b2d5a88d0714ca948cad68b0103da4d521568a2a4af82a5ff41b1d264afd1925789c9030347885c0d464952b137859398b8af97974479d4f6257531258bd042d2a8d4c39a27712ecb4b98754bc7b8b8754bc19516117733ac66a6af09185b4e8eb3da083dcae5e85c0d3315)
(br 100
(k 7 5 12 0x10b0af9ea5a1273d7288d11a9907b57bfe8b191ca44c89c850a44d261941ac7b9ea14aa9d55efd0bd57857d0c58e93379385ea648f057cc50a6913215e852648f3ad04549038c8991335315285989edfe4e493cc417f4398d062e4ac3f68a988fe5e0bd4cbfd270a32e8754c8a7dc4a8952991421d6935f42cc61715)
(br 94
(k 6 5 9 0x5064f2d06c94396939aac8e4e7fc04534a0d164628a692d5ff1922654d397f92745c931378c88cd0d3793c8e8315)
(k 8 5 13 0x4e5ff010ff8c87fc050b45081d15fe85846cc52308ca353aff78c9413aff4b5e23fe02e5054cc4a1a4f1711aff0d998c2de244c48d529cbfe0224e2b68b030a29a4a9ab55e23606ff42e32a50da49d035f927202ff2d90b20678bfc85a764a49451ac7153292324aff7288acc47e9038c92598c8c5f88cc9465206e52b8bf214928478aaa432c64d2ffbe9191fa44c34bfe02852462a527275fe8cc94275017fb969a15e91ce4e51ff0115b24f1792849bfdcafd14f5ccaf7f9fa858bf0713d8694dc5d0b126348b7abe4f23a190b1fee539c54ea1232069393aff92bc42473914791d14e58190b51c641fe734287fd1533010991caa97f927152395322a50affa4bf51a1319690b4e8a1c5d0b49db2f109ea65ca11f278b89955dff0113149e064ac697fa1615f0342d46394d947c654b41))))))))
(br 87
(br 76
(k 8 5 14 0x3b48c97a49ab4c91b227487bf4fa073879f5461f50f7889d0faf11b25443dcc5fa4657aad089d45fac9262516564651304539d16a60f73197c3ccb35035aa4fa21e3290f3baa516a50a943d16384a58e17cab42a5db0f3dc942a4709b4f615329458369f41eefae10dabd8082a4d29897a7b1fa2e7318ccbd5a1c4a926e969527b1fe256e11fa195c345a9a5e7964c540f6ff0be9380863c54ab83bbfd8f010a580a2ac925a948769ee4b0f54891a9b010239ae8ac97ea14238b99282d9c416d267cb853a505312633526a716c8a08f970c942d8928789d43e4b357e870c5d3526a708ed262e1c6871116e1b9d4c17270b1e721a4fd4284dae46494f4596353d26e136d04808851fa930f29bb9cbe2a75)
(k 8 5 14 0x9d13a32552930e10fa19526c95493a7b10f19270936a113944dda9d3d88b52a8c7c9c21f6571fe7c9e4f63b43b5524526a495f23e5c227298d4e86754e82f9c4548ca13c5a97dc27ca74349190f634c84ca1f2454e9fc3642d6324c62a61329391b27ccc47cb853a7549ab4202125a4aa61eff06956a4c349215c9d60a0349fd26ad0b21455b390aa3491387926a9768ff4e45143aae65e43c4065f4921e56ca4d2472022c8ed3da8c2b4ca22a755ca4d7a2b493cbd4124e5924e24f2f1a55b291394161e24aff404b2a95287b4c43b65aa1172b9a4c282a51a4d60ca98a8ca13d85194134c54e3431165293119526a90549a5172714651453e5eb949bf5922d40a2ff56a6c4ebf43e8c9a2a4e0d2ad4daf456a627e9421fc43dff313f53a75226988f63c66e2b53615b377ea4df285))
(br 82
(br 66
(k 8 5 14 0x4346c896aa592272ffa6c043c454c05fe29aa950c78c9e2e4f5218282a4d99ea5b0122e82a272110d8b9fe64895b65db31a99a4202ff14690c0cb25c8808595481ddfe5976c0e72405928d2e253e0a206ed1db0d98880c164f2f105436a2908c998c2c7290b78901bc8b52a278a7b2b5c845bb476a0a4167a6721a4eb942d503939ff0154876c949690496a432310d63a867225b016484aca981bb44ae27210b79593793c149ea27016cd04809da173052bf13339920b2d94c52797847aa49799ca1a5ead16a26e1f0124e6cbc48a1e272a023c55d202e57fd5d1a1525f0be6b0d94968623c7f93d2554a4c2390f988550e672b66264148bc064e671fe9681ce26ed6cab4d24c61729)
(k 8 5 13 0x85c0c48d0b33c9c569193092d9c8949f498c0d46206a31412d8d250491ce6068f20293a6516e5119728e14c8a31321f6726726a4a52f8c9330f9685d5cb191235892797925464f1a09457fce47282dcbca0c8e72a314624b272d93970a5e85a66069d23220693c65ca117430672c903514e31980893af485c0c49d7b2951ad4404ee394c93f8ce1dc3bb1d321cb311cb4f24c282c998a4e6920249d4f45adca311e43ce64bd012270f3ba665a24c5714193c045a9fe1e32398b943c6462c51612339b2489b951aa30e60be8f139339dd8e1ac8b51a6606a91f64ccea4ad0b5156e4d49784cd052f4984caa6470308b588f194c3c4c95b0b9887f0812a54624d5b19152a383fab44cd1ea628e82ed8990b40428e569b04cc05468110b5693a7f0adb9a6e4c90178a3e4ed9))
(br 112
(br 90
(k 6 5 9 0x56901459744ae06ff22a7ca06206f95086125e91c0e0223d5a81119818ad28e8ac0d3a509d44051e5244c52d81be430a4a3fcea0b7037c9a55a93)
(k 8 5 13 0x454325578aa848081f5274b1fe4d895bb4a1ab8a7a3c34a4ca79ee0625622cb964d3d1396c54da325353ca644ac3cc54fa4ac33c544dd233b62a6d4c95a1627915a2b51b0511e17c2d8e622cbe6d4cc560602ccac45b24db1550a8c56a824f52b818930939eb242352701073369fa90ab6922b482a8432a4e6a0a33d91699093898bf24c4be0649a6656671132e889a66064984cc0cfb0114147869498a08c798c0ccac98a89911aa10da195329322a0ca1a5327b22e56671424a4d23fc9985828c7f2ba8491923b8d251aad92aa41273512fb9c55321ec7da263e6933514248cae4c8ed3d927159c84991981994a10f92263d9dc51a065a3e54244d27355683ca327ca4c8c8937ed24819374c92f24e562261ee87039cc54ea9d))
(br 92
(k 7 5 11 0x815b86ca430542849c544560a7caae850be49d39478a094149c150ad93aa6c4587fa148299d261fa853fd0346aa4918453e526094bfe1e851f3034691950476c54ff49c3fd62282d976ce47ca14ea9d0114a09d67222d299588b64c54da1ff0f26c46a2c22c9ca6e2a7522624a2b1f27f96e9e4d9fa93428711413891949cac428919db451db253bc3c459da11b039c9d53a99)
(br 127
(br 52
(k 7 5 10 0xb12848a92910a5b91b4980a641494a536854c856a160a19256a8411c45c8cda2dc7542a662ac729a05f5ce028582876905aec3cad928a6abb2910f9ec0442a829484708d42c3e0305729274c4938c99891d238aaa47c854a4d0ab5)
(k 8 5 12 0x80a348540c11aad98894c1456993312521ecaa2b4c998d5d0a1b422b3164d5e06a9099728b12055a0f998c3c50472ca45694587be66349429254e45b55c589cb4581a7440532428995090109cbe692850a21da6d499291f3450eb311ca1ee035742a64728751330b8aa858e22b293e4515f2850b10b18a8a2ad948ad8cd5c3951e2049a9173bac43abe55a4a449a8af942d253a43c20a8580e2472d04b116255093569633154a6c408e5549494981cb1550b1c82aa56e2d47c9ca4e6329d2a51e1f2548a1216a92eadc3e53a9315243dda2d49d7c882a85927b428ed1da251ca790774da142330f8583b62b0338a748090f8c92921f310f6406b7494291581aa5327d))
(br 77
(k 8 5 12 0x454992468507d2662a4bc993e50abd12942aa47c961081a0a14a982b645090d504504697cc9421543052561fedb356c9d46c8fe1f3372b9354de162dca195e46ad123a088d9492342c94952b196885cd5055087515a47ac442c406832342a65b2e5092c644565a4e9b2b15683dac458b65ca2b52d26a4d4ea08cc94f74703a91cab35bb885a0b65da1fc5150a0d3250f335568a08d3250f650c93266db353ab65f31313a365624c87ca3c769f285115272f9a487ca15421e49c8ed8aa1532c7076a154248c91add620e68b093baa1532d93a88c885c56921ecb7c65b3350d99a89a95c9ad7e2b2913a26b136c91597bb43c8a1519354e8399e4399da499d5b213b2b1fa518d20f34d968733b4936c9ed0af9569195040ead97eac4428d258ca5cb31)
(k 6 5 9 0x115146b516e5093a2dd2628ca94ccb449b64405b22050f4e899284933250a9a881a7442a4d6af910a4c90f518366332b15396c3d3a1433545552ed))))))))
(br 114
(br 70
(br 137
(k 6 5 9 0x99143199abb4989214947eb2442cd61eff101a58938c9251535d1522a4b13d9de1e2b4852965ad7c74849994da2a553a497c2fea70f9694710a3d8bfa4d7ca3a96af97c50c938cc960729)
(br 127
(br 164
(k 8 5 14 0xa097efd1fa48c7ec3c2b6aea797ca086945a4e62e920a2c53911654c157e5050587cac2a6622a5622a5c20c21de6224dfa43d8e23c38a4cb69d0e9389234c89950a2d362633524298ac474890a8b0f4ca2c91962a940ce62de2866ae92a42a61e991524d4a92861f0b1521ae54c3d3341488ad10f39a4e505e248ca145a6cd32527248cad4884d5489b49c04a785b202368c24f2024dad83f6b70f15228ba44cc04e6257351d3256b8fd26a6bcac4c953012096d1e450d047e83ca743faa5d27313a1cd5215341152bf7eb5e62152858c9269d4a689992b1443c7b5486d4960729133014882fe57214142a4c5a08f194c94908ad94c04d285)
(k 7 5 11 0x21ea0c941c57e9482827f74a14506b6215ae5f988f11d2245521fde33524648eba48d52136770ef2378a4c4c4988d341748a91a450e6b2328ea1c3eb22b3232fc5fd7652859287892591d0ca094394a1603570a9428e294a62282850afd0e522bf2928731a68ab90ca7929264d375a0bc64b03))
(br 107
(k 8 5 14 0x858466169d4d84ec3d625d17e43c83c653a20b6b11987c2ce678cd44e92f13b07123014c885c95d24bc489cd5b2320a808ed929d24a492bb49489295c929ce47011464597d3218443e332956876bf458a164d5fa73129569fcb50e64042bbb44064617dda734c8f6910f63c480c3d328b3b87b0ae17ce6225e2a320a308749cd6294ab4b72d056c2c56d244c9351d49d8597e3221e772444c8a9274ef2315234a5a504a0c8e1eed9289182a843f88ba385726525b58a5974f628494ab60a0a58cd2e161d4548809ad229914a58ab492962a391c0c1499ac961e1d5010d34982854d0413b57acc2c26874a764af1091a4c145064a40c96c3c209254ca44e7019193507f24a22cbe9d24a7354d05314e5da85)
(br 112
(k 8 5 13 0x52422c73a4c8452c891ce93052062b2ad1c5791122a48949d260b2b0a3458979ee722855a1752d15aa19b84cc8c4ea8462a6f2d15b0515a10ba7d2e922b44e6461d51e59adc0cbe2745d105a4a4c219292744e9dd16274eb0338c6481845a64a305f45ac448848a665a9b918ad147035290326c7514a174d21eca0c8e064997d1e1232309191a2c528913b83ba65172d0a924454946b191c0ce701099afa5226e4624e693b49ca9223c174591dac724532771a53723968ed508a94a42f8914dc8d2725)
(k 7 5 11 0x123206731199590314281bb6b65f25e2864737085349fa9a949949295045264a5065ae92661d251ac65afd91a6c7e84c95c48d3345132fd9684c95d422147ed253a28a0da9cc0682224a995cb42153a464e24650b48eb650c22c85aac8e030352907171a494181c64fd0fd4b68301085a492d7e8a192c2c216068ca030523208f4380ca52327)))))
(br 82
(br 80
(k 8 5 12 0x4449eb5c4dadc2b98e42c81ddd0f0ae7748ab40ae6d45a647fa2a86927272ff9584936662850493c50a21ead24231c3f9444d98e0a859584452744a161a2446c9fc5067a86a2dd221e7f1d240c7756a4407e6d4ca2c42dfe1927f21e639587fc85119892786a14bf5b06cc2cfe42c859dd2207717cda8b4c88b1f422335b586d146167f3c4505362b66b310fe22ca22867f319e32742cdc4c8d9769fe52c4dcfeb12d62313)
(br 90
(k 7 5 9 0x2060be85974166066d26e2c93716662694581ad525922278cd512a321a1527d2486140c5063311366b649c85b6485927a0c466e0c27d12b938a93fc819b3279e97493a1b11808a91fe939d42f94b9790d85c0ce28f)
(k 8 5 12 0x1a501262b725227dae7fcd47fa4c948adcc480c9e830324646444a6c4e66a856b880a3c94a2e4f2d2424853a98a5206990ba4a09299ec05fe4f4e10fe3fce36d10b01498a5c647fa465f2335b27a49e470121a0e3414eac6061244a6a61a449e035339adc24f0147aa446522448d2112e14f86d1f469a0a8cac8809a64e4c493c06462a71394a165a13639a2486a3c202694287d47d047088aa1531a0a8caa824e97194f8ff13723a0a7622bf27a4f5fe3fc8c90b86c0c8585b2167a0db0d588892149b2d12d8c84596e1b11ad8978b142e4f2d29a4e4a91172786c466e264448934c90b2925303093a69624fc4626c9)))
(br 112
(br 80
(k 8 5 13 0x136324be4be92b70f64bcb1a4ab42b6930713a274759c849a755a0ed3dab66e24ead1320fa3aa65930b28e26493918ae264ea1ec934ec0cbe15a4e87b1d67296cd6271926a988368faa39ba2625b352261da7b9baa6c2256b71233687d3186d26a7d3da8e7242c45cbcb9a5b2b07d51cdc1f547134cc544b4f6568498f69d09f4dcdc0eb5d768930f2564b69b9ed3a5f8c8548fe44cb49f1314b42d69735afa6e7b89c44858b73a8a088b2dc91a8e726d8a90722d1516e56aa5db25)
(k 8 5 12 0x1031fa3eaa44454612791cb52216e69588692267b1353d89ca635f889d552bf0735191307bb0c0c898fa1ed269f4888b0889ee269312222269479f5524ad132ba28c9f89c4495a321228acb43dcacbe4e52d89c0c2a4ea4f4fd454e217c32c4cf6934cb2442c80c451623c819034451f194e82b96c2fdfea907d54a3ca58ff818771073fc0d5291016d3744cbf4b88848a1644d3188c66069d3d844d932d05f49d1f114f90117c548fa8f29654877819031dcfa4cc4a6a699c4cbe7b03d94b48c4c52452472ad8997cc21e49193a7c16e960bf4b548a5c4c3b924a990520b4b9592d52c93a225b8997c4a52325569a526b5))
(br 72
(k 8 5 12 0x2328092f4993e214ad15b011429f348548718cc0c3f68250b64ea1b4ad103569742ea7c21542756b9410a9a08ad38c0c5b89ed4c509f55256d2456c05ff052263fc89cd4e640c26cf3232469492324cf2405292d92342e072724a3c95b2d8a193a2dc9606ff78a644b532256997f8d720624e4aff2d86c8ea4dca3857a0a6c9b90f6ccd456a6e2b47520f5992c64f6d710f95889085a0aa64aff26e908a32b43dd1e331350bb44167a4c94d266061ec3a8f685508a17491940c42eee214e627c9b2d12b8a9154667a41d152332942e5a42dfb491422853e2852d85cde4e465032062635f42bfc8788524c0fa998c893549ec0ccbe2aa7e5a50d4d81ca626c9)
(br 77
(k 8 5 12 0x274919fe99157485fe44e6a13b21246d913191cb562515010ea3d8b13bb5c2e8755484d1d53a2b5633188887bfc93cb5e23f48790f95bfc27cfa23c9f34ab40f7118687fc546cc9cda56ac60a7922615439c8c1a60a1a47ec4caa90d34cc6220c50fa3f9d62331a09ed520ae8f10d4297c8c9c53a082c9e46692a43487f0d2a93a9234ec4489a460f7058692948cda48c4795d3ad958afc49e4624c7d7f8ad1f66a2745bc9c2b47b4ebfc0da9d45c8d620b18aa8c7f93e49962ad18e86a160a2dd0d16e519f430a2aad113455461159b95d5a0da3f95c369ed3ab10ff2f83da8e2699131868216859bc358e49c7b21a89a153a7588889d1c4453b4b12635d131194ed2cf77710a9f1525b87b518364ea9d42d05daa1)
(br 107
(k 7 5 13 0x10344488a24ad2329b912297032247fa14889126982869020a15b335465daa10d90ff1950a740cd7e2927d879da4e88509d429dc4489d429ed42751da2751227476a850a9f1fe2fc8228c989470f0e224a38c8d3abf04c4927f889fea1429352a512b12161dc0faa980c8e82214a32168b2ba3f50a7b888548bf2d092d0e52246a3a0c0c2026b428a97f9e5e23b4a31352aa2d4299)
(k 8 5 12 0x52c1fd2624d432d0935a94235a7c548935a8a964885112a9509ec4d4214fe54c4542ed030a7c38a06549ed6a27c54a6593292062dc7720311878b1262878fe325057ea14458c943e631140d52216589dca1c444cbc4222e90a940e4a8f1527ea1562bf4e88187b1d6022fc7b47aa4444ea9d1da56a4c1ed0a10b412830316e21553492f91189a847890f898f180a64fa24c3d8ad31d263a516a10b790a2222d4278a644456e1fd1e4c84f22c8896a3c48f3f91c45c3eee588f14446488b5fd5c24abf17d170f1267f42aa4d2ff)))))))
(br 90
(br 112
(br 73
(br 86
(k 8 5 11 0x29351101a48fa491f30309ad26a6a92223e66f272ae0fe7d9a89bcd4c2938910be8d5483f9f48293544e9753a48a4d2c55e97357cbf44d63244d014441763335ae864bf444cbf1911b01a582527f8988d80ddc53cafa5be6060bf4f0feacc4d523e42c9017c91334a4482a024d43fabdf32b93cb44ae9611b293f52d12d1fe8d0a3d76526930a4f19bb8a4d44a4a5240475578d2612928cc9d3e14780c9df325)
(k 8 5 11 0x454ca9124a489712fa7c2e34b4fbe4a0a6a53e0a46454d8c5fa9627ebf4992854c94a59534924a0fb4ba48af17ee29f29e7d8539ba26c9405fa4648acdd630be3c8fac9057dde5a2a66f01889ec4f99249c49d3ea59b86727c27e2b5107d4fbe4819118a9d57211ac927c82a94889376488124f494fc642069a20a8d368f915305a4cacbe3f446a2a26f279683fc9dfa3f6b2350a5368ba152fd46cf44693e7d80836aa42a51a3aae44f854c051a2326d96a964a8f))
(br 61
(k 8 5 12 0x9d26f6f0919bc943e66a1764b4b2024d6961029d1fa50cba919bc54859f2548174f99acdc4ac912ec962aa113a24a914655a4f4f950848d2c8c8ad5bcf957cd4c24049aa85534905f3f6e22bcf99582b55f2f15b2980892d3d138a8d74043e6566bcd44793a57d2c51c5422a6995a02a92e89796c7ecd44891f4b2a489c55932d064cbc2b51e4be972b8286ba7464a5f5f1012051f4b8a8fb35ca5ddc2fc4c7ca566bd3c829af591f22171913af95682455b4b4be02810809651656b265b031633e83e87d3f4be61a59018a81e6968aa7d3a0ad8197d1e1292faa44d5425fb5c54c051711)
(br 71
(k 7 5 11 0xa6d744054a1f93f5325664d3c64c5409f488f99bc96e248d378091728262daca49712fe021b5735395c9c2055a27d4f2a692771728095d49d153aa1617d1549d3f111012c95a3fca0a5b010b283a454a3fc38c043bab51a2568c95b052468c82fd2d234ec54eb03)
(k 8 5 13 0x9f22e9a4553aaf40c35c80c4516102d74e893cb442d03114f82bdae9d10726b371029a9359bc555e206229f38bf43e53e22a9689195e06591ae809f5164950309296e5a27b254dc92a8427cb72d93a072b1233e6023e64a142d74e8bf25a4b6a65b4fc55023e4a919212b8292b9695cb30346a8c3a83b92b96c647e83fcae5af914944cb616c7e85ba59944de4a4065b2b3084de5a4050520b07a996e4e9f4085b0b6af0b6464d60d66916e5b270b64b5f30325a9a90b25af9819dd2215c16d029f29613f2b93851ca9cae4e81349050b64b5f281819fc408ff549dd1aad))))
(br 108
(br 82
(k 7 5 10 0x204939012028b54cb493881b5d1608ba0c0454cad13051ae4e90524f01449033c47891793d8d03252324be0603e8eb0519cae9e4466226f0526e4dd2b40a7c20e9bd360a7517a0da5d9e91196c044086d1d4661d53e1029f8ba172593a3c898d727c91c064a2574f1074f9434f6024949ea4b015e87516c3a87f2dd2c369e2690a131a7e57271024f87f1e29f318a09415457b2585b5e0a85)
(k 8 5 12 0x7b24ef90ad88cb47c89abe662216f9414969139ac444e9c4444f92231949ab69613ea378840a7c205f248e024dc48d37a0a053ea31f2104ea2221a5f27f49ab64eaf017ceaa924f2d88810d95a4e8549aa49383ac9d1e9f82ae410d42a7d7a0f6a324e9f1532d88903224851599e91925e7b86881a2cfa810fa5150a3a945085319f4f6a108c9c6563c4f61a4f10b67105b1a5027f42a7e0a21a2ea22852f4569d44350a21a9f20a86a8eb28110aa58206b305789ee6ad7))
(k 7 5 10 0x26a9f14a1dd1b250a5a084d6da9fa4c142c6a8a34b6293254fc8c4c692545352364a21e4f9c48d829ec50840d0331206a592844d843e89b9f66b4907d40a843da4a24b4193c0e0a27c35943352248d91a8c27c818a94c6928d92822d1aa9455fe5048b2849391b03151348890d27f3d8b69fd3e544b946d260a85)))
(br 108
(br 82
(k 8 5 14 0x2e52d76a0b1922682cd4202b793a6a2dc9585f465221368f24a854fcc426d0ad77682a72d08f428ce1a4fb41808630bf772022fadd224b5074953f270fa205365044ddda9f42b5e0a125829357d8b9a9a1e6724a495da911324d49b9fe0ad732bc41224d88bcbd5340cfead26449424553a5c4cfeb71f65062613e6b9fcf1908d7136811ae4da7e4a8576895833cb46d929fc0b618d369f7686d9e84bcdb3d93a160aa1)
(br 130
(k 7 5 12 0x91122b935c1957207b51827d22f126e929fc40a6d0aa16bbb412271a58912dc4d87948d3d720b5afd36591022829b428f95fc0424e6e28288ae4f21cd7e9f12d9592d9b9075b8b91f3371f28cbf43e6562de32713c87d27a39a326924a811023e4d29b05b3892334923229269f5fa464e28e7b102494f6850e65bc889ec389cd0a9f0e2544226967b0e2854f9e5aebd)
(br 118
(k 8 5 12 0x2b452ea65066a910fda28ad0ad8cd2e6aaf14514baacbdfab902644ca449b9aa74859884d53e21f353da75ae2645bae426a714e887cd532d732bc410aad10a9f2332f86852d5a264eb3507f5694b3ac9492a0f4557840ca43ec342b69640cea26d3742d14a09f21194ecacad1214ec3d3621f2916e4ea1f4140cf948c941ec594e8853e55a21418d0a5b0ad214827f3a8a3932ad1524c9d55e2dc5b9943b8f69d2148c83da4b195b90a7548cd626464494fe4511997ab62829aa464a7b41c408ee4d61e21442a068243c92a6a4b6967f048cd697193dc4daea1)
(br 94
(k 7 5 11 0x2469d4d49a919a5888d1442bf57212675898a98a591949ab68aaf1fab932bec444734f923496021cd0b24a49603410e69d1417ca167f3a8b1c95192825062f0127295a4af94880f6733a8fb110f64889192be6264944de1a8112b92ca480885a150392c8c2651627c4dcdc42e6efd42c442a90b4587b4293e3f53a0f6650ee9d0553d90d85a2d3248cd5aebf22e4b5290af86cd64ef1)
(k 8 5 12 0x35c25a9bd649b5fa2eb113e26c653a885a6d7f1110f31d5e2850f4dbe4216bf17e85904ea4c47c8f29f054bed3275579af3526a44489cd4e644c445454d4e6750919aa22657d8b1be4498a949cea9b0e687a231308790f98a2e6ad75f8b935c89cd448d0f4ca265c8b91329132bec8b88bc968242c9b35e6a10f999329b0506b7354cb5e2258afd0afd1f2445ae4341d4ff139a93509ac4c54abceb1103ad162215354abc58c4e6afd7d89b15f3526a8792726aaf9b81ecfe5666f3589be42be6a17527048c2e6a126579d64f377cc9542ad)))))
(br 118
(br 70
(br 129
(k 7 5 11 0x9ca95fe8510aa30b91259cc8cea9d0568ad95c15c2246ad4adfe242fb1932d89aa49885b9584289dac96c78db470becbe3eca2ca5053fce22dc63a6572252f148c5b8afc8d32b90a1d7d5210b4178856a727791bfe4a28a90bec3250a94cb62691)
(br 150
(k 8 5 10 0x48c9298b171179ca4aa51527e92b82848b1ca9268fd153059b81275995aa4fd92b84265220db2b12b1de9622c5b92a653a1517d96e48d3d52b91fa4f9053f5352fa4a2e4fd2329aa8b0f4e828e83254d4878fd9ba4a3f69e8554b5c2fa6a3a43a54335308c902f96d935f0a17486920592204999aa530f428a11ae8928c8514a27d0b2928257e1e21543354e8a510f95c943249d42ca4508553b87710a73488a13ecd55313)
(k 7 5 11 0x9ec15aef113142885a2a745687f2b4857f9aea91ae0992f87f92b5de2147353a47f83fa62f16bc953a10f908919abfc1fe9bc666a3c64ad754848a6c5c88f4d8b92c82d97d3e119aabf45543d93dfb4b3c5229d086495c224725246ad7faa5261332321a2b66efb21af11e29492174a944d47ed0e464f61e15b231e217c2b4e67754c3e4aff099495e23c4e94e93726f0d2a21fb073c6832554b5d0b57)))
(br 80
(br 84
(k 7 5 10 0x1357d856c15159597c454ea4455a22305283153dcdc8a9379595b250a3935adc6487cacbe55c215234121e43d5a6992bfc4e8e91d84297cee2bc771fd36d70fe1f44a65a913d8ad1d53a0d7532961dca397e1e7b095a1e7b3e87d10f3e9ed0b2d9a8c90913e8d7246c20f69142d062a21443cf74140c4ecb64b13)
(br 78
(k 8 5 12 0xa31f4ff0a5924f624a9112251c3df2af2826b92d1f44892da9d1496c562621e45e967b07b56a464a2567cd5c215f22b6626bcdc245e32517a5dca31ae40a165b139a9fc4555a0f6911155697dfe55c2c9d2751418acdc26a3a4ea7b48c95ae28cad12d48c9428ca1ab66aa5c56271909ac65fe4d42b66b199891521e8507b8aa4c4d52b7f8ad3e66275b69151318a9f2ad1317ca166e3e456cd4486220f70f96a1421683158989687548a8b0f303891153a95a15a9326e7b1d522f92561b54635c3ac850b4192a6c256e94de8a44c9ba9640c6444e9625b3797ba62ae1)
(k 8 5 12 0x1170f67515a7d14a8b0a51364faea0626ce9192998a9b47494b2261178a95e5e7722a40c8a7b56a4426d32f10ea4947cc4c899f25d20e326624b6274b16b7c8f996cdcf626222b376b934878491865b134f83a53e6498c489026b22e4852d17f74c961e4b66e7b07b21f179292d8989105f31a95d248593510ca164a21248a3c432b253e3a8649e33140cd4fe3a4f924a89c847c89f0f70f4cbc41ad373ed2318e62814da1419470c0d2244c15a574d98444c633e8f6918a8910992fb5de218c2661a5f12325192324fe2b5373112587891c953624a7b3fb5c16ec9af92110256c2fd4cf72d87c4d0aa3)))
(br 100
(k 8 5 13 0x25a091709ee0642a644ad5b8181fa5fada15ae2338126b152be4d62a6b2bf0327a13539a449aa258a27c2dcc509a629cd225f42cb626a311226aabbf4b918a7ea253e1fa899ec899faad498fd0759b89b8554f9814f6a713399e3351438c9e226e7b1194366f2f36c55320896288989a8c8a83c66a5524cfa24cea992969a8fb43cbe18b4b21e154bd31462a5a49a5cd6264648cb1c78c847ea5a185120af2f18b2d2f92d4554719cd66e7b488c51fafb18b311fa21ed7a19f6296c5989348a9159a92125e454cae9242564934b5d25fa289ac5663371264b4654f52207b4889b9ed3f2162848cd44f6423ec506875f9ae04a9823d7e832d7ec4d0aaf1ae46457a56e125a86b5eb60979ed32af282930fe21516d79b815c879d515579ec52c2bcd55e456069107d04f628fa35a44f60f65f51a1440cea42a4e26a9)
(k 8 5 11 0x20691116b90916389125a8ac644c97b3589899132c710f978714fbf57212b9687b819294984b45089d2e5b3570a7413b4113335a989d2b69913275a28731ec4ca269d0fe89a4d5a0ea529727f0f62e456cd4fe4a52d0bf3570a7426a99398990a9cc4b29d8abf456c96cdd13628693a44d07f133fa153e10254cfe49ab42392645a648548abc4550a26c81d6c9ca43255288ccb5ae12548b14295226ba8c1a54a4d448a94879f4aa13f151f53699578994944c84fa464a591f222b314cd2c2f4c6498d72b885245f29b1250bf630be9f578bd4adfe2bc17d5e969ec2be4a9f6bcd53a1ec6ba146b8d7429c47ca4a35d3235cb3191225e92d6bcd492a0626492cb5aea317a4953a24a27d2398cd54618a2fd6427e4b2942817d17531256b9ec98a7c2e6a6474cabccaf1))))
(br 112
(br 78
(k 7 5 12 0xbf032172d8c8774fb1444d364d54713596a7c9cd25138c8a5a7e2222c498ad88d2c13f494c817c4d4fc4493a589354888a7cf3357ebec126918ca5652cb16b8ea28ca99ae9acb6261fc85a042e85d9a9ec5849326a5d3da44498a655d113d9d66ea1)
(br 84
(k 7 5 10 0x48c48a4c1272527aa3488893fc2251e939594d14951cb603051328889925e8999411e6d3f8933a8a32228f23cf5921632d20288afc4883ec451ec918e51a360aa512644ea61ec8f0ea936487ed2ca19283f94f4ad0149b24ac90712d3d89185c96a2a11033a8a140481bfeee0befda5a360aad)
(k 8 5 15 0x1011391cc80a82995b8732021ce0a4e49ac662b5352afc8aa261e53244d122026d11222b13489cd4a2055ac90f61926b224da26c9f408ad29491b14c23e47eb24528fd91a6c4945d296026bac4e68d0e92922664f01202b707993a2a44ce64490146b258a246733255a6910b969fa264ad11623c8b8aa95923cc4442cb227a91918469b52b245922962a4543cac4b5cae0b0307b56a844952b41d3248896a06910fe25f3744c81c64ca24c2f9468b093a7a3c49a467b1564848a6e80cb58a4b47527225a7722626491ce4bf038ca4425a7995895c0d23053f51ac712226e9151848cf4498999ec0427d264d5233712545864a2d32a18a81950164a2c324751b642890c93d88cb254628c710f658546c99e8c91190f7491353dcdd92a396a458a3240ccfe49877103829ed42911571353984be6f353da641c64e9364bf55aaf)))
(br 116
(br 82
(k 7 5 10 0x1212425fa8c7fbc49ba4215321888c93c47faf5119ab1413e45d2185a74a15ec9413ea13255e9a8c92fdae24abf13e92a6af18b85fa149d0854ddaea988c344d44944fbc53b2919250b5eae4c4853ec4655aa1137508a2a8633352524f6a2435359ba26c95795528435d7e649c454cde2315)
(br 72
(k 7 5 12 0x52496afc7892d5fa645c5261367b14b93a4d42f903d97542ad15e42cff5f8733fc7f9dcfb1af574b496a8d1a274215468d0ff1314dec6934eafdf222e0818ac9df244c7cc9e5a85117968f922e979962a0f62870b31cdcfb9aabd92fd15e568ad2272d4c8f11ff572272d4691355c9a9358bcb446497bf52dbe92d9aabd92c5)
(br 87
(k 8 5 11 0x7fa64fb1152aa8ac91f2888f92e8f93edfa494a113e993e5118aa7428b1126f35508a2c85923ec0f7354c836c9d263e48128a9f28a9342b25fa0f94088549b24408a9ca5f6265925d07b25aa1d7d927d8994c5458ccd62aad096a8a9f8888508588becf14084d4bf371fa891fa2162d28a2066335428854b4fd44a7d92c51fe3fd8a132ff4468a2532d1fa9b95b3509343d5a1e4314ca854f93594d15f64d4c544c62977a2a6b2113225ac54d6b249c7fd8535a2bf41958a2532d25335898fd38a159232496c5d29107a5a6f351369abfde2bd)
(k 8 5 13 0xbd2321fa8d91ab4216756295aa912d7c893569233f424cbe444fea11255e9153f69222a7f88afcea9d09d7e881444469a58a44451a355a1d4ad26a48e5a0ef0ba4bf45fa6a4d6ae2832396896c3e222b69ec52f89d027e472d628499d53abf13e48cf187891c3dfa8d92cc44ad3a274fd8780f6a156a8c56a765217a4f858d155aa188c4c13542a358a091a155a8d7e85891a56bf443cb142a22c55491108d1f2852f61efd0bd3a8a4a34c528abd87c94444889c61e5241d57ebd92899232bd079a497a752b5fa734ebfc0819ac8c2862b1156885afc4281d50aff0ff3a8ef319aa34509323f51aad5490d0f20556628da485922c1c64a8d5fa15fe86d045f8fd4092524b1905a495fb597f8468734da172591af48984093745928788554bd42818aca53ad7))))
(k 7 5 10 0x3fe3224aaf2865315091a8c91a144b5462048591a7e2aa505b48d3e13ec94293749d432a24359381085a0c0c0d6c94285b448429a445a24fe0d3414dcb5464a48910b0305b3d8d21b4be5264a42a851b05))))))))
(br 125
(br 112
(br 78
(br 136
(k 8 5 12 0x9abd489a8410337398b97a9422845c8a19cbd68e750511ec3e91e759784999c7e94a49a3c7e8fda4879ae8b5819ee6214b74cbc7b05f3dad442ce6fd4092918b090579ed2f40cd6722644792c5fa3a0c4fd290cb372a4f6107774c84c8af3db144a4f61fb779a9949488184ad6ce3b54255499226a91399b8e9a2bb4eaad0e99b933a382266af525a2273f9aad6ba145194a47a9e4aaa5a3cc26721321eeaa8c9d48ba5e1ec99969945687f51e5a4bd06c51559b8793a89ba643ca6b3132bf441c3f526670b68f32894984948e24f2624265a793dad6969f)
(k 8 5 12 0x45c40dda40cf598c849c98b190af9aa121d5ba132a790394c5c57c65da3742d5032d2324655f353b4465da426067502055f2384876abe32a197ab44d49ac65da4e4a2a7226b454cc8c4c8419749958894953a7ce66b217ac1c84897c651757917157308af97a0484a5e9cc8e5a25b1744c4d89b89c840ea9b9ca5b19769391072108394c2c2c4b60c29115e83a5848ad62449f2c68e5f3989b1ce431725a4a6724b428f293fce4cf137aba40e683153379a82a55b35848b58584bcea5aabc4c4e69cbd4135a29cd397a854849a0e733557c1c418b6498930e6810ea7157c26461eb390ef3508124cf59a9fc1dc939abb49a9ea5483b8a949cd5da678989f1d2814d42b67f211214d4caa907faa95a554811021d2551d281aa97e5a2a44fd166a730154be739a88d11a932a6af3ace62efd))
(br 90
(k 8 5 11 0x11e752329a94f40d02406a32d252185020ee81129a5d4522af1034091994a8411e0e2755cd2c49972a982929252124c28f7ac1c4f896ca4809421f53e813d8a11131521533794a865a650ea27c754982272996c0d42815683e97c27cbf2d0f6252831ee5b030f62026d96aa51f1107190a22499174b44083f94997cdcf71122e9682dcde22ada589aa4c97a2e44d024843f88797c466e4c43e9032d5ca7cc2244b908d21cee0be8d49a3d52fd)
(k 8 5 11 0x3142458a0dac538c1c7689f26e84a941071940a458ae904dcca91769ba9913613673829ba41ca11029b123a9a4c9793624dba61849211da9694545c3165b0b248ca8105565e6581ca522ad09ace5320e6996e83aa04486660eb219b93626b3722225b3d8bd15327356bf44a5139a8a54265e41c5ba9452a061d446ba4e7210b93ac45da096c866ead15a52643070ca1ec9e9019686590ab66f11828ad22221c8d56c143c879579d49895711a44527650734c92675569942655a242dd0616e994ee11aad07b234be6549a3c80ae5faa9)))
(br 118
(br 137
(k 8 5 12 0x94ab50a4653a26c8cab5b2434a12b553110ad132c9398948a19bab4fe2645092715040a84fe4b49b62a1418a8340a44f61fc3fa444dcfead065398fe08b354299c1233540850a8aad0a13f93685949edb2245474cc87a344b49b8ac645299d3a22a46a7552e903f8e7375684f9cd92264449264ca1421d3226e99649cc4c62a1330f3250a813d89909939ab49a90a26aa099cca916c88d2e55215abb9948d14599a622a46cd166b71266968a93643ed266b0f0a29316c9955a4b4a4cd61e27d724d50f0cad94899d3afd)
(br 122
(k 7 5 10 0xc518b1107b41a2a22e8aa0522e925e48a64838e950917106a19a8a14d89162a143d8419edd214787896c5dd28d4d90711743e5a90886a1e8d9cadd4ac70e9508999a90d3a536d90734c90f7488aa936d05914347b6973114d89c96c87845a573925b0f15f2341c1e6a9d)
(br 152
(k 8 5 13 0x5b907489fb452a715056a14b2ce5ba0e948cb4868993a62e8546a6c4688ba42651232d12b2da140fa8d8bce56e4e53783a22a510a56a32888444ea8f5c819478d6cb910748a0d1e0e69156c654ad920e3c4889cc23491749114c97c20dd288d6e3226449bf48d0d98c9d45d5c874a448c8d9525d2284b9889d48aab5369d086a850a45dd24844e6a71522a4865e8322add5691722b07049a0d5ae99a84ec44748dd56d5c275427b13a43532445432f4d83aa74e92724ccf64e65e99272275d35b0a5ccc4e53b2f5686115a9120e52e5e9d3da0c8aae6322e515133350fe8528242a4488a2a20b534846c9d49aad2323649f2728591953223634ccf62e53913a8597a0dfaaf)
(k 8 5 12 0x2148aba49090394894c0e5ead13a4a48942915749292cb2f25e2523924e2edd2433756cd42b410a9f2fc444889d87ba5421658b89987894a765ead6ea6c25a9f42864c855a4bdd20be1a5068588b1426b378a92f12f42d262e48c9ccbc2264697a1445d154093a7b4188913e4b49ba7d32730f697a4610689888b1d262e8509991c54cafd0755b8a9366522bc0ea9354adc5565afd8b8a52a4a38a982c1c5790654c8d82bf4548b2cac7ea575513329a59372f8c8295b20e68f4fcfd4ea0e224b52b063cad6e7ed4c5466f418a89d13e27cd2454ea252992529d46c1d111159c917123294c90f96a22b70654555e3648a8aaaf3e857954889953a21f2d46bf68ab9))))
(br 116
(br 122
(k 8 5 12 0x2564ae2a25ac525afd8b92f2f68a8107b2f4529fe562f4629332d8bbc4978c9a4889a065a12f2e9fd4a102f15eca444d0228afd4c88f5882971741cf48983fca6166d52b64488a1142c92c4284fe4dca42c5431142825a915bc4c2dcd290848a0c7890a7f50c5d1ac726248c91c857a4c4514e64c61642e272321e36642314b11fa43d36204e68d96c5e8244c95a2e236269b27e20e960ff3f10695ccde227e409fe2a3648d226819cc2e5217c5292f1cca140840a0e624c62a670ff29246979335f92f45d0640b145e8a5c5e1e89a6e229d)
(br 137
(k 7 5 10 0x10a54c4421491102516227b56abc26d5a24c42a7cc91263c9214f9927b57af4579532de1e1633916f2310e5b8af275071162cb415b35988ad31c9aa72273533dabc4ea462e24410a996c93a67152b791bf4529429b95215f4d4e8ad2dc56962a925a9d9189b136488b741cb4498a13f8a1214245032d3dabca50b13f90f4b6324b4a533a765315)
(k 8 5 13 0x10f4642b4466a69395c544d83899438a166a4de2a13e275068109f21e3b3292f43d06ad62c4426f1122f2907941d455e10681217110a3d265288a6d3a23c22f575fa7456888c2d3a8303fc2d3b37528d948c9a902af7ecc495a6e5784ea56bd0bd78cd58a2f5fa13ab114257a962a0e6ad1375492d62a344b441d5ce60e6c7568ad03aab4e6d912dad90e857e8c762ac41269d8aa9427d354284dcb53abd918a915e8595242cc741ab44c53d2b5522ae56cfd3185a745b842cdc56abe6abd01a4ca52cdd5a2b55226d8e26f2d27aa54eb162309)))
(br 108
(br 126
(br 145
(k 8 5 11 0x17ab92a46e8f59c8899d62213eb95ea749c8679a827e6a9d848911353aa7497839abd3ebda29c4426aa18f5da28489cd7a07341a7562ad272272489cc4899e6a55ca99889aa74dd0dd9c8750ea33c4ea615a55113a99d4ae4f483cc53e73a293110798a7c4d8a0a75bb397aa64499350e7394c848cd4ce5543992220e6f358491327448c2426a9d4cce5ea0f5a0ac427d635d25eab933359891141c274b9aacbca094154eaa2f55a2a713204759c91441dea245021325e97c419d484dac48abb0739a7e8a85)
(k 8 5 11 0x2c4505ea811eb351510f7319a899274215323da0e73130a5d55222465f050ada290f13eb17a853e96b914f58bd65e1ec1fce60f673a0d142730d3d8568e739a2abc2649da5891099a4c3d0af59ac5c5493619c3c907571ece61330f329130af27ce4136bf98aa442c8357a1219e26733a8515732f1362e5174b1458c89f969cd7a1c451454c4d326526a8491715d57cbe8a20c89a5f4526e1ee2735989d55a5047b45c4c89b43e12404655ccbd0b11))
(k 8 5 13 0x10a26add1baa957c3486886ce44e65226b3986a1616f50a99531ece7358983aabc9491715e10b4f515427b9ac4e1a43486cc410b455e96229add5292d13b239ac265ead0b98c96a16b0916ab90b513a855cc2e1a2045889927458d2441cb6462944ad06f125f2d08342828506f1215035107f41ce6530b7a91917a710e21338cd1e9eb9048d075510b2b85bd60b072522e456c4c9e232ad15e5691e61a59132e55244c2b62627e8b1926c3883a9c55a4f55b09f3995a24d0b3784839a6493252136732b68a7b89cd57a4dc4e4ea27275568755a93325f5d13e4ece68aaf11e5e84d9e50a1528f1313aa156ab91260ea49ab44e6169d3389b17a4056a4910b4197a2a49d5a97c2a5454e64221662753dc4e1a14b4f8449c57a7b04fccd1e4d8aecbc8cccc2c66683a7ae427ca509ba14c6bd9ac260b11))
(br 126
(k 8 5 13 0x1154245890944d032d132226a964a145a84cd0489cd53af510a4bd9213a7d07b9aabc4e93240cb6260673250b3910a58cb42bd93215c92d12207939a7503350812c6af4c82c4e73564d044e963217ac5c8ba129880ea8d4ea6c2762684d95262622a4196a2a9dacb789a64b19689ccd43991727b15b19139cd04b57a843a4421491b5a5e9f15a215729307d3993955e2e18e24ecb394d43d5451fd062a9957c8c4248a9934954849d4cc0c844f927331261f4854f8eb2326a2466e1275391dac5488a8a9a49fe422a6668b9ecb29655ccbd5f05)
(k 8 5 11 0x9b10b5c95e9d2a50121e42d3af5094abe0a2524dabc9d1922a26582aa6122944d58e09b2bb1e46132af2a6531304ccd55e09f33c4e461fc1c5334594c5411aa9648a124ca52352d94c2672ad2527889914af19690113652a932115a4054a4ccb50a13652a844351a1d6821329b136b9c4a14a089b1e5424c5012271542c8c14b09b2885282a596915036a368f137aca672434234fea511ab904294b09478a55cc8c4544ccb6260a5b2a361329096a9449c157232424d730525aa584cbd52b7))))))
(br 133
(br 110
(br 126
(br 108
(k 7 5 12 0x2142dd5af992c24aa84187925125478fa24648c8e1d506734ed056212339d0421e5339cd443d4396d4d32f52a299a5a194915c66a26e732441367f39ac5cb13067a48a7a7410291b7c9428d2337a08a5a6f35099a7859e6a9d9288f9bd05cb2710a137353c92249487cd53a1357a9e44e9f44f9364591349c93937350cf234e9d5622b226c910c791dc66aad07b638737ac3d3331)
(k 8 5 13 0x6386d2445a93a818489d21ea97f89f13a995cc94173899789d998bf9090508f9bcd62b312462a6122b48f9890d2130f9b85689d7cc24a08f7314d89d24439922990c74c93a4889d14163a6491b599c549ee272d0e5a089d09992a6c5366e41c25277c8f91722052228d41ad9cb13648c92462642749156be64aff0ff419253266f09ab854bfc2d44fa75f30920a41a1eb922a93a5f3720a4c84ea6cea414752e84e9159bd545192722b055691cac8b94560b0f4083e55ac721eb95b84ea8325455ff31a4a1421f493c843d313ccd4b9468b909f07b27e629d08acc53a773c822d3a835cd55c24b422a479dd3b312e562039cd51a22c35a7c48d028f48a8d920919289127a93c9682ff21e1e4a6a32960eb419194f978489ce6a5243fdcb41b990f408732961ce6b0f98a7532f5))
(br 146
(br 72
(k 8 5 13 0x9d1522f62a4b5f217f3310252cb43e56a8514a691f24cc4ea0d4b03848a590697c9cf910220d0352c25b3553945082068184b1e0a12384cdc9ebfc10f099bad5c2207095297a2744258e212850ca7349e6f2d7c9032149ba1cbd06b26f2bac9138ca95b2ad2062267cb1c7aa329d968bd18ee18a8a1bfc1adeb3514f4e9359387a8fc87081d0e2a6b7fd05ca26f2b25e39497cd53af56ca644094a40db24cd7e2a256eaf09919311b28aa64525ea44c4ac8e41c9db2812828ca9424ed9528e54d491c5533614e8f528650e673122a849097ac3c9884cc562656c2670352d9d5784c8d8e42430be47cd5c3da847c8810dabf84af48495b93b666ea3)
(br 108
(k 8 5 13 0x28c999ab942053a0ff2b26f411ca28cad95d64aa21439adc813487f48ca5a32ad21a266521d4999ab96260348e67b56be6629b13a26cea26e94ab4d2136bd1295ea8e4623c4285ea151ead08763a856e10ea123c4e89d41a56a340c240fe7558891a140814d9b56ec750841873478eab12053a07524f357283aa6a39b787524f410a63acd49ac3ce69d0a6a5f4b72ca532f507539a8227d020bd4ad0242c3c87aa56eb917a41a521a6b25049b85bae5072702fabb3751957569294b451ccd0709aa80e669acc242435931e86b725e99878c7264289322272351a042b66e15b372b9fc2b3099b84da6e69999294ca1446546b09720d28594a0e56a5)
(br 84
(k 7 5 10 0x2148b135aba1c52831d1ae150870cb5333710a7088b21e466710a50a2a234a51725fade12294a10698aa65ff0f069989298489e85794c2415e12ff468ff455322854b142871464cdfe8d415c2ad0ff46913129acbfcd2e5)
(br 78
(k 7 5 11 0xb2e508aca562a3252878751ca5a1d5231295049eff24f3572a64589ca20c810ea4fbe6124242365252c94cccaea8d32e52124d5330f7a9cc1624b1eae5518851427510a8125a1fd42b156a6c469623d53e43d2d4cae420d720713fa15038481065fabc244265703252f551932a5)
(k 8 5 12 0xa1046892697f812533919358791520e82ff093297aa6420a858788f10f90a154a26642a6c42a1d4245496c4c7ca2b310c22965a14b23819371026d50c255a44ce111595a1489b9532c72267085697a812845093226ea1709b62a4ad030a52358ead26643cad9b90f23432ab4dabd10e8a887639270c63395502a18481cd1a0d7154cbd5ca44c569151f2ad4dcc40d6e54cbd494a944f923568bd25f514cc4f4a3579492d10ea110e5685690e8130af4ac89f99a966f0942a8c3a90a49c1c50e854f8455099488510a8f0acbfe12a17ca1c9b91e1ff2750b855a212425421072b7aca484af44de12f909ba1d42e1031a1612868f50f555e5e8594a9546b5)))))
(br 151
(br 81
(k 7 5 11 0x2143e5422c5b261064c3606a508386ab727115a188720e5649d05122918c94cc5542e10a13666240d29a7915246c727b299592d052cf6ae14a8114a9b9695725a6d24749aea141950a21692324a596aa4649425ea5b159bc248aa4636452a142fa64162d9aa9ca50e1f614e826c8f0f63872d3c9690a939438aa0e52f5)
(k 8 5 12 0xd90ee1ec84d85c29d256152b57094b291b22944ad0270ad498aa6522d48cb6425b195ab846484b502875a8a56cc266e431b249c8aa12814e8a110a6c9429b12b5ab8423cc242a9652524a516a54b846c9522950e0c98a9b496d2697099b9fc1153bcdd334d9052531540d0e23c9190352a1c3e5b2416929b98b1c568b95291e2e44ad0d40a844390d21a6c568fe8f428212ad47a1c988a5bd4da4c50a9b63850a34a7a1c10d0a465b28f042cae135754adc6393a25ac72749e5493124f357c86ccc527868649224ea9ee149c31e07318a893a52d91ca4561e366de4b4529265217d2727a75ea99))
(br 91
(k 8 5 12 0x95b6486886a158e434a154bfc4a65a549196c87d2f431cfb2d64c4c28450aa5fe21487aa57209bb294b2d21e5090d4150aa909b1d6ca5054ad9b9cc43268220e52106c91925f8ff298a9292630f7894b0a18a93596c3d8e147414ac2859222af14ccb45887f020eae85349ad4a04934d5ca34cca5ca4d45298e95cc495841a047890f39a666b2d14a0a5a8a165610a1cd06a512d3990a9972ca5b2f52525066210a6ca954621a96a1448d0ac714a7a87ccc441bd50a1328393b64828a53fd7ea99587ca144150aa9034a1452c666211e852951984b655a4349690d6cc9c1a54a365320853586ca148e0e61cd0ad9419a41cd0646ac439842b64d29994bd5cb4d)
(k 6 5 11 0x20451a852d028a050a8ca0a8adcc2532b6ca0aa522a4557a253151925ec665a1b25ec642f533151b2f91fc4c8289d81889ad45abe65ae1047ad63223cbd17b35069508bd38ca62aff)))))
(br 114
(br 137
(br 100
(k 6 5 10 0x174e68513207d57a64e622485518992443f53273a5b1d0d2328a8739a9239c93909ad44e6c79689aa72fd437125522a28c5a839d85470d96815efd429cc51a33299181dd0b2d0f674ca6966b)
(k 8 5 12 0x88ab448a64489321b2a52649183825aa5579b335519cc8a88aa8d3e4b5223651114622aad48d0d4a4b43ea8d33291353855a15983946a5579350b35d8887513551a95b29d0569de422b456bf529969292744e652a37a9292946389d1ae0e244c71232956929969de328d09da48c718ef50ba63cb5c226b1931d4a25a1dd1aad9481a4fb294342b6528694a51a1c28d4a8914b4f9590ee3dd2db256c186531918f23aea7622b512118e51c96462b48a846ce53aa324aff70891b1c0fe572b2c73b8cf432b2e9121ac8d2266323fc1d4a464a498e7486311a9d51c8c5684891a8aab49963d2c4c9d231ca3264a518e0c28d2955b073a633379a91927f231279acdc588a94dd3f8693f4e4295124d90f4b63cb622a1))
(br 122
(br 146
(k 7 5 11 0x757ea644f8e93a86c8d7a594b366825f1b23a4ce519cd621d43ab645bd4ba091d329d0b14c9222649128e5240d330be4dce53a2922c6829931ca4a761e8d1167085894187a2d1a0ea6d2728d638308ea48db24dac4a0a353aa1252508892762227c43a8d1ab5)
(br 65
(k 8 5 14 0x3fc4e8af3fe863feb7411fe4ece46484cb26732727210a9ed644f5334d78852a16822dc9cb264f0d0b14e897d061e1a4a0a65e225e5052b4be873d1630d64c5415356486c99c88510b2ba081a5927316a553651e16e911425b9468d08912726a496494d449fc1ad0a69838695ba94448d29978cb449dfe2d4854e5278685796b2f48c0eaaf87a2a918fd3b111220e6915b94610a53c97ccd328b27a25b2f5b93d74a449a89ccf69e28c990654c93d74a46926b6486b133458672354a2bd3f3f83994a7f1fe529a686e91325282e642d34d2a527a46a669eb77885908fa5c456b29)
(k 8 5 12 0x3244684ea36723267b234344e99252d6b111239c90d7e9390e6c908d24646f15bcb413aa1127749fb679e89cc3447c9c2de4ef1a7886cbc3c6473995878c9c3c64e3c6963325b0f064bf67b23ad97c9a8fd7f96226491a5e9d889e2043d8ea342ac48a887a7ee612974cf442a0f2d3f4d691095c3c917f92f4b65299648c74a452e53115a843c991fcb42a253d163b7489b5bca42dc4d9392fa8c4da5ec79689924e28d6f231334b949ad1b49)))
(br 112
(k 8 5 13 0x91a852113a206c994857b1e46285059b937325214ccbc2be462068f82ab431e42099485fac922a454e62458f0557813b5d9bc554216a2d4a1a4b1ca68a156cde230715e15eaed2e6e1c58e26ec701c58e9920d5e48d4339518c707f0919c4ea834eabca183851d741a4a5948b52666f2d0712844f83d9f50729aea76220f652d06508832474b286a69d1232489148d1a1854f0a5a188f88ddd072911a28ca14d887244968a10ba834eabe9628caca0ce73756c6428d325645194b48ca55a09963949919dd1a5245669663c6428d5e88ca49ba22a95a858ab43691a5189988b1c2353256bfd4325)
(br 127
(k 8 5 14 0x16ea12bd239cc8426739568fd26f115a8a9106a11214cbf44fc9cd3e4215e9911ea594c45930d09d94a4250ca1cd4435064cc848688d1168334856d0e6f2924213af194d250a099958a1a9652f104365343529291c532c95795d1e449c45d754ac98885694410a8b28cf493c44419161593fa15279bc3542e9042bf45690a914c9571af5d2453a564a903a8d6992a4aa34a2c358692450b4940c219414dc74d0d162ba991d257532771324a55222c7b3ba442a68269a4c3d1a23434c456a26657ba44395b40d5e21a9e9ad16991162b4ee22cb7a088b588870d6af0b13692335a2d32551d2a0a4415b3788858c345b9328da09a54325)
(br 107
(k 8 5 12 0x57ab426ae95085666ae942a343651574ac4236ba0d941a5b597e82beba758ca644f8834c8831fc7e106996c8429ec42a1d5b1108cd65322226cc64f225a85469cc295d21f532122ad5a8a925b2f25a40cca4942e90392a44e6ad122e946ca44d8af11124a650612f4b506a52b60a2944f94a435ac34233592b2292175b359929352b329123038ca0d3257492c84486b2a15890f1d31924523081a64e98cd751a4540bae9579b31910a8d2d54a9d)
(k 8 5 11 0x10d132f110a8d24a495119b96ea124a5649ea9ec98689d15aa10b54f8ad50c14544a14fb241ad4264a660eaf0a111af122a2bcaac97483ebc4d91b22653a2841a6972d78a0c455922353a25a8d78d246c8ad8a846ab65a1748d324fe1931520a414ba64cb4d3378389ba364a911391935f86a5610d57b2464ad4e24ac4165f0dad8a11d25bcac0fb418286c9fec22d53a1f43ea2ca1116246972d78c1c4ca0e11e8baa93f2073978894cbd078293d20e4f5167f2d65b0d418d921a5ac444cc78abd0614257458d939850ac4a8a144cd06318471933539abcfe364af0da1f5431521b1111625759536a2265432d34c1e6ea5))))))
(br 108
(br 122
(br 76
(k 8 5 12 0x25244ca39c820daf2952cb41d64e142814292910d40a144a4fd0ca96c94ee24b4309a9564a674189adbd2945a75ae23c6bcb428502a3086a85028525a25a811af4b2168224aa9d04a0cce6a9d9cafc4187396841b5d2d1165754941c941e4533b9061d48345dbc296a4c95063ca14428506932558847287339a93526b313a4f2734ec3c87a724ac8696e6905053b317489ac9c2166aa19cd6cbe10a21a855bce4969294350a3e9a506f1)
(br 82
(k 7 5 12 0x1d32b1d30f2722970592843d8eb73e87d244879fe5aa1113838b9252a323e4ab51722e4d28292926a48d172b78895c1d3949407f42ca60e2568f828b72563f86983881d556f2978d34da20f314e43c495ca60e5bd34fa17c6b92b94c1c19e622252978ba4478672864787c953a1e2aa9a4939e29c9fc95a4a1732524f073fa3c555e250d4624e7899c4897eb643cd211e7311f271359ca565f3fade5a83)
(k 8 5 13 0x1cc83113283255f8f11e4671cd06a34e9030672069151841bc5d2bf103418a5ce49aa0725127749ae81a0d3a4ac91a571342a844b45c92b35d0777172858386d2764ab594a040ff074190d20e834950a5c840a0c42a7c41a3c4955948e56a35ac149490f11ebf10f3f90547a0d3e0bf055090f0fd4dafc89a849688f1fd0a102a15b90f7ea0cfa4942ec1c2f85f9592525292ba5af231fa2f83a4be3f6e3274f87f20c929234968249e52e96bafc429333c82e8ce73419432de83293251fa20c41c8e634174c3d3ab1)))
(br 90
(k 8 5 12 0x22711137958a082e50b4195c9c9392f49e5252ca0a1572d783c1426f2724ef98388ca272913e27d1f378892b0d227626152879bc455b2d2523e65e1ae2164f074088f11e4c5372273fc690c44c4c53ed79ba16224dc88897c9d5aaf15ad79ac34868bd2b42b66b378489f29643c84a7e227b127409091a5060832127f9bc9e56a31274f90e1ec3a85d3fc9d3aad5784350b110ad94a842b4819483da049895940a161a9f15a9d6b89d24e9f21427e221d48195a3d721ac43af4848bab90d60ae33a750621244e4729096c9e133795a8c98937939279784ea5a831034edf61226f271375ea5b0995a3d4b25)
(br 130
(k 7 5 11 0x13711e48cb941c9448827d0a1028548c945250a7e9e6124dd2524a91a7c5066e1029192cae4e1c49f13e92bf5aebd12b838d725a4ae4eb750849d734d12ba6c64215726b89b881d364e26f2795a3cda1fca32828f96c941fc19e672b9387d6bc1d06a5)
(br 126
(k 7 5 12 0x1116ba6b3104d53ab1928b91414d64a9d9882042969bcc5333592a75ae8307f938459d61a21a996b892c9d2208b6ba640f2536baab0d12206393af5368f4283ac4c4c83ac4c33c9c9e9116222cea9b132495273a88504ca2c917c875acc94ba06519d0614b9899489cb4ee0719bc95169901fd2d3392a4e759ab5d3abf)
(k 8 5 11 0x26e969cc4f93aaf09107e73ac8ae9a448996520e6754ec240b1398cf3584c644dc7f26c9b98e8758843d64acb1c40d0e2bca54a0fe2eb1c4392213242d2c51c9e6b377ca8415f2b9a82960e4ae6b2778895a2621612425220fe45cdc84ba5af350819384c90b37205ae13b0f10a4f8814eb5e124dcb712910b375191f0948c957ebd0e64452b988a31d49abc49a9354f9193acc55e26b391d3372724dafe263c5724d445a5a2160e1548126f5974afdae1354fc9c1fcea8985b5328b0812aa7488a4a0fe6e856bafd7a4d40b798c95359692514349eb250e63359ba855b0d)))))
(br 116
(br 78
(br 122
(k 8 5 11 0x9f08539949928489dd173913e1cdae26c4d962fd2e91e3b111146b11ae3688351a062a1d50921445dcc4ccce19d46819ca8451922244519225f1463a92248cbe83aa94b49c9196309253156b92508d9285090323b8af426d1a20e4e92d0406745b5d2540ca672bf29652c589fe832965e99426ca32623fe8273b7a364a16fa4a0411b49acac446a6292a9452452d765f118480bea19ea5e98c462a25684d54a9afca9a34468f21e4e61125bd028d286e2bd24b419cc3c5ea7a8681961f419892327c4a6734f12306740a967286899246a5d06635b2f89f0bf19d0227e52bd26221e5f4f94b1fd228da486726493850dff5b8794b1128d3f92b86d0433946468ff112a53fca506f1)
(k 8 5 13 0x992042f646fd26315143579fe8487fd064a3e44e5fe6ba14af7e8a515e529432be23318a89ba1a56481146a59294b50c9794ba1a962aaf8ca0c153319293924b0f629210559ca12fd1fe84845c94d742484a63497ec3d0a1238987ed0dfe3f5ae5510f07787a04a6c8e4a8bc257a8d21214198c944a647156b8752428ab5d0a05f2aa2c95c9c50521242fd2ab5c2061a5741dcce51a064a2248695642a51fa28c468c2d729419cee8192c257a42498c9c9394690a0c908ff92a2b0f084af64a17e2a9b88afc3fc79465095e8a52be1a1374ad4aaf15e0a5a9506af98ca62af1102226754d840a229b1370d9288b0f69109b488d7116e158c8c2b6121d5c3111397c82beab118484191626d47232873770a062aa1))
(br 84
(k 6 5 10 0x3f51110d52bc4505fe244776289ecdc9bc34c588afc86a841fe9135d0f7e82470926b499b94109192c8c6ba1f497fbf50d429428d)
(br 87
(k 8 5 13 0x409ff4d2722e8494e251a866d8aa1aa51099b879102919aa1a1235150e2aad0814f922243113f488c555a424ff1ff251fef522f155285ea123f5099ba043f686ff3cc3c7f841911a1c547f89ba162b3d1394287f4fc354a48414394c4e3213552a44a31494d627439bc555aa118a4d4106ff107299ebd50a4d45683fd075752c364226a992268926aad09140a42c524e123217f8ac9499ac9e6e857e94b27b3726212f939e44088193a85062267b4cab4418a307341d0d1648a945688b263439b8ad131a1cdce643d3526b271233115b290e64c6873740a162ac90a2418a59ec99268998689b92741c541463fa0e562b27f10ea393c354a0d2a51933d6284266e9f43c43d024c89bcd53e79102103354283d4cb257af1)
(k 8 5 13 0xc917e49d099189ac549ac266ec5084a061e4dd2764bf49292587d5c4266e43c869378ab244dd9286a154a4350f4249b93787c555b11137898c9204206462466f358aa845f94a1fb37242928817ec8e260679aa1f53222204855fcde12bd2260cf278691594847a140d2a536929436bf1509140893a34fefd4191543421673290c94288f1024a54a859cd040db159485f49d07555f8850c99c92711b3989906fd08350c2452c54468b12126941883b0a3c1422fd1b3d42a2b299194927a46a0c8787bd41924c66a8d62886a9410e48ccf2b2469ba7e6b095e8c91a443af4af88521e1e8d26295889235574e64693d6c17e86a650a0d24399c94a657a0855fd3c9ca1a98d6d4a4c51a5f112134994283486745a04456575d0fe4cd2734c354a49c93d6c4290f4346a0deaf1))))
(br 112
(br 126
(k 7 5 10 0x26ec9212bf11364b1c9d0c7ae8bf4dd52b5048aa626246a92b4408d724552b592cb427d6a3241fc6ba04b94f93ab589c4428ce64dd924e845921494e24dc9d51c545c84f9660e2631527547275aabc9c827672915197e2e411652eb2794189f5cd542a6833cb5d6a041a05464553eb50815198e44cc79ca3592f5)
(br 86
(k 8 5 12 0x424a31214ca74909374267291234c92061664244612b50699b9094e850d03534dd5e48d1a23434a3caf649132844f91ec9252f94bc52ca1996261ec54a866f115acb48884f946959ff091fe62862a04c2915788126651aa51a4acff49c7f8ff93a4494a8c96821e4729246ff84aa5422bc47c4421e46a925a7c893d9c204fe96be69611e4b547270ca4792d95aa613371099b8a10a9849fe6623ca921bfd6b2520e0e6548ef2d40d1e49c7328c578732572796a4448895a8d0723e4eb524a15f258492596aa66f05)
(br 90
(k 8 5 12 0x9f22a2e4fe4fbd43240baf5a1903648f595a0e524b496953099b88d1425f8a9426472b127968af4f92d08aa065b2711ea984cde4aa30a5244519b55e5089d11651d343a9c4a18a8528c71ed22af149508a5284b96b9b454a364a4c493ca42744ed26624548adb6525d0b98aa62283151066bc9e534d1159489f5cc95eb0711540890c954a4dc47d2e7a26e3d41fc551ea30794262aa13e9379692d07a9ee529bd2d094e8a30837a8792a67a96a3d9225a40e127b6b894a7f1524a22a819bc241a4bf08ccb49d9891340cdcf647d2d3f11)
(k 8 5 14 0xa902ed2553070c750a06a306d092cb502a3578a89462a34357db422d3751a233d0579ac2684d359b5464dc41935332d64811e7f54c457e2569b2da8b0c945abd4206d57c1c458899b90925a8141a06a382a9413244b2622494c90c944c450347907206133233a84ccb448d470348a358e19307109418c94498ea357b1418ec911e63ce54625664a6464b1c4184ca7c5093f52ce57e095ce5132068336a9592a38a8990c947b1c20e06ada4a2fc63b262a2922932f41b2444e5a47a52bf11e9495b286c24a537239ca8d22f5111aa9099c83ba651196903146af8a88cc0c266332d272f546820c7b236732d09cd2d0220f39889232444e5022aa81849628351c55429d))))
(k 8 5 11 0x4a494a8464a1ebd1fa86a149490a5090d3c84364ec97e83ca7a5f4a65a9912924a57622a11069f3d8295070d142ff42ad452d6a1fc5fd245f94a4351b394294b10f3ca14a081cedf25469095fcd45f892ad5024950f3daf5fa4c494cb421429dbe4a02bb7c95074187eadf251357ea0cce2666724efd1fb4b15d9a8972d45afc106a59cede1176f153236928526a1748d929ce5a1ec2592f41ccc0cd063fd1a8b125a088b5f8f2116ff46a1403f28cd49aa364a739cc3d329d))))))
(br 149
(br 120
(br 116
(k 8 5 12 0x24692cd48b90f9eb247f8d922a96c95369910f9e8da54c8acb50d1ae3d65250dfe6d4cb9425b17578a312d8babc9e8a4c5e5a9164b1483953263198a84587f9ed5ea9141929ff2707b498a59ed5f194ca7421ed74a4a0942ff7289104dd05ff0f2470904dc5e135721226e2f2d6290f22e94a7448c83ca53a43c914a46b90f235193442646193178797c43a5219248a8c49c3dcd5464e97e2e2744ec3dfe837aa347f841a32af0f54de47071175789b7ac549191520e8ba8dea6c9b69a3fc7ab1484c646ca2c496325362e94a7c22f5b7a8a1c3e4b414e887b948b93a213352690945c8bd350645ca0a764af546841abc5467215e839ac248788d0feaf27506f586a944b44f87b57cd6124d5497a8f59488717c9d25a17c879a93b0991887bd44588a34abdfebd)
(br 131
(k 8 5 15 0x8702651b453150ef5145a089910b3134abc54b645486b2151a5c8e21269d2a44985496b5135a364ad70a57a891a6af51354f9c49a9355283f8f7354e87aad51b256bca44385054b2d93885152870a49c68a5494110143a164e690fe4189aa268a7b578832967b0b5579c4a90a1428a08548bb25a6a4c4969a815a94159d7a4dc10a6d2a47fa6c954b276c8a107b44a149a842a6abfa39fc5064f250a593ae4127348439ecfaa31925266a9f5a84927d25529c48788550a4a389728d6bc1426e418b592c9d5e29a43e6a9d6bbe44387f096c708746cc5724d44690a0f64290f46a8e6aa126a4550aa91523e53a43d15428a90a994c3db222aa925227e2a9da49c48aa0a415b24cae45c88510ad952947132a3468859a852d1a6b54c95aeed)
(br 146
(br 76
(k 8 5 13 0x12315226db30d152ff2523fcf64368229aff4a4949fe7b24f4136b941a4d6464ca282af1b442a6c579374f5c9032821a443cd69b42abdfe1b3170af45db2f993b7421a8b1edae0f70f0f7190afa194d2be32ff22a465fe15edd1ba5b8bc9d2220d271418195e715ca746c9fe26ca3c8519768ff5147fb765248682a526a1296e9a46e9ec518a334a943da9a45e826d4dbd4a8887c35ae3fcd7508e53b65a3b4244f6ff1ff2381850dfe55e6b0f45dea8d)
(k 8 5 12 0xf53fc4d89f5c85ac15ea26e6d4a42a42dc9e0a20b274f9754ad91b2468f936452a0e9e152692e42a643037fbb40852ebd56a0da42449cd2d942ad5ae2d49d35c912124b5ae7b084d1dba877c87c952850f69d768f53e44db744f545578879fdea3641a4db29283236bad44553622af9939290af5acd6121ec27e1f357aa750243494c247c905968a941476854dde6aa1878abc3ca1a5b0520b0991b5c415174088bc3e6a4148bcd487a0b4391bd51a0832152d6cc146b89b36ca487bb43498a374e23143755e712d85fca440c8c7aa4f1735a7c7a8f5949da4147ac3c8794782c8dae8d1ba49d3996894a46d749e064a4dd7a90545d236cd054aa3))
(k 7 5 12 0x10f21eed21edd084cd5f245d7a212bd24e8797484ca4a0a87236e8909353661ad776a14265295790d6bb94469dac5046a826ec3c628c54f84386b2fb5d1b0991bd4878bf15e4257b0f948d98b83755e5e9eb0f11946c0c8cc2646a5))))
(br 110
(br 91
(br 84
(k 7 5 11 0x97a1c14170b1c8290ab9a5a4c2e45cd24a14688d21221ec752a1546087b1d1a23a147f90f63a850e3840f2e1a5b1cb39b238646b9499ac43dda1f4d9948c78489291532a4dc227292a84bf7f9ec384ca4261a4546cc152311b0f5c8918426a66b87d25fe8b)
(br 108
(k 7 5 11 0x10aa114586894a658f130756383da15022044e507293e889a8d621f49cca532f508b206522047d2728b1f24be1e82882a1e4740a161a204829d41d61a89a643b50aad63a6c458833f887a2cca0d21a489904d61ad468521e98a128b20a459fd8e10f48d16610ff270a39192524647349534a487c265e8540a944190f63905a79260d28512f8290520b23638186468b2b9d536b9)
(br 99
(k 8 5 12 0x5687f508932865e6d0874c8415372f508a124697a6526790f5415cb4b1c229464a851972852d74f50a511a6db79c32584984568e54c94a1ca99498728f30d14a45cb2cbceb09508e50b9a36126d7ace43a95a1372313669043b2441b86735310e0fa499b5372f50812729899174bc21eda96c8dc26d4cc543a915097d24f3055688a9d5320754c92987c35055290514150c3476a1e40693397f894c548bcb62644c4548a9fc8ba5e9c9ad920ba8394a84768504d6499c9214a44a6273920a95ea4a448482a512d8b92194c345265f052524bcab8d3294cc557285)
(k 7 5 10 0x14a265eb29058c1692133257abfc9187a9421c54b0930841a662a44c89a2af53289b115132873caf41ca9b1298aa4e7d24a847686b5e92f21e12d366b4c86b10671528bd32a161a2f47cc9c899f28524e429253d452646a7a165f09202163297a841a85c20a13d963299289b1f4bd136a7d5c21d9284a52f597c5502a3))))
(br 86
(br 127
(k 7 5 10 0x24e2069115e53606b58ca0c0c319a2c8c1f8a94055e1f25e9fcafb3c3c0bf2315e2bd0b3716a70dfca62744ec64e50d249df2b510f0fcd243d1aa9a18e1206c72bcaea32b2cdc2a42a4d285a48994155f0f3dc942a6af31c49aa624d3a8ccdc4dc3ca631caf20657c652310e35c3e862323e5c2af15e84a32c710189a333716d1f2a11f2af99c3cf739)
(br 112
(k 6 5 9 0x2a30928a82cbc5a891c25520b529612875781864aaf11aa932ca48190324f258489ec94a10b650d43270938098497c0d6a81121818ed049c662735123aa8f99a9d67228b0915590c0e5e9d)
(br 132
(k 7 5 9 0x9b15e5498f05057cdc9d8c8a920ac746c8c10abd10aa515e9b4f8810fec72a51b29046b258e11ac9276467c88d17a31d1a9b11a4557a548a55788d29452abd8f5194ce44158e4e90520b7b5492940482a464a501a8a6c922f45ec548ac16332f)
(k 8 5 13 0x17a64c549aa0719202136992949d8cc5c4d58f0520a20a2662a654f891a1cae11532b2450e2a496334b06564c3cf643c4860a8ad0c8a852a4b4b456871934ca476903828c72062470363a4494b6632247194548c9530507b8c9197ca748a8614563215d522a515a1ca55e12d4a63226a9d7cc3c50ce5a592954c14a394b9aa7216276a74a7b1e5e94c55373110648cafa288a90152cdcfe147230a551d4c8ca358e1627ca6c2c647190a3919454a62a2bc917ccd53a15e13d454da74c717a51d456cca441a96638a3b665236529a297c948579ec94a8d074f08c91ac7918a594d445a952528d963820475aca6c264edb29f2914ecd64b1309ac553a22a81828495473714607f96a0522287174da75f327))))
(br 81
(br 146
(k 8 5 13 0x13f190998aca4f928e2a66a366322a487d45191196cd142d57a6ca96524e440e8b197c9291b294bb4a8cd4528815e858a05b31991c4c2bdb22a43f8529231940b666e26c2653aaf07218d021029d44e8a9ba45f3272826c89b50487cd44da2a43e6b234e9052358e48d052e620d23a1c5652f50aea28579b8815e8852d440936bd2722fd0aa52462050a2f57e8d142a994903102bd1529bc163228ef993c24286121662a22a595487b1231432f8aa6438a94549ea8d639231298982da47298abd48492f16b298aa8502e1)
(br 156
(k 8 5 11 0x1eae50fed91b2611b2a9123508c9235ea1c54b091323d4a9091b85163fa84db1526a849454d5f27689aca54a3e44a5930908d2a9ca9b06d4cabc08738abe52a52bc34388da22aa91526d7086d2a5da3d48526ea93d83ea332324731135a291925a5791c4c1ed3107e22c458fe466d8ab85321526b0d6384b626e5e7d0af43885359c54a44c86a12a110d76a470322687bd51ac728624e3da15f23d5c23e457c35150996cafc7ca267ac3e6a0af8c8f525f1570a64455c245626b103897d163d503488f589a364604cc5606e124627c3ea662a2661ef57682a95c7f1ea3f9361852315f09319f40838c9555e4bc918be5b819c54a9d)
(k 7 5 11 0x43450e0a3e61a852a303129649294cc54439322047c95e4b4da9f310a4a168a31c1e51b03908769928587841ca494a6e2af520a514296a24ec860626421d5253d32c7274949314cbd46393aaf15220e5226e6d4ca862ae11360812bc55c232464c0d523d4baa94409ea48d195ec5420440c8dc30324864c54d914a3e50248d3a54852c8ea3033889d11a48d0140d4446aa50b09)))
(k 8 5 14 0x26d19949c36503fceae10ea515f23862a711f8f6910f67ca1a5ca14899c2384f640c1ecaf2787b48e071922e45cf7154887b28aa88b986a350ac7135878a2869a1d061a286ff282c79188722c853d48c90da08713dabe52e52060daff5c8f93fc7fc0c3dabce20a52bce3399a87c8be3fca523a4c5ca4624c38a2c7b7fc0c3dabe322868312210303435f28b93a7420e4e45c93be55e08594c4c1ed5e4586942c3536d90c7438913da4e045a3522574d3431da1b458994d27b7f91307b63c55c2a91722629b639014648c9195c90120242c3e8aaf489032bd35234e11ea708af8cce53a494f57293526b0d1ea0ea43d0b3186a6db21734288cd3c9b5c887284a7a45c2c72321ecb98831f672f570a744a535a28bd17a7d4d9318c93921c92c65c2af8a8214a587c3443c9bb9c54247038ab85532f))))
(br 118
(br 84
(k 8 5 11 0x1fc479f4868fe45d4c7091e27489c0d4a20e89b6445c0ceb410fe10b2544e1a1414656e8b7f8e1479a43ea1a709414148b7f9ec282752b52648c415153ab1e06435ae22e22e1eb711690a47037f94b41e26c924a2de2a22a5f4e8ad0fe3aa75ae4945064b0d11949483b847d3da76261373da421fd6f2526a4350a90ba5fea11463a4a8a4d0f146e16390f5c90545c63943250857495192891498e11f69281bfc96a064ec4cf6132ff1ff3721e1ecbe9d2e5168d)
(br 78
(br 70
(k 7 5 10 0x1ca3ab1ca124a9c87128dae1f2a325a9948cd45c93124b21748e9508e92972596c644661a1467f878a4c8c428e2e97f8f521438cbc43d0a3d64a3d47acd4859ca8c52d26969c2e92fa2c749136b87497d063866e4dc7fb1c25b2589d2e3228424b355087cce50ad71fe6b92d1064b4bf399abd61e7b0b61c417d4243deb252144290f7ace54621a4f21a93385190938ca4650e1f210f58792389cb5d29b)
(k 8 5 13 0x1fd0aff25a929fe13e7f7acd49293551863ae422a917c8b997a643f8ff4893970ab47f9c22274b528e196ba5264c492c4db3191257f8498a0be516716b92d3fc8a94b43e4a22c9383824e73073fb5e6a126494b63a696a5116498ac87cd2ce325748d951b5e32365310b63946c94ad751c948a89343c49916ff928ff14615c6cca4e2485ff258cba536bf1061f4a301ee1e49626ada582fa0417dae7b4287d1f2d78a9fe6a45451894d2c5191cf7253fc8a8a59fe4a3a48122aa59ec3d8209edd27f2fb5e324544566f07232ad12da592f1ee2ae97087b0f61ed0a3e5198ac944bcb625e7b2b90f48c99bfc8c9c32f2fab41b4fe43cf648d0f299150a392c662607b51c4c96a2ae12fba536a1))
(br 108
(k 7 5 12 0x991414d6524097291045ae54a4cbd44856e116b75cc1448892c4d4a2dd73190814d886a6dae21ed71134dcb532bf1ea52d2248d461298995a9128e321ea8512640cae91041a26853ec356e3a483c4c4885697d2635cf62b456d2d4a29452c0caf2921e13e853ec3411320a15ae2868552a04fe1b43d8e926ead869841eb0f4345464b1342a0536a1)
(br 99
(k 7 5 12 0x10308787bd44a5fe1a4938ca6448ab422e8321e7b4285c9b44552236a4c1d65e1d4f60f71536c0c854c95ac909b20a4844d9fe3ece61ef520e4d5079ccb441642484d703489254e452a4dca17c82a6c9089b272a58784e4bf0f64bd4828a501f935534cd261e09f4391bfd0a8d)
(k 8 5 14 0x43c7ac34878f586dbc86ce4b0c0c6492926d4a3255a0fa6bcd456a6d42525214e470d4c5292d4c906385436117a35d429b36c54142e9046ca66b079188d1ea818790f908c919241a065a046cd647071537ac3e7244c8ca3cf5324568b732a862a10590ca4828a18a92d89d86069117e8783ed26462430526b237a89f35c6b8bda0874bd54214390bd446b5ccb0f1ae4a493058684d8d726cfe471924fc8c18d422a7433f846d243a543257aa270f09f5290d143156bafd020e934a94c90d28308d6490511ac941bd51e850e144e060b782a2703226a18685f26c8aa06e14785f2322fa0c5ba6c8191540d1ee10854c942d708d87903509052fc4cc3d6eff4590548c8791381856a8441d332d9b9948c929819928f12550891a4aa14292381bfd22e5)))))
(br 108
(br 130
(k 8 5 12 0x13526e4d6474940ca91620d26d24413e854dc257a038c9d3eb95a842af423259949b43d65e5d0da2142da7cba83528a121a35d3e46435e868505d9b87cabe1b2740ad426f35428bf0af409233793af44252394881102699b91912d9bc9d06a551c94a58d74292352ca5abc49a52d7388a1048a8c2e97e9f5ed64534968a35ed064a810409fd0a242484bf4faf4e2930b9a68bd9b87f07f21696b92b2a6ad63fcde4aa5939530707d58883a0c434869b426cdb252f92924ac741a1542245ca08549d0291086c964e9b5e92f27a3e96c18f2f42a6c22d1e40cae204479f46d58a0d4ab7)
(br 124
(k 7 5 10 0x1254e49389b42a84409359ca0e24a9ab5c9b5fcb483c3c13a7549a0e49c9aa6e1a4dc1f64f0d96841cd426d6e8587ab4a196e139a2cdd55083c9d3235ccb2d2120e29d9384cc9dae49c93c4c96c2537255faf493a5a15b3514d8383f90620d410fe31cdd032551c9d5eb5)
(k 8 5 11 0x2d50f849458c90996af4464bf0834795e5cad603251622c55a5f96a17aaf2e6320999aabcb987c3449c2de97599287f2de1e2a696a8d6af5136588859a909418d7084c9546a55a89ac24898b2c9458cd612bf081c2546b55e890a74898d790a843aa324653aa5083898d726e42b1728a32745c9131629d50a6c27a8550addeb230d22649d868296ba7f7285cc3481abae58c91323228e6ad71629b20e1fc9d86a264d612bd06d4db957e2a32f0339fd4a4dac48989b588af4dc44d6e4dac55b0d2064d56224b139ebd5424d481a96f526aae919818b942c348993584af48493710384c954629af583a956b29)))
(br 114
(br 130
(k 8 5 12 0x8192d20691468e1589e458b242961aa907fa45521c246522529c4869fe838187fa0d4249c87bfc2a441a961b0342891bfc8c891bfe520b187bfe92710a94987fa14f210f7fd251b011c210db2d664e43c81ad5fe08594959499a47b57a0d5b4305ba0e065251515aa170885142a4ab5ae18ea528470c0c868c99aa146387f94834a854b8c952ad57cbc9a843a1a4d55e83989ae17fa4d2d2113164c55c24842b66e2bd3786d641a5062be1a23e6ec993893cdc38c355307)
(br 148
(k 8 5 13 0xff1316eff26aaf0af44d035684ec953211374a74af15f0352c642828ca754a5251316e1449221aa9589a50a5047fadc2956eb181afc40d4624d13233035690352ad4979137a889a8e0644e7a46489226879c61a40d6a13297852a0e86f544c2c62b032273d097a06a541a325bc34da3d448952b73e90f0b7293437ac551342b243fcd78688c9ec91d2419692ad89849692ff24624725a4c4d0a13951c8c4e5930d7a8c916f7f8d7928a32d4495fe6bafe830d0992bb59015d23673d9471392c66068d)
(br 127
(k 8 5 11 0x3dabcacc348692191ce422c22c8d7ac061e2a4819428310345afc7ac3e1ab71415291a1621fd07434e846b241ee830f908a929493ac4274a1ac88317fa1a1457aa6830f07b50afc14a834587f24e8b50845834a95074357b261ae90d27a84984d9d61b41509c23d434a06bf11622e82568568f69b4ea85620a9a0c342a4748c52b522314d28587d242dca18a4a666a2c49d56c275336da0a161ef52461b4b5a0c0d1b25)
(k 8 5 16 0x2d4ad0c97ac4c9ca6e1268f5f8969fd9315083808a324c28cfac71069d9ca4b190a95a8c9908a51ec20d8e272a99bb262a2744dcfa4ea85018ccbc70919898d7106e18a8854642a52681b8421e028a843c1e8af5479070ce20ca121458c943e94a06d4c94a57b29621365b46ce54620c46a4e0f1325e2be0e314a389a33312ba142a38988d127018389916e97b2497a4a2c672a18ab858e0eb491074285891b6f74c3c89858a269b08d9ccd5eb250af70962294af2c6722bcd74282fbd456a6e1e3a462a14629c256ce627211064c8d73d56270c541432f7088d26c50a8e261af2581c653b23))))
(br 116
(br 78
(k 8 5 13 0x43caaa331748c878ff908bd43e122f457841a06271908d20e272396b145144588d3fbfe1e247454248b8a591ce63245c9b88b11a8f8cbfe4e2948c9f2af0bd848bd7fafc3fe124894a8d62c944b64e515098c83dbfc465f28308540a855e4942143a9ecff2f8f217d1b0f25a1f345a18bebf4d8bd4a493c5c136ffa1c3c5f8af41c654b0d1222bcc5052c95264b55f19418f924694a141fe2e35c6bc665235c51e4e917ca4d7e07591a6c8c88cb5d63291360ff471ae44d36812a85d0ba7b05d2fa6d22f91264bc813d840ca52d8985724c7b41c5792397cf491a6f5541b85431514170896d2c44ecec521215e269b20e8b115929391472d13658c55c2a19187f11a2bd074904dac54248ca4bfd1b2511a26c4d9e44854a83a0b161ef5)
(br 84
(k 4 5 5 0x10d2349aa2aad04dc8c4dbfd7ec5)
(br 99
(k 7 5 9 0x25b178ab243aa6c106858b90d041a162f2d6493925b1787a341334104cc4e2e09e7b57c650648448682f506943e2e1e489a146991cb51ac51199a91316309213239689ac252d07943932af26e87a161a25b13232af04da13239a84d89133c4e52a108350c7f57b262aad)
(br 87
(k 8 5 11 0x132bd18af90c57c97aff1175290d3fe861fef96281ee5ae125e4be2a22a6da68454d26d86a9427cf99a881212a586848be62aad8ca0c7f90f408853e44b66f3525a93943106a1c66524dc9bc666b15568f50e115b1940929a1a2f1509392f8ca0cda4dd0b0d52a847c9352b61a1455694b0d1fec5908ff27a96b15224d490b1443e7a96bd50a45c12c99979b4c507b0f67f94ab49b89162a046294b137519e55b351295692726aad122c540a162ac9)
(k 8 5 12 0x3e4424919a51ec51134da8448e422944357f270f22c5032384af486886c5c8ba45928792113546cb489909478d708996c4d290849b51aa52f5033991bd4324b1478c9528831aec90b18c9234d840ca44dc8dae2c44da066aa156c542fe4e22aa525ac947887ab42061ef510611af587a961a2048aa4f372261aead8ab24649030f7c8c910d4d66e87c4c9ebd6524951517a7aca43148d7a88d84a3c3885ea2b4592889cb47ace45e88b286a70915b159aa064685)))))
(br 112
(br 90
(br 86
(k 8 5 12 0x7c92f849430eb018ccd5032861230157880d1507939438192320683207457f850e97014dc36aa450d070347c148095393cb4419274090928a48caf2935884aa440d2cf64244194b4389f30ca43d942ff0fe4068a28c5462e693e44f47a9f938a8c04c281578184ba91a3c5162e7c90130a065a4b43388cc04c34b212a591a194d2a907f13e7cabc91d15021373dabdfe3d1f2a290913e8f4d45365af99b8f97fc9d2725)
(k 8 5 13 0x2e909464daa51f21842a4612fd251a1ecda930da4191597897c56524fbd47a9522050911e4ec86064a44eabc2869d57cd42050621e4648d3713748cae835089b90136a04a1a755f618a88d05d52c548aaa40b2a53688d7aa3c4668a96a6a08d8bd144b6133793857ca4f90a194a126d26f2d8aa064aa32429484debaa4c860a2624debb2f26f298a90525e9489b92941a85030f681db4fa07b49cdd3b15b08b287b57c14a5a26f50af41a6e1ea45a0c7aae51e20c57cdcf715a694b14a08191a2e9a4553aaf388a52fc06e813da4c3daa4918b92a65e2af379492924c45652a50f6a9a69b44f8b98081864e8f49a364b07))
(br 78
(k 6 5 10 0x832720ea8320e8b4cbd41f3590baa32732d4188193557a8e2b19046c8e2644e0e4dc0f66b97c91a0d622471325b3740ce40eb5d3dc1e2aa1)
(br 86
(k 7 5 11 0x93c25051091068f82c0c48cc20fa48e4a612d883818829234686184c95032d1222065a06543c25923143ac243a9943dbfc96a3221c7b159978ff3d9b612a19287b22f2f08393c841edfe3141ac8e41c96d0e4e4be06810f6ff41a460aaf1460f7290f691bfd4211a48646ff11a4f65e9090196cde0aa9)
(k 8 5 14 0x2a412192a4e9354c1c509015488718f2181a8c2c6065789f54ca9c5c935f81acda38b1d030359b58f2d0da9ac1c21d8e31e9a08b63a8c22d8e9957cbd922a622e5e24448cb44dc8d6ec750892add070daaf1099286b1c48357858a123258f2f81a8c4bcb98195ea982a9445490c160e2848345448a956e3fd5e25a1b62ac918e91a0a7d22e1054088bb258e9141858c0c4086d949373991a3546f514a36879468419b64a213233488aa72837a83e94a832468d8181ee069125a2732d3e903488819b44be06918288bcb53283119416060db234965a8d63825a4b43912831221228164c1d5ec5))))
(k 6 5 9 0x22ac94088d4ec1c829438789d16a4913b0f91a8c9a89d2473597d6c24735046c2647395197c9494649c9192958a8d3a1ec87a6450c50e732991a8d1a49c91a8d6b25))))))))
(br 137
(br 77
(br 81
(k 8 5 12 0x1013940f7254e885465ca17a9d23288b94b63840b27b88b966ea108d768af7c9ca2534f0be4b1299c8a2d052993dacb6284578e51ca7f9cca4488fd9a87f08148d150af99bb742747d7a8bd7c82764ad96e8817092d4a47c8a3ce652dd10ad980915086cfc50cde2276a527b0ed4a64a8d72afc988856e8469fa43ccc15e5f92d1ddb0f056a043d502916e81b62a81508398aebf115569da72a84d2314399252bafc768bd48a843d4a580b76820c2204ae202812db742f85f569caa1588e517a811cc72a1c7a8e51452fce64a5459c9291d33972bd64a24493ba46e9ea0dae972ce542571da1d2ad246523866e396b6072e93958e1cae915a515cb25145252a2ce44a672e592bd4569caa12b96d1b23)
(br 91
(k 7 5 10 0x22aa114b96891509268d1eae122a425153a8454d2754990f7a8a1a1450e5291856ca4858ad954196b743e48cca57a0e686af4398ed94d050a48c1ee1a3e58e850f963a454215b292823e9cc21ec7505f231e464943e47b28ab652856e891c3c43e1aad1357cb74f2d9)
(br 61
(br 110
(k 7 5 11 0x910da2baa4a5962730ff87abc3f84ebb476919b2bfc1991550ca55e464f94a42ba58d95ff0f0b126ae110a9abe53b4b9c89d1021f23b66a5f1297693c1b2ed579453b4b1194ea6a3b5fe26aed2f434d96530f92ab41267f4e82b53b4b8b8ad0e687abc48839a453943e6ad97c89a96b2666eaf0999290f99bd5fefd)
(k 8 5 13 0x3a42b451578fd6cbe47f8e63941dddb0f1265e87f8e5389de1ee94ea348787cc3c94c555a5488891551652ad24a123298ac64589f24548aa46530f4e87aa75c21b44288cc56ca21623370761fe85748ff52e4b0f1251254561ead7f856c4474a4b0f86aa417cfe48915119176ca5162337569190ee5d119b2c944cdfe2334ba3ba61e9d7687a88cc955b290ea5690228e24652e921a08a5f0da4f4ec961eed6c88c813e329da389d92bb42c662266a3bb64a749154e66eff1528c85705751d31b2abc599bc45caa101427d142853f41a50a7f88b947e8a3b9622ed5490d21afd10a21a9c9ccea4a4b172c45b2bf))
(k 8 5 12 0x2c449afc3f95e245236cb74204ee8d04e93c43d8e774694b2532d18f232470f50813cee8d38ba40ed1fee550923495baaf35891b94769ca0aee563a841d427b958e8d3ba646c8f9748c71ca275da06372b1e46774683ab64504916c9ca7f5f84315e729ac768219de1e31e46e907f768ed4f9cb1150834ae4266824943fb65f2fd6ea149191a2bca0b65ba2bc54bb476b661e1fe8d7287f12142858a65caa1888d9126bf1523f95e6c89315e754c88bc044ca1ef942b74728dd43c48dfee563a35fa1eaff3e4232e53b92325291b94396469d24d8e8d0a92752343cea08596c4411a7763c8dcaa1748f9163231b22155e2bcf2dd0fe45476c35521cb114a43bc8d8e4b494b0621ed73711540c8cae275623742b9373ba743f8f221e7727b65f2a11232528572a355a2b))))
(br 61
(br 165
(br 78
(br 136
(k 6 5 8 0xa3bb4c52cae51da0ea94d7dca7d15d2ba4994b842b55e46454ab5da3d5c207da2c65caa11353a871568fa0831c4baaf0714de327d729371fa4b494d8e12ad2322ce38d750394b95c2b5)
(br 118
(k 7 5 12 0x1354a445483b943f6e224b2972d252626ad7969473a49aa4a3a525969555e41d252863a5259493db31902fb95264d65a3d61e8d1378caee8b945366522a448c664a1aebb88520d0492d1c1f55abb88cdbd37a3856aa48228e54abc96a44bb358391928a3d62b292861b2918cc94465b32d74a848ca2a949194a5b2464a92444552257a64488d93d46d4c93e4add)
(k 8 5 12 0xfd13941dca1cb073f56a4e496bf5ba933d4466722b4aed4d153d60ea115a7e9473d42652284ab42464a36458cb535b892d10a58b6672fd6e82f9fc26a62ce63216b2d7eab5c20832464aa9c65d3171ae3a68e1c22bdbb65a684e5b25abf43a68b199985a9b2fd16a24dfadd98856ad4a12cadd03ab75fad99a8a124450aded72d41b2995bd224655edd92be40e3436e846b96321cab51b2dd2846ec548abe45087ccd4e16ece4376862c457b74fe54872d646ca463325568728d99293f190e58ca3492840b5c913862a7aa85d329)))
(k 8 5 13 0x2b40c942cd5424cc54629da0c34772c4424ca156856b85f218a21e326110ee188ad41cb4788aa40f910eed56a84fe3243750a9f0da3f838984854fab48a8dd38a641fd0a7a86cbb55aa1578a11ca9f1c23848a9c4854f8e150ab56a12556b84578935b8af92b74444fa57b955329096a35da26476ab6521fc43ced6e8ed16d92ad1923b4723748938a655e3b47901cbf5ba996c857a5aed4440e4c94c87290b0346ca552730c943c245f2ad192bd10a48b15d20c574b2418d920fe6d50c54316324652d12d62ba5929176891092a027cb75fa990fa1ae857687d6ea85b21037c8f97eb7450b6454c69338fe16d224547ed247ecb43ea6e1ec453e0dcd70b6ad50b856a81))
(br 173
(br 78
(k 8 5 11 0x1ae70c852d1ba395537b25a4b6223fd1192c0c6b9391eae11c26bad65a4446ccd4e58c88526a2b69f250fd7f8ff0adac9474f9ace5ba050ab6232d24a9a93572c66be5b2061da8d1eae11c26bad65a36481be4262ff42bf47e9da0ed236870348c947a857d05f215f417fce5ba24a9acb4e524a88857a8e8e445ca28f8727d747f8dda39cb030b6285463a457b75fe364ff88ce63283054890a851a857487f1cb490fd0be7392bd56206cce5ba365fb317c854c84549457ecb411aa9a387fbf4a9a0c95db0f)
(br 127
(k 7 5 10 0x2153113164c3c98b74748dd3f8c91397eb748c959262857ec3d321428518a76c647e8fd42b241db4513339568753d4a193c64a15fadd48abc3e48cc0d5a3e4e10e181c4542b50a18c9ba0c9769cb491cb11222735f90d4947ea4ae51312c6cadd2421434901da4542af92bb61ea9)
(k 8 5 11 0x4d448be5d21ca99888e5afb243b64add10a6e921234dd76c3c1b2f91122151aed1ca192bd42c4546bf109aea722ca851fa76abc7ead66228450ab4b505aa0d5b171068788343dfaed9688c9f2e9206dd092a352243dfaed08318af974840d06c910b0f76abc3b542222bd10aed5f9010bd92a45bad90dd3e64a25a42b6622b5a2a04728a15a892b75f224a9ca646e9423254635d6b410c9264a188cb464a06325f35f2d8e91cb111119c8ed81876ab4a157b24206ed1397c9f54657b746e8d97c8714d462a1472a7ca188ad506364a1943a089faa42bd0a2bd534192bb61f0d)))
(br 155
(br 136
(k 6 5 10 0x890e54c8ad1c2c539546c9034b24b51cabf909010fead968e5c0a14314a2ac470ab5cb39139728bf768b526aa10e55a872c64ed50d955aa9)
(k 8 5 14 0xa29bb1922a6e93aed2128aa73291ba39424632dd64915375f21bb195ee044ccb51db351da3e5fa9cb746e86ec55dabd13a0d77e9842dc55f21931576a4e3215ae117e22aaf2a59222ac974bb64213945592e922a3e456c5672dd192e59483966b1922b29048cd62a455c272c1c728e5a2894cd4a990876d1c768932a55b351ae50d5b298aba44a4dd3862a485cb3950d941432c55b298a83fdfa854d494a8d923f5c20ad90bfd29729351217ea148a9d25748ad0cfea108cb946bba44d48270ab5429d08cccce9a3849bf48d242a156aa5db491d20b63747a5f152a1568e90399059281768e141c728d750ba483876b25d2810b54088d2b88d2d4fa384e92f891212dd272e1102469c25b50ab6532d))
(br 95
(k 7 5 13 0x3fd290e513572cb51232464af51a1f34525b6f488e1143190915eb741dabd40943aecb4c2252e12524a65a4a5eadd12946b96721cb112422065aed1923d47d6e9cb2942a8c7e9ba4a65a35cff1fe6e9294465a61ae87eb750ab503fa14bd519391da94b5c4e56e7d5087d215322dc9c90a7ca0496a327a9cb2948b643b68e1db41998ed444e6264469cc39469969f61a1f4e51db111ca48b6652a9)
(k 8 5 11 0xbd384287033a652e50a1b5d625e9ca3965aa10ffa39112067cc345e9ca3950b295184d529a3b9552c9088a538972888cd488c0ca31fe28d934f1197288164ccdc2b522a4a50a203295489d0ce206f951a4421652e5928275fef57eb742b5ba2bd9232464cb50a25b2925b49222c925288b96064a4e11cb190a2a752956858d1442be5296cb767227aad0d938632594e128afd6ece6a611a70ab4e51b240e5ab51b22ba3a51b2972c6470a06c9058cb55a253151fee164d3ebe5b)))))
(br 53
(br 165
(br 99
(k 7 5 13 0x3d49c9d2a1050b25d3170a174ca4043a15427eb75921ba9307f6ea85c22dcd93754a1c45a9baa910e6c9baa510a3d5c274892c5dbaa122d04728e918a284529437772c465a0a5a1ab450ba42a542285bab7949a46e907102ad488489b2ad1025043eb656edd50be47c849bd56e3d5fa70929728c518a72a449492996bd5d28d)
(k 8 5 14 0x12d03ad25324b4f51fa34a4a32839a464bb4838e554c74b2443b754a286c908cc8e4add4cabc2454a0d29124a3e5fa5ba65bad91d23a498bb60e2849cc1c9a8a19caddb226a96ab427dc2671b22853170c1d6a0ad509f2e90853f8c962bb4509016eb640e2d98395ab5a2a0452481c664a235920d7388e5246329f15a888569fdd2a115add5783fab456a85b21427c93e46a22ad5a8a0aa4709197c8e588ad4ce3247a881c9492925b3c8ce68d15a264ad25a4b55ae95089924541648e507fb2ab5baaf1ba468e515add32aa4568e51261f9f2ad6e8e93e542d90a4a1c19d26f9069729429f0ce919154b5ba8156ad6860657ca8424c87a65ba102f950a148791a2b4d9126dd32aa56f290f94882da44e2216221c4d911aa97e92910a830936e8ed46aa56eb9))
(br 145
(k 8 5 11 0x244b51da215ca2144fa45ba469cc285da19243a6436573112b55e1924d51aa90d9568dd1ca6e95d32af2a25be8a6c8e53755e3f39d0c4f9b25045093eb54084fad488aa5726703754b4139adc728d9848629fa851caa51fa1a50aed878b73f4b7cd5090fd4c8d285648850aefd6e92515c7e9ca5f212d74692d1b2b7135848f596ba4878ce122f52b842bb55efd1d22bd0a5e870d9deb3916e4f8ed4242dcfa15d223655efdbf9256bd1502a3)
(br 135
(k 6 5 11 0xe9235410afa0c9450952b7282146852a5d2374578dd1468da38a32948d0ffa1a86828510d5094946aa64a1d35d2a428d028596bb47f9393a68ef9)
(k 8 5 13 0x25a6e8a5429dc2d602b91113b96f7b0f94cc0c9685718e5f26a729211432d24496a145764ba42450339518445b2b52062d64e3246c8e196a043e51a4d4f964bf6a6a3af96c5a9032230d2d44fabe424c4579112be72818fd15eed42c84868d9888e17ead68226af9484b7132fd1f23f5ff390c7a184c93e651f24ca462f252425b8f97e87cd147c972913fe4b5f090a149cb656e4e4af1f29cb6436672215db679287ca8c0e643d4db2997ed05ba0ad4d5b25a8ad578ad638509fe40c6748ab499b3d0c285b2b72228198e2049f1daa11dad9a9a8e32244b518a4e542c7099364e108d7ea44e95684887370bf4868f53990ae964c5c9a85f2bd0a6e87eb25022bd72ed0c93656e405023a4a1abc72a844fa82b5868d913eb55cc465a83))))
(br 131
(k 8 5 13 0x769fb31142528d94897b3918e31dd2285c222aaf76cd46c8a9a956a142d916a3fb858e284b518e2d5b21fcc750a14639c23f5b29922d046c89915a830ed578af2d5723958e93918b50b540ab45c8b931e32364e531512a517e990ed40841b94e163a8622691da3858e2fca16c8498489fd02ad3656af9096cc4e618b2d3e44de22e5192968e59bbb55e0932a68156b856a9f0e1142ed988fd9c9193844988187bb66a524e10ed6b94ae9125768fd918ed50a147e9d270a668220c8c94ae50798cb84465355fbb43957e26ae15ac453e17e5a8936ccc45ec648cbb47e96a465db2514224d0f76cd5f29d07aa5a4b66263ba4e1132568127358c94b67639314eb96464949aba5037c8969cc8ca5a18491409411332598a75da8d)
(k 8 5 13 0x132c91d20e94091e3217c4ed05fa15add1ba2b46ebf5b2910fd4c8ad508fd2b5ba9d13a64a143855ab57c8e90fd1ae854e97d1a930911da8115a509bb35578d7394525d28d09996b753a0eaad2156a9f04e9b2dd0f96ea15fa122a1748ed4446cbe4488a16bca43856a810ed16a7d7ca747087cd9c7c93eaf6e92d4dd497ed4d5a7f13e1f25cbf470c456a0c67f0e1889fa930385d32996d4d8e22afd0dd7e883708375fa41ac5eb231ea0b18aba5c3291baf914a4f9d270c453a374385bac71ca18ee542c44292b95a87292d6ea658e35c4b53edd4ebf43e49f13e488916ea056a2843b85a8fd2fb849149be43fac49f4e8e563ab6d667)))))
(br 129
(br 61
(br 165
(k 8 5 12 0x374969295bbd45ba0e31c9918b4f1ea325c3011ea2d5c30797949949470b73b44c93ae1418e10aaa9133436ecbe63150af829458b8d711e72b86521c3459c84a5cae15ba0f1912925226441a763262d15ca848c52b5290c54cb1c76aa413250a2e8a32652e51450af3142fa866659e52e58ca742b6e54e91e3258e3942bdcb43949334be0e25a9325e43a3e02b570c442b5da374e2222e58c8ed62856cbc4a543511e26eaa4c5988b746497b76122745894351272275da72a341e2d950addea040ad55a82cfdaf25)
(k 8 5 13 0x232465ba374e51dac57a9114a5c22d49d192bdd3dff330e164a9f2f1291e32537492891236526ebd4889152d652414712b258c644968a5ac467ed7064c565e16b217a8a9222b5808729075aca44693ab18c856c649c9392662b2f6eb844448888d1fce7296b892b95fe9988d063a2af5a7b865e5bb586bc446b911222d77fc94495ea273197086b8997fc946b92d70c467e5badd7c50d25828e5424e1889113d44153944632e1af8f51437888d6ec95fe16a6bd047fc64849af119f876abc8cbfc989feb71454b4d98cc444898e17c2faddea1db4357c962e83))
(br 69
(br 165
(k 8 5 12 0x2e4c54046ca7243841ca62a212d92461a5c2e58cadc09d23d6b2f8a87aac47690172a342d4e5a487a9a498a928d78870bd446bb5728715238abe470725e2f47cb751e1da5eb656e16e9792c5796f234196723498ac4f920e58a527cb647c821d1b2383bb6722a4f980850632991322c51af5728729f2996bc943155e3149d988b514b0908ca0e0a405055aae5b212339adc4c9434be52af728992032d16b290e54ca0f77047c556a16b2d80cbdc311)
(br 173
(k 8 5 13 0x18af90b1828ff49e423646cb9632b71097c8dd13aaa9cb271ca5644c9f25ba0c46afe674d505fe2a46cadc93a8c4c54a849b28314a3661ad782c94729ae35d195f8b511970b24709ca8290d648d90d2e58ca0c962d4b12bf4113958c645cbb480b867e2a45b8d732cb45158a6909d264b641886a147fa1b7734905106a558b964f11212629277a893bd472858a3dbb19a294114a215092fa35e22a47ab64e50d97a8e58cce56e2c45cc06222a49cb742d5fe809a45b87fb7633411b272ac4519da72a364b23)
(k 8 5 12 0x72c9484c649c97d07232234f992a0e1c4525cae188b5c46470d3c9615c70c45ae0575191ad7afcfc3942e5eae1a7cbc236523e5251f30778847ad441d6b017089d10d94a23011ff25728828f99cc95bb2712d6b88d1ba7307346bd4388b5132bd9284cbd51a252e588b5c9290d0b12788293eef25a1bfe664a51112992bd45e87f828a9888994151ad79f8f90994151af520a949293fc92ac622e50a19f3393964add93afc11add848b749dea1e454c5493d04b11c215e4e8d0bd8c8e53660238472c9c8a9cb1919246bd672b71ca5c8e180c446c84e54aa923480b66123744796e91142e57fc96ce3d4e111aed1ea70c0492892bd5e244525a2b960f23)))
(br 53
(br 165
(k 7 5 10 0x1e276d045a85ac558f2f078b5e8218eb597c9472a02263111b22bcd963cbc6288d12516b3154d05e32383a145250748883c8d1a18a23291709a448d2f4892f6ead5024bc2465eed15331639571c2f918e394e68d1da16b2f988b51cb1970d0c2364ad794ab42332591846c665224b19788dd097b248ab768ae1246376861f2f183c655e6c9311da2353192bc55299)
(k 8 5 11 0x12d09928622394ff92cfc51c9c51892d067f5f1f216af93b416af99394152bc47f9271f29135d4699928a50d2851ae993fe22bf067438a90e552909449414089cbe51778a8d7e2b41c5b2991174885724a9121263ddcd22443b522997c898c64e1a0a8d064b0a97f909284488c528612424bef151876d1454a64213593b484a05222729178a8e4a4e545204315da3c4b2494a96ea645c8c55244b6d651cf64a691197f9090ed2f4bef151856aa457dae10a84a44bea392a36ca46440552394a38cc9454c468323))
(k 8 5 12 0x836cc8c6ccc46cc64918e1808c70d7a2c8e321b3230b191c656f391194b48084e9c5af412122e66225aed2621d68a4653ae5398f50e21c5e2e56ba3647070d95b98a8488cb657231449ad5c311162499299f8b731646544416322f450ab56ed984845d4a8f0818388fa8a34295e22fe82366721414ca452972addea4a42c541479bb190a56cadc8c891c1dda8d5c8a087146c8c415292d63246ab5af250b523dc20ad92b643b4e592a3422a9d4c8ad3f9111156e96a4b47b869f2f))))
(br 77
(br 70
(br 81
(k 7 5 12 0x38456c95190879281a452a164ae91cafd98c3c2928549d222457b0517a484d73865301061928a148891122a120a2b49cc668a2464abd6e850ce5d30905f87842c15090be4e52217dbb0f1222fb9443a0a84b5e8a4140bf4ec95af0994bd48b874ab6ab892b95433110e283312fbd61e0876bce44b58a525eae920296c96120da5250948c960af1)
(k 8 5 12 0x82bc4be20aff07998a0af12d85f1343c6632d26af539adc16299929fa94810b41aba1ca0873132f527addfe133252624a64ae9788853f60a286328b1ca14376ce44e5da09140ce64b191497a8a3af447c64c592c24131a0b157b0e34326249531ada5e5f29c3dd23d43ba2c5e9ea214ee55213312440be7529c3c7aa32e57ea747e850ab61242482b94992424be0a45e12ad3f6622dc7eb9484942ad8c8fd1faad14597a448b897c166210aad07745d0dfeed122e10993b96e8cb94488a15688f70c264a46472926b71392b6321db2587d0c8b8978ef2516f2d87cc49c9fae118a314ad1435b9ac25d2c7))
(br 110
(br 81
(k 7 5 9 0x4246c9ea4ca4476901142ad408ed4cc5463884a14bd4788a97aad2be86243191c3150a52f6122f62b5d9bcbc49e022f4991325ec0450b844cbd4a293a22dae2b412023d4d91b2bd8281f4e64ebd61e2f494a32ad3844969294bd62ab1)
(br 86
(k 7 5 10 0x127434cd52ff1629d0934cdfe085979d53aaf0da45502206664648a91ea5d0cd221e82cc45494b0997b1c4792993858a74c718eb7212276528f98897b1c58a744e89d13b09aea3eb61c30115e13ae115ebd97c2493a13152128a9159cca66e5b25a4e92246423ca215f053cd0c8a90598c94d20a7090a2af4f896a056273)
(k 8 5 13 0x22a84a2c8aa12c727c1eab18ab944f89d3a97a91232589ca2b7570734f96343878f513752eae514b2c3e86af2a4a0b1c4584595cbd1ea7547a462a4e4215724058f0f1525cc87d158f1597a647a9150eaf522b414c9450993abd56210594b94828ae7520a1e3314be1e80a15b210a709093648552c04a08284fa43cd2a598b946c8e14c8a0c550992897c1509989d58eb7049a4449aa60a2a48088148cbdc243c4ebd43a88cc9ce2d95884894157c543fe826cbd449e32e5131878af8a87fabdea465ca7d07ac049f1fe63c5e828515e8a8ad88e6b394b17f897b8531639d532fd)))
(br 80
(k 8 5 12 0xa31fe8713a9c8e513ef51c263c44789478a887d0463d1c4fab67ae9b393913b1122287ba496911768a34ecc439672889051cb11aec66b65f109415468882ba05293fc51902414f23a8ed5a1ca9117a275ae13b1172a8c28d29147436bab4274ea4555a2b43aa75ca9497e324d43abb422e22e50ae93c544d6521e2873fd291dcf5d3490ed88893ab60a3b4e517a13b1172a8c1da8895799aa4394d2a3438e51da72c444e9472f2fab6333716231cea5e8c72e8e50ea915b83ab946c85f1da5772a2c6c88a9b5caaf4c8b1224bd51887bb476cdcc71ea3fdca31e5a1466ca05db4115e205e29f42815546872128a88551a045495eff1cac7568549d4e510a728b1214ea35c6b85b3aa165e22c6ba04504b67529ba4408a2a6aed97962ad0b11ae8136a8d3b25)
(br 95
(k 8 5 11 0x34adc2228f348124eaf5111968da6958a2c94872c44d24943fcea1faff7483aa4a8abfddb4142aa43d5022f427d7a850e95884fa12855e94c24a475057ab739b641b2817491e0eae51ea07598b951f110d95e85722ceafd0635e8851b42b9c54a35d021b25722ceae9a0892b6424ad72987117d16e9116525ca8f58a74478ed0e6d9408a53b4e52523164a911aee9109405b274af4d22643e88a95d3a812621af2524f0196898bb46b9cb454de2207dad9029d203297aa94748ed7aaf682a3)
(k 7 5 10 0x13a1ca6d45a9422ad75282e9156ba8d3a811ea4054a991ca1c49eaf5d21dac510135d46a5929a456e0214ae522f015b84c93a5ec3dd227b1516e276b70f92d041751e245d29f222058ab5fee58085cc444389d72a8c6b9fe997a8c53d41d66238bf4728c7568814ec45d21d23d51524e45501a09a49f72a65e231436562b71720dab172c4472bf44f91558ab60a79)))))
(br 69
(br 70
(br 131
(k 6 5 9 0x84aa50118e03f48bc5eae50ee2147772d2c265223c5ca132f18089d418fd264384968d2914cb9474dacaf27152414a1146f5708a97689924f3709993949297257abc5ca87)
(k 8 5 15 0x54992b71394e9525eba4728bd4c9470124e7f97afd1e2748bd3f44b532ed5c852682e50a2d0e92ed2022932572adc7685898ea12f45a6827697b4992ba4514b992a625ebf47e8ed3f5d37b7f8a4bfd2f04882ea74b139d0e4ae510ea3073078d0d32ff72adc9c9460e69913b4b72bf4495490b192d0dfe10258a967310a4e686ff4e89d32421e868524a5bd2de2e97ac3c2fa6e3849ba1e4a31ca914a24dfee55b870a8c7fa5aa97ec147a97a1228792873139938a97fd9d6e10a51b25fa24a54a8dc20e2b70f5ada6e54a8c7f8b7638a6a6f2751a0c2a870cb58a27451a05ea0af271c42c53a8552d0612239aa449873929ea9d3ace412d92bf44ebd56228c1cd3b255ec3dd309))
(br 88
(k 8 5 13 0x314418a3296032d13af514a0bb154ea84146fd0ba3f4e29d8788cbf48aa330902e8bf0f7ebd47f9c2a95f89d43c4eb854210a52a8d92e90a55c85bc64bd08541946fd8484ca0c2661efd7ab644b56e324a19390520b2d0da4ea85c211564a3c64a5b290339445f5f9c29d7a82a64a9d03ca65eafd7fb94455c224f0104c9d5caf5083265ea82b656e1cc54c14708e17ac543891572952ff928d90a313a39a66621329d8abd5fadd)
(br 52
(br 110
(k 6 5 8 0xff384989fea906154a3c72925878e1202ff127a18bdd05fee58a872bfc6cc644198f09528ff4647090f7fc54296134d0bf87c9552b7)
(br 114
(k 8 5 13 0x3a4f51da4f64f371157aa623a51193ca44b5419385ba65eaf113243e4a74bfc5496e23c54ca488adc5289978c1e4e4a5ea3a5fe1e37b3847494d889012bb37b5c9c929d2ffa08ff24226e5d98c1c988ff879278aba6a78d03a87e834c85bcc44456f2714a5f8cb43948106997a92587adc93a1ee90e22966253452acb2d9385ba65eb07788e114af51e2548b73247aa0d4b2747d2c314718385ba966222b2f44426507011323089939c1dc23a5fec7107548b752878c1c6d1923a42dd070778a964e10120de2106f152adc4cb15ea10687adc20d6ea50f292aa5fe85)
(k 7 5 10 0x11563a454631d32c504962a8151ad4548710b988aa56a4144956f095e8418f1529cdead906c9e2b75286494a888a59e95521e64a1e5aa362884c3cd95eba44c955528e97f8ff388a115e75708f521e41c82cc65a41e969120e41e62f1628753fd52ed)))
(br 43
(k 8 5 14 0x45463857b8503010a96ccdc72927404b0bd62a990a6d9dea7fadc93961649154b4d98088308f93cdc8ab1dcb110d9809da4f6323b4c7232ffa08dd1bac90dd4e952750456026ead5464ea042e501648e5283156ea6686075395ba991cb1113254b666efd2923f6023c44cbd4a112250965ca4dc2a49978b950f07272406123f5ea18a52943391117a91152b25d24e43a5fe7ab25da49426542889112be032714216f6763bfc5a8b7928a52866af572852840c5682a3048a650992aa454848cdc7a8f593a05461e4652a4505ea54c5532fd1466c84cbd4ff0a57ac9eceb76edac3fd320c772bf4f11274c472994a97eb747086ed15277ea8d5e3a5422a44795221e4aa31eab73f60a152a30912a592fd202205194965e4b51ee10a1708f552ba6123f452b95271dab91d280d8474c26235b)
(br 151
(k 8 5 12 0x1b309074c266ec709916aa970854ad5b2b92b6748b5839154b42d60ef5152e910a455ea132f5a2b951f271faa28916c887515ca1da85070a660f4b6388c9c2995cabc2bc57ad5724e85085cd2ca95ac442754307ac9112046cae49ccdc829377284f58ee5508855a9fa8710231cfa20499215da1c2b54e5faaf989112d421c889d56ab91429d10a2853ae50bd4793ae9939192228f21c4e91e751115a943070e250b644e8bd50ba61221)
(k 7 5 11 0x3fc9392706ea64a7437ac5417a76a1e1ee91ea7f901202265baf58a8bd3fc0cadd4cabe32fd09ba95ca31c729425ccdd0e31c54a4f3757c441b2852a5723f46e9462a4b988cdd5e2a4579d22a50eed16ea5152508af3a8b752c65ff5b0a98896e2e4988eec72af0fa18ed14a76bc60e2a454c1c8a870d9d8e8896731e0e995788f1fa3f51117b1947d9c7a9fa1d41b54af11e36772c1e4f4b))))))
(br 53
(br 165
(br 87
(k 7 5 12 0xa50b56ca0482a4a1199a992e5293053e97af1142728315da811da5e93124a3165b6534848b941c5262a471529f4bd1254895252482eda0bc60e85083a1d3e26357122d728a1c53f439484968ac512548b8502ad1ea22ae12b6ed252e564870a0542454a0c944c64a28b15a1ca43845164b438aae5ba27d411ea5e816cfae53894192c1de299)
(k 8 5 15 0x7ac3c349fb051ea4b434ab693071ea49cd743dd21cc39a355b291ea35ca194346c3dd23245264e71232990e24c9db0f14942a84a0c960ef1073529072e4e220ef124e49de271039c5e8afd4c8838e2735688149c838bd4c9cc5b8b7419ba49c7e8f187840bf60ef535d325090719d043b9732f06ecbc80c1e4e2943990f7aa656e6942b64132dd34893ab4b7468a1b7421273348996bc94ca3650541c748a4b960f27046a95d30908d8788d22aa57487d2944065a24a85a4a3414942c951aed83b5de210f8290f6eadc244e16e91afd5caa4548c513e71282628a94685ea1c5ea7ce2f183870ae5fa49c93d0cd721211a16e5a9170a055ab5))
(br 81
(k 8 5 13 0xb72bc4b5397a9ae374bd93c0427c42b5e5f0510f7a848d9e4e4650f57bf42baf56b8bd05780cd5fa4b527748e1142e92f673092228490a4650f1fa6ea4a8cd0532394911ba88a64ae424a52229917a4258a914f89142485349051ea4cbb43d60a8ccd42de0a122f587b749289aa1ef52f67309468b727c2be1e2160a3a470c96137f0f54690a444855288d5e8a8c95050e19cc26c613f1193afc70aa28788d5764ad740d1411b417a8e51baa50a56289f2725f46bd6623d41525f42a34215aeed928c52dc6ea346296e4697c9cc9c46a72d7808f51ea235af2582848b744f91abd14a143354688c97ca56283d4f29f5eba49a94a4f87335c969ae9f20a4d5d25f46c9612f1)
(k 8 5 15 0x1fb0524a1ea997eb741ea731fbfc43dd2f1055528495e2714c95a28a997eb645c83887152a1c488fd76a04728e53854258d22ff5684d6721c279394728e57aa6afd39b24495fea10b98c89ca45c221e5cce493a1c8c898915411c4fa737eb7438bc532af09692757a4470b755ab50406868d5687ebfd322b478a66c62844696eb943876a2432a44495ba0fd5e1f5e2990e56e9432132556856c265a8d39aa47f90610ed90d988932b9338ff4bc80a62fd1fb0917311578870a9579723750e495422e4ce2bc871d2265faffab8875bd043755f2f1521dde28db18993145aa342350974832a64a55b8d9265727fa0cb621eb7212e910f411d2405fa4e4e987887bd4a92622be8a1cb0f7fbf682991d2244e22458a1e552294a95b9a4a89e2202fd212328f1268bb251728754a34e685)))
(br 107
(k 7 5 11 0x80a7c16a82a0de22d498a5a9d3ba346c96a398e13b4465b2a2c1572030ad51a215da9f16a4947d57a95e2126f11268d0e5a29d509122126f12e852a4d099a95d10978a051b254e9c446446cc54a1c43c4e2856c9071ea4be2a4245ecb60f270f1b6884d9e4b1921242526e14eba470893040c652538a7c2853ab116a8da288ad244089f5a8b546c9652ad)
(br 131
(k 8 5 12 0x9f08f4ebd42e5313c53ed91b2275ea2f4d95c8f50f5a0a3c84a7d8a2648f11ef52baa4d05c21fa81234245725251b3113a7e8d95badf411325744ebf6825247ab951a772628f1b9491b29127c568817aa34a49b21ea8f3493e3945ca143b4a54ebd51b310fa384a5638b76c8f53f4e14ed04e7631ea27c30a3e8a4c42851b497884c8bd3887ea04f142a7db238438526830b96ca7c4887123301529c28f5a8e50f172c64122e90e220d4ae54f9d420506a14ec9c5e893af60a16b251a5c20d2f11264eb84928d345728a2c9449849c660a31d4ae513a62a8aed1224653a39926e156872c64931927325a494e224ee58cbc532af)
(k 8 5 14 0x1151b22e5fb01122499112e45cad491478fd1fad95bc647e8b92342b56a579a64a2f49d2bc5897ae90b95bb6633091fa1dac5266ae16add24b05464529cb114790511152b1c294b184a22d95bcc409d7e99cee3a48d0d908d74c9d22b7498b508d74a229d1a51ef52121ba41ac5fa385191c31116f424928e58cd153eadab9270e53841fa3455292b1c953a5f2feaf222374e98486ea75729f222848ed5cac613319579de5e50470b1c415e21a5b2915b8e111a5ac2427612bd1723856b112124962e0dd92c257a1c2b588d8c788f14e92d2c2fd1cb115ac9d1f5b))))))))))))
(br 107
(br 133
(br 90
(br 94
(br 116
(k 8 5 14 0x8729693cd44264a15e6aa107fa5a7c2364a9b92111a9ad74c22baa53d6064d64e207430d67aa249aa0687137496baa127ccb2924e15e9b4284a5ea8914e6494a2950a9aa2cf60ee430c7274f89aa244d516a127cca1c4889495766a141a79fe06bf14a223279acdcaf1b10f14a9ac668626d1221c26b374f8894dd74c214e26d373f95d26f4343c96064bc9f116a7137a3c24444eaa5242fd04f985194debb3542bfc4d87b29c38a6e0608b5293f3726e4e17e11c9626cbf7f9a4a0a7a5f83491ea2a54287f2bc0e33557a6cafa942bf2549d7e9fa5c3457516224469dc26e661c41c5365d81867939fc44a2cae48ca59fd3e43c919366126e4dd5f0310da0a4644e5227ede1fc44a9523a192333d2cf69d)
(k 8 5 11 0x10f1370d21c4e94e81125438632227f29d122761229c4fa7491a971ba4b0430696958a5cbe1a4bc48e2a4952fa5d2636081abc46527b1251175d40e522329b8d88126e6e52c8dc94a589d89c542c89d898bf4545294b4fc6e4a71838274ff959c42cd7ca49febf149326361fd034b2964d949296c9424f62052533cddfae103ba15118d8444fac11199a94d88a161a52c1fe368524a4a626113374950b11528939fc60894d2cf70d4e886d2c849ec4eb043b9350ff2786a153ed9))
(br 100
(k 7 5 11 0x1e48b63cb427e0b0709f96ab44f92113f133b8455029f22a9157bf493827d065d09f70a5696bf421f2f53a13113d88d25f1109f57a0b1b0632a58f490928288dd45fe8342bd4454e14a67a4d61a3848d9fc70a2294a0c948af9ec54a584d4d7150ce38d765207b3fc0ceb0d528af15e910af9a87922c493dc3481bfd4e1e4851ec4466e7f1fe455278d93752dc22b6535107eb84f23f522429253ee9)
(br 112
(k 8 5 13 0x3693a4954217e50c5495bd65222c9b18e8d89bcb60719889ec9e883276629484886b26f5d36ca422cae136579ec6c389369d8a8aeca44591b09b2b9feba6d0a5afca5abe362a5ff3d92ba41fcae40dfe14b8dcf5111492bc941e53a9289b3bbf4ba31c1d4ee5714e3f0612b87752afc7ebfce22127f5684b4e209ac71364f88d742524f6384f1857e3fd2c7a94b223373fc0cf68d21220c659489ba9450959a5bf58e5c840d2c54a12a5ca4b90a17eb1c7e4a4b92534b1d27ea0624b0988cdc4a55a10388cdd363f58f5f3f884cdcae9422469b7aba48a89b5089b136a19bbf43fa4681ab5fe8711a43888cdcfe26c26e22579242c9d22bd117e9d41371146842502af7ec94e21064e8ac968bf4d896abe2b1b0495d2af528af40d2cf608894e4e24a7f30cdd5a9f)
(k 6 5 9 0x4bd2915d3e95d94b94f71126a22d1221dea0e27f1379aa1c26e4a4349b389dcf55488b1fc8d9ca7507723729229c48710691ade4de867b818418869d4f75f2220c67faf8913da1d0ae9))))
(br 100
(br 84
(k 7 5 11 0x2969b9d55afd07d4ca2a31c1fd5aa1073244574cabc3f9158391526441c1e1a933a88b26495a0e2349ea4441a66366326e9342bb44588d09a3aa22234af48e363fc3fe1e7f1fa2366b46a46922441fd1a65246ff4198c934290f20c46a9c4595d0ed48cb5065729652d4e4c48b2627e9d5070d075988ed9c9232464597c13cfd3aa0ca79ebfc53822d2239d24a796ca532f5)
(br 99
(k 7 5 9 0x889d44bd07489078aa944892d1fa4e522af4c915038cbd22990bf1fe56fd4990712d829ec25f3190843e427b44a64b687cac6927e84c65f374ca4d0aed09125e24cda29d1b1125643e96fd3d92b0c650a0a7ed6c8d841636bf3d8753f49ca2b1149d250af5)
(br 66
(k 7 5 12 0x4851527a2b76524f354566e4555921e4ca4636fd2327e8749fa7b0ea991d28aa7c2328ace6628107f989fa4c44898e2a659b9311228307faca6337262ad9064c498c549bab305509311ec6b4c98c9b93282937266629f8dbb448cf624efda4899135489fc52a0c3a9060a9ce5072d1d522828791d4879fa4c65a4d103494c9ec2f90541a7e36f5)
(k 8 5 13 0x1231510d4986d5094b1266d5288aa04418185498dce5eb354886d13722cda44af484bd6227b22a22a838f729868576364dd4b94c541ec489c6530d36836a257ae910d5289790e0a09af53c8878869f4932f94ef510d9abb48697a76c84237057687d25e4595deb2d48a64435051e642127058490920a52a2c3a90940929908da938aab44884de6a734c90f20a90a653912faf89c9ec8dd24398ea46e925f4cbd4fa4548ad0c368f6930e229cf624cda891ea434ee38a4450487a1b397a91311b87bd4919aa657a20a9921a9321b5f11b4cc3c828f644c754c87d1c27f4f92724e7f22a6d49cdd5afd))))
(br 95
(br 94
(br 78
(k 7 5 11 0x2149311624cfe19c7fb6c1c3e4992436d2abf452e4a5b5da24e25a919c9c5fa3f44fd2c4b529868557ecd5324249f42b6422c0ce9b3a95caa4dc40c34252933f90a15d032516da1a1a1274346c42a664b215283293e29b370ee08bb79b53743298cf2584ba448c33a83274a42f86d46d36525417e88b46c3b88b1267f4dd0ca633c95d24a45f29622eb624687994819ac944cd4b9289f93bf532f5)
(k 8 5 12 0x2428a91b7e9353f5d2712363d4f224a934888b4351b7ea64869097e9151c47a911849fd020fd44c6d362526d21e895287a9e43d672fd4c9153f486907948aa8f3390f3158dbd5227b1394992545502111a3c85078689b09293e364c921529252943f6e30db6a127b1023f61a9374a1438a1a1ed094091b092a056d8d9ed362372714b3dcd436c95322128102aa06967b07b408fa933f84f2242128130932934581d4c2a7a267b0fd8d91b0f621a4349c96728195c1e493c1532814883fa4c4c9221093fa4e6e810992464a444774fc6c4993e24a2f8769f24c7e26448c9513bbc350ad9))
(br 82
(k 8 5 13 0x14b224fe7b038ba52610374a4c41d263da66426d21a4e52124c119a5cf5024b5218d9edc2911260927f484f61ed028528e9e87b286a5a4e0e52cda0455267ad35c30748828ce49c912246a3c44ee24a7724a6741e6622a9298c358fe1ae4b074990522299092cb5334b3dbb50ac70141acbb4ff42c443d4777fba476886c458e670a3cce1a0929292563a14ff073189c92d708771fe8376a647a91b0a9cf636f57083d4cf0d76ba4aea90573b9262bc3587538825cb532938389f24a7fa65ea13641d267f19c81c8441849bb642991ea908b18aca5d29d)
(br 118
(k 8 5 14 0x1397e82fa4c4447e7b204466430d42a64368690e2929fca6c450a2564967212725a5bf42f8fa1d5254d9194448914b92bf44491945c8492a9643d3144cb4f60ca631319291d26854cb1c3f843519a994188d3427249696513fd7d0523240a7d0a24c3f90a81508639b48681b64a7b6393c4b539579f4408348ee91d4463c860a854cb640fe0eec742a356220c418838c95c428929d4eec7133929190693bc968611b257abfd32a910a246939c83664a857e81f4e254c2fbf50a4e49c9217ea14a2931b235a7e9a454495b2850fe578412323e9fce3070823b88d3fba47a8836ca7cea06b27e328508b9c887cad217ecd49cbd413f4bb490f10a49d2dfa0ab199089f214af116579213288546cc42151a4cd6f21eff9abd6732510a52dea4c441a27070f9a589f42c94ca27c4590a9395cb5329d)
(k 7 5 10 0x9a8419d64a4d61a9d01f63641d1b86a146c87d24a8549b1c21a9921a3b8fe8d31aa5ea24d35092c1d26851291d5b2e91271524e3a89f09f6cca5d20be9f19d32f54eac45887fa65523d4077279d532fd0ff508889d5321fe997aaa51ae1))))
(br 70
(br 135
(k 7 5 11 0xea8b0ea489cc438eaa924a494a7428899692588b1c9c8ee7a81fe5f27cdca4925969dc96bd4f69d0195332dac888d65ca215ea11baec44494889cd322932552d0aed157888a4cb6364b532f55483a5ca773d44a5ca4244ccb484d2dea7b4eac41eb391daa908ca158ee58888cb955a2742750aa974a9424a7a9de860db2548c92a129cbd4f60813fc9582bd)
(br 130
(k 6 5 10 0x99236fd079569fc8ca36264215431976a44838e17e8589b44c87acb562852122c4f23f49892d489ea7ba581d532ed0f596ac50a4f97b1cc1)
(br 140
(k 8 5 12 0x2155210ac17c9372729d58c343689a9357fc24fe4e414b40a2cda99c953abd13ae1053a665a50d07132afcbc17c9298c88a1d4a1fe43a94b24c47fa9d3339428990c74ca1414ae970a4c3f9c209f48c944fa15332d4e891125499744387f49863a96220913f9d487a5a143aab4274c7978c7a5a6552ed0214ca2453a9910e245321329127a2c0f453a153212229ea29927b1e5e10742932914f824e9e31c96c1ebe8514aad3f8ad0f71b1420fe933091b8189f39a443f877389034ca7413a7707e7b1165393a9997b1dc2e5)
(k 8 5 13 0x49c889093987f1266d2757b250852b51154bb4504ad768459b43864e3864a7f25e70b1e22e51254d4aaa757a2a47ca4531768a58989d46510e7356aa4aa93146cf69d31dc2fd11624aed444e63b448b86361fced5487f25efd2153a444ad077588b12649f2f63cb44e9da1826d0e54e9494c522f58d84cbb4f54bc728bd4ea453e24b0309cd0dd23b4abbd41eced92b95329d0ee3b4a68275db259cbd5323b44b266771628742aa45eb05fe1443b4aea930450e720f6b14c982214f5549b417dea24a9b425c23d57a910262f942bb449532f54e8bd212f5304e548a7ce63944e4a924c29339af93913998d25328592bb44b4969269d0779295aa90a5cc5f24b64a8576842a644ce923864b1172cbd8f23))))
(br 80
(br 94
(k 7 5 9 0x116204ff3705f4966e9324a3f5099b8ff0fe9b0814597d26e924a2130f7a813e4a19cfe918384248d9865e54d5f3fcdc488a9bd5025266b0f7e9ec908439a64a4a4184fd9b9127323624d2724f499b9fe6a0ff87cac3f9237f9394f636a721e43c2453f238d9237fc95eac1)
(br 118
(k 8 5 14 0x39ab43f6428914a0ae9bab442a7e37190570f6e13fd4a4991b43c9bbfd328b0fd3a41a5ca1cdfaad08cd44ea328fd40a140918a95d5a194f6a514e56488cc4ca1353287b369cc3e91198a15fa22c2f90a7b246446324b64a7372a666e494ad0c6851d248b84748fd3a891708911128582a7c8287d39892a6a737e892c3c88a633726e53cb4878a74960b2142a6636af26a4cce98c8870ad3ea2c569d22b6967f092ccc9943a1453d0a8115a21d0a4c4acab4acba53e5652d26b251fa92cc532739b84c66a8526e20e6a464429fb313aa7c3e8da27ce65048ccbc631355b4c6b11ea20d07aca7d0b051250759a97ce609b4b15d164d41ea58cd61f254c43e9319798c9ba423d64a48e629f42a6636d9091ab5fe1159b916ad49aa41d315368e91b4fe17c385fe8b03eab4e91528acdcea0eafd22ae9709fd269d)
(k 8 5 14 0x49d02d926e7e9296cab41b5ca043ca527255687d08746e4aad4281e487accb40fe43a165ae51392b325ad89ab95b2ad638819153d5d3291ca7a8104ce3d4e52fb642fa0c9b15a749fcea45496bd6527b4eac44c9060f7370409fdfa9f26224729246ff928750fe2227f949237fc9526a95693724c21e5e1cd5e24d16990af7e8ff0737ea44fa4dc93369ec8893e588b18d82a64a7f48dfead7287f9ca6d1d27f0fe4560e04a4eb373fc55d203fc9cea4ae2b377ea4d3ae122a0fe7b09ba5b1b3d87b56a45c227243bd58e0f62b522e11124395a22c53cbdc2c710a4c87b46d159e89cc44438e987c855aff7288d9d23955a7f087729ea0c67d82a145789695d8e9392525231e5b0782be5b2a5)))
(br 65
(br 130
(k 7 5 12 0xed1192488aa44369c41b61a8583a945893e042a4d72af10d52a460e24c857e8499f496bb42fa2d32e504584fcd492cdd2342a65da24e930c607d3d5db1b07b9ac353e1273fc1d26855890f10f1ec93a7d0b1b15e4c89f2e50b0752b64c1)
(br 135
(k 7 5 10 0x2148b12242b643a8e6464f57faa4464ee7a8209dc851b27aa323d65a4f3da747a90a3b44b5ea4b47d76aa5321d2399dc4c8e6f513213285132f523915023d264ae511b52c674cbd49e7b4eac4092bb5b29106c8ff7a93cf69d0877a89d3fddaa94c8870a97fcf47f95e26e65205b2ed0f515f433da75d215e1197f93d327b03b5324f4fea97f98d0aa5)
(k 8 5 13 0x933fac4498af02f9fd6253612425073aa4dd2e10748814d4ead958c342435d5780fe499b5c2af2524a5f23e45b66e4f5229307f49ac5c29d748ae9374bdfea90997f87558a761aa515d528a50afa5a4d3a2443b94b57a74f617c4be7a9120649a7532e5099c355224d3a24d220da24ad9afa4cfe0fe6ca753e1b43855e9112d2793e2943a922e157a74f612f3fd2609348b855e15e7b6ca94114fe195c207265296e1578a5898d2d3e756ca75d21dc39a44728b99292f23725968e517d269d0a544488c3449a765e7faa5321ec3f98c3dac441c4ccacba55ea6cbe1a3a53a7fa4c3987f2430d3654a1dc7109e164fe20f6d1c5b2754ea7c46e5e4f849acaa912f3394991a764224ce548a650aed)))
(k 7 5 11 0x4cc44568ad06d9695a991729d92b942750a0929ed3b5d09daccb532f51092a6f540912319820813dabd223644451b6cc948d962f54c88d8e24f43fbd5027b4eaf407d0bf3d206754cb95c21f49f1ea3e823c35234c92685042a1c7b97926c758886b04388f624eb90b938982122c193abd26057a464b1b25a928a8cb6970d24a2bea624e4f374c90d18242a124bd2737213234fb657b05)))))))
(br 127
(br 141
(br 94
(k 8 5 11 0x26cfd38ba43a4fe11ae92d858c957f191253f5d211abf24a9717e24a994bbf63208d929cc76a326b2144a4e28cba6469f0899c9434bd2e1132f285364d426e5f3926a26491d265e9787892d0c4ba6c44cd60a24a9aa349714e4d9254a497ab294d252f0f14253897d252e4d47a842d0e4b494fc8dd2c104dc3c4d92f2950b333b88d10b0f3f86921453892a148ca6a651eb433487724a6d0fea987f9a8ed1ae94b8c126a9288d8cba4ae0f2c10fe0ee414bba42267720a153eb5)
(br 79
(k 8 5 12 0xf11332314abf1198f9ea24a829ea99468a15687e9c43ca4678ab4708e1488a17ea65ca973041cabf465623f4768b6971322dbc4729fabf8f9292724cc8cf17aa748a84eca5d2444174fe2a27f948fd3dbd592282445353dc54889251c5d21d48fc655a9770ad44e9fa16a7eba6823a44ed245aa6e463f441bb6322a2f50e91d28c9756aa5106fd1424e5caed3189d13b190838c9e2ed16ac9a689d3c4e508d4b84ed0e4611a9d8cbb48cbf53225cb10f54bd644ad6ac946472d260a85)
(br 61
(k 8 5 15 0x22542e51034dad48c89cbd6469d10321f43488855f905206448911d2859192987a34708e948a84428e948afdca24af543d0110a834e82fe8622c9b24a3220d13111ea48d4381ba56a3b4a19ca2a2b51369d7a95b29113050f526a81c650b4d78a945391508d2026d42bd54a0612f90f404fea52068892929afd7aa9d6ac914e20a9490553b951a3b476a0c4187aba5c23a653231d27a8e594c3d3ab103ec0e0a2351f7683a9b443dda857e98221476bc42854a215630f0e111a751da4195c40dc2734886d2928563c8dca3b47a9daf1101468ed46549428e5818488911b44897c9e8d7ac8c769fa1948d3b8e5a484e5da8d7ac3d3a99)
(br 49
(k 8 5 11 0x48c831064b897359a43d5061fb1f1eaa94bcbc78898a158e3d483253231ad521fb051fb193d52e8d092a5e0a2a47aad5d2272c71eaa90469d5ea50c36c043d4b32372a5d32e12660977aa3425deab5749050830b28d54bd53228497048aa5db410977ea643d4ed4b9a47e8973581fd23549494bbd69a8d42b242356a27a46c455224464906a94c8e51eab521e80b2472a2221f537aa0c20e323c483a0bb435a64153413d5e23d56b4d1362d43e96c7687d64a0cfe691e2919ca394f53245c9925b3f91982a350aa5)
(k 7 5 11 0x9d28238919a984ebd481ad646e920a152a191ab47e95222d5ac908d5484192991b949492951646f54e84da755ab1135729213c4ae94311af578ad488923a1b965213af5708a1ca4e516b113892356a944d8a1324e61ac9b5f8ed414f12fc7a91683a98a10b12864273122a99ac1ea8d35cbc830c1103729da91468c150a6e4699)))))
(br 149
(br 61
(k 8 5 13 0x42ac43c52f8285f91a852731f76a64244a4a15da40e4a3b44dc161ead081bc69a26af19488d459621d250e5241542a52c448839c8d2550b855a4143e9c3031da40cf263c8c2c64a3c9422c5eb0f4cb947a91947c13e1ef510f76a064e5eb2521e4e50307097e732349ba51a1ea3d652b11ca3d5d2e15087f24a9f1eae923e7aa65e29d15ac121e5f8f52b5923d421cdaad70ad45f84ed153747c9307d17d0a215198fafc17d324ea85da4143e927372724898e5aafdc220a10b058fa647aad592fd)
(br 151
(br 75
(k 7 5 9 0x4343f487aa5eac921a1329d21e8d7a90543ca921a5b72ac4a29257a8a9a488cc850f5688cc7c2a505499b41f4ea2169a2e60b497e87ac3c458fd8f8b949c642a30f9a92107d42c3dfae52a64663e2429cc3deaa94cbb4879258c89ac653216c214c66d5a89aa1f493d5820d6871826311954cd6304c651087929357ad0c2e4f93063282a4dfabd)
(k 8 5 13 0x508c114ea4bf4b71913631852542e93050f0f13e608e59182950f0f30487992997a8bd0e92b58e2f53a60a347ab24324e17a8e95ead4c35d192465423d48c853af5825b91860af4a498227532f587ce4325fa2d61a18eed8c8c90c917a4fc85fb0518e74c64b626c32692432ca8c9457ca2c58cc14152624d4e292e94f96e6e13e9d0dab51da5160ac758c5e8ed16abd09f5ec25d25b9189b1928b18c4d8a1192531339358d8e324325eab521875394288f9a988d168787a144699202fa356264a1431e1ef5046a14f5649ad0e14ab52853648ca149864d2428434932f543c3d16a9))
(br 161
(k 8 5 12 0xe30f0f55eb043960a12f059188b8785ec150f0e54b88f9d6465be1f4938ab44260a14e274b61f57eed8c8f9284509ea214f5a0b244b9169aaf61efd1e22d44c916bd3c63240c9c96abd0ed49a0616c6d2d57a29284768e19c8ed3f458a1692296061fa429cc8b2d57a711fa6090a5ec257e0e6126530e6949c67ead0edb3d949f89f25cb628a48a74e6bd15d5a94978c145a870cfd5a2cb7717e6d5ec26461d210f41265eaa50f53987aaa50eb11696096748c4cbd51a0e69758af61f25)
(k 8 5 12 0x4161a23482932851a430962870614297a638c8319b45ea9345042be6a6fd28a5c708b53b4e1525d21eabd608e10b52f6a29cd9c9c8a2c64c110ab55ecdc9b962a885166ebd3b6329792d64769c22f42463285389820a14ca145b042d353e1ca85284f54ca5dfa7d17e0f1a7a5cbf749823c4c13f83d5d2c7275c21da3b4bf748a2d6481afe4a9d0a2c18c87a9f46498c928f5496667319231c246857a9b51a870ed8c849522649ce465f9ad521fc8f8bf5ea5c5485ec357e828bd097a9a16334d192325427ad05fa3f))))
(br 145
(br 77
(k 8 5 12 0x1215a87348428aef492664cd0f2f4baf4879ca7687a9857a42418f39485db193884256ae10e51cb294eac44e89d5aa9424e7227454ac61eed0e609ebf4e8c1408b511a3593ac1061276127c90934a152ebd92ba45e93a5488d5a8152e192c26660a27b21e061ec6d638bd17a12562269dc17a7570962874b831d1a5727ce6ad2062f503608b110a2c5eabf5487890a81c144295799b943c48546a66ed638495828d17a76c641d58f05060a7c3060a57a18891629f3dd6ce699)
(br 61
(k 8 5 13 0x2d4c12944158e3b4e63b522990ad488f14e82449d92a642d49e3c4f939ab63e274488997896b1f9a9c4568b531d4a14ef51f23949d58c96be3a4c9a6880b944d53a0b1a1a748fa464aed10f3b53af54c897b1ca18e64bd8e5aab4c182a34819391398fc958e4e8f540dd227481ad44693a7356b846484162a27ce6ad1ca9ca663e10a2153216d4a205429d10352ad6322b439532c715ab516a9d7081c29d9c9e3631ca416323a49970c0c386064e476a653a609b46490352ad44e856b94c910aed489cc2b6124bc81899a4c960ac716a9c8ed8ca126096d1b6b)
(k 7 5 11 0x1013045b13260d445693ae104950946b84c939aa44c98245456a74c19a88d3d464a1d53571224e8548969942899080bd532c91ca828a9569821330125a34ee3043053b354f89d08d5eb04b6292ad29282a644cb243948fc153247d5ae10404c73560af52f2f)))
(br 129
(k 8 5 13 0xc92fe731f1e25fc947f6b17a908f95687ab245ea742757e99258259f2ad1923c5f212c5ea151a4709d4cafed6232e9086a3f335ab244142d51a978f9d2e10ae274972fc969929a2c4cc31cae93bd85f9e21e32510e444ff37bda4eae133052824651ab513a2b52eb11194b892c653a1d3294640c2874689734c956abd0b63c45b9287f9b874982575fa4e869b23e1fcc71199f9058fb8463ac41ddc223ee12c4ff5b292928b11cb434957b8991c494c1828b14e9130855ac94394b549687115289d296f623f2105aba54b25ad96ebe394e1484528f14e89d2c51b2541870925728e1889fc7c9113e84cc151516b11a199222ae55888aa74889d2b570d6e6e7b)
(k 8 5 12 0x47ebef115278a1f5703310ab5a08e52166e17a70bf487b96a60a974cdcbf4993725c4b937468fd3b6835d1d243c7f7ed4c326d68f81ca8adad5b1f9b95c8c887a350a8f8b516b1970876875215faa92d59208d42c64235d2b55e92c768e94e8f14b8995fa4e868b1423b61e25221ead76d0de208987a64508e94a51aa5385162b582252b12728ab847e8e150876a14454a2c9562a1b5c644294224252a141ca3a64a7fa1ac6b70f0e95290f11f4cc95daf14e8466bb1122a7eb24444c247cc98ab856a7b)))))
(br 145
(br 79
(br 130
(br 141
(k 7 5 13 0x2f45693726e42f11620925e91935c8532464751e478a355a971192c5ca4dd257881c512f13d8a515f198aa8c4853244b04142155067b1e2a3768939274c9e57ad91e28a94e5ead44481f66a637a86c9c45291aa30713ea323d51a3d93699768389e4248468b54dd2e4a6b172895ea448c8ed1072d994a89daf1448b55388c8b65262a464f6a358826c3da0cfaed05b939255892529cbf39af5b285)
(k 8 5 13 0x4c64eb92a29292548a8c304e6495e22042b502489cc3b64af1389ec608f11e26b8385eb04305732f0832f68a5cc1e32102495e2af0ca730972d45abc64a182b99788105ad266af1839ac5e9191825aa4b293c55a3e47ca4e364769d632b905ad266af18396ce2183251832f149a29e3072d42d68a2d5e23c50a2d55a2f5825b46d2c1cd7a365da12e8aca42f582839cc92a0ef128a948852f4b56c925112215db07789c66a4a521076c9546d98c896bb4928a59c60ef146cac45686304215daaf408304d95ec44489b3250d992d2c445b2284ea7b0ed579822845897b1117ac16cd0ce6122365da2d4933dc95e29b))
(br 118
(br 66
(k 7 5 11 0x20e6491b451b272bc42fc83838bf9b8997883a62a41c48cded67320e26b0730bc4c67b0d9399077888aa5ac91927889d3c65aa196ce20f12dc947ca5a3c4752dc1d1a49478c56332b1ca4097e788d91b28188a6c7a8f546851abcd98c83ec64e23652d92846d0c6c86172c662224a789c478a6c2f4fa13a7db6c662b1b)
(k 8 5 11 0x5151b94ab48dc841725b4691b113969ad3224c2da355af105cc1e32d904bc4d322943ea64418ad13578a64fa558c822a6188a8536af0f674873127250b98d8c91133ea64ab19092b95328d232127194b9b20fb19093359292da35e27183a441854a648e53c5132c43e992ad9a88fa944c9720aa999a92b4d4c2589f63244cf522295c7d1aa31328d87512e993e8995f8a31472b44c5184b5f3454b89378c1c39a2b430e94997a13774a4eda0756cd2c5ec6c5e894bc49749db60e1ec41de24ba4cbd89c64e246c96ba423e91389d44e5ea28c969914674848c1cea4cc4d1a9d))
(k 7 5 11 0x429948d91a09b50b04e6f516a2e64ad915a0bd32ca411548cb652214975ec6d6a11b5295b157883eca4bd0f183891214a3848a18d83cad452a8c990e64067a4c967a6a164e6328a78911b381350b09958428819497a5b286368d7ab2412984cad2e41c49c649b788ad07549a5a9d15a14a9315a9b92bc62a4a4a294596a74137255fb657af9)))
(br 61
(br 112
(br 78
(k 7 5 10 0xaf13957bb4729ea3b4f5748aec1d093e65e02668a713ac1e3e8d1139a907768e915f077a82b5271972a842847ac7cce1cb194255e56884cb5d244c80872c665f07ae92d1ea4055f0725ae981ad44a56a588b114296cbdd315)
(br 90
(k 7 5 11 0x80a0522af25e5788d3a58e7529c5293c74a022b4a5839845095a4acc7278c717a1e453b1e228d236092a325f1b057d8e4ac788a6cc35d1ca0cae99f89b20e9157c0c63a524254221c84cbd3626ca11371b2054631c7aafc7a91b96cbdd315)
(k 8 5 13 0x3aa2a5fc6c0ea8d4c9032331f2855a730991092c6d68d3989b1eb010be611422fc54848a58aa065e23448849728282f548a962a6b04dc554a6115f468ed39452986ba20452986736b5fa8c4465a2650958849a069110e17d464457f15528a51626d1259787520e8d8fa45da1b4a311f83a2241c9b8bf1146a94369061d4890b1369dd1a9972b1c5fa2a454a148836a65ca0ca9913d47e0a46e5a103013b67241c96c6c9bc16069101c47f071131163b9457c929857e4b4c76482b8c31b44830a24185132f88c554a102931029107344c44499250d681488791132188afd7a24475015e0a6d84b255aaf)))
(br 118
(br 78
(k 7 5 9 0x4f2c41fd0c5265e4a55f190915e85ea467e1d4bd17b0f4da842be3247c57a3f1926e520af94c5457c1d2613c3661f3523e90c6532f104b58e4f4c84493c389de3e264e91354cc7e264a4524f59684289f2fa1a661e8d)
(br 87
(k 7 5 11 0x184a38da143c4fa142a3137269421ad071b42a448daf4639258d9071b31b3986cc847acb4bfae9072b6bf9c841c9a7d78a64368a5518f14e5321465f50d222149ba44bd106a1a945394278a663617ea51066489cb24fa9105735921649215fa64ab191110ea3695d323c4368bf3ac94204da87935429b)
(br 99
(k 8 5 11 0x524a712271139272993692d4891125b0542a3421632232996483ba649106d4c8c2222993aa151a4f14e4660a1494650b0546925157366571925a88a34bf3f049c654a26b252325f3288383aa44e33522b196484cd144293d2520e92c1426dcb1146c7c888f1132245923fa289110e53ac46c86c9cc3aa44e2999a936133250fb4909992bc43e925968a5a722165f499a8496b6872b64fa1d14428e588db51b0f10558889184839b420e639c93720f258ca154a2626d0a31f83aa5b05105b6c453652d311112fce475468938ca1532bf)
(k 8 5 13 0x20c516268d87346e0a43de2991428d91f78c644963e49443bc61e4457e9b10f8d92923f197884163ef14987302b93e5a834c89fa94898f149a844089987a0db2910a7a28e54c99224a998d874d252509a994d81350b5b13729236a74686c8734c8a4d6d1a115a4a866b452269cca63e214c92368fc649a8898f81cebb1f9494e8d1f84163685153879d247c9c9159fdae5249498cbe37351b28fa37192f84cd2442b644293509b52c5426c6b42b6503450a54e6d7295f91552513082d0d33251328c84cc9492c151a3f22a8c97c4c8e2087a1c7c4ca151a24a874dc3de2a3))))
(k 8 5 12 0x40c1e50946a14446b6948a1d6d2946e1ee50969cd1a46c8d89942a35ca5f10a568790369de5a992372946b1c5282f9f5461071942b6421f154e8ad6c8968a3a195ef102be5a7183857d2e4a4949b6cc144653a1464d95f2578c554af918240c46bd56a28b252d44296a9b09b136bfa2c65b221e9d0735fb65f226c40ad428536c1038a8aaf0938c8b68524b03408af46442afce65dc4643893777a5abc8ccbc5889139afe36d982af4444da5698e10f8d8a763cb41232d38c556a2b456a0ab516a24d5a4161eaf071578af46e5a8a91b20e46d4a7d5acd48d7885b1327321e2a66121e52bc52218420d226b42c6c8d9e22c417de20caaf8d9350aa320647c2f8c2859c897c6c5f95f2f9ce5a0c281d1447cbf9cca6120a7359019ec3de243c409e35f5aa35eac9)))
(br 67
(br 77
(k 7 5 9 0x3b4518a69716a4b892bb52b51ca4708a324a82a15dac714622b2576bc46096a16ae19f8e110aed08aba5c276cbd8e05756bb5e24f0b150894af52e07c9850aed6380f942cae721a41d9428d92bb5e30f)
(k 8 5 13 0x20cc10853c54ab5087bb5e2a90969c460a64a09daa9468f92343d60ec9879cc8788d2f4898d992ab4c194869384c15ca5c384e611b5743e8a264c15cd6c2a5c2385d22a4b5818e11156488d76a1470bd5462122c5c2f51922a47376a14769eb43278638a9a1d24c10975c87112eb936c1c2f951648ad295f21933941ddaa38f8a914576a8c84a0ac70c93b42e633054b98e18e54bb696931f2648a1a0446b1dda850b570bd65e3b47692f070a57c896ba59214a712a4a19394bd8e78a35da8528616d78a34a96488d76bd43e52e20e975aaf61e0a9295c2b5096a4441dc2a946811a7ac1d92a9879cc4bc83c7c5c8bf0f4c92f00fc7de307648399731f5ea5cd72b))
(k 8 5 15 0xc904e973192a5da64cbc2a65e6497caf838be439632b997841dda9d5fa5c7c9574bcad1e3077685ebe4c9388f122a20cf183bb5522e492ab47c93b0770abc76852a0af125df21da97468972b5c23b4c717a28a5ca5dda2e4f9828e9649c43b53a5c94e63a365e46457e5278c944ec7c232ed4ecbc3e53ae92f83c54b050b97caf4c10e14e929648829c5e2ad5796c648a118ec98a846a5cc78286ba58d913a2e49d5ebe4274e22e632465421cb0546bb474b24b63e46b0ce4b9c460a9c7287099c394ed38aa27096e0e60ae63e38505092c2457b5ab44e9e22bc7c2360a0db1511b05a58d6364a91197c9726b338811da9d04e9c62ae92dcbcbe18c6b31d7e17e8cbe42a55a10754a65eac909d7c8f920b254c86956b855f2b1254289d22b432b85e9da0ed42a662260afc3ebc55e9b))))
(br 151
(br 141
(br 79
(br 130
(k 8 5 13 0x28493a343da041f4897ea2a30696305061fa769d43da043845ebf4f6892dabc3e9372248ca0e2aa30d95787ed7488b049e464bd28a6393870b962a192b5539e48080c13ad8e32631927b9b83b89e9ba5a445a9fa3868e484c1b18bd1492c4be3b08c995c22fefd23291769aea63f451a34b1182bd1463f47acb532ed31a5c12b5897d2e1950640453a0c418e536456fd26cf64dc7a8d220d4ab10a325a494c8b11f6326cbb4c685)
(k 8 5 13 0xc10e22946542ad46ccdc2d4827aa5c52893ca56a2d4fd7ab249a89eba5fa12efd2f48a9fb2d509152422169a4dd7afd6488abf49ba847ea0c4c9921d31550a4426506a32529692d46a742b57a0b935b95324d424532e5a9838cdc46cb4c6970834ea5a454c95e8711626332496a0e9a858cbb47a84ca5dca17a9727b37074a5e7b2d5a851ad464932f50a54f63228d6ae5809110e99b8e59ebb44883aa5aad57a8449d222055a3d4ad51b244d5061224096cbd5766e9393d19301292a89849d26264d041d4b61d4c7374b85ccb44c50649d31a4cd696b57e8b916ac90899688c8ec4ecb4e2e90655793a25aaf5a9ec3e92e64896a947aa5ab5a8a8e2ae1))
(br 112
(k 8 5 11 0x1491d60a8d1054cb245a8c7648e52d60a32464a6602670994887ea853a13a12d4696cc3495a97c2b60a80abc5a93aab8e5a5919142b51fa9d0795a94b3f53a5b2628ca8cbe2643bb1c7a9158ca749e0c2b513a4b48ccd62aa5a955e831065093a13258c148289152b241d60a88a358e28450a8c3b4fd50a748aad482a224151128c55e22a56496ac71f85722a234c2a30918a8a528cc2b516a2d65a455429d2f88aaba9d08952c14528793f5322f47ea2a3f48b24829fa122a58aa848092d8a891574be22aa31fad55f37)
(k 8 5 11 0x2d519142fd10a092857ea65291530f23d56b5d1365a8796ca161ebd0c1a58a710a3cd2db21f5190652fa35151321e442b951ac7085a5b656264c14539361ca997e8fd136f50fd2f94f2b13253c661e22258c64515fabd10a215fa72a666e146910a12654f190854c82b35d9ecdd5e21546fd648958a78cc3c47e322744289ec77e857274c79b80fcaaa3222c725a7aa761e9911963857244a889948b1c9e4b51942c151a27a9909d9b88aa744a4994e93e9f1903090b1951c4420aa321e82cd51af506b4292d2a90520afd64abd06ed)))
(br 130
(br 73
(k 7 5 11 0x11927c7eb246098e8d0b172c5416d3e2327eb1d92394c746a146c9371b271a28d98c83661a990e54cc647284cc65da712349091afd329351356ca642357ac117a465dafd4088d1ca60c6423f19768ed4c93f2657a468c942bf57297)
(k 8 5 11 0x1824b14239450bf58e192fd5a9835d0c7258e529c3849a9b5097b1504dc7c5cb95da11a4da8c5f7aa5c46992729492330d21ae527a12c524fd259451ac776a1426c99638812bcbd8a829e8a6ccd458992c70d65894e814283eabc137214650a2c4bd29a949f62b6508142d266e3644cc645aa6c5388b10aa76c982384708851fcdd5e6511653870ad4ce1f4389c23f57a042d88d1f8e157b1e967b182468811da44d0e2a2330d4286cabc2d9726cad46c9222e4b6a7a583c88d214b66316a6c8992050a511da26db27d9b88d3b4428817e8810faed38b641acfa2128d7a885102fd16a1f5da716c94d2e9f))
(br 112
(k 7 5 9 0x15a5f16a812728c9438aa7c638fd2a59218e5cbf440ab56a192af0a12785cc944b2dad53e252524a74ea848a8fd4558ec9125839252a73584894bd47e9d2611d283da62ab53dd2c102a115eb519220542fd26a27d6a224649ed5ebd84840ad4a90675aaf44f89d0be8116a17d467d3da862b37)
(k 8 5 14 0x162a986bd4bd0b98f97a204b94541b62ab10b9a48e93696c5949fb95328a84e87d1957299133317e97d265242e5fa2744e9c48aae4d67d4fc641b52626a45a66721328524dca165123254ca142453a937e8276929909ca7532f51461ad451ed8e24ac77aa1e1e8d2521a55272881252252a710ad94084daf53a7b8784c9022f53a7b10216cbd4ebf45e8e59ba53151374693221d46a78ca842654e07542a649e10a994387b129469b485498fd07b8788cc7e72265fa8d0873887163a15463d53712e21f3928deb0d08d429ea234d6c714b3581d5330d2fa4d52c91359c93d126ad8a84ba4c42a05fa15f1905b41ccabd608a4c3c4564b194e88d22a971fa4a62aa123207b32a9e1e4661a8514992949879254549f4b843e8a8aaf4454be9350a75da15a9f1367e8813cc3db2f9))))
(br 79
(br 169
(br 141
(br 130
(k 8 5 13 0x1826b27a70a4435a4e2d44ca45c2af1b26088fad4d92933d1e8b90e2ed789fc708c92a34983850b646c9dc6c9226bb787c4f48d0a53f91af149d461427d1274d4938ab0d78a955e608969472714ec95a8c92a21cd4e464a48f70750cd4a48c980a1b2d1516c942648c996cf50a830aa7890a3c485112e15183f0b1408837e9932739afc94a4e215220ff11588b512d729943a869324d691708fd10a9148494c4417d7148870cd6b64f5731f10a614ca11a6b488fd95cb5da3f57a97)
(k 8 5 13 0x94ad47e96af516a21423482b54baf4107135a8a34054a325ea1eaa57292d058a865a2757b1917a7a8a11224eaf6330716a122735f85a8b55789950d24bd4b8b50a62755e9705aa0c30a5ea22f512c996874ad49589da4af696fd9a84d6ba4691f56b944d5fa1cc4ca5dca4d52717a1fc619aa5d6b2d88b84899920719aa65e23f477b78649c2af142649e27f198750fd366321dc52b65e2a31295c8ea46428e32f152abc4e4fd0fdb7dc55e0e6754a5b215e6cca53578a742bd921330d13283cd5e20eb6f13a99222968a56c89cb66a34d8ca15064a43e95415aaf2f66afd05ed05fa8508fc366af1083888b9488e57e8af172bdb78e58fc6470826a8c4298ede4d44d5331f35919889411934d12247ce2235d2e1172bd2562f622997ecb52eed))
(k 7 5 11 0x88cb5c24b51176a8c5aa0e1fa8d3c50776d2c5a8b55e8102fda5ad4888fd30a8c1ca915f9cdc238478cdc1e26152afc142917489d7ed2dda7b0c92d44256a44dfb370fd5aafe6a12e9d0bfb79375685f9b335465d30d0b986878ae63f071558c945898968bf4ec4e6afd768c118f4ba963864229690d24e225d73070ed268d90be9740876d366e1cc6ca5c6b5cbf60b2b))
(br 141
(br 112
(k 7 5 11 0xb522a24a973bcb41d2975ac44f516a51afc20cc2275324dd5aaf25a28c7312d28e2a1e4b588abe6e24b0717a7a8fb150b5396c3112232d12d28e2b6f4b851b94445d22226b51ad57f6b074a455e2354622ae95a8b541872a6472a34bd07517a6574ad52e63)
(k 8 5 11 0x22ab507b0e2736cafc11ab5209ea97097428a58a9152862965283071a2a5d6a24eb57ab247a89715aa1588792c49ab24648cc5e8b51e28564a5c22a855796a21a8558a0cc61225acb4225e3371463c56a2151210ad958a0c2c5b23c4a316273388734dafcf7051424e9b21fc3c444e52613fa843fb255e091214c65165ac92228d2226c88892d8a8f12460aa13255e339b85d3c44647891982a84c68512d22a889c4f6a325a4b6329d0c607b42c16862741ed0b059a8a10a32aa943aa7410b3d3ee3c5288510a274eb0db78851424e9ec82c34fb6d8cb6506214f128a829ea8d0254281d50a635e826523057a90720ef596cd451878a141cb59b1a44489476f31c652eed))
(k 8 5 13 0x3844b921afb24419daf10ed578731e217b258a9db19ab83c64af917aed83d2c2f54246456a8d9222aad13709d60d2e2b197892115aa317ab539622292e951478afc789355fd6c252af252a13fd2dda7b2528389729b27789190bf41db3255e8c10af6489d2f57f4512e4ecb4838bfab92596bc44955a4b892af57ed98685fa8d2707f498934eb042bd4a2fd3ae98a821d6a16aa392cdc28d6abf708d911a6ccdc92a0e11a6c9cd3a13ad92328551afc42842a8d1a3643648592a8e3228c7a98f9ac1cd6977688d12e5cd0cae929434909e349388975cc1c215b29e8e1838b9a19214b42d5b235a5c3b65a2d5b2bf51c960b2b)))
(k 8 5 11 0x4dba472ab49b95e1ca7f08b2fa8457b24838be97b5c443a4fe25d5e0c957ba62af91ca4655e6086ccdcaf0b1948459fc9786dae230519217e7f14af17c8ad1cabf7088cb64c9119578bd5fbe4f61276483a54b152f632af0e283982bf0bf838d6e1a5c4c5f8f513b1574850c955a1fc9bb247497a72afe6a09d3d92e7f01e61ae96488caf5074babc74a2a3c5150e23fa754a43470c1c24b454eba57abf7c8425653892eaf1194b8bd5f8789b2f95784babd5b2508d40b0438470d2c1c66a975788b1623c4e190d247091b255fc1e0b2b))))))
(br 99
(br 112
(br 133
(br 114
(br 80
(k 6 5 9 0xb124c2f923899119ba1c1f47346839a350ea30752f92f829398a8af83891bf4ff89846a9e321368924c499d47fa364a99)
(k 8 5 12 0x10e8f27a4c9b92646491a4e0e24dfa15f1924a478af24a8f91a4c889fa87051ce3198887ea22792950e50d3320f234993eba464446327b06924692c1d5e177b3a4b1947a4c9b8da0f3378888f7ea1e96b5039a8d2245444922a73a9132728ca0eaf1464bd1ef511396c454a44c369fa1fc7152c3d8e32383abd262267523227b47899dc244ea2241ce86753d88ace44b5fb5b1164dcf72f9583bd0c96a9e32af0959d46d57a26934cb248984b5fb133b87f48d1322707499290897e8fd1e672c97a949286c912339c1c28cd23f9ff13888ed0e63b58a990f239899275139c9dc21e5e07362ce54b29653d54aad767f110fe26d1e938c862ce54914976a6c21e5f1111e930c518a8f3cad45193229c5398a993b88f49c664a8d))
(br 100
(k 8 5 15 0x38a4c464ff978af83db41234de56af978a1061aeabe3688cf44590997a3695a272d02a67b2b5793d8d8af83c144683fd332f958a913157c560eed03dc55fe11e455333114322e2aff8db748a8af0e31583857a272d88ad4489295488d5392f1b4a90af9e8a745ad45aa36221ec17d22a50be8d00bf1bad9ed4a444898bf3946afd4615f4346c46a4c3da6288896cbd5f4b1babf47bd43e8af22d6a28c57857c5516b51156ea85022bc89a2ca9284ea22aaf4ac284eadd4c8a14ac958899de42444a1aa9d488a962267754ad45243da274b14273969139cbd51a24622a7b5aabc5fc4d26fd)
(br 72
(k 8 5 13 0x3d43e62a11cc245d7eaf1155aa731b0f20c2af3756a871421cc8991527248577adc944e4f6456ca2571596c655e23689a7f397aafd4a3d418b3743cbc1ed520be24aa52bbd672bf46a8c4ae5a12c81bfc9289ccbe32ed25e9292f95c151a105928929ec8dc6526a506996b157e127251038c89392cb44be6e24c97cb6322328da4d7f151fe4565f2b6ea640f930abd6a126b5468af11926e9357ad4a18a8930e68d1262d46d57d360a52c92c1427ea59cafdea1cddb07)
(br 149
(k 8 5 12 0x1e48bad44560b0708d82830a4d6afd08d8c8af24e0a990a928c818a949a65ba1fe47a4c97c0d1a06d82a346e88d7ea654204f2bd26fd04f5790349a3d6a09eb516a930a9828a18a9051431592a6482c1c9f89350884ad55efd3a8b50a120a5acb5fb3f1ba21d432f33c8c6e90916b15b78b5578468af5aa3d26314469ba37542455332f0b547899508c50dab557c941527f6e87f5a95e2347525e526826750bf50f370479073d89911f3d3aa955e264a3509052271520a3762a5abf482a2a2d457a271592861524a109e997e9d526bf)
(k 7 5 11 0x22a9b3d5110e62966143890afc5c93d57ad54a2d40ed367f49c9409d97c55ba28450b7482c841feed0ff7692d1aa992a640fe58bf53a528f5132c522617e221f48f7a942a55f839bb476c9484b144e892bf532a11112867a628990a957c1dda4fc17c4b46aa48f7a84cbb44de4a3884b4787b0da9b44e96265168d7eafceb39)))))
(br 145
(br 114
(br 70
(k 7 5 11 0x75a5a660b2f46c273638f88f1c42fc8fa492c8cc4d27071211ce0e2844cc7eb62866e24c98c7c98cb626fd11f24e0e44c4da4c22c8f9e52650ce48d858ce5420751fce63e997e89314249c4e33250c223c9e2731f45845afc92a364da3d2622c4ecdc4e41fd2eaa4fc9327e9d07e61aed9c2748f25852afce70727226d6326282d14a2ad739a4c7c0f331a58790ea99aec94f711)
(k 8 5 15 0x46490984a313ab12360ea48912af838751371ea26222ba4ec1c3a95d30c456a4545366f070da3a9164dd131164a9447cea4bd060e67d0fa892221047357a5658e3e7564a644d8af47c8989ea2d398fb2532ff15e648369071512b6487945a665e2bc36ad64a44c415331f132af7e84498a9926e44d16a5177308ae9854ab588a1c4ca2247d6225f114181ce229964adc648b182847e970511658c4dfa0834c9a4988bf578a5274832c616a6d1069d57c06ce13a9cd263e7b888a4836add1e52425cad7f631171329605d1b8890fd26cc49f7713a1860238861488fcf611176ddcd2af83828f414dafc2fe92ff8d8bf22244632489073f682b592a4c1631f1172f439464951322a7d272fd11b7e9133e98c3ea1c4ae2624a6d20b1f27a4d322448f9157f9b40be8336ac43691f4962a8888309e79052737e9d56ea1))
(br 90
(k 8 5 15 0x1f31f4983e63e5313650cbd0e1fe8d20a8738bf445846e42ff4681d64a9b0a992bfd2622c2f85f51cea9b43ba48888d9288111a9b8c87eabc3a87c984753ba6d0e24a4e9526d152406067922a47e06751172d92b258819d5368d0a5c9449492cdd5f1ba383755f1b49602f949a3c24d921c4969460222a750a49d4938290129d524662b3d04a55f2b8a88f9b6026112622e9395a364a163a48a72935d57c1404b2bcba93ae86d3b91f12d1b25838a903b9092f8ac0c4e9039899240d3195cb5d226c4389b13649aa4ae83c7c4e90154cb43262aaf7e849afc92cbc9e8a97e8a9207679688f26c2494b4b507bbabc87aec044047957898d4e3e47c763f48a92f47d53052cf5d9fb26227b)
(br 70
(br 126
(k 7 5 13 0x1112b6274e35f41c83d140eea92b61ee963fd1652cbe399314da663e1fe9b50c9483850c248b97f4b9285b12f2dd2c8baaa0c449624ea7e14e1126d4cd1454c1409e45a668a2744e9c4992d9d63e1072f15287508ff2f6750b92589b3ad1426d7e7f84b26d1f250792788f3fd530549cac3095217c7fa2ca123e88aa4ea46c446964e5171f25a0f7510e67584cae8ac9)
(k 8 5 12 0x41d119ca74478e2275d22baa9889d428c839c522a50ea41d2220e8f20e919c8a8cbe4211e17d3223d069d88d144c91f8393915483cac7fc6d5325007d308f6a597c0d462329915448a96363fc1ee3e51ce4a915251c264add028e730996884cbc74bfe060f223d37093a8979b4479fe3fcbe9d41825f3984cb48ca0f1f03f9791904ac7f219eba5ff0348b144251e1b424e4a88a36a94190910650aa42861217ea3079589268f96c9454c1e564b454a06a390395cbc1ee06a3c6c5088781a8c5163e494bf49c1d2305))
(br 78
(k 7 5 12 0x98a4c57cd49c88bce6223fe06c51fe5787fc6d271503dce4ea2bd4609e9aa2a750ce5048ba692b9a8b922e2a15f1f22a3c94ceafd49840e7a3a92f4f633392628b84e6367b80cb424c48bfe364e5fa12271206657cd148d92b11e93236afa59015491346e733523246d1322747a087b20c5b5da712da7d12fb6a26759c8a316c4091454c7fcbe72759ec5532dd0c63fe2a3a526a1)
(br 110
(k 8 5 14 0x1eca288b1ecc2a30711472f8a86d7e8fab90ee236614784be067e883929850e5b8fd20ca89fb05283250ff8d892985153d99526a90f94bcea3b946105455fe1ff2b8f9b42d84be72fd9e9d56ea126625621d5ea32dcc220661548309ec184f71b10925f0330a8d22a520649672544272ff36c955219501226a29052791307b52cf67259c80afc4d93d579497fce5038da4446e0a0daed92aa41ecda9583dce4414db5132bf5261e43994149cac7e9527b2954e4d42933d7cc948f8ee1ed131dc8bcae4a0e61ceb33d4ae0afd3a86d2375312b92cbc7f8a93da9c2bc45bfe36549252569ca025b939202ff8dd4c2de2616f132ed04da930e613f4bea2a0b25390b9a8825cbe736d12616e40a2e3f13368c4d047fc6c325ff2f489d62a99)
(br 98
(k 7 5 9 0x97a9b032ba92c245760213258c96572d20624aaf2dd22206914c847a8c455465ba44a692f9684065f2d12f95c0d229982a0c4c848a65fe047c062a2032d84a9496a644f63e2ee4d9691913983a7b1f2128da732d52a44f6bf)
(k 8 5 14 0x2647f8a4cad32a909ca2c828829ee2a6d1053daa532bf0e915e8fbf53222ca19ed1b12b81ba48dc1d22245050f6fd23620e5e4f41ce0e8fcd5153da6552c925e83a3222a6d11536a6412d95cd4834caa57e10f2f0da489ec0aa7b48cd40ea7b4c84cc0d06a9649f436909244e625a8dd6d521027b1360ca516967b5789309328a7b9ed2d3211217d4348a56af51c94232076027b578466026d245271b20a516a7118a841c54c444b5524d99cf7391272b7688daa48f9374b5038d88093d3aaa6227b2ba132a99e89153cbc9e86d3d88fa2c9ea865163e7b8882bcf649c66360ba405174d28b3d2868fcb40e3459e9112576d5c88fa02909ec9a32a1c1b4f640516ff97c559224427b414989b5bc5542a5)))))))
(br 141
(br 91
(k 8 5 12 0x2c4910934cb9422a69445034cb1424d62126e54c915147034884b435d35ea7d548a3c0ca592b81cb49683aa6449ac696e53cc14899130b14a69e5f41a0a25e9b2454a4bc928ff5f23e97d2c96ce457cfe0a3a997cfa2be5f3fd071572a84488631ec4787fd4cd68354841a644c97c20e5e20623dea83549f5da106444ea1731f49a643f8415267d12675a487d1394b4db1541a85cac913652824e961a48f1172d0d223d1fa0a4e2a6d04f49a5a794c8af92f25ec9a5bf464864cf55d1263f8933a87f272ff41d4c1d5372f36c554222a22a6932a4c0d2f547cbe80a3c22b535085f23dea1054948a7f1a48f24cda1a499069a791e15dfe9332a0d52dd)
(br 73
(k 8 5 13 0x64bd4afad44059215dba05d488f2b574abc6e8f54d81d51b05075a792d92b766e8f0415ba162697a84ebd4b51bd3d1e1154e9f24f08f5aba55e831ca395622d55e3e429ad5360f98aad5d21b492b7532bf0b51ba52a73211ba64bb4495425a9ba9ba7903202829054e6e69b0dd4145062a54cb5922e48ac148ace43483496c6ec9a58990b1769f4275ea5a8dd074f478a514b0507f4888340cf6b51521925b0b6574cb740b5418696496e9e8f57896a6423536fd03f1a47d5a8469f29b7e98448a03391321854a2d4a1d04a1be5361626d0db452a67ea8a6ba7c557f171ca9c8e58a84acea81ba56a23441bb4489da4ec56324cc8fb942a656fd101244489ed4a23f1572a660a2e4a908ca46725485b5285f9ee2a3f44ec0c80922a2ce48091f48c571a456e61169120c2a6560ea3693c799c9ecf992a65baff)
(br 127
(k 8 5 11 0x1190a1418c5286328d142c9103464dd4e9c41eb392a5d24046ea025b1ba808e537480c54b68b2224462a54a0d335309ca853632464ba4394b6404dd4da66e614319142c913a711ba445521f26ea74b6994198c374e54e88191f72c143ab74818fac94c872a3423523192064ce0247dcb0510140d32dd222404f552898b750154901262992db26be1dc8ca446e903446329d0dd9c880c155212b62c64dd0a995c16064151988a6506314256754cbf4e50e5529844d9221931f4cc54489321bb1f4454b391fa2462a1a68223e88a64912568d8288d11a6b6eaa57e7b)
(k 8 5 12 0x64a94275323b45aa95221ba7aa95928f0751eaa56e9594ad6a1d4415da9146a6c4051e4892b223015a852896ce5dadd4c8834dc1d5221d532dd24256d4d4b42a30548b76964549e91e44d743a848b76423f9ba944788acb522b564abc6e95e324455ba8f16a2be5e0c28f6496c2f83aa3d5e83ad89ea62a0952c914a6488aa3dbb392522364a4942951edd9c850ba4235ea8f64d2c1629d162a947850c953283a7846bd50103fa369e57a2a23457a0d532b06e57a221532b46ad49c8a940d1a295310a54ecb48a92b4e925afabd32dd1357a8295bb811fb5715f2d95852cf47ac952b809111232d2222451196b144054a2965add9cafcf717))))
(br 149
(br 91
(k 8 5 11 0x7f132e5162348fe81b140754c9ce3e2324f498849cc0e6992dcb42429938c0d8a1f4a30ff498ff4be06990f53eaa5070510e3d9134180f65fa589941aa40e6832b87b25a90a0d527d768418ea1065749a65cac90b622b3911364bf50624b2d0fa3f9b49152882c7c4e65a8288797c544944bcda838ac65caa109b24ca507949a847e92f8aa641d532294c21fd1f4be73732d849a0aa92262a426e5ea112f3aa662efd152508a9126a1369534bd3315a581b47f49aa47fa641529ccf5fe978fd0fe0f2759cc243fa5f152da8506dd)
(br 127
(k 7 5 10 0x41421c489f441aa60b211359cc64728a96e87b3948cb755e50c942d62e4e462c257e153514e513049ad60721a087b23481b144ebb632e90a4ce49cd0e2e20c5344e821169789b2b96c43abc2e5ba13adda1a4ce2287171458bb748f94d2bc9390c1532264495ba61117495bb3915249505a489d1baa9579ea8307d58a922a499578991344c9534915241532dd8fafcf6fd)
(br 139
(k 8 5 12 0x4692c2584b92a644d84b4c86b26dea26d42fd15e7e83151ea307ea3ca322abc968322a17ea517e2a682dd4c8ed14154ad44e8579a5255ac55d220a8f2fc16ac919357578508af8a96cfe2844c83fa9c557e572c43f858afce22a4751377747a35fa93115828a55a8996e849932dd1154cc14ea27ab5234455ba4560a2364a993a446879126a925a996e89307f49aa56afda5925162fd1357ebd4565ea4989d16a618c849526a982a3c244a925822a4b5aa3d26af4187691562cb4628af26a5acb62ae920a5a8a7d962a5050522add57a5b250b11392a5da998f95e26430a0ab549bf57e7b)
(k 8 5 12 0x414b109b82a348c8dd82a64508c97a9132bb1517e44cbb355aba452ab214ac9103ac91d1e52c64a0af507582c0c2d9053742666f21818dd485257a93c4689d7e8690faacc0d321594c96c64a0af50ea5ac0d1f4f258b5464469fb1f1ba2d62b374d813b199ab742e9374260e232996ea9445632564b51438a8e5ac9b69a14a4dd47159e8b57e9370ea996eb255e2bc3960a39632324a18aa64828a9264f5132a18abf46ea2a3746ed94576126d1088ab94aead4496328ab7462a2a54c14f6374132dd132a56496b158189922afd50cdc82a2a7a94245482c0d1e2d4828b58a9741ac863a49e6d374548a128e2a16a54c566afd57a0d0f2f))))
(k 8 5 13 0x14f14f40ba445d2f8aadc2428cbfdd20795aba6966b16e4845ac0416e5eff25eb7259010ea38ba450add269b02da349ccb499a5a50e964ccadcf452e9f2d48ad5d24648cd3e2208348c1447ddac95b91f0e94893364d7c0c990ccdd2837f9010ff6488fa347491180ad482a2a22b43ae8a52de5ac92723262a47d151d532ddafdac5b8992ddda5a896a646496e91829596e92d202dd0998fc162e2d4dd1322650e10f6da6b262a2d505192b788d2e5e7b052df28ab757e7483fa0c3f89695299102a35fa6c2448ca5add9289c9fc937482354f1f24abf0ce7f19255e3e2849b3fa1c29c7a5f84da04fe937ed2e2e47c49d043f59216b4318b1941ba40ae48d0d7e1babf15b6e8454eadd5f8fd16997f8969baa11fe8b048a95421a5924e408b393fcfc7ca2e22d931f6ed2d6f13)))))
(br 127
(br 118
(br 141
(br 100
(k 6 5 9 0x1fa892068d1062330f20cf620dd23d54e9111540d2243c5110b8190a7d2786eabc854588541a644186b07f6e8f5419ec3d882bd5073d4287d45447cea4f20d321bb193d51aa9)
(br 65
(k 6 5 9 0x1398c89ca15d3531523a414672858cd0c56e7a132919288aaa4488929ed1a49552996e9410919089354cae0b031522428d5b846a52a90da46addba12b94aa42a32954a160af5)
(k 8 5 12 0x992be4ca8ea92bead0992dc7c5c8857aa3251e4a504aca832b12b4892b54895aa50af5239030c18190a7510ae52dc147296724ca0c64e5428adcf45c89b24c176b67b48898a735b56c9607231d22bf21548b79cc3c9c8a9464ad207391eb0f046966725b0a2abe1e505454887711a87bd42dc7e7263428a91527b23e8b02e672757aa6d6e1394e8b96096c6097213a7d2944954af912922a7d60ae6727508d24b19287239c83dc94829179ca35524c43a91b250eb151433a91b3960a45264ac8ca7449663030751764a093af95191c96064663f3912f9c95a273192320f7039c91d231502364b3904f3dab6461f47b87aa481ae651c46846c0e47393a83da3424d3624d433d91d2213b1987a1532dd)))
(br 149
(br 73
(k 8 5 12 0xa8c5c608915b8b930525172fd2dc143e972495820af51525d3230fd8b8a91222650a48552b710a54bf60a13ab91f44eba454adc3e90548a14a893f286437e9392a5515bd2632831393a84e9534992843506a95b89ca2e2dc9cc5cb25b09114eb99292982c8d82dd14a0ea9d1a5d24e499162465327d7e8359a4728593593d82394306ca1d4e5a493c8b0b239469a49192330547c349513ed249e853dafc4948fb9582f1)
(k 8 5 14 0x1cc694cc3c8b87326ee64fd2541439c5e476b10622d4f2f11a9186e9d434a9c8223446a0a8c96c9e06587a242d9d57e08d90c3d1903ece633170fa92c15621fa89132a9649ec2c5321533f2f85051aa909a5645f58a661e870a7a1e1e418b10ca4d1128b1ba8c89a834c84f09a994146295b1924a46672dd4dadc9c84cb24dd97846532c9182dd3d86ecbc6eadc53c86e650c1169997c14a9bf458d1a58cc97e852a646494e162ad2651a858cce64604e5324d3d83a91699a4bf57f1f0c9748314929525f3d852a14a92c50f2325258a0d5a515250c9053cbd8a8d9093992c8ca1a4292bc4234a90f6c162c15321825b1522a462a44a4a5e8d90a0c20d3241552c95bc0c5496e24b2114b3912590a72a921a10d2a87ea95bba51a14a48c8424506a93060a0856094a2529ca3552b76e89c93948aa592f5))
(br 133
(k 7 5 12 0x2644c926b709915221d0aad8c842ce42a4854ccbc1cd520e6654c84cae4ef253d61e1522c50aad15714939d0ebe4c49c8e54c69285153034cc96468d0c14892f17242c9497952f587892aa44563243e928522a2931592c0d5add1fa568af43457e87313948ca1532c91261d6861f582434fd14aa387b136224259dcf6af87c9532bf)
(br 145
(k 8 5 15 0x27f2515e3762b430b1ab6921ba2659315a1891293056293d4e5fb1f11a488548a982a349d58845df2216328d5288d0549f2ad3966a326631f14590864c8606e91035451a3c454d8d5a11a57a8b49879153c5cb2511a3a55a4548aa9d9319064963158f898ac64a55d4910a5fa0633394cd6c4164a1ca9ca663e10e4cc9421d5a1ba9992c56863243250ae9052a162a3a4429c6b6ad8c9392731f0e526339a4a3f2515bab93987ba44292f1e3198fab51a15b1907cc9532af24c58932395394685cce49ca9d931f7ea2c3e53229499057c96870f2869993a52b957e1a43083d985e2a528a8aa8612f454eead15a8a9d6724be1e996e83d9cc8520650e7272a4c4291f0bf92c0cea3049782ac9686858792572a651a9b)
(k 6 5 8 0x3a4871d24b099649051e24960b21125828246872578c5d067b0938b9334be0a1431d527256e8b63a57e9b)))))
(br 110
(br 91
(br 73
(k 7 5 10 0x82b947591a6c0854cae6470b0991ea4cae4264fa4a57225f297a9d6720f21f49e9a50a992a60241482a845057226c34d9e028fa65cb1b04a60a8d72827a15724a426d1b39508fd25e58e3f3923648e16464d20fa5b8fa153207b2cc8c3f8d24a5eab0a0d532b)
(br 80
(k 7 5 14 0x1350f23985f4290b2151aad20ae511a216527c98494846a64265fa3f64692b94858d309398990f2e5428849b47d0be98a162a44c7ac6c989312dc8e72750a5396164ad0b09e3c8e7233a885c3cd687153098ce4fa34821a7d2bbf4ba5b95846a143d115a28a92b9f41d4a98a9a636830d2235ca07d5259254e72850a4b250a9ccacb60c92a6f53e91534929898857cc6c10b511174a61269b0cad067f)
(k 8 5 11 0x8cb24830e511aad94a6c238b6a510616d4a7f1ca0d6472328d56919069949239cc0480b954a611150d22da72b994886ca491ce54a2025f034c8cb68b0692025f8da0d327510f4392b828833f827c3c4a61f0b0e5948b982cac17d5a15b19469f26111582885c5572754d885a5e454d222a6942cbe9b0698d9050d280c6cbe834cd243d88b252236728516c8c8ad8b8854383e95c4ccfa3f458415ca84a2ceb235281a62a16c39a34691fc8d331f2362165256c98a4a6187887cd53124aa688394d465621f1329a57e531b9c846cb68290f4087546ae53643c42d1b94b9480835a1e1ea921e8988b2528543c3f9375f8dce54af5)))
(br 100
(k 8 5 12 0x1495096c7a894bd44a5eaa946a0c4f47f07d47cc6618c89e984afa5282b94a19f29488d18e33395285469b194144be0b150f594a347f549ec1e4f623445c2cea20c3294a7b1224690d22a7b859d65e99286186324a48f98439a1c15e6191a2c514e61ccc220cfe4a616a1848874e4439fd01415522ca2731354a16a12662aad044d0aa94688d106752460aa6b1d6568714191a7248c2361f2b43a15422bc1ee567308b15e7320852656733e9d532fd)
(br 86
(k 7 5 11 0x24a26480b96375f136212426869b39857d3440ca47545c8c426462468b4ac7e48d2911f8c8653f838ca4aaf110f35a4435835bc6524a42cce5f285a190b2132397a1c123393963650e1646c78ca48e3c61e42410b19425171e24650b2946986467b)
(k 8 5 11 0x13946480854c06724ae334d2722734392898a3481d0e2ef907acf6023f9451458fc0633050e5859571cb5f4695117f5d137393aca49c8a93947292f9c9d6520b3292a2a98092905d166a2a982891c5c4d9439c939929d5f254ca8a0b8b27229a6125282cf4b30117ea393d29eb9d460a918ca4c4c5ca41501548979dc80abc72aba759491f23f5114340491b9d15f221e28b012c87cd4522af8c9193e4232aed0ebf1f17194a1ef59c98c48d16273439589b7c88caa6162333920b0f0ca1d49d38cac85d5c9cc7c2dc0cf621ea9394319529b0ca879ec4e48fcad034e92b1269b4296e5e20253c648c9192c91f4d501207199ca741ee0623f3540440e4b199ca444289b80b94404f62032349aa63699))))
(br 114
(br 100
(k 8 5 12 0xb92163f88fd7cbe7b27a23506a12865a8734491a17f1f13953d0c436870b5290b44c42d433f90ea142c444490d4889ec6cfe46c78a4488a851ae90b13a8399d43d98d1225739468439d43d6164e51a4ac185172343a1542fd08d11b4920b2b2d92b4384e6bf1b0738688582cad06b7286449153f4a19128b8f82aa362623f0d12f9091f86a344291f45adc3e8894590e29cf652486a3539509238f88942bf65622a571422250a83089958429f63e7b8d9210fafd2729ec4c3b929afc361699)
(br 88
(k 8 5 11 0x7a9dc539172b0694c834c44a545adc09f4f9587ea847ebd52b97a1c348f59582f9d49d264f21852f10e4cc84770e98d90ef528711469ec9c8e9574fd988a5a087b14a95d04ea23652bf15a4e89d3f57e2a2852749312689c8447d0efd468fd49446d6e75115a196e34a644ca4a227214555a42c3a50a44ce78122644e72ad13945cc5fa8750c8c2b4aea363e2e5fa2dc173494fc9f9356e85126485324c572fd9588d15b1517e498bf24e5680a163705)
(k 8 5 12 0x85236b91d60a791118787d0e28fc964621e919850e1267982890c8c4d51187a468762a34829112466911187a468710b054692143c348fe48e3f2910b0548ab48f90b234830fd23537118790144495a471f8292107d2353646e6a216230f6291f4ac9fcbc4da16f149a64569d257e8218c2fc8c8da0c788da934c915888a4a2b1b2929e9593a8b5d24e72b82a848593911f2471394a355a22c47e528d08ac8e72a15b887c2e22089c55329ca84101a0a6c3dce50abf09d21e6114e44cd28594894a15239ca3636a5)))
(k 8 5 12 0xeb238bd04e64ae12a122644e1ef51e24ac7ac3c9596d1a2332b4cb147ca1a43e2243c07539a6e6afd50ab4888a902a6567b7ea75ea314ad27632116ad2748c81dd0a879187310e8b95a36fd50839bf4c52757e424c501d6132b50bf462821516a17ea1c46d06434141959ed2f9292b98bf61ef546ac411b032561ee06915a87b29c8b942852dc46d5f9491342929237392367b53a35ea23410f453292b21cea03ad96567312b9cbd51a0af9ec6c9188d48e568742a8442a65fac9))))
(br 91
(br 122
(br 130
(k 8 5 12 0x5882fa8d9285304469252e483949929121e5455b2f91b1292fd1c8dc3c90cae4a46e2210f17d0b49648fb07b3e8488b10b13d9f4474f2fc6c11a3eac65a94a432b41aa48583ea8c2967a42c3f87f52cf4db2550829e5f548851f41ee9e5f58c6c0f658a164a0a3429534fa682c50b2508dd25534da3cad06d91924961e47df630422d4a509834b10f6ca3e42c529ee522949b97a149e88d47c10a7b9ed3cbea98d8a50fa24cdaa108b528931fd42285834b18229485a85b25aece102b93069a731425c98245c1ff1325041529ec87c2c28c9609a4f27ea591d372f6ca141ec7f428a514a7f43836a1d261fd2146aa656dd)
(br 133
(k 7 5 10 0x394c91932f1ca22ea528494b95e211a4a54ae56e85f1496eca51364d2c08d5ccac2f92d5cd1c2e656e514da3b751efb11e4d44291aed4d86ea942848e479cc528dd222675091a9b3a9431baa191a235523c5423f0a92e51a3b48d11aa91daa56ea3d0f0f)
(br 136
(k 6 5 8 0x2a454ae50623446d242369211b39524bec972c6c3690f5189ca149caa51a0858d97c0bf1b9c85f11b4794aa50626ac5234989b427b2146aa5d2fb)
(br 118
(k 8 5 11 0x3ea1c25a858b8eaa90879782e35154c941fa1a162a996ba62e8d0ce25a19cfaa98b86e45c9b46c6c5c849a0d52137171174693643cbe1e07b528a98bd3c364f69b1722724e4be8354c5636dd11542843a2e9122a21e1e85518a1c3c2c54742c5414ba7cbe2b290979ae2a20c35d2e1a4be1f3954843cbc9895f43c7e062448a841a46b61f5ba28c6f4f29e6e88f9ec3da3c94a1a8d9c88ba34a7834a0ebe855197e36c929e2448ab245ca2b39438959419ca1e1e46c2c62a2444c562c942c5c162856488d22b4148c7cbe17c3aae45cb7536374910b9a0c5429f299ec8481915afa1e43487d4e56376521948d25b0fa3ce54a3a4376433d11b2d2a657cbe29315958e916246d465b4719220e21e72833e8ea21c5f4351b3502fc6d06524478a53fb7447a0cf62950720f3946ca552fb)
(k 6 5 9 0x12d21e43c7f50cace62274b30bf47da1ef1039d05fa1412f9266d8a92b1fafb1cc3992b46cbe834287f23c932564b6364b69a692372f1097ea3552dd)))))
(br 137
(k 7 5 11 0x49be44fe46123157c94b88ab43ec6d88b142f8879f82b66afd15af95090d083629290be8321a45e4a496471f56be5e248c9920d3911b3ccd48dc344d86b0fa99a9bf61ed9075a78fd1457ebee3e1170f0c2235461a48a95d171f918d90a5569fc4b69b2385845d5a7f1422fa0c54cd6194136ad34cd445a7226c8b9aa95b30f07d508949fd175299254ca98caa55693d4d61e3c42b9269991c7df2dd)
(br 132
(k 8 5 13 0xfb1f612f4dc0d1ac520a23c39a1c889d55a4ad0624a7510b43be485895cf60aa550b6421cd621e5e1d52627275468a1039ce5525095b150733ed427591856b164e443a2e3ea514a56c95f211b3f266455171f14d8fbec6c83aa367e28a8d2a62e51c2054a62491a3542731294688749aa64a24c438a54da8428d428fc5429e8749aa65f2b8281cd430512650b245481fe573f4bd424162a7d10f10287508d2ad1364ad2f12f56a1f2550a3424a6112995ae5364988aa6c8724613e1e73509d422d292892f14392c3c4588b50e1e476c8a1c3c7f50a9616dd)
(br 92
(br 167
(br 125
(k 7 5 10 0x58a2a2c49b1f1623f9fa85046c5c72952264eb1f82b744d9392350e26c8291a872f852a34fe07f32cc454a2f1915246ca4d226c8f11a7f2d8438fe6510e4e4fe8d10620dca45c4cb95e2295526907d1fdca9587f266a65b968870a53686954a3420d8209a8d549d622ed)
(k 8 5 12 0x479152fcb42a70f3687f24d221a5528d1464151596926c91da3b61e08558a0e0ad923225f19968991332d24d9227a850753cd2d2f129428992830d2fac60ae51260a9a0c7c97b64a9c3c2663e55d27157681d6928d08323445e9275428815adb22141d44f42a6d274182957136fd7cb7422add3242648d6ec5c264d90934ca53156e8a322a23e5e996496c3f894a2f196c88bc565a83047b66528bc3dda4bc9696c87a14a5906931228783fcbd2d2d83f96c3fa0d26ed02da6cea4bd0f8f89793d26dd1260ff2fa5a1e25f4b43d190a4cbdbb713c8930ff1741b660b2b))
(br 152
(k 8 5 13 0x41bf40b143a64918f8fd25b1522a81bec498937ec15060ca93648871537dbc54a13241beca292f1270b8ab24ea41449a0c8191764bc47d906c112f8183a8e71f4da451aed03aa162a918d90a58fbec9788bcac39d4c8fcbd331576887a148ba4c43c9a43dfb1b7c854a347f22a7507f1372f95a4c459f63f41ad0f2f95c7e0a48c548d23087ca965a4a5b30f22a485154990d6c9d405f8aa1532c985b7451851b2417d931b0fe115439375f8fbedda1f4978b191c7c97a46930d63a8a50cf239792310e52cb49305f439267958a160ae5)
(k 8 5 11 0xb19594b0511f8792d24dfa264a502c48395c35b226c738f9d60ae523e97848a353641c6091f1330348a3447ea70f048ca63ec98d88bcb44be063a89b126c110394a451b0512d2b92f819395187f1843a8ca9149b26564e4b7a3c0d31747a1f2d22a3f6721363fa3583112722949126e822451a2362e446a71f7dbb41150a4651549a2e2528ac7c8f9b247e2b1b1266c836a662b2b7691943c4d92f7ec6df211b2b28c7f09b59e569325e9193f1372f95b6446e8243d1a051a16568797c7e0add)))
(br 82
(k 8 5 10 0x8dbb482b9440dda365432b0912c4754287511a1d6235f3f90572bec2c50a4e4f12d87528f037d87da35057288585b76bc5b225a4163efb36482b947291f1cb239c87f48e9af126d6c789231f2a16cc943a856c5c3a89cd962e857d90f15345cf73927287b643d91b8b88fc3de20f62151f30c3db3237c8e504a65ee5429531f828f108bc3cd610ead3fcb4061a5a3c439fd5a48e5610a9292c78975215f26187b6616dd)
(k 8 5 12 0x1a499102205f2ad2162daf9629119284352556be5e22b5d22b505729e42b53243cad7c84387ec8ceb1172a842d8fb1e2ada488f1230311ef1928fb07595dbc8d9574b6574f0fbafc7cbe4b462c0c8ba32ed445d223efb21b47149a6c14a48afc3c49c7e471172a3446834c2d321f669031a8245069879f5f2a108b8a915828d93e8f942ca7a4d0a993394d7288abb445cf222b174088734aae6b0be4a4c2a14b446df20d28518616d95682fcad1555c11ddad910b7e82f8e70b6c89316e2a9911587843d32fd2572f82a84eadd))))))
(br 118
(br 122
(br 133
(k 7 5 11 0x4448391e06297cce8751ce487ac44c63623d2b11f0f9292b49b74929258792d4967214b25588529b32549afc43e4a4945ca44146a992897d250b0f969532a6852224ae1e8724e728d08d538b925f1512287c6d1e2441cd22812728d51907051d6d22af20e2355243c54a3705519ec57a4d0ac9)
(k 8 5 12 0x24436aa60a2a44d9d426db254c14242a982c3dba1520d2a941c15622443aa341f88341c87a3d5ea9648852432b12918254d5636242a995a0c20c9b1368a92182cad822534d25295d443f936758db741bb1b2e55e4351a036a44a8b750b1b54b252652c83074aa454a2a30490aa60a8f4181f4e94692c5489b235728f87cad0f2f0914283d10f1fd0a914688f23487c45f611e651221f70f4792b43d0a8d439112864a52546a446e8badb5f72b11b90846c8686236a30f3d874bec3a5357d8fb2a48d949a18b28d3d8184f68d43c3c4b69e2f87d2160a10a9d23df6214478a923e1e7d11a4e8855497cf62344688d445f6a943a0d623a44c5bb1b1218d890c6dba912624a44d4fec16ecad262a4544a94788d14731428b12a41f51e578756ea15271b1624d423685a8843d46068d96ba59317))
(br 152
(br 133
(br 100
(k 6 5 11 0x9328c4b52f828819ce2a9908f1d522115479d6723c497c1446cc64d483a2e18d2626e7ba1c5522754c847a04a1a655a1073aa441645f3aa642f8d67f23683932630c625e4b9ba4d0aaf)
(k 8 5 12 0x22245d652b55e99122135b22bc3197c2fd75461fcaf8387f1dc9ca2a752b622a505f578d908f31a460e10e144bf190879cc0c21d22d9568af4996515a8f028d0b659c8870aa7b17d5aaf4cbc49591b24ad91b2a3047b664b474ac4cd170399d4fe5712228a1db2ad5292513a4ddb2ad4fc8a93a10b514568e48e572f4cb74415fa20e81c153206d4ca3c4c89341582b93a8730439667278a955a172c100da7b4ca6c9ba1e5f03083a14ff2d48a341273992808d5de7285889eca32f8429446c87b42a6415d326ecac959334788ac454a22a365fa6d28e1ed1a6ea1532754d9154444960a991334798222492a3c8552836c54564cb254cce55ebf))
(br 73
(k 8 5 12 0x22ac90a58ad448d14b132916ea6c144b95791a40d3504dc558355232144754d91522ac1af8af22a9b4cce5ba10a0ca852e4feaf64c6c2a2996e8c13f460a357241422b4ba8848b04fedd4dcac3757e1368f2beaf1159c84dc56bf4f05c9fd5ec98d89b4141728f468fe3748f4ddcc4dafe57171ba39467122329e27bb191b3192b46c8f23e7b20a88820a4f2ccbd0a4792d1a2348747c236568f5c84cc1c83c6c274992163626420e368523c648dbf55e41472c94445053d848c165e2e51b4ace547a3448a56132918284c9d55e1d433c6d1edd1113da969592572afd3723)
(br 67
(k 7 5 11 0x4ac4d864a151a136dd568b920c96a36225249b74bec4c8fd268c911f52b750a29413942a96968d0da4293948490a35ba9b81cbc4165e8c9170d95295d320ae3f55a3f572990a1ab4aa1f2ad62a94ca1f440cfa99418244b957963196491720b2d18226e4b03062c5c5cc667213717292a5c164a30442b96222b4b97ec7c5c83a9231f2160a394aea729b52e222575181cbd1b23)
(k 8 5 12 0x484910235228503aa5a9b9ca65ba1228a8f942abd931b1118c847a651a0b99cc654a11f48a3536fb20612526855244be578f862a0b2b105429d57e24b0724b030dd2b8f162c7c2246ecac889d50a44488cddcabf5284dafd25223472446e8fd32ab46e9e22fcaa414bf62a9483899244a78cb255e23288a070520a4ae320d995c6496dd28648e321471b4c8991331b1378d9fd92af20a11f31a446d23d3215c868ae2468f3aa65ba9b978ad9f71f23c47b741d50abf15b27a4db76462b6855f86ea6df6af2c417e562b5ba4ac6ea86af1398cc7e4623457a23197d821622755fa962e7b))))
(br 92
(k 8 5 12 0x26c7e8d2264c91530581cac4ca229291511b291232d25a697d83313725058ce432cb6224552d7ebec415fa304d32b43c5c234d63753620b1909d305063ab74266327eb244888a9d44ca45ba9b8d8a6c9499122c9040c564b191fb05958a5a6c8a9153267208f46b764b1b09ba5cae2e9311a1b2dd32457c9636132fd11f9cd943f9228d7d84c89b78c949c8d23f51afb08d7e8d32b136304fd146132c93689948c0e572f1160c2a54d83ed327d7e887a6488bf436b0482a451b23438305228d09b4c9518d89b11592aa2c195b744c92b7eb2452d364e4245934308f46c96361fb1f24a789fa7f13a3fa0e571720e3f50e1399289b6ea751e1d43e8cafd57c8d2745)
(k 7 5 13 0x26448a3e9b13264a4b1b11f17f079190f10a43e921b50515b5de4b0f91afd364b49bc8c96a721948b125adc3e46bf7e87897f170bf8bd445f848d3456c5de2c55291f1328fbf4535039b95a23f1b7ecbd927b0dd528a53142b532fd7d91f1117db149b88920d92fd91a1c32517a58914d885182b99258b81a5827f41b7447ce93f8fd4cb263646c1d6923c64a6ea6c9290664bf64693))))
(br 100
(br 110
(br 133
(k 6 5 9 0x819035488bbe50b1b2072f236b91033d93f25b3d97850a5a7d075509cdfb0925225242cc63610b2d11e7d25a45c54cb6925f11e1ee5643c7b969cdfaf50468993eafdfb13)
(br 139
(k 7 5 10 0xaf11a53e867f2648a875198af9aa3c548579f28550857c4cb94c90914eb90619abd51afd0a52342a6971310f47cd72b3ed5a11fa5a848acac5089910a0aa853aa86822141b63e3f2e4f546bedfa870b92be5617f131723d6e72b7e8a523c528fd478fd11d3c4c9153f50a1c5353f4ea7cabe3693)
(k 8 5 12 0x4b632af42be4244fe2a50921ef540c965443ed242534f54bd426553032322650151cad5e1529f8af2e5fb2b042cf4489379ed448c8eb7357c6d263951522a4293106b42abc931914f5c8a184bf452e9e27afd27aad849eaa9090d44546131554c0d0e21ca301866e914c55e119429057eabd271b7ccbc48831c545294d48c65462954e1054caa4a511a75988912344a68aa512257cbc468ca29452c7e52234eaad0aaabcea1855246bf612454a28a529a3f3dc248c84d62b435786d1f747898a691a652961339212194a1a15725491f2734542542fd2124251a1397d93984a85fa7543882cc45cc1848bb9cdd5e2be631b10a508f94082da6430a04fa116878491510a8aa2c72c4ca957857cad1b10af90fa4687d2155e8b5cbf52723)))
(br 114
(k 8 5 11 0x15e5fd2e27110fd2333157931263190855cbf50e46446572fd498f58dcbc24e3228c937e92f2331122222d2641488d0c93284eafd5791b1268d9f436973191079c8934288dcde228d988b123e8d0a346a5687ba51128a10aa39a89908b3ea843ea347efd11f988abbf457c1e56234bf1faaf45a4e272311b9c887a265a2862be9646d4387cb48d84723615f49a1c3e5b5f31887bf452e5f1546c41d4e1268da4c44ea042c44fe2e6af97dde5228c9687e9d50a28e754c8a31f63b92d1b51648eb61577ec8cea992b90720f2349abe270b)
(k 7 5 12 0x4ac7ccdc435f238887569fb2f22e4448da071711218e2f155acc43f47e8b14b62a8b12d7ea8c50e5a0c28b1132d7ec3e46135428fb9fa1c568935aabe2f1322a57a269792d126969fc7d90e24c49a0d62fd15112b4290efd49ad40fe5f23c10687d6cbe858d898bc4a17d8989fafb21e8190a1fc61215faa14388f49a362ef5)))
(br 88
(k 7 5 11 0xfd0f6ad12656887a1d177ec4ca511321e81c25421721fd5b138690f0a156c241fd425fc4dfa24abf02fcfdf72b07b8d83ca7443a85fb0f7ac2c87895a4d06424a152850cac5192f2588da0d26851298592ba6852c3c49a0d0a7d7ac1450ba497848d27315c84950f4112b8a9fafb13a1e439a34ea11b2524a28e93773193510a44542fd1fa28e4a88a350f0f0d23f5111fafb3fc4e16e5)
(br 108
(k 7 5 12 0x92ab51321e5690f2b62e5b25e9692342d0e4260aa123646e6248ca3898438878bab5132620c2af2268549a2f1b3f850cf723123878a32470384cbd360ada1a8f250775688726e20687a5c951b4788512c8751c23d565e1324289b3dc6c2ba85aacbe1f3144e16dd)
(k 8 5 11 0x87a1d2396cc48f92945e7a48c78ca65b09057d6e1e2635b8f88f98c44d0a514ca8730852e86215371756ce45f94515b190bf98d0c4d95a2b633138b851d0d3521240e72752c62366221e122351691212ad9183ac2496a134707f84ab6172523e20b3123ea1c24f642484cb53620aa1c242b4fe2b51b4b10991a2e9b818a8c0c40d4656c26172f15a0a8d7e1f2d15e09198a154f96c5cc62330f1648b9175fa4496a0613a9940e1626c276727d9790f4b491c0ca1ce62f313d831a2f75202b52024d6721c49c8c73144d2299020a918cabe8a5448c93242e2e919893789a15271b))))))))
(br 127
(br 141
(br 110
(br 73
(k 8 5 14 0x13a5abe42f66aa28bd3856b194144e8da57bf4514a2d4c5ad1e562d4529c3539e8384a5a9d34f99c89d3042154a3855e60d145e89d5284c9a56e7096c469c26d17a70ad4b3010855787e8e27d10a38925998f92da953a11547b856a830bd8a9fa1f25b4e8a9a64469f4696087d0af30826cc31942a9447b856a7520a414974692926c69589292d494a154ae51011647541632514428f138c64818713c63285a753224af942c85a157a2324f64b390f71522a5abf5c291)
(br 61
(k 8 5 13 0xc285384b11ea3d422c8d7a9856e3d48a87d0d28f2728d7a985921ca23cd31f0fa3f51af558aa411e697a90a3d61e23c850617ac3ce65a87557a9411924a3ea5429010db7126dea34951589166093d0da2154a5906d3f4fa10afdc6b24192fd27854cdb393262a429d55e992829587ac944d47a54e2a7523e57aa532202a90c23ac64828c239932214739cbd49e8c220aa0a1461a89ca15ce63c4e52dc7c2790a03d7089ad4e33393a88530abd4a4149ca7a45482bd6a21a4c2a9152214ea21452cf470d14c2184758aabd9291)
(k 8 5 14 0x5cc8ca7b1f13a8d0729cd2eb10d23f42d8f54da7441aa2249faa9588fd2bc20a6958aa592119202f930ad480a5216c7aa6e721c4831d6329d0d247caf388649c41a6668328aa4418ea70a454a1152bc7ca5d6a755ea3cc107d016dc3533680fb533591ec97e9d55e609011fa83106a51154bb2480936b15484e4b67d1061c4b6a54e8a996c1c6a69726c2da745e8a9708f94048cc2c9e1e3532d8a921703418af42cbd4d88d11abd0ea7083ab263e2357b534b9ad2299102135a99a5321d4949fa3f4690eaf558a5dca0e594a0a8510f408d21fb1f46a5c4b810e3e0d31f2dd4c8f3aa65821f439a2c32501a99a44e49aa62fd468692947ea35061cc34a2c4c5fa41535879acfa23c830d28d36bd42667ed4c17cda7ea34860fa5d0ba8d0649247e6945a1552b7)))
(br 114
(br 88
(k 7 5 10 0x8790538542214e9499110e70f0a640d6e429b52e23c88adc416bb0f54a341b545399114d92647cc93a4a283cadce75f23f052824d88f44b852e137430e615c9597ea7351ea9a87b2342fa16473150552fd0a54282d89791a6c74a7cea48ca5123749168d2a41d51e49a6e529d)
(br 82
(k 7 5 11 0x40c8098446a243c652e90714048947849e533d7496c3262a4d5272de524a51f4060a1ea8f70890c7d0119236a1480b84a09e2b7a6881ca48992964d351a912a6a0a561e27b8988fa460247c47ce753202406664549b419e894a8ef11cc39d4c8fd04fa2028f10f35adc7a929878e67b46aa42831f20c54c069a4047ac0e52071a2c444691124d37297488d2825b0e947cb646a7d0a9d)
(br 112
(k 7 5 12 0x8f1fa4888f8d6f51a4fa11fa48913abf5427b057456823d4694b83f517230d3411ea24753506b6124d27d548348fd494f6911251f4fd54cea9750adc3c8fa0f3254888aa2cf623d6a931fa1f4fd488fd25d6a0c93ea44b54060a9f192112a11318faa45488faa60b113d87a8d2970ee34aa51e8d)
(k 8 5 12 0x24a4287d27a9154d047a936314754a4fb111420fa085a69fa9123e7d3ad05530520262836aba215fb413a88fa7c851fa489d452622809a4214f20949126cd2c50917a842a4682a9a68207419594180aa60a2452511f90a4a4cd45809a44895d53e1e2150fa0aa6528d04f522714b95223ca12a6822a529129959d45081f4b71f11f4b916a92bea13ad4d6e1f4690698f98434a3c3d50a8f8d2911055b8489d488895d4e93057ea84f62844296e16f4927aa6a527182a453e25c2448b3dc7caea143f50a4ac4795d2e3f52307b8faa47f4d14944d2e54ca51ac9))))
(br 112
(k 8 5 13 0x1c43d87122a7b9ea447a9258f88f01ee3ec9a28938c86b0ea931922af3d809ed326d8a82da644e4da54cb68f1d2932724642c85916c9a998a9ec3d4f6499191845d47d3522a512e54ca509790a463223c8a8f248c6526bd15342c694c88b2c56e20c4c943392528f8d6c93d8aea64488b7266b72316e3d86d0c95069a91adc54a9911479115b901080cf4daf527b11222731258fabcf70552858c8c8f1924ae4afd0b19190147c144ae0a4ac8892b4063f051019ea724163e58bd6b67b46aa42f4548f54ba349291930893a44a69312e4944baf6329f74845632612f45482cc052e8d22a5788d22319418368c2a514593946029322218a910bd8c9e62a2f4b69f47888d744aebaaf14a3f55e2333d808a53153f152a4f6b5)
(k 8 5 12 0x157093429574f9031361250a5b3a83aa6df22366a11a4fd744ebc4234854188d48c0e52a51622966a2c44fa5c52a744bcd440e4264cf62e14a9d4cb145a9521d440a0c98c3d3a48c1075585a74819394ea365213946aa66a03aa6e8a9d588294c59eabd92f508d4888ba45262d542039a364af50a0c5c9bab8aacc5ea9d5882650a7b64bf42a6af2d4e21f285a6c2d9c48192eb53a838a3c7a9fa242c53f692976485a85b24a9d529d52608d2688d214e21c48552a74214e21c53611a7734ad53ebd))))
(br 149
(br 126
(br 94
(k 6 5 10 0x51471112154e28f0c58ca1223213e7147be68a730e2b51324288524e124653511938d4e8aaf0ae12e4b4788504f9951938d0c3e49f38a3ce6ed12611f274887123d6ae1)
(k 8 5 12 0x24a276921ecb748a4c514ea27cd62dcbe1922c6131716e2768a75398235363abe4c948a841327b42abca68428eaa982891ce42368a435234d0f65163e2dc509ee43056484da844b9524c464a84e70558b944c8f625c7b498524974984bc7d32c127a234309f63ea95b89eaa4465521163f1527b48c7c4c81c47e458853da44eaaf6489d0754b84ed14e21d4992a4fb1f58b74275624c84ea7c99a48a4c149a4953111e27a742829d9c8a0b052e7d4989d25ca90972743a93e22ef946b068a0f65f989cc4c93a0ea72add2e0be4badd527d508b10bea10fa970b6964166828c9f5261cd3e9d1493d86b20a1747335adcb107ba4a64faa942bb417d264e5422923da85222dc4587d2456e20a4e4edb2a4a7b46a855227ca124d6a3749087b6e9d49328a494758ba655ee1))
(br 91
(k 8 5 13 0x754983dc3d0350903264b64a48d08d90c143e83dd8e930f252484a6d06a65b4288523447c24d050f3a90a692aa21ef99c9f52e10b4d2529f09ad26267514227c8fd151b551422251b0539bb4808c21ccea0e69f2f6978f86d25c1f68a990c21f52e8149b7470886a4b5125223f5d82ccc929393e95d544e650c3c29b0581925509290a582c941ec8ba9a7b4d42c85da069459240d2a9c3d1a7312e0d68b2e89736c7dbaa9091c7e0216c8fa2c87d661a17308d54a96031f09328a92d060612edd8fc369a7084bb0549097368c1516031f28a12743122aac961b03949034a4324a981a0c609418fb742c4a16490354d24648488d68554d360ae5)
(br 96
(k 7 5 11 0x434a11e245d1a1254dbc48d949299085b1ec7ca92c5246235bb438f885061429ed4212334c845b0c60d2854fd0c92a3c468852d84f11add8f9ed320b6486468511a6d09e184b2164a1b94b64853a04fa1b94da9b10a13c973a85268729729f526ed)
(br 116
(br 94
(k 7 5 10 0x4ea2c24b193690a970a2c8e5221335a488789f4284dac44294a9fa2839a7e129d0714f85710a2d98c2da5c2eb592d0c4266a4d58a5350b4d4a2a177313985a6a6586887a74b50975a91c1e4962d4ea24e6323493b84ca2992844c9442cd442919768878758cd142153ea592a7427d4a708759aad4e28f)
(k 8 5 15 0x1caa50ed2f8ed13258b14b6970a9768b172a2c1c33d849ca2a5da2d4ed48c8486943cc986abc85c0c22d0a1230d72886c0ca976e4506234e525254bb692266b51db490b14e88b5aa8420c548b59489b3a95d4a2744e53b2958c0c418730c68352abc296727288493649a9494ac6060b59e89348a955e711e21da122832bc0d52514b14ea6413e734d84894a931f87329454552ed91a164b4321649536107255a8ed162728a976a169231472b2490a129a9ca24449a0e1a24c574c65acf64a24c1533d629198698e16a5578a90b60ea729c53620c4ea6c3e4e25a96d26a510d4e9cab181a3c2964a534aeb84e53167a24b171534d3261a24441a142454ac521a50aa42a454cde1ae51255284295d2ec94e19e8e146ad6ca24a8516257b1458b96927b))
(k 7 5 11 0x2065157a0c6bd126754d89cc2c8198481a354a9d0a581aa458b9449cda11993ad441a4e4f48c96d4a6d57921244368eab55eb844e869116a1834c8507035489112238c64244e28b04f526a54e8488832bc0d523c54157d0c5453d579edba1199cb746eaa5c299)))))
(br 133
(br 110
(k 7 5 12 0x3e522bd01490d221e5269f15143e3242606a51223d50320709529169d1ea488b187aa44f9223d48aa4476834ac4349db497ac3d52992661ea8b08b7ac961eb713a32464a149da48b13244fad447a829d7abf4428693d61e13c1a64a9f05490a9992c3ddac1)
(br 112
(k 8 5 10 0x48408fa3bb6423d522e9047a9476a664212136a95064848cb143c84dce632bd48c944c83591e915ebf488850c95fa07590ba44c9499c87b2bd0725769273b4830fd2c9ec1323da2e73237aaa4a88a91528da0841d76322342bceabdaa9193d43caf53e2ba9f28e9ba328f8889f1274455d41bd44688d4185490c4685349a4499a0e8e0d230d75274fc95d24cd2724e99a6e2f4e215da1a67251c53e1ea9f41d55fab5)
(br 118
(k 8 5 12 0x1ea42af48690f8a841d1e42a522a2326d9c85ce8f1522a2433d1dcf68587a64878a58c88f099a488f1ed0b4790ba4126855e8855086522ac913510b5992c3d32fd0f61b432836c9526af9c81ea6d0c63da164a9987899484318ea434fb042bd1e99892ccdd2292243498ca64ea07aa2d6e752329ba661a5164643b91f2557846c95ea99878fd6487d24a23e32649212432552abc4861a11a5b9d44c8b73aa964b030b72949aa364a14a2651b2591bd672a92421fa7dbd92181841c8489bf420690a3d4a4dc96662674351c529474ca3c264eefd08f92c3c3f5268357887a647a8eabd24d169d)
(k 8 5 11 0x21ef508d8787b4dac43aa1e1ecbdd6dea3d4a69eb3921a946284fb156ec1252485fa628ad9ec930f62426d2469ac50c66482a9ed230d52abc49c54486613495149d220f73127a1ee9a20e334715da391a51c9186a24a38914d69a223478695121a4ce068f219d54ab503abf43aa6d62464ae9299cc0c15abc446321d539818931066357a3d4a9d09f23293029928e28f5293650c50d370f4588f1a414b21243194290c22d3607127a6c448529c49e8f31c3c34869bd81e6ba4281a50b75a3c94869f5a90913b4750c4d8852751e6311922d320d28947b255ebd))))
(br 129
(k 8 5 12 0x9730492a645298205946ce42367241b744bba533230c52352225d7a32483046b252e534c92c48849e8ae5588b117a2f4e538d0c58c8dd2244ed32532224286c976aa48681ccdb435890511f1fccd52e55b81d68ae5122bd1222bdda990ed395923257a3b4c939562e90c934824a8ad0672ed54836ac4105918fc4151a9139aa5cab7ada2c4c846a64965b85f08f9192125d6ca9748263154795dba0f925a3c62add22098d5d330b650663433487182b0444d261c49195dd2a5075929232832974ac449858c56461634911a4892324b434bdee522932982addca9b)
(br 137
(k 8 5 13 0x9913172a4c728a92d6ba4b84993eed4450a0aea94c83c5ca1cd3eed6086089770b94574323e2144292f0f2024047342842a65eadd60adc384ee468a9275323952617a4990afd0914e926991f8f50cabd0d20d2f508d7a985ba3d45524a7ac3ddaa95ba2c21442d6d5e21430a2d6e54cb51923d562a97e89f10a8d03aa151a4f6090f0b88fd0a05542a6592fd0126431943e8e22a2164a555b885265faa915e26621512998780f130b14b6854fb05da0dd48c943a99331246234ee376035d0aa24450bf511ad9cc194ea235ea7683d5fa616ea2cada22b5708a12a44e54227caac90509cd16b1139122730f5549428b918a93b66ee104dd293496d0a49b042850a14d98ccd525353948458937319bc45ca7b)
(br 69
(k 8 5 13 0xdd10f7aa74245f21c2f9448f91227527692bd1364191516227426aa6935b075549ee1e0f71504ea343d552b1ad8b13dc3dba1bb15202a970a643857a20d6213a8d13a2a49ab12bc70af4e224abd0f93a9931f162f54c83aaa48a912225421f4a10faf51da389d552c920a1f472a1470bd552b104f215ba195da21eed448708ca7554a64f615ee139526fd0b10b154a65ea2869b5e9290ed7aa64f63249355c64af63216ae1125a1af612e91d22328d232849a435882cce031f6e842b743d9d20fa7b2343f6ed6c26b0f6e9a5ea286750853d8468ea8504f5351af5ad84a64b0f34aa4909417e83d5363494ef61370f2bb152eac5cab7)
(br 77
(k 8 5 13 0x850696ead41846b1ee4a12c5eabdba17ab510aa92869774c3c6083684ba356b2570c04708fd11e3f4aeb120aafadd2ee5212385fa43dd23b4e90f53dac4808f587a65522c4ed21ee94e852c3c2a5fb057289d21e9906ece532e12f55e202b10e910f74a3d7a632dd2f33057c95fa7481c2fd92c7dda275ba2f4e10f646bb44eb763218ab72f5223d492b14dd3b53e30454b8602267254e4a6982485fb057291517a3dc3c9f21efd3045495e5b8b17e880add82dd0fd54b8427d4a384b10c64fbb5423849f1624ec3dea5eba4768e9528b116221f2553522b70a158bf428562e93a8b716f157085bb0442942fd82b96b673)
(br 61
(br 181
(k 7 5 10 0xa6c245260a243057a874a956ae107d64982ed15260860c7e0ae511f3f60a1ba7c9da9f608e52443b4593a8e53b512851923260aa10c19c870c062e3052182bd5527309a448e1272466c6214eadd489010616ea454a2a47ca662333764bb440436a44d607ea927a3abf50a24a6b22f339cb7532af)
(k 8 5 14 0x41470a0aa14cc505fa11b25808a0a1efd133256e84cc94a0b25da3b5d2b18ab9bb010a11c2918fbf438542e914a4882fa66923946ea446e9da99348a5162529250a244b750c94769fa74bd666a90d2395421ba914f88790f34bb532c11ea4f8e11eae952ad452a623f60a20ae51ba215da9f608e52441d291a48b2588749da4f44a142f86d1c23ebf72a1c2590852fa3522f5122728e11cb055b8e51eafd64a85527311f6288ca2a554aa753943ab85222724d50891232b51b48c8c2dd08987bb54a3d453592608a543e4a3f4878fdb1ce48510b153ab74999196481ad532587bb532af))
(k 7 5 13 0x10f13e46a744e51aa914a50d52e114a1ea835489157b744b897428a93851a214e15e87cabc8f95ee12ae0ae326827c94d5edd0e17aa0c4685370a5d32fd0a9274c9ab846a950a1172c9091cd7a9d4f85717a7294d2ee9034c961e10539bb53ec10e610a8d54821e8d7a97ae920a42ae61426d8fb952eb7)))))))))
(br 112
(br 133
(br 90
(k 8 5 12 0x45483a948107e41d033722a4560e22abd1d28d929251ace3290d2938a323d524443fbd44787f96abd4a2441e43da04ba23dfaaf49a0c20d5e3d449c55d245452ca5c567a96a0e224c51525a4548aa0e97114082bc57c55265eba451a048c915122bd445362448aa967557a3e6e0e98aa44469150a992a2ae93aa6c22a614d9274193d07f0fe9192a6d271119ec55d2938dd1c3f926454528a52cabce2408af28c8c8bd8a9c43fbf45e87e96527091fa929ba6511a6ea0e819b85093749ba454955103518a828d334d95e28d49a795ebb2594cac2f64a2334b888a5ba4a5c465251c1f4530eb7130a3c4651e23d11b899e364a43d60e51a06260e32912694a3c3151e18502a3252296361f475478389f4dd4099e4e9f)
(br 84
(k 8 5 11 0x1070ee3d87b3fbf44152b4469a2665aa51fadd0af7a846bd6220917aa3444662a551ca41f4837a8f56e8af07fa7b74ca53d170be1375d528caf59c8910be4da647aa3412d9cbd6b625b391924f457cb522f5b083fbd44b5eb394da944c898a534f64b74af1b2222c47f25aed7a841c1476a232506d1a42b9fd06f5469252bc2455e2be0a2a68bbd457418912342bd066d929fc958779286d2bd06ed528c9058c94d32d07f13315a383da95224c5270fefd64bd5ba8f)
(br 87
(k 8 5 12 0x92a3e2a1259ccddfa9903ace4849ec1ee372d48b14889070c93d8929e51e7f192a38a84ae6ea34961207ecde2ac904f7e88f8a9d41fb1595a6d120c53d646648fd0b2f5498c93f4af1b24a8a89ca5615c779bc543d8ee2329b2332935c95468107545e2a1258cc6c4264a46cfe46d2542633152ba3d22bd25209e834951e2048ca3c4962e8310247838a4d07472363291947b244788f51cac23d4607b36a3e96618a8c90f651841ba525479b61226f1946d070818abd44554ba0909213158cc94748a7c567227228e6e14737a3c5656232bd90d344544ae2a3d452ea7199c9ed023241ecba7f1478a8a5d4e731947846673470f6adc5d218dcf423d2912b8ccdcae56c51e32a1cde4a28651e2ef5159a3a97198dcb522a5)
(k 8 5 12 0x4b42f54b5d24a7ace42457a26c6d0915ec654b1522a294dd2f9370f55297c26430a96be3d4c548a6e72295274f891142222c59c9ec2f49ba45ba2f42254a2f5bac98a88d0ee910bd8a9ea599cd3c0daa53f8bd4545e8c53d51b3948a6caf1b0836289f5e890a12c517a495eb3949d1a4949f4440594d95cda46522bd0fef552a3c5e9397a826dea464bd9298429aa4906928f444e5a55536617ace5224dcdd089ce65a29449e6e9192af61224e912227a9427d2124fe26496224fd557aa943893741c388529b64a9399e5641c4d9ac4265a6e81371992d3cd6574892949d0726f3964af62a81))))
(br 91
(br 84
(k 8 5 12 0x4052b06958c8c374d21ba7d459017d8ed95d4c122fb12d419117d8691f6284d347899f5ea4543ec45ca1432b282958f62bc4dda09789bd47aa5621325369a5bb291234c5922d6ae9d6724d49ac4c19d0635d8c45d1c44450d6cf739a98459fd62101a9c444f60a2734d2ba7d0fb7d22615e8e186032da9962f55288a915a9934458973f8972f8a10acd6e6b5350522fd0f548a941a5160571eea6f522269418910d34109735d4cbe7d7288b1274c87d40562147391b4f6f5252809a5bb1b)
(br 114
(k 8 5 11 0x3f4499e41365a36848e727abf4ea8b136a512e0fd3a8790f2829b43c9113f6961a4799a9f4be12d3cc8e4a978da8419275829050c93abf64625c3a8754f8d32714b2b19226cd323479072b715073ad875afbf48a9071e4fa325fa9f14947dfa4647ed26c63f64f5313d47ed627b19a091907d49d1d3f051ea52e922333514939d8c406928c91727a987ea840cb2550a4e83238d87125b152368f8fb24f1b96a965291)
(k 8 5 12 0xa51227b034b15229b10962882a454a5082f89a4249292e8e915ecac425173ed115291744420e6134c8c8c8dd49492ce61222f658acad7a2f425b010a596c4dea911ba7aa4e3d91617a7ca2e262333537444d16bd95c56a68112b3262a136bd25715528c905ecae2aa114195a94da03db25ea5162abd25a8ca95232912228672135a995c34a245ace61ce821cd19406a649d193483ea7c82a2a4d6727b101969a5ea916281ec612327362a4463d19406a7154444b4da26b391b49698522f55295306d8abd4a56e81f536a11172262bd4e2a810f6919151e4ae2be5705738c5434c8ce626c15cf6c924a44e6b2d30a457b1b)))
(br 79
(br 90
(k 8 5 12 0x8fa2e610fd8bc9c3885f88a044ce5a4b6ba4b85e91a49e5a8cc5dd249e0f290f61ee520f7070fa7da8d03130c25e847af54644e0e0675ea3c8ca2b2974905253152324b62ae911efda98bd0c24b62aa317a45652e93f62f2b22a0e31517aa4bf42f62b29308f5297191fa40cd44d4388ce61a595f4bc46260e25197c3c9026291126a80af4ea670e2244811fb01338a522a81519ac40511257355e879222244ca757e96e4e02b985262f64e8f22296817d26611e4674d8bd17a4919e4ee906626a61898409ae4ea3a3840aa649c543d92d4b97c3d85b4787b8aa6c3b8bd4b4fd2d893478814b45ea5a591ea4f65b6b51c9e2f1b)
(k 8 5 13 0x1f61e47d8da84236422c5fa71047e428c9cdf607382c7d137e9355348f1923266afd8d88fa3a446284652d30a95023143164f2d21283af4236523cc4444876ce449d1afda293994c5df64545164b1710548a2ec51da2327326e8bc258a691293f403d52d14d71709a8f4974739849517848c5649cd1a11748b151ebd9581ad924142f92735bd4b28d0fa1f48d728127a9cb6c2c90e646447bd4fb3548b141127d7280b26b46a449a985ea3e5274642b8593d9393b9124943d97d27358f44d4e644b947a92924f4745e2a3d4898811f633159a9865aa50939ac39bf51a4548ca948aa4a495f34724a8a896a94b23f495c5525b193d93c5c8c8f649c663f64b3548af636a3))
(br 73
(br 114
(k 5 5 7 0x52abc8b13645817d629738c6c929114968a0f640622a557a3c22226e37010f32512595abd1f47)
(br 90
(k 8 5 12 0x2031105f95a2c06d40c047e25b018891b7eabc206021fdfa52d2b1257ca231b8ac5c25df641c83d743f8db15958751ec4465a6910748bec2462a5ecac4ae4737328a591b170921264e1ed2d8acac2f89120d5e45496994fe1e4f90bb3d2348a8fe7529d1e36e91f62bc26caf7c98636232af15f1b41836929a5abc51cf2496329b14b3a9537ebec51d360f64b5257ca6c7cabe961b51741e2a14b1793c6e02414e92128ac940d64b1915e20dd2115b089b2bc04838d830a6c409074688d1061ac64f24b92d1cb087cc55d27e9153f6020f2f91457c9031522a4b63614423a368a6192c5e568f)
(k 8 5 13 0x11511efd07b8d88ac8c7e84f26cda8f1ea24b053d8a0a8e247198a9b51e0d24f28a6d1fa23e262c92468a6b8ad4ccb1b4cb747ea021ec8f918496128adc415cca23e2b4595847c5422a455f2759587ed047b64d16360db15212e908dc56023d44547e6d919ed0251cf51457aa047c8974562efd48af447836c55d223df223c4564ae98b8917d87ca3c7b20e910a58fcf64542662a186127b929b6460fe7b3e48f8a3923bfd4c16499a2a33418a9b474899a0880a2a5722a6ea83173d91f4b42c9d2577ca4636a5)))
(br 139
(br 61
(k 8 5 13 0x809840db1580a048d88dc55fa91076a3c49652749b62a3a61218430cac90c6c8d91b8aba522a525a1018db74ed9c91f494515234b0da1b4914d5bb1b0da6ecae2a9914a2f6025151b236a5225220918daf4768514c2915e95480901125a29852276a94488bd3ca5a2445ea34c24b492c59c92502f52325a2a043d42b6bda0c9417a9b92ce522272a5282bd80c6c629554148dcb54a2375b4048d84a64b55a2a457b2b8aa8c24aa52490140817e369b222a53091128c949d32b15e26c9135c6c4087cc95018d89ac6c811553fa3e56bd8aad43755e404e62c441cc6c23b53114a2364aa32621cc809fd1b1194857bd446c949aa4add0fe4d5bb39162234ba4154b2b0a55788d8892911a4a54b3d7ac0636a9)
(k 6 5 9 0xe911522b3995a8c3b5320fd95b244688ac4512a522a3b52595a05474508d5a8448f546c043d51ac951ca4578a314a7327a6d4a6020d2c92a496ad4649367eabe562947eaa47490112e7546ad5f68f))
(br 84
(k 8 5 13 0x80a0e23622615843286ec955e12582a35424f482a36233708b468e64456f3b8a5a35425789e96afd09b529b4184b139a35ea122328c2af0b53289ea447a27aafa1bd5bb1b0e64455e2c6c221264a843a88aa964aaf1362955e454e539c466e3942bc44b129612257091234ea3f7a846b2542730fa1256250a6c48a2a0da92a6480985baaf8dd6c47875729ba1ba6b4c8dd1b5626908d5088d1f84690720f11ae8fc4d95e522243f5ca1fae520ec9308fc4d8dd494515795d1eed)
(br 90
(k 7 5 10 0x44488ac64da3c41d1157833a946509157a047b4b0af2052215c3d4aea34684b67aa5c0496a27252324664307089b963311529844d92223c4899c36a22af3a89ec047cc95113087e840abe023f06140d7d7b15)
(br 87
(k 8 5 10 0x7308972a8413661518fd44af415420c71729247a83295e360c309929b51e203091da184a592622e544a943c888ce41de369cb75fa0ca7924a1931b528c91ea2ba3c82995ba6d8aa6496a124063639449502bd8388ca3c30c247cc6c464bbc9440c257b07a588d9d484b2441e360af1b6ea948391e0fd012128398502bd057808bd4251e11e40af60ec59c83d4ea28add648928f49ea654b1b1191e6360c2184ea2952c2bc6c7e8f11925af992857628f54dd1b5ea062a91)
(k 7 5 12 0x6d1631b026a7364bf5420a1a2c1d4a910e546850a34a5448891018daf44251a44d758a3d47aa94888be1227d1faf4949018d883a044dc6d7b6f08d62815612815e844b254b5d30872a949906d948e52229b1114da047a6b089bd51a2528d8f992a4416477409557a3d446c24213455e82fc6dea91529842f54528b09469224440fcbd489cc8897a9b8db167228513091284ae9b111628f589a2e2aa3)))))))))
(br 133
(br 122
(br 118
(k 8 5 13 0x25a52ce42652d87c54749424cb644f8af45532c11b23650a5052d1326ecc62a10aa7c5491842a665b49132839ca8c27e6628cc112d34aa445e86a3abc988998ad3d0645c96aa44ce6251e4648e2ac16e9391b22648aaa4d94d95f4726650533879419cd3c4cc99c3e9e15f4714aa39339cd3d066592896aa42a592af14628cc21466954851c569e24c4286354a955e8325a4b55222b4f60b76a68f26652ca5b643a66aa91924cc55064ce270d1b257923889154cc2be2b317487f12554ccc19d364d4af3f8c10cad99998c2a427a66664952d20f4b21a3a62f3331a0e8e4cd354b44794a26b4f4c89b28edf258784cd33134f83a8ce9b2461d43aa6ca63386126a42a65465f2aa24c5197c42926af918878be9996a0c968ca4cc9353e0656ca0d3e6a28c4994796924519944c857a65b229231d0d4735b7c96729d)
(br 110
(k 8 5 12 0x3aa7426cfe1a42e34f32c3d5243c94a953a8f0994e8a51361f52d4cc3c4d87d54b64f71b024cfe7d10f3eaa51e27e4f09f4ccd449d3f414ebf4949299294943c87c9546bd0614d8fe1d4788f1879a44f9274952934a15324a44261ebd09b87a654626c3390a102851b68e4d61e99609232a32912919e9e7b4541518db664a2665a3da2b4724a1324b3c51b04ca951f2524a78cd69f0f54adc3f8d21fe5253dfa15f22a4cdc66207b429fe534f11a3488d3fc9e363f498a5293894a634f2fc6d46c9)
(br 108
(k 8 5 12 0x8bcb4939273ac1411efd4891b458a9a268b4091b0ce4891b0cf4d34c9d0341a648689197c1228310731a6bc478d05324941328386a8c3c478a450d9a8aad3683278289920a0ea83aac3652850919688fa092723646e1f2d8283aa0c50d3289ce6527d1274191b1843388f0c665b8c9d138691b3f4749324c449d55064fc34be21b4d227070549ee5b1b0858d9fa2dc1ed26653f5075525a7e84dcb6370f3e85f0839d64e20e7f4cc3ea0e8e23c9b8798c0eb1b2827d0811fa4b2fa4a6793a7d3ab1)
(k 8 5 11 0x99091868993681b62e7f1d552a512786a5224f0d54a3446892a351e05f3fd561a1fc5f24e2f8938be7fa3925107314ce1e630be9f4eac44f64e27e6a2be7243c4fad48dabc1e53e204339fc91d6d3a46d5e3ba492926a9389f94bc4af0679390913f399193994a74be2bca8ad529045a6c3199e728793e9d92af448cd6818d220527ad88bbc4469514fc9d0613d8aa649ac344c498c6e9e4c64ef122a2f5e224ef12350b292f83f87f9ea448a9b448b144c8811fe527eaf48a8994a43fa4c94a2a7898e7a4d43fa4c8f7ea155ec9))))
(br 132
(k 8 5 11 0xa514af1036d349b3f53ab10408a342cd5e244449bf42bc953a27451c88a8e6f3528e4e5464444cc6d33a053b25529354649acdc4966f0f57af4275fa3149d928c55b81f53afd5884465a43d139aa7495a27291d214f5266b2b7ecdc4284298d3a0d2854f888a1442a741fe8e818787b57821546811469d0d2252a6adc8136a3d23255eb644e9292764a1030513e8d06947aa56e11efd6484ae52850faa6a8c4694728d021dc127a39b5b28f48c957a4a481a8c9ea5226e9151af410af15e92954add4add)
(br 137
(k 8 5 15 0x7b42ccc1d454e3e1a4e85e8bd40c5499bc422b374c88588b04889e2a922221442c45324453e9d3e80ff19243254eaf448d3a484a0a7553115290722a24311869ec224f68357d1c26478a2a936085658b2d0b7d265a24cbd1469978c560e096cc6929d7e8a91828122af11469d4d824cbd83a747889d27d0a5ea8d4b2b20e41e8e098a8e2a8125af13f55ec91fa5a8912823f5622644caa56f2b1fac99686489fa689192a8d7add0b716e4cbb4fa26b110bd578fa811119a84cabe4a9d0769ee963b48505acc6967b88845a145e9f56f0d3a896bb416333948ed116b73a95f2517a0fa994b4b12f61a24c4dac442af53afd959110754db144d84da75fab10ea2dc3d96e754d90d3eaf672096c3532c50797e894c350a06d5bce4fd2a70d6281ee730d2721fd3afd9a87e8499c60e51a742dcfe2dc730d92af522d9)
(br 147
(br 110
(k 6 5 8 0x2f4430ceb717a5187d1d56f2b0ce435255e8bd3f56a24a4ae1ad960a7c325fa4348d2f64a910a38d85aaf47ccf64aa5)
(k 8 5 12 0x8d8eab506724d3ab10f162adc19caa1fa868f134cad461fc34cac8683099cd29f5aaf424c21493aa818d0b6d9aaf4c564abc5a9371269d0ea46ad692234c564892b156e9124226eb52a66a27a4f5f2af1474ec462a1d451b2481a442d5f216f558884feaab781a0c4e4a95883aad53f378689f09d15ebd152b7aac3448899ae85aaf53f1b16213ab19c824d7ab5222a34fcde4aa503ea3d6a3a433bf56221a9906d9286725aa34c87ec9478c350ac55b84f9fafb1d21469d7e96f2b0fe10ca30d2b74289cca66f0d102204b736c957a1f42d65a3f66a6303fa4e0e125a398d1e755782666b0d20e4c846dfa4b61a9910711f25a0c158ab705f96a0a1747ecb491c14339f7352c88dcd652929250e2928ff074988141c4b5291dc349c847c36ef255baf522d9))
(br 87
(k 7 5 11 0x92a748d840d332936836cf58ac90494a2850632671747d553a23c629127b1d228d3a28de35502328599964c650d258bce54a2324945569f0347ce4c122a22b11087254791122b071ec446333942a941b45f8a8478a4a5d6465929214563221490c546c97e8e993a8e911f15132f10f13d840a65d226f191471583a1592ed)
(k 8 5 13 0x4966e3646cc369611b92a4c1f51ed9309e2b50f16289910a3a91b12d92c3532c56c83a90ad90c224285498856cb05bab713a4949d6e824b3331bf41b64a1fd030f64ad6e613ab75b2b11423c5321e299067789bb2b08899c92867958941a61b2142a7d821f44789f5092b4ca1422d32756c8670e94552b3aa4d3aed20623c519b451d0f88a762a2d45aa345b9b49c91158a764a21440e72f10d2818219a5037887b139ae9397897d0a8321b2506327c77a684dc8d214289324a464499651f4f4c86323c753f94f1254d93e85338a79dc4fa15469d768b51f24944dc6e2e0eea312676a75332d141648f992c0dbaa5))))))
(br 91
(br 137
(br 118
(k 8 5 13 0x14d45c648bd8ad1c64dac9b17a5345ebf68226c8bcc65b2b02da593e235362929b0f98ba82a195b042229b12524b4b3da84ea2f4a0a5c3aa84a0941a3a6e56d913220c294c69f4495f08550d1ca6d4cda264649326d8a9112851721e7d12b3e936990734691f4acfaf96084ca6c4c931494eb4b24b2b296264909f6a70f6c8456967d9d47d9214cc3c90b245069a40d4b2b54c347a88340d4a4ac30a7cc913e4bcb50a27c27d4a1f5423ec62e92326ae7b42d1c23230af657538a94b222fb1f70f2061478ad5cf72b097468a18a90f1cd0a9b6083da829b02c9cd36bd07d3d8184f685131429d536a114b458754da65b20e64adb2852a655c3aa82a1a3c5422cfb22a1eeaf4ba3bd41123a9ec46bd47dc468ea554ca40e73342a1e1f7471313d92d0f68544a7c83094a251f87aa54af1)
(k 7 5 10 0x8d9f43ea5c434c69b10246cfa9907586a0213228c999c9f421a85808fd28f0d3aa6d8b110fd404184be913d8123a2d068e9b1418dc062243c869f46291ba0a6c3ea643c61a1c48d8e74192a45f2bd10a1ea7346931548265b2bd8b8bd14a48d293c4c2a304d9f5621467d4cb65f2dd))
(br 122
(br 145
(k 8 5 13 0x43c4689b87953111224550224652c90a93a812e518dd7d293e828cd345152afa9b1b2422a547294683a9cc88a0c889060fa52d1b1139d147e898a4448a7c9895251a68244e6970b14b97c4592e830da11e8548d24eb1b22a819112362c69b03a4ca592e50589313da521ec7302ba34e75b21e698daa428a8d266362f47b0575151b1b39a8d9228b090854cb045188d242b18daa60add1ba41e921369f28442ac4a4a44e622c6e90392a6e5228442ab6a910a284f62933d24ec52927d48a7c948dd93ac636d9)
(k 8 5 14 0x2a6527487f78c5c8b8971ec7f78d6c989da938f12528d08151af447bb62f4910d8f9924952d2430daf8fb26c1ce4a0bea964dae5223ec914148b660a17c48925a092c1d27f64bec80a6e2f0304688d35b25ba2a43e90aa329e406d73d0fa0fa91498753c4127479ea14f69f041c9cfab114a2527d1179ea1552073ad83da14fea94682aa344c9f41f55293b6562dd829314e44c50a49c7b46a974d29f2910f4688da6a534703ace6da26a8509f24e4e7509f284ea52535429cdfa0a13dd6c54d53493e80c532a153114da4ca4bf4f0be2a4cb2726c2a4f67346d7e231b))
(br 132
(k 8 5 13 0x256a30a5102bda2c444f8889cd6223c8bbe5056285f09194c9492a525241ccbe4149a23c269454d9cd1325a3be4406ca3a53e04f9ce8b497cc5c2464a4adf28bc0c4d8d23a4245f3253986d94c8d7ad91255e93d36481828c1182811925e94b0d8b84960a27d1742915494f951af439b048faa47c952a5948c109b0f95283e464a36566b11a615e9cd463646c9cd834504fa144689b10a30a3502a35e89f0816ca6d8241552184a952ca646dd)
(br 147
(br 82
(k 5 5 8 0xfebd444a91f254b744b63611a7f8c91b206358919ad1a1fd62855491b4ce22e5)
(k 8 5 12 0x88b1422f2b51af4968469f2a35eb74113255e9252f4519013ca658a21a8d92d25b0191b14919f22054648d192474142af622266892568109f2a84f9cd02c5162ac9b41baf9519f4589d446c8d8db6111b6ed1e56236bd80961434afc6c398735ec8d3e8582b6446d2946886b648d508819d497365620c70d10d3aa841d30d3aac47e8c1828e907290b06528d88b946288b206456931b23629b497dca5ca12ba9b1413e7321a506025b8d82693e732330113339919a6c3428afd434e64b95b662e4f41fe0e86841e1b2b46e4abd7c9010854661a94901b5a3486841c36322367164a4c3f63654886c642faa51a053194f9d47c9019191727c4c9ca1fa732057b452320e7257cc36564943944f368fd3285ec950122a4c3a9021d43ac5cb627b0191a7c9189922926f98db660a91))
(k 8 5 13 0x911057291162c8c88c6c2230362821a8588b15b23f42370d42894c8c1d6bf1b46c45ca40c3d8971cb291cd1a22ef142ccc4b860a3460a14e72b7697c222c518ad90b194b964626637251b2365f20c140a160a24e2e8d8d91270591b7483a5244488b94085a3ccdf64650395bb4888f97691174a362372d40de35b22240cadc45ca1f281cadda8320676c9424b0542b75460f6492466b2c46ec7d03206ad84697c2fd6e3674c4552a5)))))
(br 79
(br 118
(k 8 5 13 0x7da149b8fb88895d5d2174c6462877222e53588bce51f0618ca165618430a35f6a3132102375b32b0aa3c4dd3ed0b171113383f64a8d10aa139c8d829b11a3050205988a353a15b429cc51b14f643c3146111e284e74542b05362349c91a810c54291a3050210b114d53a21a194c2850509cc9b42b6499b043a49928d1a9db697c3150a2144da65b228a8110a9b6088bc854520f354ed25f6f50fd7d9ea0e58c9f71126295c1c215f6fd4e88920494a34408739187b8ba142926910a3da658a0dd40a1a854dbd5821328502aa950a611fa628a3b154a8907140847e4ac578d6c464c151e22275fafb1fa18a25af109d42db6332552cad4713)
(br 124
(k 8 5 12 0x46ad40f28f919178da6c4690d117a4a3c339d56a46d2328e2bf152e91a1238ad2e929d05b3a829cb51ab54884368a22b1b88a743388d8b8bd9591591ad54b2714684827612fd8b84ea44a312e8fbf6262648489395bf44d81d5264f49dfab5127359094a57aa391b742d64616ac10b549c6c60c8c0ce994d8f124a9d17a8f8b91f4d492bf492926bd8d88da0ebd1057eb7646919386293ac10b5828c526d7b2513a629fb170555e8815a98a13c81146bd1fa488fd4d45eb14e72b4ec8e12d9)
(k 8 5 15 0x1cc31bd50ad9049c6d0a484479258dad46290aa35281f8934bc842d51b290fd4e835a8e4e4a52f2309d3f4469a49ba484dc3e4b1b7a87ad249ea6a274f1a4cae126e895cd5251237d90d232788e656a30a29c52648ce624cef1b02168a5166b2b7ec25b211b237234288f247071e224e2e91c6c86a8e8dc952224d2310a44a472584b660a1291d68b1b09aad636a505f46846bec46a4f1b4e88d26d6af504958aa526c46885628469ad3a7391c24498739192907d1253ca14e72384b6622bd11b2341a4772372d8bb144464ea52521026193849c93cb51a20d8b178d94525b3111bad91b2fd9c628c518b4917e370f91bd44a4fd91b7546146f523629547130938d8498ab1b52c141fb1b7a88d873359a425a263d4d6a551852636f526f1310f4690f1c63729049c6e4f0548c8dcac9)))
(br 139
(br 61
(k 8 5 13 0x2d44ade21371b5ab74495ea4244288f5485490b1b92bd5b2b1092bf41fd6b4b242f18784d5e2a4cae1224c94823e2a9121536991152c93d0e2a0c55224a41b5329b7ac6c3e448c5494936f58dad5ba4e49c8f106ec36373935a443e522414f98d84892d62c364a123397ecac26a3fd2cfd579464c84664a733c4499468548c4c809294054652d23096caf420eee1327eddc62d1eb68f84cd243f889265fb0f7d8a3256a50a5ad89b7dabe62304a91530f17a2a5322949a91e9987854a9506af099a2906a3182548fe3641d273a9cf52d4d61efb7a82fd2c6c8734355311152c102964af151a0c518a30fe93608b17ecae26ed)
(br 73
(k 8 5 14 0xc13a4f5182325fa048ce686bd6c9db1323e3a6861db1157874c2484c648d819ac2457a2d4913f5f2123030fe7a96abd74848df29d76a6c2bc9391948bf57a3d47a97a7eb25d2325dafb15e2bd09748f90dd7cabcd97e8608465da9d245fa5b0856c98274c24648e93f5f2af0ed4e9821827ec4d223a54a32474875455faf957d5c7e15f270f917b25868f98a8ed98a12e9304848bd6c9096e8494916caf4ed4ebf6860fe84af42f592af05abe5062f64aa51623c47ebe55ed93b51f2b11524b0d5287a94a755e8f50a0bf47aaf692af6481f25b4c8911fa4ac416da92be4e34557af5b2257410e27e92ba0b247ebe44d93221593310af2657a22afd64bd5bb1b)
(k 7 5 13 0x3049592b4dc4c8fa6289abc57897469062bc46d2c47a6c96a6afb87bd40b69d4c8b51274e9432b748851334b21e479d23ec8cba441d94ae21f1110a7aba51a4c51325b2b7ca744d9299293d3a5f62234789aa4958a9bd47aa376a944c9fa0b69b749132849ac3c95a0dda1064b447a6deaed548ed256fd0fd95c2443df6f56cac42bdfa23c35aa5ba099235f6a32221e2fb7aa9462854e2b5b52abdd2c9)))
(br 73
(br 145
(k 8 5 15 0xf525c9292724a9b80b648d90924f536c89b1163d50ad958c142453622a9d5289911b9389d4d83aa744ea6c92a45fabd6c84db644e913389369109b5aa3c9b89998c6c4dbf5baf9262283153e4af8579bc64e223c7ac6c1eb1b32a45fa22c8511a4894ae910688a3c6e85f222fd7a847a34a508324a464f1b72b244944eb95360ae7b1068f24a41a75fa2423753b191f6fd059469324665657a9424ac105942a75ca1b49d10a1853ae557a6e623f49b012e75389323f26dfa4b4265fb352960e9d12e4db047eb2412e8d6089714b0712194852a36321f5b2854eb96263ec17e722225f74a343da6deaed)
(k 8 5 11 0xa53d43d83dabd361ecfa26a1d5371380b640e2495e82c4fef5058a2c931372b249a893962d99298220ebd20ee57d8036c662ac9a9b7426d6254cb16cc9c609b2f58dc142122128f93c957a6e84da9617b2d93c344354a4e8b515e4ea964f1574951129528c95eba44893a29f1947b7411588a754a5a8b524a5aa9464abd7a15e4caf5b3278d84c87549c26d234192af49a957389365148da8a789c49b9293526c26e87256cb7626f9))
(br 118
(k 8 5 11 0x47c51c1c47a1e44492c3d7a9b14a2960ec51123ed9219292a3d32fd0a18389ba4b3920ec94c8d920b2b13788ce4b14d885252e509bc1caa62abd4b311b228d92444f91cb4d2bd4a284a3223475e872992af19250911a3aa4c11823f4a50fd64a655e659b9151928aabc28d7a21532d922a4d95ec14085786498546bd04db062a2348142a6472885454e551a9411b47528729b27d111a3a94aea994c4c4d8856293945441841e7335315928551842cd4c50da8f6090f1029b136b16c841a94419f4418e66d16264907610469d4ae3747520d4a25b0764ca552f5)
(k 8 5 14 0xfd1018da42f52224db94094a64faa9215ead901854618420b458dabd224c484c956add52be4123258985152530a8e12424488caaf2c60a4247aad5d21d49109b9490188c4c205361fa7348888a6e53096caf443d1522a8d97c4681f97d8a737a8910c2711ea4788dbd47a9ad32fd06554dea4266e022a912bd4d5e0fd28d4cc23f562f58daa4548f52f8244ae7aa631b57848c54468bd22a659ba527ec4c468bd1966e516521cdfb090fda28bd8d846d1652f530a8dba14244bf452844bf63f110588af1b2f882cb41d553113989bc1c548a362c455f31135142af7e8a12348b8887ea9b2b0ae1faa13e9966e2631194c4c4446ed1ee21fa3a61e2847d1468d889ce8a244a69474908f288eadd1fa2d367a6851a1498a46be1fa1cd2275b197e361468d1baa994bd5cac9))))))))))))))

end OMA.CellHiereed196b2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9.H4 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 noRed noBlue
  have hn : ¬ OMA.CellHiereed196b2.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHiereed196b2.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHiereed196b2.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHiereed196b2.AtBit] using hbx) with hq0 | hq1 | hq2
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit7
    · dsimp only at hq2
      subst hq2
      exact lit11
  · intro x hx hbx
    rcases OMA.CellHiereed196b2.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHiereed196b2.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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

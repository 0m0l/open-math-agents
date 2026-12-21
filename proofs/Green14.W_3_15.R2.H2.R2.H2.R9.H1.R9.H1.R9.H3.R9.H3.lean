import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier19c94f85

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


def rootR : Nat := 0x20000100008000000000000000000000
def rootB : Nat := 0x20822a248200000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 87 ∨ x.val = 125 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 123 ∨ x.val = 99 ∨ x.val = 129 ∨ x.val = 109 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 103
(br 126
(br 120
(br 142
(k 8 5 13 0xabcdc9b899a1c3c7513226c4cacc98d8c32c6c5866a46d67174ec84418c32a4f62029912248d33452a83dae49ba64ca0974ca2408e5b22526c108726a25eb67754b0c833a819572262add46369330cb2a0d3b2f0b52789d2d41d53a5a8a7d6ea6738d84d9743e8abcd56a2ae3cc3d3a8324e5ed71154c8989459b89baccc30f4ee4d5e89b8731c51b3d57a93021d0655aba368ab253ae91168a83e99dda13abd115379a4349744e61e4dca9aaeaed710e0eb3765bb4e619c45cbc4e642cb918790b78b8564bab787bb43c996225ae75137a293742c87a2f6348c44ba53669418b71d247e33530e635a3f1716e2a7558b8b713ee99bc6d2695)
(br 118
(br 74
(k 7 5 12 0x13745c3c754c490a2e2ac1e537174f89bc6c35d378dcf48dc86821af1726a43e7a35e4341a18a0ce465a627509b98a7c4d6361d6428bb5ea6732722dc9fc067645d156ba4c4d9159d9074e6632326e8b85cc566a35d154289b87990c54909213993f17b192f232a088597cee1e83)
(k 8 5 12 0x16609f87acec60ae8510b399dc7ca489161c64246c58c81667b9dc7e1e4dc98a248531523187350cbaa8326b7536b9ae373d13926a24c57b2c062e2931729254e2ec9167019f845a1c1ed0eb3137b692315202314852da99244d717b183dacc9f1329dc56620e76313a8326e26f351121ec9f42b14e71b02456f634192646e87176b93961c848790f4c83d9e5364c4809318da6e46139a9c64a2a3f170b9328914ed8a122c58bcfc0b732ae53748c6d2621c8527213b0fa489721e87809f4a4a369c8790f69146e02776193b2aa2168a554a2d0daf1713a4ee7213a9b8cc3d072f))
(k 8 5 16 0x4293e27d7a265432dd932109f5ec7c47d2a2748ab0d324c52f5eb645a95112641a24d94a8b1a0dd221424dbac318626d267948440a1ee90e6404d749a5410b3910b01172d7498555392e926dd61849a1642275d34d21e46c56cd68dae5260a7d5e0213938d9432c04eedd618932764212285748731ea46e5e934acd53224d0f10b9a9269504d9549da1495628409542fbd53a4d51b10a0d285256b22144abd66b634f84ea0e1ee95e89ca86830b616cd6931154d88aa6ce650c9d89135d8d061ad2721042db4b1d358a02dcb691a494341b167227c8fa74858a8852c69f9a84285f216d2a8cd5eae964c5c8da5e46d2a17c59d348da5e9d2553226aa0cec4f8194a73580901202691061c5269f4ad6424d2a2374f80cbd7a1eb410850c342d8e0e30c85809014ad645062a4de373d2722af4f80cbdbb23)))
(br 118
(br 74
(br 57
(br 155
(k 7 5 13 0x1170f24f1214144dd35ae8b27e83a4c416b258e7acb0d20de83136408f2ad11245411c8ad72b4f213c809ae8b34a157a0698aa0c9f90245521085accfcd2ad65d04568ee485ae35d151c245daf3f25b0fa18778388aa2e756585725ad7197630a996c3e27530999886ca0c995c87714c938f8ab1e5361942f9e50a9f2920caadac98a032a1c928b86f4188b924ea892aa2b449329a5971d)
(k 8 5 11 0x4744fc6c8da3e8095b3f13b0f08eb2e3e8789f82a1c4763e4386920a6515365a5c4e92e10ecb329dd5a24c48e3687d044163e9c8654e50f70d4c9c949a987787c74cf570989d6a62369f54e6644454c4ca986945905329068505ec4ea6057a9a2e37359f84b5358dd0418a6f2165a544899966b531564ec761ed713b2c7538e8ad20cab0ad9a941b1c6d8615ac31b29f1358dd0498aaa6b8d726275a688bb18989d498d8cd7538293132c4f91b61d344fa3a87acc1c969724f49ec8c6bc84204aa9a506292bd6bcb432caf39a98791a496a6a1e6b247d3589ae53e44c55875a99358db2e3b17))
(br 65
(k 8 5 12 0x2474126e8b822d4e1e9b22e87855c8e8241d866f0aa3c86724502c502e63b0fa9cd40de875c897c1d210b927c7756c4c65a671d9b88ec5c97ae46ba0e8b91762dbc32e228b98b379c93c9b881a98671d63a0aa409a53621e44ca64cccf2f1139f8810ce9d87d4c4f89f10eb787cde6a97067a691d26c81286878b7a08e98e98691559073a46ba0f6f54c4e6a70f4e93f43c972626920e4da7c9ca2e54e1e14f28ce66689c757243d6325c5266a13155b2db341081b19369f13914965a72515c83aadcb1cd4f31d1264088eb2c4c4aa45ae481379a66f151269786ba253e41444954b186f4588b8aadcd217c33a4c4f8aa87a253a85)
(br 97
(k 6 5 8 0x23225e7f4d58c8386f25ea69d0794f9224447747c48c1d96ab0de3a95647453101474923a9dd2e093a99bc9a955a69de0f1b)
(br 73
(k 7 5 11 0x27437ab4d725e8ec5c6ba2e2731f037ab66221e3b3727dec475561b337215ae8b26e3150a4dc2e48a0ceb93494c214ca3fb5c862e43fb5d173f0d2274a9aa2b93386b99c3389f99daf410259ae8b9bc75562b44de3ab715a27e261b56f151596ba14cb3322a42915214ca2e4428b7899955a4dc9bb844dd6e70a148b95597a82a98085bcdc282750ea8b5585ba6f333caa489c563b1b)
(br 85
(k 8 5 11 0x35c671136bc846b8e187a5caaa1f150678a93ba1a1f390ce45e461f43e9d489a452e4c49899c44d6e918a95c1dc989d422cea432668d91b1de1f135b86f0d937a45964e4e126691c1c19a7244d8b3f33d041d43eae40d65544b84a64dc9991b8fa5c9b8798f8d719d731589a7c368571f4ce45cb7ce49f0799c99d8a19c4852e750be8b13a22c54d4c9d8f87722c3ba7cab87998996759b94e664b45b8ee2752e8912e9f45c2a6a699c7c3b84f1e4ea0ea2eadcb1a3ecb36cde265751341c3b88b4ccde471d)
(k 8 5 12 0x225724753b1716e8793a54d378d88929c4c8e85556c8c4556e4e88a9a49d299e42993a0e13491344add7240a5c58c4fc148a9539fc4d72215138d8b91d41d6a6172870b943c544dd0e21eaa97214d2ad1720d31532899a241a44b9ba1d2f1d0aec7512214d212e8947c34a14ca9f29b2c2e99610a8923a8a9d4a64051d9193123b210998ecdd071321248a994ea538d8021d663ab72666e2450f331154cc8d728b))))))
(br 66
(br 141
(k 8 5 13 0x126ad13a89107405262cd1622ce644d3aa90d79086bd4e269921ee915a16f01498c3202934889f1212f9215e626c50e12ea75122633548413e4759c4d3255c4891722e9a9358fcdd3f6322f0f7499424d5a22d01448934c901197131212426580a4cd61ac89c3dd29719622c8983a2e2424b93e27eb2cb26c65890b2d3a2dd3763568733845bc4c4b6822f9c28b0bec38787309a4dca68b6b88ba4ccb05190b16027904997c4f8732465f4dcdc4893ecb9a9012028b2ae809014594dae3a4574b31671f9b97c9e89d13b3774b2c11c8b2ce5f01a291527c4d91549c7c13d365725e26ea6b735e26c9)
(br 78
(k 7 5 11 0xe127e08764964992a8511333598c543249c9936d106d72a84fb2dc31721e598d71af330ca3cc3cbe515172724e623332da4ccf30f41cbc1c2a2cb61e15e2a0de8132441b862ee907b598f2418c358c9b0531dcdea9102e9568a4a0dae32c568fa2c38121cab352a6a089ac85412ac55922051522a324b59ec651867d9ad24a28109af45969498ad061f13)
(br 64
(k 7 5 11 0x4f46908759a6499ac658e0a17e2a58e2626c27ccab387ba44f936315262b586790f64d8c56b9418a84dc4cb310e938f90591824cf29f101499672f8bb248b88bace1e1d2b3a489941448ba4749226f17a619e4127498f93d9190f22e5ec92f848ab59632456b5c6b8e70f0918bd8e275308e3289165848ab4ee13217d2213e5517e8ac921e174f60e9a2c3d3e65599130be17e2611cbac91ae499e53737)
(k 8 5 13 0x4f8708d29f29ab4324de348791a52e2247f1ae91b153e83047448874884395411d3f314cacc4198a1066bb153e25cb7166554ca2ca1a0a0a66918a7b21921458598b72fb2431516d708b97a4301ab889d04898a0c568ac909f88a26d799a4c3a62a196ad4063e27c96c061e19622a799ca031f27a9a84d9e4a996c3eae43c263539fc4dae21e4e6771f2664ee3e2654187ba49192654c160e324649e46488325a9bb1c1464a020f73509f5ecb6c7138b8d727e4711208ebd348298f62ec4c91a2e90c15921ec348f6c53ca6c2f85f458751ec693c8d71ec35d369307e82a2d92a9246239012790f13e2635d0106bc4cf67d2a8d798a6422b4189869a485f1dc6635d0618b13484e904f6b9a49932854c841568b2307d1dc5f54d2420caabd3ca7e6e73))))
(br 78
(br 151
(k 6 5 9 0x4f23b3543c43cf208bc4cd74db24eaa91863a5360c38ec7c3c90620d8755328830a8ae4f31b1498e9414c4b3131063d88332913149a2a6e8343c3e6a1ec41b0cea97)
(br 137
(k 8 5 12 0x8b9231928ed244fa5a8ec5c6ca3ad7b788bc7c4c8f254e62ad1419bb5c74a768dc743c9d29d89f3a44d9e63b0f4b89dd04a0c4553451518b87d4843e8c956d044f9925689bd04fa7b23a524fa755491d4dc15e7e48e6e4dc9bdae3659242282ad9f83d87b9ba0e1e8722e0e5315691b8e88ed04a987b9bd261e794bcd49f890a93330674194165923a1cfc156671ee8259454d2f499ac3ece2648102ba36b34c9949883da5e1e4c5498e944546425b692c90f23e91b2927d658a93255b419b87b0326c7353da7c0f73b157333bc3ca087b9dcfdaf15)
(k 8 5 11 0x1931d65a6e0bea98dcd43b8ad09932acc324ad4d84c99566299b85999c7f0b3b69ec4dd673130cbe0774396447e3264a44988914c55a79658650eaad08edb59291098d8e6e4d9e4328324bb3f438a0d3c8ec44ce5941c5425e3647e76324971079cd4e3a46ce10f31d22e1dcbe45d138111b43e5a1e63b452628e8cb43d1da2a5cca0aaba864aaa553d86f32caf3b132419212444892641964ca0f339525921949da1c648ca9165c762ae9)))
(br 84
(br 92
(k 4 5 6 0x2331508925cf648c14119829e536ad)
(br 85
(k 8 5 13 0x5f26c224bf051172f87b5b9361124f3bc4c8ba1e5b93632521193133bd640f71317512910a0c3d232836303cade8337268770a24d0f31790c74a28971147489ba6e8222b0443d2e678e8ba25c9b0974d94190c74ea1453d8d69721e404f69b3683aa7cd71ae74d141e4be1ee2626f552ec7512c5048ba67645cd789891116b7226227538db5c358be4fc62cb62625a48c4e0b17b1880c6c27e2e22f353993f919ac8b91f0e735878919f93f2de371323e24627056488eba4899d29728217cabc75d21dd3f89c6c648c92f85d244c989c166e7d)
(k 8 5 12 0x1d27d13e648619f55b0527a0fb1126e37d04c91ae26049cdcdf1382835d93211b290c4e6a750f647545499164f54508928ba423a59499ad2ec50d712e6bc84ea22c936284dccc62cf424cea24d8b5b2f88eb1602898269e43d9d244e2a25c649bc4b9ee0a7d2924443697e7a25b0f4ec26c7424e3a5174a26c526a5263a4044497c919578f9ac91a1e7a45c4382859cfc8bb5e2675a28aac746ba6c43acc1264f166873a8753cab44389e3c813cea931dc976083cba4ba25cf6c518a2369b649011324fc4c8b3c89727cc9829f66e73)))
(br 72
(br 138
(k 7 5 11 0x131131a9956830936ccdc99843a7e62b908123a47526659b882a4c32b2c30d028320a4148e9952620507373eba45989956864cdd57211334c5218f9351673b879515342cc56d0e4298c744ce62909315363e9f9b8559262ad3791a7cc39f887a369723687adc1f61eb1cdea62ac6bc6c879566b90f32c32ab66ed91562dd3619cb732b268313)
(k 8 5 12 0x649345b879268c940820e5f315c8771e497ae55a5509348c9a30cae47c224f737648e946502c50ee4486b166892b8659dd020de47226b7126c9559d465a26364ee24c2f99ccb64861927451d28156874877204b24be3f1b16616f1d499218fcdd8a65172205d2568b90831bc649ac64ba48f9024f3ed14aa4651702797d3764cbc98891c5e8a90aacea08326d342031f25f17a293d8b392362e4ad25b012371d14156cd5962e43aaaccb1025686b5592165c8c1ed021ec409f47565c4c8620469092449d432ba4314f23a99c2e67e870f6d71055c8653148986f47e02758d9ad2646c8da7ecb0798ca2631462ba419ccb8c9d636776185ba4c8798a8708a0d68995435c14f6194829150eb922610f2f8c85cc649da8a27c5c1ee03139f83dcdc62ba48787a050697))
(br 76
(k 8 5 13 0x83ba513227171d23248bacc8ba6e276f1d245a5c2cc5990e6f2029b3ece45160235e260b9979f6722ad2f3506ccd68a21e43e6ad78985f23b457491b9085f0f64749e475d345b789bccc91951202b710d272f1314766ee911d47e665251148ca4886405178fa4e5e43d1d74880c7c74cdc5ba4e274526610f0f48c4756e939789bc6dd2236bd9091d11b8eadc3c8799baae27354b9944d91d26e2626eaa405370799bcbc558792fcd445d9216e3da6cf3459c8899ac7908dc8cd75509e558406369335add2e7510e4092623aab3e82a2292aab45987b1e55a6523a13536ab90899d1432666ab1728723a87926971822a6ab87adca8aa62cd23b19358785548d530aa9d9ed924c4439e4a1c8d3e4c5498ecde2715)
(br 86
(k 8 5 14 0x22a7d02dc4e2a5c98679073349051a4fa1cc32e2a024cdd0e551b275398c95c9e66a830873993965882c8d170ea3a55335cd50630c9ba2e836088388acfc7343b0c32a0cf281021cb789ae62a1534166e4708cc151324b5ce6365150a2b24928ac6c9e84f35e6e6086b4f4c18089b8fe6cb5e26733a8752024393774a0a35e267326f39062d746727a0c3a62ac140a4c8986b364e61d222f13648b2733e93111741ba50227c3a8779ba0c44e2e41ae43b8778b9ae41a04f29b0a0a4c591d2510932789f8b2938d9a4b60ca4660a4943832ed2b9365050cb6c865414928716e3487341ba66e08343b6432cd227d0e731261cc2464f9ad26498cc6cea266690763d91b2371f1dcd2cb0f63b87b1a44de2675659cc3987b43c22e554f9ccb99aa0cf297)
(br 68
(k 8 5 12 0x11b1319ba5eb7499941648e46e0e0d31b5e8204b68391d2ad6ec1499d48f9136b8d79083c96e9323eab04949897cdd371b8eb142f4474ea83b048e19c8388d91e6f1d26689b5d8a1012788e4162ec10558084f6b9ed3673099cd65e1ec19cbe9304d8dac93e8930aa7ba2a0445cf645dae45d5922f1d90824e6e5f23a4762e8374aad8b391261cd1d43c359bc2a84993cf3358984fb2d0e35e0a2261a602651964180931b2da4c40a0c9e0ae8b080cfd96ab0fa4be031b359d58224c2e6228ba0c41b5c3a9355cc043a8754193543c3d7a035a4d3e1ce1e1ce761cc438e7378e8ec59dd22bb378d9ae5051d26e1f131820ca9fa2835a7caa10e738ea0d8a97)
(k 8 5 14 0x20c39b1443d2f087979458799c3c9ed069711722b0f6086d12ec510159a6e113c0904a1d1592553da6c979260c922641c5caa9b0833ca5cf61ed054e45b9356b8b735e27150d73d832c7e0a26b2f9c83da04b09a4408f3138aa7c4644fc3e665344dd6e4f21e87126790831ec9e550ca2a8499064f3ccd44ddae5ac878791d43cb7158988316e930b749d14146d211641adcf220cab35978b7083999372aa7c9784f154f6d782a5cfab9)))))))))
(br 112
(br 74
(br 141
(k 8 5 14 0x54994428ca4056e1531d83a2c4490a1e5722153a9b09f9b93f1dd521e4e926a4d6670f4b8571fc3f8798b8ad43d2eb94d83bc3cb120e216b29f065549d4548a94de3b236587521e8090158a5c2a63b074594c4f5ae4862e22d6b8881d66b0fa0871102ad20a415021725d264819ab5c409d6a6205110711ca8274cd49b4f874cd45449923f579ac3d015890722e45ec73744426cee2c60f2316a505172aeb9908b14cdd3358e9cc9a93fbe8be3a88ecc4a4839d4e3e14954c76b735839512a4408be214a67f15b9a8f2738b89fcd5014744d63e39c3c399d52ec303a8d6672dd5a30c8b86927e6f3d8083ccdc9aa2e9b9cc8b9179baa63a93)
(br 57
(br 139
(k 7 5 11 0x4ec1d4f2c34744f541aac8c909211271d9d94324258d5e6ab92460a93ac8c93276b990a3b531578f95758c4290f0e2973c93f0ea7925d52c39a9572b647451aea092654d965051d54e1e504589ae83b1cdc1d49b1023aa5c3aa826faa881162b9162a28cb35e6e6f1024ddd2971e82eaa5ba2056a58d2324265e5447e8b351271d11f659d4f339)
(br 143
(k 8 5 11 0x2776703ccee8b0713e4d905475973720a1a62291887619233390b30d973f0ce2048ec45962b49f83ccc3aa0a5154d404a29d62224c4b9269f90865cdc88ccc9b89399c163a25c878298e4754fcd4838779b8ad2a31d99c141a55b21d79942c44bb0e6a1dc9bc8cc326e53808810656194c4ba6c619dd5a1025f0d27724c85a662051da9b2cce27ec313365cdc338673c8cb4bd4ceb570ad619533391d15a8eb0cca43c4fb0cf24d5371633f2b449c760ae9)
(k 8 5 11 0x4ba869f0b9b395b050adabc2c6b8ea1d53d4f858a7c34ab475162568ad65d460b3710b5c93554d0bab8195558597456a4c6b8ad556a7359985f1d55115356cd66f0727249a6a59c9a9d2544ef579d8b550456e722c55599d9c9dba61e2ce406c64f2ae40577b1945999634e53390c44b195780cd4a9a66939bc74a28ad40686416ce20c1960a85ab4588b13bc74476ce23a533b9119fc066e19c5c8992e6a23aab41d4b15488b5c86715a45aa6c71d0ea1d5620e441ac4589d6422e454a74a99d4556a658ccc19d3aa997351b3ce60f23)))
(br 153
(k 8 5 12 0x27c972a4438ea0ee7554a744288510a874b8f2b910f2229d0d2814b8268974f897162a94463a4d61e533baac5c89d2e43badc862dc889fca69b0b78f85bc7438cd43890c4b8e24b879221c5ae2dc2de3a25f3516f1d25c3c368b7348b78eb5d728b0cea29239b9114086741d112231d5c89a9e4b90ea33a04918b9888b19b88126a5cc860e4f9c8812e42c573210795cc740ce9d0b73cd165e2de6f110f232c678ec3d2e2229f162b91114fa750a8309f8f8ab1a49f908569a49f828d71ae9f888a911f54c163a93)
(br 135
(k 6 5 8 0x1bc8911280a6c8ea2c9a8ab45ad43c90a5153926eb1aa3358b8792c4e90b95bd4c526a6ada5e3a8323e4b8874744ee7e4fecf1f12ea8c5e8a47425ca99ac7ea6c3)
(br 159
(k 7 5 10 0x97c451713a42c3baae421028720a978f825cea4e4d6818bb0c4163e2731fa6a4c4e897226b2116ab54893242a0a744ca049d935a8ae55a30c8f89bdb67b1702aeb277a1a3e2ac65cf66f0b9c8930b19baacabae60323)
(br 177
(k 7 5 11 0x85a2d7230c4e506b98e9530ea4398641a7419d0620d16b991c1c2031d3b9361dc29af6404eeab20a14ef6102b73ba6e462e539111ada142750a2c49f232024d5729cc75073726a568aacdd3523b455488ece5ea27455aa43ace5871f26e204f59184e4d681618f510558ae461935a1a742c57240ce50717)
(k 8 5 15 0x9d0ee4d89d26cea8089ba194c22ea93a956c3153415019189cc1c97923a1d445cc063a3d4475127aae447541a1a762e830ad4e8349dc8ba6c45d37432981d53a53618217399795326b07a1c849a82e8de3a93d539b95397c74339122035916f393bc8c74a727a9350e434ac572187352173940c5d060779194c0ef2f29b0c4e9534dc9aa6e41ea743909354bca9cde3a20359103391124f91a0c47c9e9309dec4d87712e9b09d33aae460de752ad864748ec7c90a3e47e3b530d240c5d264851d15558a3b1706d8ec0445c4eca26d9cc2c2c62e23ab120616e91222a90a694190c16e83ce5064bdae48d0b16e2160e830998e8935464285b5d728b)))))))
(br 66
(br 65
(k 8 5 12 0x5ca5c3b92e9d58c3c2e6864350b0b7259e66642c499354ed5c5c87515b354ecce0e2c44cd2f5b1413db5ca192e48864a5a9d298752c4fe770b120b4129a5a0cb59326a21951199a7e6f210b14b9435050513ab13b882a443aa161539c9e5861e4a1ce53158a760f230894b93e1a45965ab18687b07b44a6d7226b0d0ef110754452e446873309f2c66a27e230f4ecbc3492626ab124e1a3a4f54e8b113649ae4ad955589d21d5ea9dbd815a61d543fce6421bdd29d3985d434b927444a1a5c85d4edece912e25d3ab1878829d2ad20a34a445a85894ce686a7c555922e55a2de7961939588c974a76c717)
(br 73
(k 7 5 12 0x43447e7ec30d72242c96526ab5920c9b293464a24ca09e13e53bdb249b4e8ad30e1a2b4c9116d71ae09ec9449a5722d48fab63488948b263721099c7c0a69f8389f9bc6c34a371764ba49b9374f8a92e67e3a475546a61cc38ab4b9aa93f22c0be718da0e5462e9f0733a8b9449a59209f9bc845cc5daf05)
(br 97
(k 5 5 8 0x9f90a740964d26a43b2cca48847cdf214eab412c534f86f4883ad14549330daa897a067277)
(k 8 5 12 0x12e65162909dc4392f23087328894b8ba20a43a7c7909d4388fa753e979a890c6c4d6429d648b115a9ca8258a1c5055a99a5e46530ad0532790ec990840c3c90b25d273040c5cf2202999ed2e1215cb748285cce41a5baad0ef0197c8d6e46c7b05c9ee3e0d2b99087f29ccca98a6414864042794e36272a0c5cd628b0525e9d3bc8c5466e26b37919518b89ac5dd235c85c5c6e83fc16664cd05b2cde427364a6c41e4208780cbe2210f012c61a325514063620f0f35cc91630d04d439ae22592b91361ba992a61a0d264c85052c5724399864a6490877858a90d6b987854ae45cccc2a66a4fd4e3e87143878755493f070995c91b9f8b982b5ce625e810873746ed0d3254b24435320d33f5884452e53535abc351b97c06468b))))
(br 78
(br 75
(k 8 5 13 0x1e41ed96772421ba733b9122c5111cc3cb0c9338a7c16a713d9d2093249950ead099cd49390b5c8b9862b6464852648d172b4c31d2938d92128a7ac8c8fcd43890c90a4e6645cb117291cbea24cc998c3979e45aac6771d1864389b1c562205d30f1962c4e23b8714d9d448c2c6470d24311212b2c766e204751de5e3d49091d7a875399e4e90759aac62e1218889332e473707947475888750f63ac45eb2f99935224b3a044d666790e2b13a61e83)
(br 84
(k 7 5 13 0x1e44399645c9f35e3689023a7735eb6332b6a997e3627d5b98847e665f2b6aa1567f1079991f09687cd4ba7b9782587f569bc3d90717d458ea4dd2651920de7f59491cbd6611b8b8793fa5e0ff219cacc3ba6cbe2c59675)
(br 156
(k 8 5 12 0x3383c9de175741c8ea220cf1197a0c6e8e237506c309b40833cbd0630c9b93f97a04f21dd0f2326e30c90a6e83859534d432456cd464d8d064d5871d0adc8490aacef2383840a6c1e4e2c307529a8a376822c4e9b1a0e2f431d2106c34866a4dc770ae670ad20506715a8144f6711dc90a2e2b66e42cf2833a91f09340cdc8fa6f0b132419864d461c8e0f2123ae90830dd9199e222df119f86ec4535206672f7a93c5c83aa0d861378fc2c20ccb30ece0ee41cdd0f1116aa2963179e879099389543c86eae438b0ecef52762b4e2b51321fcbe3253620f5b419d6423248ebd5d273)
(k 8 5 14 0x48c8493f1f0659b8654c835dea35eaa55448991323da26ce1332330c5c87b4cccc324d7ababf1b2f89baac38ad6760fe991728311b5cb5c5ab24ba1fd0f212124f906b11924752d7a8772cc64a24499c4cae924648d1b9b8cb8b88389c1c47b9baac1d53364b5c5c8b52e43fa663a20d55649174cc419d5ae5d083388224ef371093bc1d5624dae79908771d49f0e283588f546c27cc94ee6f1d0fe3788127d1d7ac5dd36f))))
(br 90
(k 8 5 12 0x4d3cae48100aaab38a0cf23a88725e25b2f8793d8ba0d0339043cdd060e28b1624de428ba0cf21ec2b66f113a87f0be568ad3ac148d8d73dcf5027306bcdd5642d2f10e47e5eb303d978164b7179e8eb5311d0e28b9793d90aae72912429f90548d1d9b88b81ec5cf655cf445957219c86b20a81069358690d26b3aab4e69310f8088da4c8348883236d7084cbd1110197c3d06874083485935a4c4386910521f2f38a04b19ba0cea97)
(k 8 5 13 0x9112e445232e44993d45ce6c90e70f4c922f501072f2a5569164c144c897a0c8f848cd61e30e5e994b88da243b9120f69959cbc22f3524513055499424e361cc9f03ccd521868c38da5d621bd3111b9bcf4498c33ba5c59ce5327527a1cd0e20c24a1d2e0731bd0eb34c89748825d066b106202cb4ba1c9ca0474902910419ac874f90d099324e68780897489566a09249a1c4393580a648085966ee9498691267f40522a9087246a2073a1897cfe468780a5cca0c9499099e9241379eb249b8de46ccb4d46f1a9349281091126739eaa41ce7a20d224f4e2978286b106236909252645d2f1326d9c93c12651339ae24c831ae419ae421ba938290908124ce435a4d0e730494990646c328e6870d30565a5c359014384059290a0a938d89726eb2a0a933290109baca9326c8465c141273726a028739aa4eaad)))))
(br 110
(br 130
(k 8 5 14 0x21c41d1711765c54d258aac45e2a4b9330be459a50ab9126918d9558891fc10675349124dec6ab65898aad6217498c8c73044cdec6655483492154a244590707b9bd566622b3506739a2b114c6c67d5ca7c1b2713491b236a91b242ae4ba9128a4d87346c8ad15210e7315484d9e5720e7591364bd2e214e3093a88727c4ad8c3a9334b9cc4bc6c4c63e426464849ec2636c315590a62b934ab426f11113219992f1172142842885a4a462a4cd3503a9a66f3d29a858982152210a91a8c8423e915589b2a6a912f9ba46373d84824c91dbd0a48d442a63e245538dcf41dd5210f15489513e8978f691368730b31dd179ba671542d268ac9)
(br 136
(br 74
(k 8 5 13 0x1c5b29f1b20a73f659d45b86923f394562e12e9f15d2de7227d2f2f998671864e65e83ab8971579c89f1d52f594c67e18652676cb0999d4999c676972aa0e35d3d4418cf570f53aade72226754bcbc30e721499d9ce7e19cb7b1c5edeab1134b901459330d2530d3014989ea26750976ca6c934e898ac4a6a5ef509789c040ab393ba7d5615a127154f9a49887d26d3e226978089f27e4708e27d2e711fac49895a1319cac44ee1e693ab2ce7370e60e6773895a4bc589cc65b0c6c89797ab662534b70ea5bab6271b)
(br 88
(k 8 5 12 0x1151870f1393b81ccd61266339559d4106b92ae7608db26665507b20d0f39bd487907153e935113154eeab0551b557151160d2449b4278b9ccea9b25e5c90d07d3dad45a86ca6a55559d672154586c71711622e473711741932154f6b98a829a2e419d42f8a626e2e3b9f4e69f21e418695b88317255cecda1dd0f15713272ab8f673272364e23da0cea9709f3e9860759ba5a7f22a22a87299f41d62e83658279f43e8d965a7c1fce625d870f0fa618f54ba0ce247d2f3d43e8834ba7c25e2632487a5e667706c9546c9f6721550f4f87aa1e9741c5cf69d)
(br 78
(k 7 5 11 0x3bce44191b15b8990697849396c93c4991b8984ba7d965916613c9caccf60f58a9fd3e25cf555e5e792362b5864383d6633913e5690f8db0c61a1e5e0ca4bcd49890a30d2e9f1863a83dae4759a83aa5deb3989a64aaa2626b3b4bc4e66b135c9238488921497a1c2b7399ac4caa42497c4e36c9)
(k 8 5 12 0x899070908397a2421e1e690833d8ab0fa459ed122acd2930ab8492f2630d3c8934348aaacd29f10a43c791d52e1d44bc4c8749843b2c15c7f4d88749b241a52e498691e53675398b722a1ace675089b250a1934139a6c5b849c24ea978dab410e87a256a43d0a0f29f8a842c547a8e653c15673133e8da1ec5962653d1397a4d0a896487d0f544ce48b827ce526852eae412f377a90a564693d47a89fc8ceaab09a8eaad98c6e7a0fe2e6724b8f27d089559b240499a7d2e6527225c1cd5739b29d44b8b913f379cbd425b01868c95c8b97aa16262e41b556f526a3644c49ef5559d41eb3926759898f51e4358f3172e5264351b21a8d9dd86971125561a8d824cd7395ca165e99))))
(br 139
(br 100
(k 7 5 10 0x13515713ea99a855cf62b3b11f4f8abcd48597d148d935358852033597d248d849aa65e048cd5533f8989f32ca909d41c5563410ca56d3ab7848cd55215a4f8ad4e8b7499233b8a80d3419dc550b2128a1d42790ab98f850677210b941ac62b39)
(k 8 5 13 0x58eb29f0f22af594293f46e7b0111f13ac397891a75370ab09e9d899f6ca28b130d62dcf32f42855ce6ab4ace446eaab187323697acc8aa36c38789fcdc1e6b30d06b5487d2c665898564e6c34ad16022cc404f34f07bb1c4c58c599e48a9f61a7522a2b2c355a5673351568d8ab2158646e7a1532f06f3d89caad6f638991b11b80aac56a021014f475919459a9cd56247018db0d2b410ab46e7a1ec0f2732a4fb0d27eab9a8c32744eae417315b1a7c2569a0d2abacc064226aa91528aa6c26a493aa5cac8493aa54b182dcfe469f12e2543aa5d1248db283a084ecd45a8a6a55062dc27507233a8ab6d1154e8c1a2b352c25864620cde9d0449d4e6b1a5eab9d94d29aa18a1cd4f65bd8e267d12a4d44bad61a0f6b5055b187316aa0d8e769f16a8306f0f71344836d95b27555d64aba3e2aca1a9f358aae672b1))
(br 88
(k 7 5 13 0x454ea20e5520d569f22627e6e4e60e8da544e4ea04dc793b964a61f4b7394391541a744188b868834e91327454c365e0739fa7cb943886cec64bd44aa1eae1d495039d0626282c98a9549cb651b9b864cd44fc84a915712a9d2e42e44ed86af359dce60e7113741c714e93113b07a18871418a90d98cdc55c1d3e4bcab2b28dd5d3780a648a93254a3626d72b7)
(k 8 5 11 0x4c48da7b012268691b436028513f5585c9569bcfe262e4ab25f5383ce4404e256501ab8556af2f27c4fc05520ab48c062a4542e67f1315a0abacb0eaf079ccd44be6e22b374350e10b0d23757157438ab46d2b076190154c4be369b2028b0d63388dcde02ab5bd0417339839458484c9cca9869391220ea7713a59a1d5b3709d2ad962826943877196ad9bcfe2647cb719628315ae84fe2a7356a37379e848a143ad651513f89cd4348699f834cde774115626643b2e762ac8a9a66e26b3383a7e4246c8d91b424e29120e20cce41d324d565226895c93b3904da7cfa0774ed14caa91262ca41d1339485721d4aba0c3aa6d3a2dc4dd22938da165ec9)))))
(br 116
(br 142
(br 78
(k 6 5 8 0x3d9942c906b10f61e62a26d1b25d7a932a68b8ad112c5293459b94546ca2ceede1124f0e75323e45d060f273b989b56b167226f552374904ddcd223cce62ac9)
(br 141
(k 7 5 11 0x24c9bcbc588ad26ec549860996894d45644b55ac52a7312a20e9558aa49b8d212b3558858a549bd661e0bd25cdc7318a9345a5c87825d274fab8ab191c0a2c0ca8b62974c9192598c54ba4c45993219bccc58c49a6b374a8245273726a5f449cde62952f8a4cdc24d3526b499ba551715)
(br 85
(k 8 5 10 0x2dd2e8aa6464ac49983b927599b897117590de649f5622728f94c4e4ba5b844ca73964c3c398931c59224d075726e25d37258695b88324d933344b144e56e4d5398b8910a94e5635908a9de26b7878879c53526a971154c83bc3d1f34ade665f41a56f1516f1f1159a8731525d65834a0d6f37137ac89f2252e2de2a4cc3c5163e54e6a59d354b88aa644d8978f9a56e0b1b392c930798fade6f332984c9592e9cc349869120a2c60e0bb5912d2ecd4ee1a56e830de20c8fccd6e4d4a9a66b78a88a8e6696299eae95)
(k 8 5 14 0x2b420cb364b1441a769f0de0ba838588b0de8344a542aec92dd8a4c8990c94fa0d5a20c82a42cb4ac540b70b79992d12bd298259a5962f5334d422cd2b741a5c4f8de13e8b15945a54ba0f6b34caa48a9318faee12e8b116b7908239a49516ea917a34a5ea621cb716ea90b3a7c54106bd44a5eae930cbbb8bd9a85ecd6c64d421eb29ad4eae2549913943887ab8a94ceef5915a99843ceeae2928713333bbb261e15a1e52a6912a998389f264931325b1829a847499355885513bb7cc4459ea3ba5d32bd1621927d4f86f4b84749b144c87d25d0649ab4588992b5522433b15353ab885d4c858a9a9c3c14d16162cbb3a2e2c4da2c5524b069829525dac88aa0ccb15b579a84749a566e73))))
(br 130
(k 8 5 13 0x137a989b9cd0b310a2a057a4bca2ccd2b1945c6190647cc3558654288510642974d244c5b8ab20cb74ac548540849c6c811538c88ad15061751b61a544f6363490285aaa449a89897458cd5560974194539a550246517aa84fd439aa54499099a859a045250a930b342c266f558d91747ca4a3e98cdc27b1f4fc9f8732a66f139691f989748f9774391b8b88faf48fcc43e92212b15989766f350739b883117248f241d06734a86542a06c69f2264cc9ac560e0d2958f88324d3d26a1ed6f1512a45c9524c8fe04598de8524d4d020d25448a958d92d0ca812444a93e1a46f398c52551540a0c2ce364cea646d17aaa4e6ead26a1519ba44a8ab62a4fc9124d490919ba2b354288926e1064d9e62aad09312249a063e24c1271f44859a452f9ecde3615c9b9a44de3647d3554e92918aa168ac9)
(br 139
(k 8 5 13 0x9122a831228db0c456c68dab45697d5552a2050f42881085a9c3dea47c4ed5427495969218ad8c4ea469a01cd5ab3b1cdc9e8bf1b9aa644aa6e09b254bb597a9351374a89b9032d4d5ea7312a12a40cb44acd6c713226974f89718a26a494aaac25c9c9258a174349252a811ea3d4de454a0bd5029d41ac47a87996a6a5681372d2e9a42058aad09d96a6a834282c6b32d3d44e95741e04546369da144189ba0dea97aa89b84ecdd0b2d87af4154714187a9a840a449bab42b6ea9d8a89310649a750a15a42c844566f3515a42a6a273994f54497d34a1d8d352429aa16264d5eac9)
(k 7 5 10 0x5bc844e9214553f4d08525515398839cd3e2dd1541ac42dc9bc7e6227e42bd131106958a8569ce3e2731f1ea0ce9140854c7c5566707a9a555611540a0d559bcd419d22246728f91f20e47d2144b15564848ac1d3a2731f13a9cc566ec9))))
(br 108
(k 7 5 10 0x97ce444d9643e2e971419c94112da9ce61632c4dd3d87a5e2e9526e4e63e97a260939b92f4126e41d37a0a7c19e2612b572269761ce64612b2d0ca4bcd48a84bcb4de25e6b418ba641c6464c48fa669b9cc4d5061414a9cc9aa0ec71725a3e84f9883acdc8ab2e83234f92d0ee43cdc32e6f15097065cde6a73a0c5e1eb1)
(k 8 5 12 0x4551716a98c444d62e6b29eab95621455e664cd3e49a244c8ea20caba1844af4f2979b89aa744e62aa9cdc88813d2f374493a4ccce3a1568909b39a646b4fe2f210e68a88124c2f6429a9ce2e2733345c8baac304b1adc4fa5e422ae2b37889434cc24d7a9d2b2133ac9d6ba3696e2645ba0c2e84f4c84f3a9ceaf378ea542750a9f84c9dc4a8a69721a1f4ba4a909222b526438c34a68b05d388994a85e93a7129a6e664342d672ab12e2ac55cce2275086c452ebd09f8889f1371d9c90ac913f0da9a8f349033a24794b8891d45599c9f3388a05060f210a5d86a7d1d0852b70d88cfd272f)))))))
(br 120
(br 116
(br 142
(br 82
(br 65
(k 8 5 13 0x9599c2994b2e85d30dfe879dc6193b3ba1e1dc930cec3a5c5c1bcee1dd638b92b45ca29f4922f4454ef45879c43ba2e5965e0a1b2c5cce0c38b99c7f89222e4926d941f62f15ab9651398bcece33522e2453a2732f45c9db284ecbc979dc618712a8919493b17a584b24421e864ed949d93ba29672987c6427650877488a1a5c5d371130fa183fc549d10e16c34954ee0aa7709a87388ac4a917a182fc5e6a9599eaf0b038a8b65454865ecbd9dc4495b4868a8b8788bc3c91516962db174bc90cdc175221c44bd1922e5291155246524de2a692d92fa2d2c97a2e5641a46f45d0c1c8ab38913551884d0692ddec249223597437a24cb0fa9891131a5a770f0b62e877174a2ab26945cdc9b8ba22515b09430be6ba5844a4435ab25d9ac5ec6b7)
(k 8 5 11 0x54915124e27d0de8926a12d2a32535044b24fe651a66e8b04e890cd513171dd922a454c84859530f459cca18549ae2e1fd152249101ae6b1738b26ae4ac9745c488fe4b9578acde369312e033a2643351226b8b83f87f3e87d21642c339fe6a89adc5cbe55d67244a595b84cbcb2a524bd1b0892fd2eb7173887707f958731fe2e17c298f450974ee890715483eaa68a4d51b3fa7c9489da64ee919bb0c9c848d5cee0aa910ba174d27f8b91b037cd51253c8da969a97cff17ad89d9394ee330f00e69637a74fe55d224ec8d92335adc5ce208985844c2d920ec34932770e22ea1c3f48d5c0ee9154c6e6eb3))
(k 8 5 11 0x22e4de72830e24d91522e1dd9233d2cfe4895b2a61c4cba19ce1e9908b1370f25937398f29510f42cf5598559fc8b9314de16831069b64a7419d1b9e92db289bbfe8a26ac3216b32161ed36559089b0714d9cc21e5226dea4668ab38789342c85c841bd070f04dcc61e49bd53a0c24b0fa9b0de4dd1b0619a94c9627d367308b7f8615b91928650d361a44733bfc3c8870d29730ade1e8311b9087922e4e9c47316e83aba4d2abd))
(br 94
(k 8 5 13 0xb713b1942495a321c464a1642ff28a4ed1b25f4587ca45462e22eb309d0e62e8309541adc2cd0222e814184fa0c734aa6e1e43d2b848254cf0f13a2758a12a835b85b81c53a83adc3c26c554ed56831790817d3a26d3e27c5ba0e0f2194bd48c9631321a52b194f8c51262dc6293b4e96d07550834d98b2b8bcb48c89725e939b894d2c85d5c42e9259d3cce4fd0726f0b0c509742b0e424c54b958c526c0f532429c495b1c5d3e45d290859e5325150b216481e89b2a92995c6430e5a4b92f4dc5c4a4aaa50629e4648950a4ac847f89527690a57574de162545292b2b8bb650735)
(br 98
(k 8 5 11 0x4dc7aa7c8ba36135864fd2f4e5062def6910bec548fc1cfb450faa291b236b325e839ec3c27c4f97cfa07fa166722e85a0c927d4a8851871712e4e58641845e7283339f523351578a894a2492112c312f4b89761ce441d15a2a7c4a4e70f2524643fc5e6a26a6726b1708713f4587ca62a833e871117a586fb6ca42e8818b838a4413f073889f29cee53154ea94535ea8d8831358bcfc9a8b39e897d362f4b46d222cc97cee1ea2846d3b3d9093d0e645d364dc9bc2d1741a762ac9)
(k 8 5 13 0x42c98898c3c4c66ecb4cca4a1a2e32cb890a3d99683859174d8cb129659fc488a5d0cfe8302edb4838ba6e62c913b9093b95a5201c66a5b418b7488b3257352ab4b3fcee2e20c4852b85833c2e52b34e90b21f2929a20cfe217291fd3ec33ea941fd0a1635bcb52a22e41d173facd3a21445e5a959a80e2c39ac5c45c2c4d89fb0e176309d59a448582c97cfe1fd0a59cac2cd3a276430f4c820c4ca7e6f85a531511f4561645495a2a7f07f4e5861fd3e284c141c2e9a7d22e1fe529d528499fc7fa5e948679aa444d8cb3f86720d225d22aa523e8b89f9fd3d949f592f5))))
(br 118
(br 91
(br 65
(k 8 5 14 0x4135dc44e6324660e2731d11d3fa424b597159b92910a2452b390489e49d9217fa5672550a12969a254399c9ae2e23b551426b41c98a9a4e6431997d4cb2890ca47b0ea60c762a504910f71983898917199783c9374852b1d12217a913c84ac76e2552ca978c94863a6b8bd0c83880890d0e2b3741d1628491252a192d9ca5430291228a1294951425652a5d8e897194b2964524d245a6891294959cc862f6308ca54514a5908c524285244f24748ca7b211fe8ecdd2b391815ee4209190c66760ea7b14a918e8a52853d23a909e68b2fa9919139a28bd9a89ae04565194a892b090a8ba99370752926929492d7a0c8490917574091294935d90a2e760d72121a11689909268b2f08ca84ea04990a2c87528ff224b94645ca32490acbfecb394ac76870f)
(k 8 5 12 0xf71790a2445ec6950c54491743c1178e9d642794aa6c4de3a4564226e4e5374aa7b1d1522f5323754a27341276455393ac752b211522f532224950aa993284cd149b3ccbe1e8b1414c66e4de3a4642734190a3b3728a8c89c9d4958ecbece12b190958ec7c3f9124a8eea62629b06e2d9ac988d6670c5132752153644c8498a562e4b424245cbdae2e4c52567319065b284f4d92b150f26485f6b92109b3cbe47e2242e47b39095325722e68b7135c5c4c86b0be8b97435ce49b23e174792426b8ba24ea575191e42f9fc9c917a1c852b1da58a1a7b014e44dcea256721235d4544caf426e6e8564cc44c92f26c359140bb532fa6f573a9371fc9b89e99ea7214ac763693))
(br 101
(k 7 5 12 0x991074188309141a1e5e90a7420cba107431172343883266429509ea453218641d06871b21dc8348cbd214e89f2db392722968741a45214a91ca1a5e4844ec64485865984863a99186913bc6d2fab848a1c4ecbe0e43452d3a455932104ec558609d142c1a5c55067911d50922618c3a1a1e6e083d4cea7320e41cba46450e6f1d3aa0d2a7f)
(br 96
(k 7 5 10 0xc51244d901628920d6a922ec5a287d3fa4c8d9378787d3fb0c43c24cfa7f8aa2e154758ea0c48d1d9b8a4906752160246c20ceb1d878c321f4328a87a5c8f91d30e1f5735cf4a298a405360eb450fa4d83cd158b3922e26c8f9ae8b0106ba285f3f94b1d4991b4a45291d3a96c429014748ec3cf33723a404ee13e779b9fd86286851424281d48e79a19fc2041e6770f9bb15072f)
(k 8 5 12 0x1350893266a8aa44649fc24eae315019088122c80a4d2a12a80d5e7aff09ec3eae2847721e799bb0c22f43809014587b13d80b249b85492b3587a2ce6d71014d84726d263751d10ad710a5e9e67a13d80bfca513a2a48ecdc9a26c4ea3ab32fcd64221e4fa6c1fcd79bae52a35c5e90e3666e1e5af0f07b5ea6c8e95228a77202d70d74766b1b4dc8c0b6438eab94895221c4aae4fe254d712a3c9af174da4e5e9912247ec60919dc649cca61e18a314d69320c45487994a15989d41a1e961228318613aa1a0cc38cc3e5e0fe931f24669a2f66a2944a56655aca1c879523fa549189521d272f4c90f21c0c98ad2e6eb3055599294bd86a91224bcbe24ca5a1c499872f9b8d710e934ab150b07))))
(br 110
(br 91
(br 65
(k 8 5 13 0x129035cf63a2ba476b277abc8c12aa5918a0c8e42486970717a4d91d5084a542b516a56542751574050abd25211539a0894a25398e929252155131d2ea96424848524223b451594a4ba2168321b1894c7697430a09fc596871d448ea4a5f3394ac5c83894a3a8b45e764a48ea529da2f39a98b2c5cad8a13c93d2ff7ba9822b539085db8dfd171da1c3c40646515538b9314f4f51014c4ef238e91d2aaa1945474922871d2ac5e9614255d2a4755b4a54a4bd4e1f2f)
(k 8 5 11 0x22f6312aa984a85e8eb21b1cde2e9b1378e85a89780c75079089d8a9264f212a7517a1762b21bf8b29d49d85d8ac866f1d87a2c55890a548b264ea137571374114b2f8085b0b3630b61d52a772729782d67a909dd12ab045642754aa6c4e4b2486368b8ec8ca58953e62e1fcea4243fa642f6131b80879132449941e47f4c9d4b52020ca2e9fc349d486950f245499224ca0f23fa64ea1f2239c48bc847f4a8692256b4b03c9d5323f8a99096a2d41fe2e5f0fe22e47374ac6e3a93))
(br 131
(k 7 5 9 0x12f2831516348a462b31752c84ac834986a590a37291f23e52a30c61d564248515a5849a563620cc309da0ea621d872987cd44a4934c91b10d9594594d4df227d0f0a513af938a0c8a9063e4ffaba36939a92110e994a6867f0919194aa9)
(br 101
(k 8 5 11 0x4e64694a6410f9e9a52212e43916a9a453204b54dfe734ac74122872567221df22027915791cbc7a93e48c7580b648e8a5cbc59c7e0228ab38aa444bcd63e52f3c83b896734ac3d333529630c87cd4879789ac6c21f358dbe44a8771325d2561e10e255073597c76ae21f291324a91b1870f9abe44582d53d4392af90ee439534aa666b1d9b9fc1227725cca4849112e434a87f23a7321e2563a5991b2548086b2563b2f919dc97a5d32a9)
(k 8 5 11 0x80b64911174988e9de469b21e16c4d8ff174989b91ae40d7358ba3a12d9b8a89250f1d0d61ac35c066b173e8516024dd578e924ee4d432d2ca596515617cf3019ac5cb2a870d14a1ad1d9a879545293ec3ce2c322ea0849ae43fc91cf4d2246b9a0a6d7a26c4d8a952c5e522133710fa8a6df245c4e6aa8abfc1dd86455271d07f8a917adcd4ab92695246244a9a6b577f8752563b3d1358b85f1fc3294a918e83bc744dcde4654419c774b63a12d8ecd4f27f61cbd331b))))
(br 107
(br 142
(k 7 5 10 0x8788b07d549ad4a24d3ac908b52c6c26d321425d48d6a24c8ca0c49893549ad4a46c87a6c1d6861d5ea8308bd0cfe406ae934ab0438a5e459291133927250e52492472f41843d168335883045506692ea2c1c8eaa15a93905d6081a4cf3d24c3c4e5292487a924ea174d34313659e2a8dc8c8ba4d2ab7)
(k 8 5 13 0x242f52642dd8a485ea9b1322652a12ac14d9cc4356e25e7122a86add9221a464d6710d297a1a2829c8d36396adc4ab054a8312a534d69687914a950bb43304b78a92118a2dd332d7a8d93d47a89552b067e9316a21e8921e43cfac1628b70c1a5b142dd8a7aa0c8da1e9685a9334b7a9765e3146293aa516a11534a0d4ab7266424d4931459691540b048d86922e4996adc994aca426b2f868256521d48197a0c8aa6e4365e4552a9326e4362e43d5797894cdcabcbd26b714b49c1d8af925a3062a0c162cb60e3d42ddeb2dac89911b26a8324d4a24d0a2330d4cc1c2962a9691b86ade42454b72533f27e454c54fc628c54fcdd371b9e9194b45a8b56490152c348cb043644ea4c9b86a64b28809730d4ccfc5282dd92c54dc6e5f23))
(k 7 5 11 0x4d48b9359b90f4d4e20ef0d13f2d85bd44b452e6a989dd86514a2cd4e24daf425f358691521e30dff350959ba6d7b1b0b57c8969030b5e8f53e49493b12283858952363da4e8642c90a7425f2ba1a4e1abd388652949492f85bd49093a38acca284aa4e2a4844fd2e16bd4cc1c25f3586885be448e764bdf30d5a8436464a84aa5f0b94a049489143cfe43e6a25a9521e4fe472f85a65eacb)))))
(br 108
(br 86
(br 118
(br 77
(k 7 5 10 0x3cc4435c773cc3486c6c348733cc84127134883d883a1a44792acd427c77399d22643b9e6421cc1de8273c6c4dcef4389c548a915738971ccb935873a7cf2752360de772b89711b3bcdd193991b1064993c878f273a7d7295)
(br 84
(k 6 5 8 0x95051a288994e327509bc4c6b3a92b1b11b898694ac544d43ac8439c566e485156e8185d21430d43cdc8ab768a1cc3bc4421b3587cbc19c6e26b3)
(br 63
(k 7 5 11 0x11914b291294d66e4be26b30a620f53398a29844fc1c436873705b22e4fa6b373094d263a49ac4d671b166418951420ca7549accc2254751ae8b907191264e92a650cb9b89d8bb74e7211219c9539f93f226b916689c6e8246c74cfc6bd2e5239c21d667d10732834a1d72939d8b3226cb264598913a6262ce366709159c5c3a972939a84a869439948b83b1729f1de6e8307789aae2644f8ee839bb2e8715)
(k 8 5 10 0x8732a44378f222a7b4891513a9dc3450d4bb2bfd0ecb10e54c43d0e2a10e4ac544ac3f1a1731522641e770f3780ff48a1e87150e79d84e9edff399a93311743e525547b7f9dca1883d0dfe87a5a0c4cc4e90720e6943d2c184ea4ed0f2f5c96652c5292f3aa5ca1a1c43bfc4b94343ced964cc99d2c8397f2a74b99cc48790721f43a590f20ea1d2cd2ff2862665de9753838731969726654e97073493373ced0647))))
(br 110
(br 77
(k 7 5 9 0x2361cc94c6e2a991fe3fe368494112b350e63fd2f438aaf49793526b2f89897d553539e36f90e22f4aa1662aa7a79277218a8614a965039c6c39ae6df55172173334e9332acd42cc95a58b990c54eb11)
(k 8 5 13 0x9eaf42433b94c5421890a1c43e2e7b398750752433b5ca7c89a750646d152aa277218aae5271128a4aa528d889ca532484ea0f745254751ff0f12f499febd809373fc878ea9d09f4384ea7d06552424b88bc853e5751549ae6222730f25e4a6668dc4c949fe99a36cb7ccd494849c6c89ce452e52899138d9cdf229494c54454ea1d4690ea2eae48e27c4989f2e89f3aae5064dd9711a188bc3c0f74b7f8571323314a5c9d627390ff499844f861264661ee1e24c2bc5cea730b39b9ff0104c9de1e2cc38a4e3646c949cf139c894a6f0f26f1b39be41e53e24dfe3fc4fae4ea27d33159a9fc4a87f9966a4dc3fa9659c9789ca443c978992b352528d8e643ace2aa9))
(k 7 5 10 0x4da3709226848978c90126b132553642cf95acb49784daf68a3e56a1e66a2320ea9b9acbe122e5131452d65e1f35389a4e370d26a8989925288a1c46e264aa6cae24c0e28759d2d1332c542a845ce66924d2a39c8322220cd2954d865085a0cc29513226e733fd06799a89d9cc3fa4c4990622243e630b12d4d9379ac4d322440e683a0e531920e26239c1e6f0b52ace2ae9)))
(br 116
(br 94
(k 7 5 11 0x838739da8b190e708f078ccb48882abfe6b2109b838a56c6739a935848691ce9b9689b9cc117114d4e2798da7c27d861bc88a927b5991713a5f419295150b26d2d14599a1246c9ba5cd4c220c1a50541a6d2f2b05986741a941a50695398872862a69594a0c8e25d364c44ec9dca506951294ba6e5b0f)
(br 118
(k 8 5 12 0x1fe870b39c9150c340ce596911074ee66878819ca0c8790f3fd0e9501ce833fe7281b289da0cabb2eaa9d0778d841a26675991525d962264189765a953a4cca8a269712e8db0d2a4712227d4227d3213f151cc328e68313f8a89126e83a5b0c4ed06a5c654a5143d893252912ebd42454b1926e8d8e646672cb4e89120c41a7c738779b8cb1dd2226e794fb0d2a7f10f39cf643c8360a6c4e51243ce611289c3d3a46c8922a7d23225556910733ea7d86a9)
(br 122
(k 8 5 10 0xab50c544c9b41629ac5e6e187179484fc7d294dcb48290594827ce6b11fe26527433f8991231325d360ff438a14ac39a7e6eb10791bce67f8c320a83136a140d36167d115419324547308ac1d16833682e8ce830e633d74fa45421c925061e6d26e13f3765824a0473419f48e43c90ce41b6424f90b879cca694d8b84186d50d3653153fa9445e624844850f39c5c9b08b9ce1f0ba09550a5909fc58a6c9cc2e529d)
(k 8 5 11 0x1dca11fc4adce94c648c8811032b39e6a4d450c513fc5d112ecf40cf0b4092b1fd3d46e221fc44cce8cd76526d0a64ad0f94887a0f290ce1cd060e6838889326e838bd0cfe222655481fca2731060e657676838387365ca439a6426443b2c43a26839499e167d1229983fe668310e34a44da20e42e6e58c2c4ff378da7c30c818a8ffa6cacfa020e2e8dd64bac31864da7c46ca961cae5a24c9526e524ce08e4b8ff5499cda22b4d0a99bcf4438b346cff632ea444dcfe0e7092e83fa36c324c4b9ccfa9f2561fcfa8989ecfc8c8fa3fe7b2b849552130b99a0d4b05))))
(br 118
(br 101
(k 7 5 10 0x2674b454a5cc496d5422c33a0c87528874e867243170ce6f20e834ace4a5882a9452e769525a3527e9dc46aa2949525e750911aea73b153a5c1e72470989d52a4dd1916661895174c31b2524587fa1c4ccde6a466ab154893746461c6c5584b4191b8c9848384a8ee830eb359bc553e13e27d327d1322423ea75ba87091618e630cde41c6f1727541a56727f)
(k 8 5 10 0xb6b905b3ea729110e9d10513a6549843ae45cc65667f22a172b39d875ac886d165e1724f9760aa9093275720fab9079aaa763222641a043a92eb90793aa753643c9f10e4fa744e5332ad727554c4435e3644dce039c6dae6f4a89f13f118a84be1f130914388741c3d87586cbe7625f0f89aa566991225589f2ad4219ca089389a44fa1f43e942530ca899dcea08f1521f1325b0514196a2ef50651cd4b214181d53273a8840a0c8d881a1c54205065549726650e2a8dcdd230503cbd61e1028ac3e261ea97419f536c1))
(br 110
(br 101
(k 8 5 14 0x10d22e4e61a48e2ab1272a682561eb11a67a4ceca242971239ca4337aa84de433b8ac444ac142750613a834fca4154a67a96a0f4296793d87f9e61f01116ac9ea754c8889eb0f12e279d47a843deb1741ac53a50d593d446df26704bd8ca6999458aa7c45845d0d32454a1ce4ea27c8bac4f92aab24ddeb0f4a8558cb011568dbe5233513126f297f896a366f09537ca444e528dbfe722c407194be61e3aa543aa64e64bc7fd5c4553f618e737a193f4bc2ae7e878ab43e5e771fe43e5e1cc8aa4637570c33b875598770ef6b39812d623aa54990ea9f2462b379a9fc4d5224f9174d49f5892f0e64e9164fac61a0919dd178999445cf697cd425cfa0ce8bc6c4894144cd4d6a5808459c452a7e0aa9)
(br 76
(k 8 5 12 0x89a4c13b3989cd44e9368b89d87bd4969570113520287aa4ca4cc275599ace4eb0d139868fe54c1c4f61e274ab97b339a894a549494b350ff0d64aa9444cd5870f3f848c50e6e7312d9bccd3e4cc4f9ce1e950e64d42b9ce66754dc4430d2d879553a8754d94b10f26247a5cde6a1d487a73358690f1d41d6969ccd430c674a8ea1d43cb0e6a7f0734a84fede3d3aa6e222a41cd36549dca29452871189cdca28fe54c5e031b24639c4de460d67f8bd0e82948750758bcac898d6919a84ad261fdfe27e5343838b310f58855ac677431860ea3ccc452d867da19fc0533fd0d62166733c86d13e7d13fa19d44c67e1f57a952b90f26b313b8b32da7573a6e2315)
(k 8 5 13 0x9d22e20d3a55106113634f89d4b8e725d26b90d21fe349f56a1f434a0d7222ab9498552ac8aa1f3b4f85ca0c0e790a0c9e754ed0c4c53e2e4448f4589ce439cd3a14c932744ea26867f0fa25eb14e81b4773aac43aa752e13a236733aae5ce9b0e61424994e86174b154849ce4499cc8a855646255eb21455622564a88aae4734fc860a20c13a9561c844ce1a45572455260aa9d506b14e89330d2b39889051073320a9303dccd069d1334fa56534309f9486f58aa4e307)))
(br 122
(br 101
(k 7 5 10 0x48e2a90ac427e430513a27486ccd154f8819c89790d232913e879394350f1134099c2054b87c5d3b3521e44d299c929096be61e953989ed0490c14979212cf159bca686273132ae9ba5b0f1399093794a766a7f1294e84a6672f4884cd0737071999339bd7455c553e5649ba2e7304c9f683158793f4cc9493108337cde5a9514a4cceb1326e9acbe730b)
(k 8 5 12 0xd7127172ae0cf579a852cb50d04f9f65a4d93d4339252908c39aa5c12b218284cc8425e414f6815acce5243c4ec847f84aa2e53155883a87fa75628324c2e9fe49894acd3a7b102242a5c14f648440ca5721ff1513a8358d0cfe21a4e4e323058b5ce64be7329162272812856a25ef92c53a25459d2c4f89545a96734ccb44c8834cca109f4aa64256527158c561707095436424ac142958a92129b1552c5c90c142565a13f1705d4ac84e7513f81cd327d09f9ba541fd4aab0811cc4fa2a6b838951cdae8b08196a261bca68a5cde5a814a85090227c45ea69ba052b2d829054ad2d11796a544b62eab04f91e8652d0583cdd4a8385850e0a17c9bd4497be65a8113e1cdae21ed737a6489a9a435ae12b3321b2b1231f12a47e27391272f7c9f536c1))
(k 8 5 12 0x24c8908671112174e3350869c5670b21621cb90eb2113d8da5f450b9969355ac4e1a9d126a18a5acca18590b14588a5f0d4e93120a814657a0bd2c4ca24258ce4ea9d14346d3eb517a1cd2a35c48b0c938d848af45a9195ed1667051662457a1cc934ac54e30720235c3e9d4439674512ebd86825443acc39d7e221a616a508185af62a990e6226832561607da5c447cd44448732526b45c2d6a2428b226a508141af41bce641a544ad3d55a3612a3f9f6821171b0fa1bd2a7311b9ea26815ec662a25c24e867f07345c2c858fe4585165642667191419689f39c2d06a513d388a510b529cc22d22267578c897a1a0506bd0e226e736191b1267306b9ccba7f42e961749088d91b95af68b1905cd35070b37a560ac1))))))
(br 132
(br 116
(br 142
(br 78
(k 7 5 12 0x1cf5b1220c35b9bd54bd095ccd63152b68da662cc2ce979691b59c4420cf227c4fa5ce2937092d12b1bcceff10620cf2935eb144dd3b1672f6285b2a621e9f4ba0c85b2c3f8676286785acc7220d620e6cb066498feb3041cccca1079da92652988924c44a0cba1065d039498831271b2e994e2c510e32d2b19737aec2eaa1667110ecb25615bab9633997d743890632c8387a5e32a5)
(br 82
(k 8 5 12 0x18a18a97ac862a5d269107722d961fc14cfe896184594d66224711125d49aa42458632ca1245064dc449662c542464a1245063d9c848a2c599224590719d2665548c325645a4c48a0d2eff1124ad22225151f52631422c3d48c55063161e26ea98711168348c54a28711deaa194aa9760aa925e66ab065599153889b87d4ba4c4ce2a4ba458a25c9ec14122896188949aac39e921ce5f187079a83fb0cb39b93512659cde2a4dd4508b9ba1f5599995531b26e8587f266838c88b20c45c2cd224c4b8c546d3e6b3884fa4c4ba1c298ce39c6732a2422d1987a667d5488727632e6632e7a47c8fcf5ff190b220ce299c2cda73)
(k 8 5 13 0x45899c5526710979fc21ce33312f4993f372ec144b8269cd1626c99aa4fab10c324e0e41c971864b8b454861c1c971ed6c46d8649974e225c4bd4c21c3f9753ec313eb309f3e9052af5d2ea4e6e20a87adc8290faecdc18536ff09f438ff4dd2e6541a2449832a4e3624c830ff5990649994d2911c20f6919a8691e58a2442a5423fd22b30b7348c50875998a65ada4e6e384859c225d8b5b0693c9cc99ab61cc2458b5b34bfd06ad18a2b6614189f589350c587a5cf231416f2b12b82ccdfe8308324d8a20a935bcdd12bd)))
(br 94
(k 7 5 11 0x2751926b1b1374515316f51988b7073a893341a6e8a2dc4f8690b31139b165a0f6832048592e7912d5658a41a166a51425cf35128a4bcd6e2ad10a3e84ec2d6641d3e21443912c3116274c242acc0f69749adc61c2e6e0894bb144cd6e25e328110a3c8b7828afcce6aff10b7aa5a9d41cac4adfe2162226c979373304fa0e6f0b7a8b7097adb165b0f)
(br 130
(k 8 5 12 0x548a91ce42e6f4b237833f9227d13e46c54e2a16eafcce6e832368aa454a26b1b42834b148da9a2a6afa951941cccdb5516616eab10ec32cc285862a5260c597a4cc348d5e921865984962cf4a4a7a236b362c5426b1b5283fb0cba3165a3ea7e6e2ac2252e2255611297266b77fb1455c59cfe2a17c4b90a8acde7aa541cac12e9ba984d94f5096f15409334be361c2aa9dc958ee850e61ceae87142528a1998694292d4891511550c2c39b8502b30b7959351534bbfca62449f22b551c24d58a490d35132a4e6e1fc9b0d2a51ce899425b8e74f513286a6810b799bfc4b840cad4a314b7998b725ac51ce39d46262a27316e818acdd06ad)
(br 98
(k 8 5 12 0x1573d0ce2b66e09756a45ff350f64d4ca0fa77558465073d7fac45ae4252e5611f9ca57574de161ce7613a8cce65e08ca5ea68d88306741d2cca56c8342ab66a2dc87cdc5bcbc55a6f3596b848787f0ab61aa50f04fb0e6e24c24dfe83428295068d8b74bcdcdb559e842cd41b5264b8ee1a5075514a20c859a9955a45452d148dd54aa85d8a9953a43c8795a6910f4b95a5e66a27c970d2ad39cdc4ce6a3eaac21e834ba765b11)
(k 8 5 12 0x4dc9b9392274513f379d87f50b9c408a1619261fc26cd2731454fa05071110741933858b115a41a6c27b2b99c2e229d14d8c9390fead9a82065654cd456ade2209d5999c658a173895a743ba9224596ababcfc2ac8b5b865cfc6196f2b88855cae6b3785a94267139a808141cdc61c7e7a10355a6a6aa5087a7e6e0e69acdd0a4eac61627a811f443c9f2acfab102deb2878619b6ab3d9ba9495a7a4ac97acc21e7720cf3494092b2ce6243c934da7622f5)))))
(br 110
(br 91
(br 73
(k 7 5 11 0x3493944ad4548959855a20c9c883a5a1d6a2a4548895aa1c8ec1476ff12e8989706b1d6724f44952ab0959160a4ad1207197a520ed07053e8829ec97a0b1d2b4ea548bd2568e92f25e5d5ec14889d4f2226f92521852924753648c920f2b7cd142677b27911325539c8bd0f2c922294c86572f1fd0ab9)
(k 8 5 11 0x790b954c1441656971058a83ca732b3aa6c4b852a5e4214a64c4452d360a8b08b04da5e5e4f9085653685136771528ea2e0a43090a5f1b3590d2950e4bc7520b335583bb241b4ea892422e4ad4044397a15361920d6a52a63b210a5236a98ec15172312fb391ba98875292f237534b880a25335581a50a56be41f345429dc2b501428ad1567799cbc04730a36bd4284bd7a851455eca4930f4dc4c8282eae4ab139559de5e43e2612f2f1518ebfc64a461dc9892eb910b0d97d5c9792e47452ca672475fe1f45eca5730fa98898b9569744b83aa5c4915b3d7f93125d727912b7fc166683))
(br 112
(br 66
(k 8 5 12 0x1871f0938fc1c2734da2c6c99841a7587111962445d4458625c8b328659873f18643e6f2d0cba99871f0ad5ac8ce625acb07ccae0e93196c3a5a1c4dea6618ad30e464a430d3a554c939cfe9a1dc61cad3318699ca60e30d2d26652d8729123041914f2c3aaa762209330e8b2909bd1593238dc8427d2314a64c866e112733fe221534527e4fe6ec926f2b8dc140eec9294a64d8a521c9b9182d4c94f9943ca750646cad19491a75872f)
(k 8 5 12 0xb37f9d425eaa9d07325e660cf1b59ad4274484774ed54ea1dc52cd6835a83aa744188343a948d9231ad06b538c1ca590f236c94e95220c97116a982825c9c9e4aea123e1c523aaa74ea1844890620e5e5d192419070913bcbe466b0c9a98b39787548c834e84ecbd228752b2c7f848c7e7e24ce78d841a9441a366b97837a0c41a4c489ac4e92e4453e12e9149ad44992f48a942d49d23b1b9e849ad49daa9d6421d49192f90d4412e6d88bfc296c3489373e4309d5264bc6c24e3e47e7e46c4bc7e7a2a49711b23a4e6e73828b512249a5220d2e65166252b57c92347ea6ff0ca3aa7454e3a30c82d4e4213ac32cc96a7b538f83b9673714b39918cb30c52acc27d864a56656507a9c7e9613ac3878b529427d66275871113acb9f9cd0ead))
(br 84
(k 8 5 12 0x32c49838c8596650ee4e893838439518e8955a22c9344c22ce206b338fe486369356d14ca44c27ecb451133d93626d269d0d60f7296582ea7f298d923056cce43294560e7342b2497a528389991d4beae7711d3bcdc9ea528988997dec46cee898484e624323ab9debe6b65a94949572cea25c833cac1ce6ec91361ccb33d92913764d4526ad8d82248b8ecdc9981ce6e8b6489756d5c4492e27c9755cbd9705)
(k 8 5 11 0x214ad15a42a7424d0a21c83a7c428e6935a89f2460a5d10e95a5e21d96172935655a44c3c90f0732c3993a44c7349ab5f212639839a4e36ad829d4598854544dd271b2b2515cf2f5684ea0c7521c438871dd2246d3b571053e666456a7376589d0f597a0c5c95743a4c4891b484f33383b244165e4143e92f49d45f23246492705ab89122a17a7324e7e2f516c97382787d3b8829f566a11ea1e4ea9d10595883274ee73d7c4a59244c71289334bc9f2382f4ae4ecbcee44dce21eabcbd5908dcccae4a572bdb6a162211349b24919ce44df28e9d48aa1e45567999154cc73c8eae11373a4ebf1127a91a0a43e3a4144981dce721afc766e20a931273f73c6c39d923e427b257239c3b8e224cd634d344985cd4646bda29292674b82cbd5a9b))))
(br 112
(br 86
(br 130
(k 8 5 13 0x8d92225d36257111cf1b49ccc3fe564b91b39cf421d666188f924e77f0a8a1630cbd0212b88ccdfe830854095325ce61528510e3090a819788fcf5fecb1066581535f2e35988cccf64f6a64b424566536ef1f29a2842849f95d66da2a4a128a7565ccc25e46909232476d97d44ca20c88a4c4ae7a8fd2c4b53644526854088526c4753723152b30ee1953e0ee6f17522c323aa8885c8a4e363143d8cc26d661ed3e419d454d2ecb1022a5364b84749c6ce737)
(br 67
(k 8 5 12 0x4f1f2810b7949a49786d9c8e6b324255488ce6b64e61e19432a7c4093e5e831391cc3992f32a5ce24e8c3428850ff2cd5d22274970d220cea732b647c3fca66f3906d4ecbe7a214a11a434a0c42839a94db392b61966e52cbe5ac51421d48324c97ca4419261d449ca64297328809234b9c432d2e6d0eaa93987506524c41d066f27a443aaa53b1d09391a6613da9a4737157a9a473f2ce55e5b3365854d44418c39bc3c54cce0e13ac50abd4d3341a5c949868514259aa65f0d)
(k 8 5 11 0x3fd2b47c62a2265cfc7f901202b739d271b1021ed2218a7f24586315360e33d09aa74771d13526cc30d14a2056b2d4191b28a7110d4bb2c6593e20522c31022b25667696d4e1e8335cbc998e22a53a26c4dc8cc31ad0a32c4dc8cb318ac34887126a42a4627f2335b2d2e4d48eb5c1ccba7126a3a883a14754f8428eb0d348b51cc3d8ea6f8e8c54b4650e6b52ecdd2612675097cdc9799d3ac50ea38936730e67f89f25e1e6b2661ec4752e564e3119b8aaccc958939b983a5c760e2746290a38a7c759793d0721)))
(br 78
(k 8 5 10 0xc31dc9f242931865892390c345992621d2e2cc770ee8310e21d06979687712f670ce4982f99d865d09ba0d86876284fb0c4fa4c13d872d42c444be7213ec34292125ec3388b11cc909631b26e8d8b3a5b14aa9554bcba0df2314b1da4cf224659c6d6a718e8a91d4419c461a14428a29c4859ba67211862a442a06672f86c1c46d1d4b42155296d9c4b89721d4a0f35542c849b9063fc90ccca120d928ecf412f331d9358e8a912e41a961e24641dbca964cbe1acb)
(br 90
(k 7 5 12 0xd7106043b15431d0e64bcb417d424e4ee2053925d073d9983ca729325a8e8799ca8566246498690d2c541cb50b110ab0b38dd2c7314b489c63b07097388775586b20247522770714592eab91926257050d6ab27a4b897ca49796a0506b7)
(k 8 5 12 0x5d4b425e0a61a8430d421271d488c324c910f30d2f8648932ec345092648c766e0da7327cb10c9093a59963a9138c1c4e506272833c88310d419d52e4dc414c2830f20f33727a4c41886a0cda97449372ac95c8c9c8d64e52e830ab918490bb39419e54202790526c75271b27aff48adc20297256a125630d3e1e52707202565239095b2c66b1b8689187b41c34284d60e66b41c465a8508923680a2c359fe835b849c6c919564bd06b70309164288797d3422c8736cf59247d3ecb828b313e930d65890f43887a1cda731062ad52b71624dd0e21d2e0ba8b26e4065e48c80cbc175174d9f89799a1cc232552cb083658831072b50a161aa5))))
(br 115
(br 86
(br 141
(k 6 5 9 0x47427ac925f19389ac2d5112d7359bc4cab85cd4c8e2a4c19bc144dd26054a4e0b5323b0c456264157248e7e4152326217b539a84917a5b9bc4d3e9b)
(k 8 5 13 0x4f48e87cc446187959c767a454c354e0b37126418c3126a9b39050b982b5ea62a49b10a54a1d672f106809662a335026b0d2d9d52621d66a91669b97c8c86a2244529272ab92d27294a1d670b9e82d4c38ac449692dabc2e0a2469b1354d96b2d0b98cc149a813ac3bfd6c30a963294c365f3f13e20b3723b2f29e0fe0ca75a296a9f3dc4d2609e47618931421d50f0b126a915250a5f2913e4bd0e26a94c542856b118586d4bc2da23130de829e5368112d88a3a4b6269d59d2c4dd138a85cd9c172a927a1e3a444465732f0389744f9d57253828439373dc2c3d8f246444e53354388a994798e94f2532f829c4414754991d4eaa56641c52ce49c882a449dabc2c4e9f25166a275138a92f4dc88a04ab93597a22b9829c42e4858289d8a9fd0733))
(k 8 5 13 0x30c86905aaa4c299055c891619fc2c5294e8a586a0aa91138a8a9c54d75ea6c8991317222cbe25a9f899fc89875599430b5a84d8fe3d1c4870c38e8836490f3d0e285ad49093f136b39c9334fbd53a1062173f4d66f1509327c7d3f8a51ae3fa7e16204b94dbd43e8e21c48b85ad4859454d87f5092113723aa859a7b450e2419fe2a9d42c4424c4b6673513e9d3f899a0c41a7c0ff374e9292961aa94289f12227c9142cd499840acc8d9532ce967d12f3ea466ab521a2ad33163152422ce968dc742c6af0d9a821eaf0d47632a523613535e665d978931ea2963ac39087330c1b63261a0d629d38c1c226915a94a20a39a47574591341442922bd089d4ccea5419134149190555c7410548a0506bd8c952c1))
(k 7 5 10 0x919024fc8aa6c204b1abccc939ba14275624d4588b194d4cfe22285099a4d0b5b0e61d5162747c9e54b499c58b0725688a160979bc464217a831f30d0854da065e10b91a0485cde0ac127a58a42949260ee2a67741a045092b4151548aae46b7)))))
(br 96
(br 118
(br 135
(k 8 5 13 0x12d4e50113b9688b15749117378eba42255626cf209b8ea770d089358896294aab5484d95b378ac842ac54d3b8a9157ad241dd17377482a66f1b26c4d83acdd523152eab0a53e897153374484ba94529fc2252eb705bd6c52cde3aa945936e929ccc9984cd0e6e0ef432c91d2456e294968f67d06b3a98a895486b0c544ba52e22a5711b5590d20486774dc4c48829a7e6e0ea156754fa241a4fa9754b0c55a2e10b2f45dea22aab0854f842c34eead30e6e4a43ace4348a5a7d5a284eb1513e85a88b90f28a9ea814d8214f33311394a43531721953917b152152245d4a5510d459ac4583924489749170ea8b3ca5d6e4844fa144fa5c0d29f42844a7d2f2912e05d4fa26730d1174f94aab0f24ee5a4dc3ca5b393084fcb4794ba058a83)
(br 138
(br 91
(k 7 5 8 0x1f49324275133898899f48b52849c8447d320f2b949c4ceb1d0653b82fba455a6c82ae5263fc3e91b1d8ef1d89a442e4174fe414df374589108b3eae696294651f23a91d2e97a8b065828e934c1e6683)
(br 84
(k 7 5 10 0xad1327d23a0ea3fce66eff126b92664cc3b957372e68a514a0bfc3aae55b0509b3e87d3f8525378e9f556e914227ca52827526e72504a126ea0a963a13652c9749bfc3f9cd5b2107b25e8225cce25a7d5283bcdc9bc6cea0a18e9dcb9294854f84dcdc909269739d5b13)
(k 8 5 13 0xea5949ab4289f41d54a0a2e93eaac186812153e13b74d5d22650a6264a0a44fa18691569e414d3e5691320f2913e6589129556e98ea843a60e27d53076294854f91c2768e9a54a4887329942779b8731424fd8c5153e2e63b4b8ba0c5c9314de2682850a66422e427ec348ba49bc4cfa297212841dd8626f1340a44a088382a4d5a28450a7c8122e20ca14fd8c94ce50b5110699949ab8ad10a3ed452e1cc8512254eeaad0f948d2246c2aa3656c74ee50cbd4fc4c8889f5cc141e6720f3432a8915e9110f33956c866e4845ea0cb91731b173570e62467282891748558e6a5cdc429568390d0e2e9b)))
(br 98
(k 7 5 13 0x1230f33922f2112624e4220e9f246da5f1361d29f0f2ad399393a4489e5273725a484e62532109b8b90d979e5270112258e4213f82ca602ff24224c4992d505175712691484d62428b3b8730b690a4c1e49b398488fae749db4be25e6b25e798089b0ea7483aa968b0f69b3c9cc398ea2e9177492322e9b3ca4e6f1d097c76a603ac863a934bdce11f2a5129f27e27d122fa4c4983fa24a14fa6e6f13)
(br 77
(k 6 5 10 0x3c92e912264faf410d349e6a2ad039c46728b94228522142204f33756845ce67980a143493e4090125d2228450c5c8992e9109f398694bc050a226a11374be0289d455b05)
(k 8 5 15 0x3c9d441d3e8b917a688924c8a224508b28b14a56a4e6e610ad378ad41424d5aa524882a4c993a9cc2449f9b8773a9428504899425e613c9d6aa284a2ab60a1ac90ba445e6f630cb010d6226ad74c150b512821ae5a25c1ce3a8b1d222e42ab3b84dc9bd3e827510a4495d5cd8c4488b29e2ae7a75214ef010499cd0aad82845cea9303c9de0227f574b66e17eb2c307d3592f27a97d44eb1daa8112930be3bc462e2145f0110a9f1424dd5149ab439d5a1bd120de89238ab2f8ab3b911222e71550892b52737a087745c145691d0518eaacee2ad43212788920e50aacb905ccdc8fc4d12470895597cf240420a9380a269720b07359d68aa91328eaa640454cbe4752f1124e4a28b359d41ac35cbd73550d617c25e5f0144c1526b7)))))
(br 116
(br 138
(br 82
(k 8 5 12 0xfa6512b55c644853927e286932b55856a852b9bc2c30d0252cfeab8c390c5c3f9338982dc9fa0e63634ac42c91989767a31420e8b19106a156c141fc61cac9f9199993721665187393fa0c55845aacff0f3e9191033128646499c2e0f3b09f859079db0c238d29356ca425cfa45c7d6183b8fb33458c326e8b8d90f22c459fc0a2833fa845b9264b92943c1de674f10f41add16116284fa8312616e834590c1751620d266f3f9a44146f3f87d4b9c42267f508694145ba0a5d08e1bd6e3d41a45562164b9265b10645d26106714f9fce71d)
(k 7 5 12 0x2b44a86f24c4e4419456ea1558289cc464e69562842d224a4fec30693f9cc3fa4d5af923a24d2204ae6e833f88d975226f08332adc934a83fa44489ec418950fe0ff372ea45866f12a9356c148592d4a92d3e9371193ea558a42c24eae9bcec4de9b135688c919489f4488fb2d07f44df239c4188399c1d379d84fa0e1ead9484c65a9513626f4d7cab60a81))
(k 8 5 11 0x484f9297290972dd6394d1489840832a0d1394a5d7b2d12e0955ba0d022433d528ff1063fd363fe97315ebd46288b5287b12a22d4b334b9374e55b13794c4c3d4a545ccdfe25c54b1445845ca522548770624e4e24666654e267d4ba95571d12a22e4852e954d873ca52d628bd27aa512a9e9fc4654a294294e31926d7b450c52789318ae79489b3165a58c62cde7a9125a2a491229454cd2f898950de5467a7f0de184a6939bab60a0de930e29b1427f93d82ab41cd362f438ca5860e32926d3e17a790f29f2b5269506f39848a5c8bcf50f388499c47d54a9434a661570739844d12ab2e81c512ab7f8399644b8b2164e68b528512ac41cd69e9e4176b21c54aa91298389ba7c9e965ce731f21c4289f54a9749b163b1b))
(br 115
(br 138
(k 8 5 12 0xf91022052aad0e62b49582aa4206a64167e257058dc64444294d697629112366b11ba9c4cfaab152256a62543e86988b156a07d889e418a5497448cdd43050e6264299d622959990118a809ae468b0f21750a2942e9fce214a46df2c53e93341c6ba367f18ab54a81763a529c44063246e267d558389137cab42b456a460a3d489ab444e367d7cb149ea3682c65029318a253113f8839fd2a4e43e8e31952852cdc88ca4ca222c50919c880c1632a5558f944d1912e7c8f982d5c44d2624cf229e4aa0b5711982c1c4b332263e42ea0f1982a450283)
(k 7 5 12 0x11912a5684aa668b09c964fa2d55a514734aa4d8b1d017512c58e838d0ca50e6c5b08a94748509bad4a50be1d66ea98e840a5ac56b9cd1629437a5413d399f31d4a9d43fa440de4891cfead6184f48ca7d2a0a68514b2ab51949c421475049949c48ea94655b4514a4dc35d4d5b1315a3f848a5c73629614bc2b70a18b2b97ca494cf69615a490e67f0be2e95aa937c752705))
(k 6 5 10 0x4a8a620537330978884baf51225ca58681e52f4545d028310d90888d144d97a8109b40ce4f2266810e61cc8141841b140f68540a6d2624c96a0cd73d26620c99a4c739ba55f315))))
(br 112
(br 65
(k 8 5 13 0xdd12d0f2ff9ca84ae898a1c968ce7930a740c29d4f8d69707f973556e89727c4f9732f96a14295310619792f242979ed3b11010f5d4eae622dd04fd2c97d96222742c53b6538c76862148885d1865e9d26a2e6224ce52dd1533d83da76231d33c1c9092151425e0298911162267315085d4ace65610f1194bfdba44494a4445e5297139909114e52aab8e82c66e9713948aac17411cba99d665e8196adc4465227e324bdf245d290275233995cd49ca53010875c87b9489792f38ae6731113a4ee53216e93514ba2c6427e22b907b3b8a1951838ec7c9727b2dea6672a24a56f178e9392321a62321065438915b89d2e88110f33adcbe5aad)
(k 7 5 9 0x3ba542e9624752a12af516f1d9c8b14bccc1629d10299877a1a560e7313e2dc7a12ab74b91111190b748dcb50a1dd2f1ec2c5bb0712a12a7ca14eeb70b74a88fa552e37488cb50a53998d712a255fe21cf71107b6e88ecd53ba1c1ce68b))
(br 110
(br 91
(k 7 5 12 0x7f87c91534c4d2a772222563a1a62a2944563a889a52e1dc1a4ee950970f52a5399a2c4c5622e9153483dc4488ac4889a52e222975292902c65701acd0c3486929412a6994a2c21c1a48e99ac6532baec449988e9d45d45a2e17480ac4f995915476a7397f81ff43589339586512d7c92f94926a77f2621de262a7390ea4343a42a112f9490a2c4588449165e499ca961a83)
(k 8 5 11 0x948f70706a2e84e9dcea22cb33db2c4e5358e8b912a730f60ea43bfc9d9c85939cd5f2ad09f5c9177f91665845b2cf61d4b30ba274eacb1720a6ff1729f8e8b916679989ee6b110879c8ff0bb29565622c495c04255622c4ad41c5c2c59652845bfc65ac465a96731d02967317398870755ca7c589379da5d1625e4e50725e3ab922a2c45d9cbfd0711a19390255635321a839c94594c1c868399ac35c354a1cc8aa749558b2c12d622c458a5cf625c1f652485729f1294f8448fa734aac67625c45a373912eb98ec466a71))
(k 6 5 7 0x3241632d10a206931715652539a9c7506b712f13397a0d02455331cc2056e25cf6839b84bd844bac55711))))))))
(br 115
(br 108
(br 86
(br 73
(br 58
(k 7 5 11 0x42ca1c25170973b61b2720e478279956b152320e2dd60a547ca022549f8a98b8a2aa62220e49ca6a926a4f8cae5da4442d66a26e631b13694c25ba5147cc2459a025c9362e56b2786cbc5a8ef7fa4e3e6363bc5ac6dba166a926a60c9c60c6dda2cc2cc4f25ef993a36b58684dad41fd6a8d9962b13)
(k 8 5 14 0xb51ba951555a92d6292b4b12aa916a13d2aa589554895152c50ed9c548b546c5a87d2a58b299c8a903ebbd6a21b1362ce43bd6a628b52ce6a1db395d2d45a9442555287459747fa3210e475991b22e4bc44899277fc058aa5152514c18d83f90ee52ce1a4fd2712e8725e53cafccd3f196ce51226b38c8dd2cc43966174fe6507b5c843aa47f3062e49c51d0e322cc7f0f660d0e26e525652ed1d22a488b7662434968944bdcb2989844ea30d93a6410f0d3894a6081df2d3e9643be5a4a9a56a227351299aa2e1a61b2724e1a6271b62be4489133e84f438a30ff1b2b843bbc44d52b31d220e8752b14ca4a427a1c43a7e9994644c7f8d95c3a1c4951825114b3fefe87216314ff43a945151359bb444cca85a6516264a5dfc899ec89c6c266370d1098d927518ff9e8c546c4ce724de37418995c2ce7a2d49ba5a3df315))
(br 82
(k 8 5 12 0xc517b190f63a51f15282283158d8bd8c8ef6294c9ca2a218a6233154bc8aa16bd7f89512a629ae37232728a8a6394a0a4642e731522abd7f8969355046f8a97462ce637130fe145160ff178d830bbc7f47889cb43e93b93c243bcfa8f07b77848a2d278cc6d7aa30950fe37a2e2a0eb0b146277157490c328eb09479271133a91f158d89f23245cef11b8ccf62a12b2e9ac8dbe47593a3c12e6621274cee4e655e93944422e271513d93a2aff0499e92722f439ac6d8a83043cb44585743c558a48d391066911708798ba5138abb61620257454748ea24e8ba8e03191daa5834c04835186d2328374c2d1eb3)
(br 76
(k 6 5 11 0x85913939138aa6c15e722530d44c25f0d446b72d0ed89a23335492d226e585897c044edca97a470d93955217111da42e228f1d223c32ba55209b31262e91da86c4e163f22224f37748e989ca62ab3)
(br 94
(k 8 5 13 0x2030b041bb652809019ac4c628c54bc6415d3615cef1370da289b12312f193c9944d89b13697a19d66b0908b172834a8b98092f0f7438685192aef252c51de85a6a226b980986ba45c3790e3052a17573132b22ce6b0da588f0694aa6c44cac9e61ac54bcb44da1a27b094a98a0ea471171309ac34e2a3a5c6c89847b0443a12dd0f2405096ed4423d826ecec46cf2f951874a5f29434196b21ba799a89acbcea8f598dd1ba9510942d0e8f20289ae50d202848629e52d868972e6261d13584a1a4650d1824aa3e7a23c9f74cec4798af928642d2a26d727541c9c465fe232ff1fe8fa681477125541a5c2cc58388b1361352269a9bce26b45bfc8998a4d8951ec44e329aa2d465707577a3227a8386a3e3715)
(k 6 5 10 0x2e45c944662d50d459743160e142c52e8456732320dfe424628c53e9453a04e9fd6aa322a958dbe44a8954183c87d199ecdd5188a9e58227566ed1724d93320e4eace9675)))))
(br 141
(br 73
(br 156
(k 8 5 13 0x44e22752267ccd49b851ae68a3062a2463bc55c65fe48e6a3be8a654e8c128a47982b9183213abb41de7d8a8b128a7128a44e22b93284f243311de9ac4ceadd0ea5142c4be810827547843503115c94d3e4185465ca7c8a91e753e83ebe4449313ec545894388a2a8f3a5de06d1f4b28f07d47ac45ca26454989b51e754dad4af9827689f0ea8f1d260a0cfe1d457cdb151da8954a94306262d4c12271524e1968b1722a51582ab408412267d7c84eba41668a93c5d4a1133dc34eac5)
(br 149
(k 7 5 11 0x11749c4f54a13a9ebfe227cb143fe7a5553516a26537314f6961354c6a34b7cb745889d14d93ad4c57c8f9172b59a831587379ec343169a6e862a2e7a28b3da59071fec504ccfe7aa528add54a4f0526a4660a4d5193a9492973516212a8fa58c561d35f257c2d5df7921a6ecd42bf4b6eca6621c499133174a44cc1493cf482a52416334d18b0d0c182b768b15)
(k 8 5 14 0x1d426cea1129551bb43d84d953453a92b051dac113a184889d2533e91103e4a34d3ec54e9778e94dad43a4a94a8a96e8b111e958a8a93e58a1625edd2ed22a52b74909d2c5288e914ac1559150956e90d54c84ea24ea511e9508976a1aa911eb91d2c51baac8898a89e8de6d93b060a0f9629f49d13a4abb4748c52d4f62d08887cd362a3dad438b14fa3153a51182436427512a304ea8687b0f6c53ec153e4d496a945c8ef518c174bb48ab14608ef51b74608fa528832e44c983377684f2e48a8dac16ec152355)))
(br 65
(br 82
(k 7 5 10 0x414534758abbc478e90953adbdde30484a2626b6751bbe2abd2728a9417489c9745eba66ac521253445ba632212a329a2574d779762a3e64e113a0c5439c1450e0b2724e84a42ef60836cf44f46d2cce4a692782921127a6cf4b2c11154e4fa49d11454b224f3d9aba58a6b1159592236847cf445ce7151419cbb5d24558a22b0522e4b47c9760a53496c166f2727a9389f8ac25827f)
(br 94
(k 8 5 11 0xe9aa93f270948eb551bb35939134643acd62a71182409165552b4d44adfe12a8f306a73d18220ac16b8813fc86c8eab6f3987c90536a3c42512e912a4147538b064e28c6b93e5b05d4a93e2549f8cb0451a7a254aaa8c8f7798b4d127519272253e3e482a3d22718a9ac1d5de628c520a713a43292a82b04608c16b858c6505aadbce60eab3d243d875608911459aa2c7538c64919554089512284a05824243a9cd1eef3162b33)
(k 8 5 10 0x1f22a66a5583e5628f2267b3ac342254611e955588f58874aa44a91e7f6187f2267560bb423e4244491518aaa2aed445822744a8910ea95609fd86075479c42891e22275aaae562dd13e2a4f661854ae45ca3c49cdec13a88913f3787547b0c4acde4642e4ba7f05d3fc253ec14a875109a18ed93b042127523d2ac3047c9eaab16ec144153e20aa6bfc9b4492144d3a2ac9f1569688acb52a6904d1f444aacd68124e1533d9fc15d21f25915950aad82c5)))
(br 97
(k 8 5 12 0x13f0bf3a9527b1ba1ece28f22223e6a23ca97688f0f654d1e716ece428d1e222dd1ba8689182c9ce2244afce58a434a504f6e9c4164f6c504b478425ba86d544fd2d93c14e262a46de5711e0bea50be9d14a999f8c50e2a4cd452b762e2642761a8a8a56ec5cea0ea6521a9cafc2962a23e0a868b2434e99a847a55ba18a7137673174883e8b17c8bf15122c51355161a9d0a529905073a6c54ea95132264e641527122794488a9d4994ab76567f)
(br 81
(k 8 5 12 0xb517e9d2643e4fea51127693a0f682975ba07b779bac14c8778ef8accc4d95c7790d18319246ef8aa624364f555e88123c1ad024e51ec152a44359da4e8399c505273111ec4582ec45df155a8247150fa3fa856a515890d09b4ac153223d170fe47c1419c8f22c1fa2e7f8a8459fe0ab552b5c3d90d5a9070f6914e8ed295120f6ed039916519987b0511bce3451159192737d54d6bd0f63f91113339be445c35c4503157783fcdc3fa2aef93ad4fa1123bdf3150a6731ae9a8d725aefa58bd3b44d68a84c56ce20ac1226a252c8a94d98c9c1f496a128177d55f26b1f29a86f0de30a4e33828a5c1dda1bc5d102b58a9fd2a9f)
(br 77
(k 6 5 9 0x1ce574344c6287d5aa7c49cbd958376a675037642751faf4e68f12a4e9da2d56225449e2a734f8730e69f5eba444cfe1cc48c549189f35ce624691091944e69f8a9ad7a99)
(br 69
(k 8 5 12 0x3b46ebbcc50ef6e93562ce4255d235c4f96c718c89f1fe992820c19ead69aa57787d294bd182d762c543b4ea315aea905fc649f0b5314d63154b39608a94c89914a4c8a51ba999c838af426672494f9ac62932265225729c8c2d61a1f5ba374a526407da0a6a9b94e2a5718a3154b394884660a5eb0477952996bc4c314fa133376b84e4ea265af531ae4f84fb5d8a27e476f358b52ac25956a5152374ed15262cde727502d6136718a134f75f2f8c5264629c4d69f26a142c1629da315355eb5e6673)
(k 7 5 11 0x152375321d5227b1ba8f1837789118a38ce4f657088a253e1050eaed44a7e4e112b53149092147b74489baa59c9ac4453e9c8489ee6a4e41c57a76a44528718aa56320f66ba258a23c769ba376627b54ccc13237522ef9c8dd3148ab5c8a93537672ef3dc4c6293a275120a54a8bd274b32b21298a7dd23b4c51da896084fbb482b753273)))))))
(br 136
(br 153
(k 8 5 13 0x10113e6ba02594559892498901a592b13e2951f3739a2c35e5a22d2a2cc4c93951855a0d1e8b132254ce26b6d4ad1e751554b1517229731b888acc67225417d154aac44a96252954996bbb44f96227caa25d0e514555293114b3914ad776c644060a27c7516506bd66f28b9bcb42574d5587b0e635c9d4baae5b4309f1574d4f4ba2034b4ecd56a13e2af3d44d56b50f62c4339d455c4e7295ae427e0a4e4ea0d21eece2728f14ceaab5ad0dba7110ea28b91730128aa5829050751ee8b392a64588b4cb5ddaa9043cb56d3e9664ac3e8a996b5c35e5b4549841c15d23fc9ec4c409fe4b626a5095a062a22c19d2b2b404e62567328a831ae8b529214fddc958a2a56024ac750ea8b5285d4fd2d824a455cf4a79354ec040eb6d9593d164acddd074fbfc529010e69ca9443a7cfa4d497acc13d07672033f4ed14f6c5)
(br 138
(k 8 5 15 0x2ae62204a325ab34f87f956a5315070b12a20d016285a8a547ce44f96b290bf54bb68a26aa31628308292ac528ec73f6b8dd08328ec6ef1663aaa663172161169f6282c52a1cd4a6d27e4a8a6ed098a4e9603ed14e67fb1852a05669f7488598a8907d2258a9307d9e88182a9410b2ea7d06618a5a050b49a5582484769627540459a7d32242b3131a99cc85931a9a2c419de405ba1867f4a8dd2a441bbcadaccbe35c3fa0d161fc832cceb6316a3bdba1bb3580d2d1e30412a9f04345b5cba13e27d26ef42cfab50d72e8891f2459f41028f2184c8cc6b974fec17793927e16a52022127f12aab4fb7547370f62b7630f613ea35a85acf54a2fddb457795717f0985c8c7c8b11627f48c9fa4dae08f5a9baab09ba589b5aca44c81ee96dd9485aa7f0b55a2c5a8b12d4fa0f632d2cab6e9d6632b)
(br 132
(k 6 5 9 0x27f6f0ea1367591b74a1a0a0ea976e8dd216416da41cf72d0859f4f68292120a3a9ff376ed56969f136183373f8a39f89b262ab1363bc7d96a5d6ad7)
(br 144
(k 8 5 14 0x99aa99495860d0dae1821bd727fa6841aa461a5cfa1828335cdb0502fb5cc119532247394ea0a112d74abb444c9ca4cbe28c50cda2e8a39faadae0be9512a2fa745c9de216734dcef458be7d4fad40837f9ecfa13aa5ca413b3941854a4dae107630e655b5d3f671051129f2adae8b2eb14599de85862a0a1645f4e9fe9f146089629ed56d71559e8a69ccab609570ab96cf56f3d8970872acf6a97687316f549ee0a83b381ecfa7fa7c5589ccdd4689b5c17556157371573f7689bdbe0a8345a942ce4dd2d2620ede254399fc9ccd586224a514a8389b741736f0934a90618a972875d6b9b45a98a548a5d76520e21c58a9318a83b79f60a2cca289f5c9e482912c51661f45be864e44fd2e16b9247133d8b309f431435cc2d1eb586891ce45752a54b5dda09ba5a4c3bc4f49dbc9ac4dba75)
(br 98
(k 7 5 10 0x3fd64891f454ca426d5626ed7254e64044aa7e9635c43a7c4584061b054993e7b549a44b959498ab305062ae0225c4a895b69012f9c452ca1a97134e9ed8612f4ec042467b306ca24d2e4dc59c5e969fa2a04898d70d76f55827d2ea59ac2c91687a28a6d144a9054593941cdc2265935aad82a5)
(br 82
(k 7 5 10 0x35c6b9945508f465162a9130fa27ce68b5ac2c4186b8faa31ae95a3d6aef0ab16250dba306275318259e87379c8ef20b4330461876a8d2a812ac52d26518f961a3cc23bd130fa9f0859bd8283399fc11e8359895c0447ace0aa9)
(k 8 5 13 0xc3146b92644c8a99de99132d716283aa9940f69fa1c145c9de28c9fa28a911eb11662a973350872ad0227d334586a7441cb917280a4d5225e6a224c107f27e936b8c1253074f8b126c389ac958c14f9fc808c1a28b16ba4f26490934c8c141860d153e1367f0e6936bd9e864dc2a66ee927ca19439f8b128d72d776a5413eef1014acfec34a8951294accab928629eb9ada97139ab7440877a0572988227355ca05563bd3128642e62ab958651f477a3c8987d4dc1426e9e0f76fa2aae02216369a44a97454d1e51ac5ae139519c49b172a2cd458c2c3e9433d8a307b519843d8f9959ccfe1367b85d8c28cd64993513574cdc83d0e8a0f68798d2d3eb5)))))))
(br 116
(br 138
(k 8 5 13 0x2049306f3f926aa86f1193497522c315642c4da4c3fa7eab4f893a4c12a5d0a3499f4e69f58ad44f89f2e89112727b0815cd2950de498ca919484485d4a9a5565855304dced06ab2769f1222ecd44993f0fa5f338c3187390fa9f3d893127074aca502c509dcae922333b2564ec9fa2c14fa24e9f0c59593b99971256aacee4e831264089b9a4810b53497657359e82ce4e9f4e49d8930fa50d864f2b0a127e4e20c28b1677450ce3f93b9c8ef256564649390bb0a8a45885a0e772b3e895906106b323c2cef069598c33f9df3736a3c9d9334e4628739dcacbaaba6a944ee6251454cee669393f4a91913152b048c8fe46566c326e9389985a760ab9dcfd2b5548854b0cb11339d847956838c8b10aa9628f2ad073b85a96722048cacd3eed)
(k 8 5 12 0x1298c88c9ad3e28a99c66562945295496a67192672b232425193583fe97212527fc9e169f9aaf45550641d0b4f89caab355280914bdf6c72d25b35039a068a254d225d0b26695958951f53ebd13b41a4e28b339aa9632c512a2ce260f260c2c32820ca24c566a585ce642048a76aa65127348aa4b42fc9d3e49c9161a541ce763fe4e49d2249d3e24e8313a37ace72a58cbb48ca5a2cca51fe2ea5a93939330812956626e5d49c9cbe4d44ac9d4206d28abd152a2a129599c6429566294ff9f885cfdda5453f27e4de6a94c2d7b271529d919999190fa5e82951f4d4d66f0b93cad0612706f93dbc959ac7f9827f61a54465fe256659685f1f44740b143b632848b34654593a952215183cdd2b4244a9661f68a1fc59c2e6e20c419277f13b4f687097f8c514ab314a3e89ea9676a308352841ced8b4340c9d3f05))
(br 96
(br 118
(k 8 5 12 0x45c8bd0c55512dd11247b0c22b3f45d222253ea32263760a29482a7e429ca0c4e451b965215e421fe4c93b1ad5626652e589845c4c49d568ba8c8b8a32ae82e5146504ab3a899c84894f93309f2ae9f2141d34488bf3a93e08b3aafc8bcc533398abbc4e65210651bbe5a41472ca64e20c39a4ee589929157370f7171423788b9be4ee50a5329bb39909394c5131323ccdc559498b83eca4a5cdc82a9755a6c9e2a7f07f50a5a2ad4652d3e1469f0ab5192d54e2691a08132734fd2e622ac24c993aafe7224543122bd1139689bd364f4182898a86753fc22a99ab91349814b432ca0c1ad4b152af27559572932747b943aa824c8510be8f2c21b5568352ce6430b)
(br 130
(br 147
(br 73
(k 7 5 10 0x1592e4949726f2866bc244f8e6a514a25a8acfd4b0ce6f4a8a1a5452885ae52b2d4f5ca18a50e42ab232ff07f4aae44a9f32d4f6565d047b5ca29ea424f52f948aad35fe294d78492925e4ae9a44bfcde6d)
(k 8 5 13 0x4795c6b28aab89b9b69a14a6d299ba113434fccc3f9bb131434062e17f4315944d34dd29ab0c2e561fc35d0d3e7322e23c2e86e9d52a45d2271b78914fc3987f9c51f2b35880a94545ba890ba8484adfe756e84deaf2b37a54fec305ec5d2f4a88f5286b11e40a95ae3e48ca173f12a53e5a5ec5d224a53b27a4256a812942e52a2e4de52d353ea31224c8990e69fac8b92065eb317a2844ad7a257416ea45564dc9baf4de374194fe6f1224acc50dae52eaac4a8dda1a7c998ab4891723c48a24e2bdac9613148ba56bd1193148bac2bd218bd84d0d0228a6b28a217613165a9ec5c9096145c8627e13431094fa8a1b51e2126d55d354a83))
(br 153
(k 6 5 12 0xe506d49d2c9744c295019d84b572899131c6f22272db6b9490c069650e130b20225d157f895bfc4adfe4dd16a52027fa7e96c517a172e52f6ae17b45a193d17b4552a1319)
(k 8 5 13 0x1fc94c2c4be7b1910b94a330913d4045157b19958489468142cdd94c54728a5277159592b7f8b50fe42c7349a55720c52181d58a93a5d744ae769b90b18b37838ab0a562cde8650c7fc047f8ffa5cae9a7336827cd74b041901b79ad2b19055a0c23c839d9cd4b0b5e893297590ba2b9269514509f2e92743399fdbb2112a255262049389840ad441ca2c5cde951074ed4a2126d49839d4e27433f86f1225b5274b023e86e540884a053e50d0142526b512b40af448884d0c84a0d3e1cd32137a5db51305cd5daf0949a54425599b90920e406ae7341836ad480a127347a961620427d02ab095399370956bd2e2693101558404e7374a8ab8de1ec548984ad5e167341a958b2d)))
(br 138
(br 94
(k 8 5 11 0x4aca4c8cdd121b2d541029159d042567a1129f2564224490a473b5188310648aac90891a45f2a3ab9c43e8a29bd2a48c254e33bb384a9235535c93923b791e824a4953fc7fc860e49c91dbc28d2a71a6c644adf220c1c51ea38b8a325a47a0c7324e9ba0428c9526e83528a9ccc4193339cdd0255a0814aab2668f9ea0ca29339195647a8e9aef1ae2ad2935c861f6c235e2644c6b9ccb3a588122e33aaca7a3c55a7d470b)
(k 8 5 12 0x5341fcfab515683b742465a05d5fb160e810952e9274f477ca4fa091519137f848c4e720fb1394bbdba9925624c4aa7e9a28cab7784a869499747f8f67d62be4315239b96da4893a867a45ca9bbe5a0fb3d9c9211163fb943fa329db5c9da3262c1c9d93b3bc2562f277288b23daf3d2264f52a1470b216ef4791327ae518b3955cb68249c95cec8f005e5180bfcfa0fa50d2422d4222c6941aacbb21080a57571df6718a42e134b9b86194972975fe1f51e9513e404fa42c7f41a8a17445a455608c984a253cd27d47a8e9aa5))
(k 8 5 13 0x80845d1951a26ef04dcfaa326f4d80c2d4a45c15e1637c044a4a68a52066683779714a48185c252a2948135c1f61691c04254e64ad0993827d471777be56a25497aad8b2d077a8c3fc4e7a27317a68a694da58832548b9fe7d4bbbc20c4792aff2772d39c2ca0a7a1fc142835591f0ba6c9e42277452ef5d2661b5573d8c88bcf48bd3442e5a24e256873d41c55c2e8225428d56ef12a1ac7fa541a5fe4f36c2e9b214c84b52a0954be5b593685850ba1cb4fa991134f5022065f1994b9425a52e4212b3d5964ebd80852c33a0ea1ded2b552f612dd))))
(br 131
(br 138
(k 8 5 14 0x2e8ff9ccec2cd2ba98529ff339d87f9f4e227d2b2e89593f5390c141f44f9760a6e89930d2b291022f5fe0ec5e9462f5ae5d0815e9c65230d530a30a31033f5e9c6535b1fe7612a93212b31ae38af667190936b8933a8d728d2a0a54786ba7ce27304a92935a053ea31397fa4d6a2941d499a5bb44a56a3944c697377688f131a5cdd4b3b5987fa444dd1e2fc4fd2e76b31022c414f1cc5d336b93b959751e266ff244e28314a21d221329140a8d7b0b28a61824d02bf20a12282a06536d2f8951fe2cd2d12296a4e530508159af4e2c5)
(br 130
(k 8 5 12 0x1414ad1905d0bd2c67f19186c53584fa0c528a58ca8c41aa44f946733f875106d78590d53d0b1ae5d1ba1c58a971baa909525c736b8a94dca2caeaa25dcb570ff4f90b7290b315af4b49c84172e5498419ac9386824d6a7314ba289386d0cfe1067f29e50c95a2a4d5227c2ce96122c337873408d7499c58a146e54ac12a834fca44184f9cc83a1b5e172d25624d6214d85b9412a7512b5d95838d558aff908548bda2d8c52b945eac63333)
(k 8 5 13 0x7f4649cbe45547f84b742ce160756eae49b8a0dbe867f0a34b5730b589321d4399fe12146838cb94418ff3f986374b51862d5267b9fa1217e38b144fad5094084ad26b5315f20849c5866e9d449a161027f5190b10b91a8ce2b529a11675127173f9524ec328e67f5192d143919274d38b956221662a44970acc858a486174b5e9292f45ed140d73a94d7fdb6aaa290b5ec84e54cc341433148e1a4cc75266952a27f9482ecbc2ccbf07d20572a337ce44189f2c69db95720de9594cb472858a54d7394ba041d4e76b19ccce32ed)))
(br 81
(br 156
(k 8 5 13 0x1194349387f2e62f45042d024d3bd331510d4644a4de9f769421fc25276cee16b34cb94224b32c444d42129ad9565af99a96924f0d25a85a328690b4348b3521a8c91921a94cd67e292ef42cb7c6646657685162f292771930c90972891294cacc4c93b7693b2c5721df174668b2372a744ea020ab93cd5f23b422cd41367b729f44c962658689930e2add0b35153a8a87115993d6c9f9ecb307f1c48315868710e2b30fb15948a11c449c349d881123779f5af15589274dc1f662ef25255c4c9aa621fc930ae4d4fe8193c349da8a28aef3ec55f2b51f23b62e22c8088926b013e56b1716196c54fe44c3ea5b0126f150e5456b62776176ace160fb450e5378e5a2ace32a5)
(k 7 5 11 0x94a4f0d24e2f4e31910252a32a5840af444a76a50a54e9fc2d5020de7d2057a4916a3760a7c923059a056a595e9c42ccab82855c4dba1946ec161a9993c044c9357c893be60a09b93a65da4142c632ed5c9270f7052c482a956ad716622e9309e7b07b8bcd696e5))
(k 8 5 11 0x1273940fe5ecb6cedd0a580939a2be4549caed02ce8b016e849accd7768a6ce4968fe9fc85cb17072aa666166f9938a89af2d072a02932cd1e294b137557278b8971fe2e9666bc9c51527728936b85d295567fcfe43050909c6961bb394d9293744a5234ec84a5894bb44fe529359b955224c49a74bd20255652247015e8919d43a9fdba3748f22440cec4fe0a4e5ba7572b0c1d449a46aa4ec555529372ace4f0d))))))))
(br 114
(br 81
(br 138
(br 156
(k 8 5 13 0x3ea744eace4ce276107f2dd4222e1addeab1dec34ec745f8ef0cb1d1dec144bb41449fcb459b0855b061627f3b08b4fcb2b7aaca08ed9dc36322ac21442cccff095ba94868409648b86ed45de8961ac423aa1047858fe296333b39913112284893690b39cec1fce68bcc61a294859b485a249d10685d6c4388ec2ca24762e7f9bb241ae2e14b4d060c2e6f23898b716f231364b43ea86262dce30b7a859c2c1f4df19166591ba1f458c4cddbeaac326262965b0d9d864c2cef2168b8dd9d8b799aac22c71859de3bd3a2dc9b3bcff378ea6437532324c34e90b1fc91a75ea42c4da169d2767f3e9550c915a3e860c2d268b07d859833ba7c4d1718242d92204c94e89d58cde9619212664a2e274f11d45cdc19309a7cd460bbc588584dd8ea64fab79987f1de85d3c4da16f509b42d92435630914f8590b84cee7f29)
(k 7 5 11 0x7f0649328b91c3441a6e4248399aac48832ac49b428c3156ef1452b291121de41532899b83e87d90a6453c69a0844cde3b490fb195589b913490fe55a6456ca69ac1131193378b909132ed3267612a99156449374cd245293ab326e4ee92293378ea42c985898c34418c9204ff37106204fe1f47f55ccd6e13199d04a0a5a4b61b3b8c8dd098cfd3344d842159252c9d59cde6b07))
(br 156
(br 148
(k 8 5 12 0xfe598175ba7fac84fd0d930d2461eb513dc4c7092324670dbcae1bd373fc5ca194d3069e1834f8bc2c2c5162dcc3338b3379433bc709de6ea74f62dc6496e2cee18ecdd13ad91725e8bb0c60cec978a2bb62e7b3591722f351ba37612b7385261ac0aa324ca8fada244eacc24d124f4d62dcfa45cb516a3591e9340b06174b06ead43269a59a74275c32384881157433bca18bf3f8c1779ee2650c2e916195823249d59d3cae96e919660b7b0c75833785ccc4d8e11c34f8b95b53ca79933b8590b21693085bd6867f1173fa176316a102b57084da7593091c23d61a85865136c91264f616b58492410f0b86cecf73f)
(br 118
(k 8 5 12 0x4fe172113227d2f1173b0b94cade0e112a50c14493b4ea66833bc224ca27cd627d0248ddeb985c748e826d3a64dbc41c35024344eacc9b4c859891c753217e10299b7cfc4eace766f1234ca6d731921a102514e9821129d28a85b060248c44b05de0fe7d11242c358fcfe5690b3e857571924ec6d858c14c5de4f21613a6b3f93152dde4d9ec64883858c14c460a476752dde10e5127e4760e9d16239a2485856813f9957317)
(br 133
(k 8 5 13 0x45c485c2648c90e2e1192709ad2648c48d02e10e19686da6a66021745a9332d4490916e21c7f779b49fcb562b925a09ab144845cd68109a895284727ea5232e14249689390ac4da44c80a6435a94faab109212b191852d34a6bd65b3727e4f49bc4c9bc264627c8f1c2ef276ab908b3324ab28253dc244ebb6f8ca74039a254a44d6359968ab534a694f9fcec1574d898ab4fe766b90c34399073bc7d08b83982a126ebca949a3bc8f08f289de53667379e886cf4b923d2609bbbeb6ab16a36a9627e76b90da2ad6ac10ab117379694256c9d96cfa9908f8b966a51724d839c5cfe26435cec4ca764fadb251229e3260e40c5c44923246ada0d0207a894ccd69f24626f4d48d72ef2cd3b1d)
(k 8 5 12 0xff3527670c8c649c235ce126b4f35864cd627211c2535de204ef3993b13e7f29aef89c747092f4ed922ac70d166a27d4a27c38572ef9193b13ee110a9959c649194b4dd4f136a126227c362e16e709ad3114f9ac4c9b93791c2666b122ea09175f41ce8a27676719a90d5b89dd14a289da74b3418c9172dc5c8854d92f86891bbc9b8bd342ad452462cd4a9d8c849cfc779372330e2f414c92f13637427dba659ac4c9b9361873784c8c91a6a26aa526f23b387f50d359dc5d620b127a7416699156a53690a4d4a54ec6426a9d4f67e1c5354f647177093512d9a93350417f33b3cec276df2f8c8e18ba942fdc22fc899aa333f0c3708499127d2b4999b45891917dbd722748bac457612e19bc8d0301))))
(br 66
(k 8 5 12 0x329bab9123588dd465235c89193c85d2e1a40427e770d1722830186c8e9ab717220ab9969214b6461323847b35c849d85c975c3194e9171020838bae5632d06b70c844fd721c3334853b198590d21b1976c1c918c9192849ae4244d3b21c5ca643585d5cb863242486cfc4e90541d721c2f54264689ccd6215d8ca74107199fc35da26b09212528812244c9ed727f1da20a995cc641f4d23581f642992ca66b70bf9fa122fe2e27632e180cbc9b83bd7309998dd09d8487b9fb0c3bd724ce6291882ccc4cc05bab7a18b70f7092cc46516598b12dd07330bf3d9094ece225a4e95986cec6484749cc63212359112c970cfe5f29)
(br 57
(k 8 5 11 0x899fc3e88bc7682710fe1fcef3d89527e8ba4e0a246334ed4b012764852da093d2272d8288345e3a4ec4ac74448a8c4c8bc75274b94c2c1fc3dccdde07db0912ab23a96ae616ed0a580890a2f012272913206f36a660276d44fe0fea5089a586952bb5de1378eccc8b86f2266f2d14244837c1436a657224d1e11241526b9a5c84474b0a3b514cca6174d093b7a4624648ca135c849a850b86469dc653a16f9fc5c4ec939f93f9ac65da173191358cccca88c1a585bd723b489a4d2e3a5fd199dcb48e93fa89424fca1c08b9172c117295a5c861707)
(br 165
(k 8 5 12 0x1c29aa5f21474225051354fc1e668bac48b849c15822048bcd486b865f0121a1831325b1777bb44b4478999b88fb7c74225722e52b218384089323a6b5c91f2d11220a6b4991f2160c2c3d88b9ad8645d2642c8587b0d6acc2d32891029f84a9ac72936091d1bb094dd0b5b8499ec3b5de24c49c7616c112ab7a68c32dc4496227ec94eb865f29020616216935cb065a2033508f102b1a0cb62e22eb917260a24204859f572ed11e44885ae5da4ecce3a27e93374b72160d6c313f0b44811e3b41216b705252b1da09c526c113616e7d264708e2ad498b520a76995124e9ec23a47616c145876bbc4b63b0b448991da89274f74d0e2374225c33f8684fd12e18bcbe523d)
(k 7 5 10 0xb791c0491c2c384a6adcc1809da0b19bd3449956c185885a0e892c6c72d10186a160c9adcbe523041ad5aed1c22e483b85024a882c05293ea4c839093865e9d8ccfc0f5a6c2e464be260fab78e89320e9d095498b3385074e9747086b0d6833d89d59ab63333))))))
(br 131
(br 153
(br 140
(k 7 5 11 0x42a550523c4a9052551660aac4395a9688506149ab60ab92428285512624d8305408828b7306ba7d4b557150ad7089149887a29564ab145f824d0b05988bf2629320d024149ca1d564143095b5d126a916e54d1e1d5264c8935f856d653b4390c21e9e398a78c27d2b5522fc56c16a7355cbb4978215932f17eb39d899558ad172852fa214c535c84b688510b4faecbdc29d)
(br 138
(k 8 5 13 0x1310e22b663050ad7f99253c82bfe923fe733b242828ed14d4cc85055984e6db3b24d2164c2c2987d0da27944d613976d4c4ad352629b2120a5541854a7c4fa0c5260a255328b14d298b141507373286490b5893142527530d22c509a69214c85d2660a8b478b1415021332105da08dd4cc1556b7139a693724d92c5121a68b75595316f499d8bf4e422ca69c57e5364361082aa452855a2d52bfbbd25fe324649c4205febf0814eac61335)
(k 8 5 13 0xb116262d053117e325524bdc21c36f152709069d58c24399054990520a733a85a89939a73492de5aa5470844b0b6f82ae4528b3083529adfe16b491cd39558995c9b69a2ac1568bb7a665a2ac192b526339a49562ad315c97497a82859372e56e20ab909947a2e972d049c14e22adeadd5892d09555b84c9628ab212c91563885c9ccfe991263d86712a751725f39b84558559cd6a1ae59075a68ff095887f6493220c41841aacf6611124c9cc1fd9285709ad3b21)))
(br 138
(k 8 5 10 0x96b1435a172113290aac5466e4ac5883fc1553375b8434ff310912e90a476632164823ceb21152b12424642a55b3182b04958859885bcc4da4fd3190b26a6831213a9374853247432a1aed08f48c1460a3b2185acc9881824151f49b0c748ea6a4155331958474db3954c9a9353d51dbfcae961c50b02066305a996c7a8ad989fe233311ff353982a66305a99fc569ba324ff38898d04a9cd57e2acff82a447a9313266a4d6323258a1924cc349d5990d12aff18af5a9c867e93)
(br 118
(k 7 5 11 0x2de8907b39ae4508b9a8c34498b39d8b320a4ed0b539a8b90a8a4d72ad12a20e1a8598c6452cc5498c9988b3137ab854a4c264dab3a5a1c24e9648cb318a93abafe3a262932deb31162e5264795b42afe33390932cc3152650d56bf15142ec62ce720faa947a1c9503fae50e24c5b9aca1a5e7fa4a663a2fc24d7e12e934cae6332d)
(br 133
(k 8 5 12 0x3f85c9b47f8ed64418991feaeb1163414a6ab2a0ac6562b4b90ad5cc16333f23a435192333f5988f214ad5c92324d2a0b9348934ac76962a452a86731578ea4c2e4de52d2620c93126b5116b344d260a0409750a7f48c49849a4757a0c34a18a91ce770558cb42f8e231516132b197ca19f8e1233050d68c9c46498a0b26b4edb48296641526b9429631c28b1cca1cb45087b30841c349e12659b860a095b69fe7310b4335cfede1c32b2cc48d06305677b14a192614996c4c9c23fe468b2b220c419aea6384c159cfc9185a9cc8e8871831d44a0cab639c86089e0e27f917479a496b047fa5a95359530d30d13f55e864fea6b982a4c224a79d57260ace9721)
(k 6 5 9 0x2426b26e35c8c25686ab2cc3850a242c923a91aaf393589cc349cc7458c84e2485194aa4c2188121b2d1ae4648cb125a91c3454945247579cc744749cd157e17ee19fc65275b)))))
(br 96
(br 118
(br 144
(k 8 5 12 0x2dca33917e24c8b358833991e0d6830d68fac9a4478ca4041ed8b1311780a6f2f041c164f4394a447f8d61454a144ff4994345c89bfc5b8833fcdc5ba7a16f01978194fe9f0fa93a1ca4d2851433996e4f8a5bbc3fa7cb7a4a84829136288550d270ff370808d275a6bfd3e3bc939df056182eaaf3b2af370978bb1420d333d93347c2c286920ea8fa6c9c27a7293d0c4b87524f5950848d344bcb4ca5955a249384e66e1fe9315998972664bd86263bc369fc890cb390891f5de2264e1ecda1ecff43398651fd1d06d3f93355ddea11498a83dccc7fa4f0b3989cbbe468f4587b4ec23d2499a3d664b50511e7f0ea12f2d3eadd2699)
(k 8 5 12 0x5584faae3b0b1422e43fa0e2f2f28a938b39987320228a8162a4e2e24c141a4a72ab549df331271cd56499fe2abf1222833717293ab83be63578a92726e05d1fd56ef4480df45939d573318bc149b9275593b0ae9ece737089a6aac4c8ab3eae65a5a44be6e55cb43f92e1175755c74132a5998a9cb43f91737abc569220c5c8851572710b33449498abbc24ce62ac499ccb227c4fa250a7f9886198b4b49c418931268562824cae32a14fe672661874b7789bccc9b8852265a49d2d8a7b152102c52a454a64a6c9d0b2f01fce65f92d54ccec249c3d89f49ccd0a15a4b4969458a93a5d0e5313))
(br 148
(br 73
(br 151
(k 7 5 10 0x264bf1522c32d938a2aa4850fe2b52242c9e0b131726e93214b5bd3c5ca8add82c84828b322d6a2869ec14de2dca90fe548b37fd8666262b5256dd0b512254ae454b76c31702793572485314a8b0c85bb05a5c7459893dee7e2e45ca56489c50b19)
(br 161
(k 8 5 13 0x35c4c9390b35a544f4513752a4f4dd899d4564bf4f6ee24496ae50a2171328a49cfb3d4c8714fceb1916e244d644cba2d67a2e438c4dba4048916e951133597489cf489cb5332108bdecda44d3d5aa5a1c4afc2c6289738c5e4217e54cac408dd53cd690819cb698d2ca78b6308e6754aa7e6616a8ca7c5a97e5052b1793c7453d0b90856aa45c8a096d2a12aa9988919681c53f1356d2c27d5a852ca2a4734f8e20b39c4f69f89895d3e42dd998c2891898b0e4ef6256429f9382d89142ab4515bb2142e7f05)
(k 7 5 12 0xc537462ad46286d9696a912564f6268a895a634b08e45a636f0b798d7c478855bd3e663147fc2e7e2e45ca14988a4c74925ca5447512b5939d423a474aad20da7b11d4a91cd610a8a986953f85d23c5c9ac1d5721ba7549e3a8aa556e9923a1ba3763a890e2b90fa1757299908629ac4758a1c51e815f9271fe9399c22f0ba59ee2739)))
(k 8 5 12 0xc518b433742d52208935b16869f1ba2458ab71211fc855b83fa55862b242b75133493f56442952b7152ab85893bfcab24242ade5f050ce4146ba1893c8485cf480b76461ec42cf6b37f89123c4b893c76862a53725e80a2e664322add55919226ff2724e64f2306ebbe424fc9fbfcff1561890d345490c8aa022a6732311623c9129aac4852780b0c2e50a5486515293d0c0ff275c9bc8ab752a835b9d44590b7f8b716eab3e9ba464b7534dd12a286b92e8ff8ea7b0b3a93d10a1f62aef20a1666f1172396c2d121bc619f44e43ed1626dd27a4f4ff3e91345c2c89895a6c54fe9916e8991d44d5627a951bcab127998975b89755c758a0b54fc4c8992ec5283159c9192ae5e81))
(br 130
(k 8 5 13 0x157270b35c8ab9fe9a2a54b2d24f171720fe990226de731feb34d3687f214348939feb2896ec844a95624f432acda294b956c645286ecc5fe1ba7f5595523a892ac6ea3d321ba117312acba7f075559317fa4c2e9416ea642ac931561fd033d98a26f21268113f99aae3216e50666554ab12b792ea669b1515623a93126ab448892dcacacc5b912ab11d998a549c9bd2cda8f4c824d2a14f5ba4c9a24e9309393adceb410b7498479cc3a96f27a7c85722332b1562151d9ba2c409571329e4088eaa4b95b88923a2962e2dd527555a0c8995347883113615591d08590d353f29f4127e89cb57293ab854d3d13102509127323a23a759091d8c8b9474bccb5124748927f19ae895c753f1132d54a0c232a0ae6664765a29eb90b9a7a3a7312d4fd734b90a4e870b)
(br 142
(k 8 5 14 0x156264dd90d24a91221213e92a995b889bfc4accd52931415484ca269224e3fcdf49a689bd5c5f86b5bcce727f051a4893224244892aa0d561d4b55c8ab25a992925aa4c4f9562ad0613eb320c7e75278ab0da9916a81045a97377f85ace50275112368830ce4740a4c4e4fa2656611cb34589f4184ca2c4c88326516593f89907bacaad122e455d748b83aaae328149976260491e9d44f89904f899d526b915714b274f6564faac123a0a4eae958a189bfcd608911e6b7fa64295137fd5c908810755bae4de8314b3a86f10299d2ede4ac149a0ae4ea5252b4c91c95a3dfe934ac2c4ce462a66e0f71349850527497f9392845f8baa916a89558bf244a928a49828a4dfe534bf55d24d2055c4d26156b544ce42553e55c6502c5)
(k 8 5 12 0x45c4e5419eaacab9064791355c6435ac2534ea0d3497f86b06b2cce43aa7b2755c843fcbf5493b099dde7aab8c92d9c8ab08f3592b99855cf64339a6c545693722e8f06b2c885d0cd2ab9e8a5a2a3d4b5450d60ff35c2e7259a6c044fcd655e824482a6aea0cf63214927743a0cb4194e61676f256ff27839aadde1ccb90b99f90b530ea5465622692ff358750ea95224ab06b4a8b332ae4bb4d9081cd2a28b1935cf44865a3bc61a562e4b4428956e9fe274d808b3055d252d939fe931ba48440a54ba7f4e44aa662542dd2a931ea890399bd2a7f2ed362a99)))))
(br 91
(br 153
(br 65
(k 8 5 14 0x16f232ad13e4269b2714a216a5849238c8ff1daa58ece44269a295097fa144f8a6b25395086ea7c4fa84a59383b5fea1109a69617fa950b210851feed52cbc8c88c9d48ebfcab528c50989b522611da528935ca164214a8b979747690b2170952929475ba3746ea4e3750b21978851bb1d0a1369ba1430b9390b09a6a5480a524a4b90b942c069a29a8f204939ff21529274c47784f8db315cd3612b110a2c5523fd3e2a6d2424ed2c45c8b195a16622a4854045cac5ba978ef2acb10f63764e3748525656b9a6c142ae3a156a1908ed26e94b5d6229469254144d32126a5891d2c6520d74f252ef6b8515244d516126b1a9cf477c161222d928f0a4c84d22c59265054e129520a912eaae9b15)
(br 73
(k 8 5 12 0x2f8b942c842fc74256e247532474851924ccbc3867a8ec849eac67253ca4a4e244b9a788f13359244db210997fc744594912a45974d656c269b2312a5496a5342c69b29848b9255398c8479de4a442bbcdb4382cc46494f21442b24949620fa61215730590838d8435ce49cad482a647782da652f2134da5a542660a1fd2f4aaa63add29ea49ae415222443be4229f214aa663a2b49490555a56122c458ca67315)
(k 8 5 12 0x1194752118a80c8c768c92949196d4762a999088495a2b5ba9f0ed42cfa6e8ff23e02a51ba3b4a22b4dd80a64d62128a915769ba8f58ce43591521359299094bd5a101848edac94c7688e35ab5fe2444560aad0dd29a54ca0d6b12127693948e022451d42448b5e2a5326e288713f8992727f8a8a57682ca948aa66022126e9d4995890d1f4d11e2788ac14dd14d82c051622a959d4af92b489ec828a6b7642133154e5da62a2ca6ab)))
(br 138
(k 7 5 10 0x1093240feab2e9924852b94d8c9b94b7787f4a447d2e56c311635a7a4a49b90986d5c3bd16329b5623fcc90ea618ff1450145a6412b6f48ca6432310d588d74d6422ad0d2534b9591d42484a446ba57571fe52e526494f15686cad332193a4c91849929204db4b26284847cdd2b61d5d6214b191263a88350b243e8b1369014587f0fe7d6194b49a664339)
(br 145
(k 8 5 12 0x14d29a8ccf413f4386c8410a99a685ad367a4a44288b93a664216b272869c90d13e43495459ad3993c84eb0b27222c3ea4d324f4a6c250b1217f845a5a5193a4d2a10927290bfd16a525e9c824d2f0d90a6448437643394f86ec8486cbd172735c0421ab5a6a724652d048c3517279791d4652a4e4a68b586ca48ca1ae129a938a19c91942b2642c505c88b4cd5e5a49c4a64f2d809274b449e525cd347f8835c9b6422e48b1329308b8089949a5c152aca15c225d332d1212434d4f85acf494885266b249d35172786886a7c9c929a6a2c3a8909734d85d5e12b1)
(br 73
(k 8 5 11 0x5b35a622644bb163a4641f52e2c5bb0107d4ba62ed90cbc6ea7a4c60aa693120285c367222c58a173920a6290558a5e432b21a12f0d1331d76884a2c4269a1ec42ae5056ec844c491a987d08e9ad2e7145c365228ab912e6e98b1d097628992b34d0c92c6b2dd1722c43eae52e2c442ae5bb2194c365685d2c868868eb4b4e53e434948fe8b368484fa5f1292d90a1a56a21ae10b994a9b055688b21a76d35326b12920cda5a8b5848829da20cda8590ac52f27)
(k 8 5 11 0xf69f0c511f2718b4b35cac4852262921315273a890bb4909eec6ab12b869196289092158ce61621b2b232c52421fe57010a92dc2e864650b4e44c66e12982a1498ce4fe0ff42a961721b19052930b2622056339094c844bd3cd6202ff374fe1ba4054b0d101479fe574393a0c25c8f2786f4a9271ba953f847c844152a23d3252c9cd61194aa5d8a23a25442a72a590cdc8ea3254e972f49dda0834b8ff0d07fa54fe25d061da069959fd06a525e76a5c1d61add47c8562c3)))))
(br 86
(br 151
(k 8 5 12 0x59b75270851c67e2e4989333f5487116ab316a8b93c3459951938b52e8710e27b40c2449c999f84ba1c89acc9994438a050b191c22644cace321ff3f49c2ce7f19119b396a811fee194a74998549ec974992324d6a2a41b5321fd0221c4c9ac7f3909db762f2725623c21d1e6b8bd2d86016d1e6982aa4458a5a15522163329049e727194a75670100d2874b91711e9d3daa423cba7f4991324e3dc349389da53679fc658613f94c345150594c4c4a67e27494c4e671959bb46b90a6187fc351930cf6919170914b93389ca49f92e59a2e0d26543c3486967192324350e2ce52434b348b0dda08b94c34809274cd0719032ca61a2ce324a440487194eb0dc2c5)
(br 156
(k 8 5 12 0x48c93848d029380b8470840bb4e141b14264da080b8502375331719b0c59862d146eb0e2e42cc52d240ca61a186810992d94e2a186990da3f8c38b8285ff4d8492354e32e1216918c32cd6347ca67a16447a043fc2c3f87f8598b0d036c8ca54087f1b53301ac8592461262e8a9442661a24e2e2671545e9665465da87136ada1224d098a927267159a81b5361b4ff010ff15127619450deb34e83da2b692874528b271baa6a2b33498dd30cff294c82e9c43f9268ab0d4b13)
(k 8 5 12 0x425030170a4c24f2909d4f893cfd031941b149d93f059204db2924e99868a51275296e3249c9dca612c309ea5b232b21272794c5e0220c932470b12e91d9c20cb61bd4ac38c93b24661b846192e40ca612952460ff2d4c917529192942e63333768b39370fd3e7b2a230c9398a041c696939274d8dd0f74b61a665313097809da4cc24a126b1fd060b64189fca5332e9ec96a66989ba331252605b9f8a5cfe1642c951eca8cc49794a4d6a10d36cfcdd0a89fdba2965b0124e49e323dbb58705)))
(k 8 5 12 0x58c4c534b19cccc13b514b89122e2461b3f938828f66613342b74fe25c9192e5b13a99a1632931134485f2a485918a907f1c50e81052a16326b49b243fe0a1b61a45c409aca904925c488fe64d34dd8bc9c49a3212a9321a8c9aece41486aa5192fcfe523848b9c28cce49692d91aa495a42385218bd2c2244994a8f0fedd8bc9e02c3116414ba5a432a26858c82fc3486a14266dd8299425a654886ecce3a5d54842c647f84bc4d5227e6f8cca53a4a44349fcf60a41452cb50d4495410add276261249d2529386aa40ea3f86b84968526272d949134ec66021bc9f9d41d52e44e0a9309d899138eccc4b88b13a4303da7552933790d12e9d42c65dab3))))))
(br 132
(br 138
(br 81
(br 159
(br 100
(k 6 5 10 0x46c93036a95622944290ead499c49b15b948adca6230b10b9c89d376224cd114389d2b533a690d9d8dd1635b17ec3083444654e96a2b49cd2d0a4317e99976527f)
(k 8 5 16 0x55a0e2cc8dd2e729d08761ab44a886cecab388ab8d91b237679cad45a8fe1239ccb44aad5262b42169dcb4a14e8a15687115ac15ccbb39a5ca42ad298da6627c4d5df394483cab49acccfe2729d304255867f15a4a456c6e72ef49be44d8d77789f858ad35c56b0cfe1f2b5085ad4a29f35c2d5161de34ad50ead4984aa1659a7ca491b14329ad8ef3f93d55ce4246872acaf9565d19d553b111de27e16088b053f333f8255829f182d70389f28160861cde36ad49c141292ac5d48ce2512223be664ccfed726b015aac45a89ead4a22675b9d9f227d01202bf08556b0cfe3e45693b619fe4e2b456c6c8dce4850ab49a448d91b9ca7448d3d49d345588b8dc16322450108b32ab5de272145050c12ce9a16a5174a0a6545cdc8884eba672ab85a94a598256a02bd))
(br 153
(k 8 5 13 0x2f50529a536028335c4ed4ab324e2730b4669e9d888c156e9f15a14a204bb1d126ad27cfe3241fd561568335ca35f24e14b3dafa7d6ef90c9bb864c6eae192a4c6c94d6f1e2f45ea446bad42b48eaad2745055b5d6a5e8c956ca69e2f4b515a558b514a56984ff450ab5a95a15cab5ba27291398cc6ebe293072ea40929888589c4b7b6d3c2955a06b55d3d275a8ff5b0ab2dd3d888b52dd199ca375f4f84a4bd40a7567350ad49883ced3a276361af2d2b47ca765246c5aca47c907949298d9929f3f8bd48c648afab420d0e9d2f66b458c8bd12d6bca446e6a9d8b11acc906b3eb5e5220f3b5297a815bd9c515d22e2b0d7e1605143a4d1b20a46d4abf2dcbd8e8f90c2a768a23a9d5ec6e6a15a2f53b5f15a6ece6523e4b12f42aef91f2595aa4c6088920ac123d16a52de9aef)
(br 141
(k 8 5 11 0xc909391c64224d632526b716e0b76b944ae32562194d72b494b245f9ec6e906ab3f83ead4a514a910b582ab46e8a2c949a2c2be7d12a4e6be895b92720e67ad87cc9cb70c989d7c6494b5bca44debf0549829ca460e3d390957cdac15b29bfa4f5b24e2ac42a766e27b278e9371513e66f5f82893d2e53833fa7c375123382acbd9a8bd94d6c35e621133194e0cd60fa9f0889953e2263aa51835a89f5893720c8b5294458ca48e89f0599ec764e11e6eab3f860e9a9f1f2529354f4671167cd156b1d2aeaf94a5a852c7522ab4a526ef)
(br 147
(k 7 5 12 0x13557c325270d0fe42c93489aeab27c2f5022168b529260e31d558ab1df0506bc151d5b82eab54a779fc8eabe939b8d715aa50ad52bbc569294aa7c2d60a890f907d48aad1693a6b04aea7613a9f5889116652ab66a24424d23550c39a840a2d26ad8289113e49ab46089348a949d8e9490ad295df050872850211e8b2454a4ec76c2e9)
(k 8 5 14 0x8588b15a59cf92f456ae2a5adbbe9a2ccb8d6e6a3bc1bb6b77c44598e9adcd662089156b5779fc20af92dc8296eb577a4c2cdd214a48a2c5ebbf070b0fe2849aa2e1624cab0fe2869ac32f5df5b8ecdc8c86b5b91d2b73526a5290b5b90b325623e456c4cff371133fd14648b72b8b741cd616e64ad45a8c2a53fc351642c5ea75673b2324356e42c5ea756607d2f5624990b32cdc8f2030d45c8c5b90d3fa164343a6bf31145af84ecd62d6165b8b749849d9d925c44eb25634f9cca62613927622202c39a85ea74b194bbc4e4829171d528a52724a982814f82253e954e8c958c2c22e164e45aa224749582a056e93049c14858b719265207077f4588e929869517ce0d3e13f4d09f5292940b042533956a02c3779fe6f4b)))))
(br 153
(br 91
(br 85
(k 6 5 9 0x2224066ab50d7af883a7c4ca782ea0cddaac141f49a9754ae9096298a69319ba0e530a67490b4d4ba834483a91d0135d26951827c8dd19cc19c848a95d353)
(br 69
(k 8 5 12 0x20a891073bd12930b62544a96cea25441522533884aac4893691c4a8954494d8281b54b3d58a0c12b4d10e7a37485a95de839ac54d5a1d5628289cd7c3a9134d7782e8b1a6a2453626ad155a6a56521d444dae7d0f2588ea24dae0f29385a54244f235c91369353aa248e3bc448c949c6c6495a1672ea55af293595c4985b0662d5270b3e83a89eb5448ababf136b88920289ab44461656a7c8088585a94d625c3aab42d823c2c749625b10a95068114b2525267610e176f57c5a85367b394054a5104aa3a5d4884abe44aad55a2de5d41c14fe2d4bd06b809af3d14ae90ba5295548c151210a9ca94c929b01588dd14d85bbc389ae511630114da4aa6375016494c42c9a92c4746b90cba6b9e84b2af0b82a0cea8f)
(k 7 5 11 0x224b10ea25512828a558bbc2936f54e7a82a7c4f4fe6e885957829d452ac5de8f16230460af4ad1c45892260a95de444a50c2ad4fa044450227eaa252ef237678e9013bc77a248ea54809922ce5d828b125652572263be164452a1df1d40512811011d5de8f5a8415de8919225652252958295c4aa52415de8f6e8dd0b516a4340c4c4467a10c6d408ef479d4a693e5349f85c155a93)))
(br 86
(k 8 5 11 0xa91ec3bc868f17aa69359cc043d91120447a321854225b0532a9582534809d4aba1c23d5223c3291ea99cd2d927f1058890220a1a51e7f0d21a51e409d54a11eef5e8a52049d26aa9a3c9ac6c4ea371364a0c9c8871527b0a54393e6710541a3e1619c40c4d3ab320e44cc911364aa4ef948ef102c182832637131fe29456e6a8183a1c305fe4a4548e2c13d9192d6370545842a1cc91927f20b2720aef7c90520ac120ab5192226b35489484bc6e6b135a9945988c9199f93d929d166226c19c871888779b4c18d94b83a0420247223055990577a3cea93)
(br 116
(k 6 5 9 0x34c2c1165d52c142e93a42c77b069a8301ad1e59aa74d528baa8aa59ace423735122ef528ef2cd3b1d)
(br 96
(k 7 5 11 0x1ba2a4bb111f24756b4d113859bb2920246d163e6263752a751ba255678ec143745abe6262371d3760a46507102414e283a36934aa7c5f9f24149f23a8994d82c2d6a44c93c15baab2364e5f21535f889554065a14f1175735d24aac9c808aac1506efa685fa37678ea94478d7ab880a95debd)
(k 8 5 13 0x11914d3245a9c6ae2f6bf3517a4d67a82d4c11d3aa4cbd9ebbc2c69a9a9295357e27b4d10548afeaa17b356b9191134e97b3564a142cc649ec85528648d755ac56a17e27eda15673a4ce4558ab9ec753a274b535c23d3ac916d35eaf493f8950fe6b8a127592672924e435b267a5257e7b15607541cf5923246493d6bad464a95162746959a3e160ea7d05d64a5a3243fafe3aa51ae951924ba75531119213abf13f54d3ab19485f9ae64a7408758db4fa35e5a4b54a11e932fcd7106c94e89f116bfa49fc156b1163493e8812c455b5e5a5252d528b1156bf08149956d74e9c66a274bd17a554c94ecee3307)))))
(br 141
(br 73
(k 8 5 16 0x4f992274c99b8bf9cc449c9134ecd44f8ef5a84acdece30460a9460ad5171d07f5892a1067f272c10b6193351df1d3f97c465828b528324fe8519226c712d939474c93f97c4dd92f94e93d44c89839be4fe3d96e215362227cd552a9f13677c7444d36c95ad34a98f9489134449acfc44d6a2c6227cd4e7210274dcc7497e4aa2e3aab044ad49a27311475ba2d4c913a29a8f2256b1d0b5a689aad4aaaaea60895b9df1115a60c77066b9e85688b64cdca89df3954c13ac94286506ec90971b8b6b556cd626304899f2ad18230622183377cd542256e3e4dd60c752a7513a1955a9c8dd2145aab456c9d9207f4291e9d11622e3ab55f87d2745b93627592b5588b5274226dd3aab42ce75a2d551d4aca44dd6a46413f4d60cdd5a4fcafca4448be374a9608a961cdeaa4f42a58261cde3b05)
(k 8 5 13 0x55c42b0c64889b24892c552831362acc35b8c3186b74a8d75e913294c32d84ac8d6a2fc6e94a22daf1330d22226bd226ab30d3a11723136d71160e2b54db25625716a4767a156b59a824582831355a8814d57a52c4dde226b527c7790abd4d8d748c5087c9752a830d789ad56e2946b9f4bd1236b9935717a791929e888a46d7326ae6d07d4d864a1445ade262dc47a6e46b55891308577af41edde1d289ad4e2ab11377a6d3a6b13e3759220ac1558b74d49a8a52ac47956b78887564cf4174548da755288f4e90727a8f5bac5054185bcdc544b79baa7390a8ab435d162acaf9ed3f4d9bc142955a2b4ab2feb7351821ecc15695f5bca62611c56d5c488e9275062a49d4e48297e91449055689d3e45fa44ad4acfd867f))
(br 159
(k 8 5 14 0xc310b3a90b49ad4a6cf409f96ad6162969d61a46152ef42c619fc91d14858414fe9f4d8dd4a464cd52629a9e87538c2d6691ad50a2cc94b0d6f087619fc619392d4a9296674387552d5382a4c5a887598498f2b3a5c2d2356c4415711859234f430dde2b61711246498aaa4e969ed352a4a4a52ad7e2d42450659c2c15539a946eaad06374ad619fc4b527a68ad42eae9382b0417f4517e914982552735276bf8c8b11875b056a1e6a12b7394a96935485f95a4acd44a97f2913549d4cff07042d6a9f20ea62949d598913bcb11392454a444914a881569fd86e9)
(br 147
(k 7 5 11 0x48c648c9a78571fc938695f55c4c126b589849cddfe9f14b8e859c1459d2ee24f513a485facc415013a85bc1489a0abd448a549a2c42c55d3489c8d165993d246b749ad4558ad5285ba4c82a9b13459feaec10ef8293d2963a2d430d4a2ce0b551166193526b0549ab42cc61a454a3f833d5c5bab482916a549c766e4ec4fac459c753ae9)
(br 165
(k 8 5 14 0x64864a3d6a325370b0b58e840a1ab794894aa42050d94add16040ade239f096c453e415fead074c2d6a1d4a68b558ca56f5525242c94adcb5902569fd6a60ce423d0e23c2d56eb194b26a69319241443ab444aa482a6d2614a1a56a3cc44c117a2d474a24d22f582b7d3616b309d404bd77b0c54827d82b585936618aa89b93aa5748b560c2d673b08726aa5968a790b499d4509615aa045ab2652216a525241494ad6169302b4ff05529942e32d56856ca67281608ad01fd3e8156c148289aac6732d748b11fc5aa4c749292a6b59c8ad2444e5628b85835a2cfe3a42b4b0889b3ad6533949a056f13)
(k 8 5 12 0x15ae988861bbc609275382856c142d526e99a8b309382d4c6187cce6a6ef089a2c56ace9a294b109345ab6a70b1ae3a57156cd65a3bc2f55a43845845a4d4a8774acc43844ba44aa0a2b5d25b0bd568a574d6ddec38ecdc1521f3393fa94e921664ab464906a29564b61ab74583a54a226a516ab145d9c5b935216c19c9364e586113272c1529fd16ad22616289add16c9a98c117a9aa24839d29d182275d30b59cec2dd354589aadc9b2b8c1102b74989baa6c93e4648c940adc5b8ad859f20e7374657ac18988cb057e080a2cea47d349c90b43c456323)))))))
(br 128
(br 86
(k 8 5 12 0x166452462cd2322b842274d5b8267295ba5d2a52af42765e4ed2d0b57fd664e3844ecb6464fd2d0ea708d34d2864fceab514d42d1652dd159979c2122972ce522ce8a16e7b2cc4b9662ce962873d9f9d450e5207559cf64ec95a8a2984a29944ec2dcd72f70cb54b0d26630c972ccf212e871baa31164b849b25bb2f328e10ff41893a5952dd116123abadc566cf3341a5c514dd3ab052a3bc369229713e48c86af5161237fa2c45926ef4a849cff3b2f54661528e1049ace1b27123388c13aa5d6b1d252ab95714b94ccd7a0d6a31469311e8b139aca5f33918e110e518a391c34488eabd9f84ccd624c715ab843c96a750ff08b42ade66184eabd4b92d2f44f864d14899fd166b0bd96a1a23ac94e68aa30a35ea1418516618ef34a454a1035b0ea54c3447848a1d261c2b51ff331fcbd6735)
(br 96
(k 8 5 11 0x55424d0a5ad0c3fd2a7f1559084292b5599adc2dc9389f25d6e489ac619fe36a54ea27c5992697055cf52608b44a5d6e6b5ac7409539a7c2b8833f92e49d4607548a3c48e5e99bfcd68b8ea9448d1e20e2620d2a2d441a32958e92325b0b0ab5bc4c9686f3985ac75fe50cef06f45ade52954484f90b3313347a533d1294a8a514d97bfe324a422e6628e4eb75ac74778892156e1f44ee7ea55593f1bc1852a23d0ab794cb4d6bd)
(br 91
(k 8 5 12 0x1565186b28d23388ab30c479566b0d697a689da46851221c28babcb61aa51c2948b197a1a1566b10d4295793a8d4a287292420e28b3865e3fd2f1d0974fa5e10a459d6af0d91ad402ad126b4bad451a96c20a5bd9224d6668314aa3429432664cc4a56b6112990a14d72d0ea35a1a045a3cd6b59684b6664d4c935a2d0b239787525c26a8b91895246755c9841fe86a2e464362651a1414f35cb52a26a3d0a5358559ad2b2d4b9291062e48f35cb50b33a6af423c42a8c12b23708b523cea932793b14a4b4d7130ff3090d4dd0a29673234583a94a8b1162188b10ceb6f0c3479393fd3e295166b0759493e7f9385f0ab0aa9d56a2f4754aca642b3a5c5593917a85b3842a4c4a94a42a728b479ae66dd)
(k 7 5 11 0x711ba9526a1c63aa513a4a8dd2543dad4e24f17a3752a374b317a1e592224b340d8494a765590e475291570d409c56a4fc8b1667152c9c5894a408e12673f1c2949ac4da6f355e8812d44d966bd26a7096aa586859a941ed4ac91924daf5ba851239a93748dc221444a46b124e2cece1253d9fa065224eb50892cd6b35094cd4408ff5b44ac4a193b048dce773593a961a246b513b9393b1672370a95bb39))))
(br 133
(br 86
(k 7 5 11 0x46491a67430a30fe59a1c9fd0e5228c9d55c1965285889291599f87b4ea1c93cf5c25ecb4998a3528a360824d829517a3aa9448cff52cd516146a57789dba43aa941d696748b54cc9e8f274d5dff3559c742953e49dd216e8f2e69a54cacaa69f608b949c3dca67e0ef41a3c11e8352b044f8b72668513e32aa507433a8a6d3c8b294b310aef2864a494b5d83531295c8b68eb2960cfd2705)
(br 94
(k 7 5 10 0x1272262e50a1ae3a430f242a0c26c865748541d0c4f93355842ccd0611691835a2e2610ab941b5c10695969235ac769a891ea828951cc99a0444c835ba2dae1ac2dd070508141a563a27ad716b1d3ab044d6323fc449ff359384a9e5050779031952a763ae9)
(br 130
(k 7 5 12 0x10a5ca7c2a63a4fa9441899cddde1d4226de4754a6104deb28909e7523aa545c9d5624e29693cb48544a55734d2322264e06d4a967372a65892b19aa84f8a33bd125f88f22566a58eba41fc4996f434a895137aba86831279ba869f090d3454e5a90d5d2a936b82e4e74d15252cec528ac9cd2b430ea13e27d1247a87374ad763ac1)
(br 122
(k 8 5 13 0x1fd292f91739182d713994aac0f6b5948850f650a7ab5274d799a7c749315584ac8e2227450c9c5c96a4fcfc2b6b552e7a2ac8327d3b11262b794a0426f4d74a46888e913174cdc49d7c4dd165fa1c89812d89975067f1228945aae72a513a49d295b8e9172b74f92321448ea654e52b76bac43684fc8d3a4cc23cb91e9b5664f49ea264f450c4e9f4d2261aeb191d5c2554d49d2d6e0a191c4582751272bb235b82c646751310f73f9eca622c9)
(k 8 5 13 0x1fc752ac4ccd65f9668f06d0da8ca1d66e908347849ba556464ea20445bfc358ff4a9d53ec10d623c2328b47d35062868355adc459de2ccef1de7f4e860944ef9b8813bd56a31de1c33d2aeae2ac3da4c559cc206524fd56a324824d03292a6ab5b8a512a52add221299f9acb30b34fc58a14ca0fa4ecdcf61ed17110d645811cd72949b0424cfa93add3e1635730458addae2535b2526b13e64ae4ef077943adcf6ae50c90c8c90a6e4a9379eccce622d4d1464dd16a5024cd2ada066eb3a5c44938ef29252529359de93252a3a687591adc3aa862dc959e93715634a242e64275a4b063ab5)))))
(br 88
(br 153
(k 7 5 10 0x2dca19353f96f552462229738556d712d1734d5b842adca1a36a687cadcfa83aac1442a0e26a9d4189fca4ab1279491149d56b56b8b510a49d167f22226e4d4a98dd5d4b3d11e8d88f24c93a2c20d0a49e6e7fa69f592f5135a6877a15aebd)
(k 8 5 12 0x444749ff1b12149c82c6d264dd46b71ea4862215735434a6a4f058d94d46c3fe4e5a54d8dc148d9539bbd56e8314628d4a16e4dd1f4d14a715a889cbc215f228e5f2708513e71528a53ac6deac917a1fc938892f50c3be8622435a23314bea71b4788d853637537aa0c899277aa4d6e12f93912f50ef2235b9f81469b2755512b551b5c558ab9781923ad5e5e7fa94ad86ba8c7e7fad61b390ca35c3084ec6d527f7a84fa5c3f9436b9cc48d3e8b5a841cfe930f91533fbd6368309f24d6b390419f4fec9428c941c91a425484e952324ff5332a0a3bd7b1b478ff2368890a9f0dad70d71267d1af2127bd44789f254d64e62611723246ff4d8b8a54348be7d07d27b2526b55b849d0664a149389f428649b4ca1aef97aa74414a227c1feb73f6b87126d92b52f54729))
(br 78
(br 153
(k 8 5 15 0x813bc59b84409371ae226b9cc2966a2b5de2b5c297051779563bd3e252a5856bbd1189ce53d2364ad54ea1ecab15a930ad888b2c453eb37088f13e7b0ef4fa8cb35281ad5542ca4e13e4708852b5de752262154a10aa59e852a1442ab68a486aa830730f66b428329cc7091b28a14fea364b741fdba59a46174a1408afa7d4915f1d53e7f0a58daa62224ea29fdf24a42ad471314abf23650db66a0bf28c6cab16607183afc1fecea340ca6aa27ea31564fe52bf6bbd41926b518d7428e99688528ce977af45545ecf5de13e7f166710ba3f8b354a9459a3e2207bb3c8c3aa5c6492f5856af92ce26a6564a0cb3568ef0a577af45e94ab3748f90f99ab2432acc48d2a4d5debd1f22b89f3587ca5424e72ef0d6598f6559c49e1f33727a2252b11071919f26b13f1b1f2ef39ad408339a7cfe13f3b2ace23e52777a95471d)
(br 81
(k 8 5 11 0x1ac9b6eb2448e224365f5d0fe4f43fc350a1568127ae10813261a5cce1499cd6a1fca12cb3d0fe2d53e5d7ace48e8ad0f632b25ba2d45096a5449fcf4baf516a2d5c22cf4564b76731b17a2d440b0ce221c428715a9ec6f7086f25e812f40f6b53887b8da7cd61dec312a0f6735aa7cfe2049cbe43d86527d0a7f12a2556ae149835865076145726b3f9367b06b3d95132b75934b1661f2b51fd560f9adc4c7cc6e6a2cc9f13e70d6e462d45ab8470c8c17f5b1eb2f968899fd6af949886c8c4fd5542b759327)
(k 8 5 12 0x3fcf527a48d3e2d491a7dea7b065499134f93f7a93f06b499d444cf69f226aab25bb4b16a7a9432d854b244d593439086eb250a186f52d4bf0b55590d49b5ce30724683a7a166b510f0d978b5064b75865ad0c24cb35a849ad6871309fa4cb35acbe4e1f20ca7b374ea2267b28add6488f12a93b849b5aa4c1ee6a1c4958e87524f55515bac32ce96ad093a289330d2a24d6a03b4f4bab50759097f552a6ab01fe7ebf9cb0c44cf60fe7b5aa7dea2aa751c256ad4ab03fa14ad898708eaad4ab0c359130a9898e135a168ac96e8a993d778f68f2157b1b)))
(br 86
(br 130
(k 8 5 11 0x2b33705b88f20cba6d99b746083aaa4970f74b4f83da7daf130c15447f9d45cb5e7f2708f53e4e16193aa20b95ad8696f98e85bc9d3f6bcbc5b9432dd2e16669548ef1de970651c4eaa912ed79f93526c5aa2cb716a6906d379ba7514755a5c44152c1376862d4dd4f63a1826ed0c9ec74b60a9608429d45d6ed0c6e9f249cba47d56f225cf90d614dfec10dd4fc8ed2c6ea7ea9b39742a4b3a14a2aaab9608a5984850baa96e91ce31b)
(k 8 5 12 0xff1523fe4f4b097a5871519944083d9672d488ea2cc3da8c518c9a1c4ccb3524e408ca50c7ca8c50d0e51c9eaa8510720ea320e1c5461d57228ddf45328aabe496b052b1d13352c60cb63a1fe871de0d76764a8c54ace6088f0b636266ffa5a5423e7a23773a59d6aa25428c87388b39148742b244e50a16f1d4ab868add03a8d31baa8899d470c740ea856ec6c4393610220547591033d70cfe72113349ac43b852e0caa326a12a9f9bd544a8f411e751a5ba4de262052ab71134f8ea9b1451a5ba46d3726ef98eb869628c4bae413c81244972ce73130adce5f22449f9673770cb4a789786c764eb5))
(br 90
(k 8 5 12 0x7b23c546aa851ba6498259ca198337aa827d82738ed2c648bf4888f1f2590ea9a9f442a463641c25b0717cbab923d03391399f9f247864a2c23b5bb6be5460ba82cb44fc758327226145ba376aa4784e50aff0733e9662e67e7b88a6c4dc40a8e72215396e84ac1c4aa8e3ae109f4b92f9c90520a9f2728f998851d47d07da7a7e4e0faa307d51a043e8f98ec166e2464bca9aae9a0fa91a065a1acc93e61b39898434b33909712e698e8ff4f9f41acea06b279d63a896e8ff24e811ba4b64f711021a4349025d7f8c129ef993c752ab7)
(k 8 5 14 0xa6adc3a91b0ea82a0d721fc751470d0fe51cb4a99c8b710f3d1f592851ae16e710b3adce2d79788ebe6364f46bcfe222db4308f36d5449e7a29e4fd55a1c9edad7137b38a5d744ce9f6d4f65e52c56727434f6371d6088292d3089f52d6ed77aa540e30509e7796e753e8999d454e8650e67051363f827adc419fceb390873f96e56cc238b250a1f49f90525c854f827eaa853f9d40da4b8574ab25eab2127a24ea27c2e4eb3942add821c48d9670e32f2cf1b8ec143260e6520a8390541a7246c45c848764a1552121afd4cef59c4298333075296b71cd829f2960c34b2a41b68699a964cd2f46c67549756e59cb3cdcb3cbca282ed9e9641c6c39a967560c752add))))))))
(br 138
(br 73
(br 110
(k 7 5 11 0x14111f1d2ad050953aca43391e992424c87323e0a1412e91f05569130ad94a623fe3a5d2567fa652aa90a99ca221127d558792729991b09e6b0a68b5591e893a8ff1464ac748eccc670533f93112b6d999d5324845d11e8525699152898287d0954c9d43a9c43e8ae5d13ea324288d7c9c91f4b12a414954191d0e31311e953ac6e52b7)
(br 86
(k 8 5 11 0x1f2c51f31928a9bc5c9b93d22f37a891331422e6f277c8aa90b3f4ce330510a518850f67d9b87f18a7d0fe858981848ea308e7f2152a0b38991d4a89551be4e329133288f95a91926e8cbe52a122c51412e87f4aaa446e7ea9c660aff0d20d27f7c9192d44a9fcea8f0fe28c93c7451c5c3e9d5f247442ca2b14a3291f3177496122688d2ca5838c6ea269116e90958ea260d44ded71d628a0d5c246831b16a27b618e9236b93be44cd2bab87142c660a81)
(br 74
(k 8 5 13 0x23240c14a294af914b4d2571b11952a622dc8293294c2c94c66661ea814045ba52d7518d7119529cc7a8f595a049b2d1f252905989062d48288c9fceb1b4a452d298288bc6d117aa06563e481263296b974465f23e4814187f986f90fe9980894902f96b9f4445024cdfe2a6363160228d29748c520b0b0c5a8d1422e6eff0ce11c8b9085f9cd47272ae4149a1064dd3e7f9388354c6cde35c93be5170fe750ce28e4e41616990a3938a6c4ebf4529a1fd4d4f87c9fceb1b0e95187f28c2ead637291011bc4b459292668dbe53eff2928d8b57c8f92527cd362e8f16a3c87f99d325560a16c5f2664b19dd22d4c506762c5d111558dca5517ca06971d)
(br 90
(k 7 5 10 0xe908b74c2c4f83c9f6031102264f2b74c14314d62dd279688140455adc3a4768b91780c9cfaf908f408ab448798080b27d45aae720767d20a3c8791275fa26593eb148988f82addf31d06b48874a26919694f137b0b142e91b48be63a16e913a4fb29)
(br 98
(k 7 5 11 0xfb111332ab1bb3c741f4e646ece03b9990189be50b4d0912263a3e448c75031711b2c90138895ba4d2a0845895966367d7c87d174224ba174fa59888898f28dcdc3a45d549fc164939c54b21088cdcb73e65620412dd2691d24097517338eaac244f923aa288c8b5228174ca4998e20e6999a453cae3a474cb502912691922499a56225af3d1d27ca5613ea920cfe4dd299094125259e834b99c74bb05)
(k 8 5 14 0x7f9cd34838ff110ba244a09fe4e2656ef90917c88e8b7d35f31b3f8891463a65638a044ad1e518ff111223a8fe998585f2ace9156f912b48a656e7d07ace6661cc813391e23d054c855a252223cfe264476264e489aad2220aab20e42895b8398a6793d4b323682a0d5224498c8430e42a9242b717e419fd0a52499883a991e51ce4266965191e5245fd564e7f1124182bc6c55a368b48adcfaed1d220aed47855a8d1b20c7c8f93a4ed8ba3c47aa4829d22a4ea27b4107327e3ab08bb057c9c64e05f4791d13f35ce5572d2669f92d4fc8bc75324e4a976d0454c908a9a0c7556474992a51f05858833a455a3635cf91d9064e49caacbb3d1f32d1fe3fe7e748591fc28cb2ab7c9f632a5))))))
(br 63
(br 81
(k 7 5 11 0x2040e66f34a0c8f14a2ead45288ea7d020e69f1f2d713f1b2e8808e63a429c6d294fcb420df22dc9f8da525d37a5445869255861cc34a3d4a1da83174529a48896556404590b2734c9f4768698284d0bb1d10b239bc9b83b8b9650220437a55861164312a1d29522cca3e4464f9829ad026f52ab41274faadda828a116e4fa543b63a899486727e779f532dd)
(br 97
(k 7 5 10 0x3e49cca4fa3e41f5deed2c902910779ae022ddea44dba06b2cb7512990ea908ad8889bbbce9768f5094a452777bb48287541532dd2293d15ae940a3c2a4ba3fdf21d25d205220b6752055a3e49915a814292b2522b53f95cdcde22e890ea88ca4aba65ba95)
(br 65
(k 8 5 13 0xdd2443a86e91b95c14ba950953aa3c3a8828696e9d54241482b74b58f5416225d096c6e2682869748e99cbb50a174853752a1a4174dd5bc14a28dd9082ea8b5382c441a4795690aed32a7c20a5d1055b8cd160faa93a4829d31b3785d0a21a4ba8508535a843285550a54e63e46b07d28ba43583e945d36120a1a476945d23b5528547a943883286b3b4fae9288ea0a2a52e83586710b50ccdd2a5085945d27d03eba66e2cee999bb42dd4a44976c205d88b142e854c4ceaed2c8488fa6b09cbb50548975baab)
(k 8 5 14 0x7699499083c14ca1d482a256e12a752a532dd0ba8298a1a45d1376b944408cb05529320fa8f0ea3756e655490c414ca548a0ce456bfc1ad5a81528754c8568757694c992c84fadc224ae996ec4c3e9021fe1fe8b9bc74ba284459227d7688906b0bb1376a64e61a4359072ea644096a1f2245d2a12563dafc2664213785a85d2283571ed7f6152874a3c2fd320d6993e6a6673fc5fc44fa0fa8b2ab4908b74cddda0a54883ea95332b1fe988ff388be8b2eccc860baa9257271054c9cc4489f0d2911de9935848d044cce42728b4893e892ec4dbaab))))
(br 81
(k 8 5 11 0x23a264faa517a17aef52a3c9fa4e7796e88aac52ce9488578b93e15f45ccc20499528e91acfaab858489f44589f244ca835b82051ead14540a7c4f94242c5e90d028310214a830652da46aa264559327d9c9addeed0ab858d71334b5b87796f2908b558f691769110fa338d2b75a8f52640ba94c74d681131828734c87a9118eccd034b4a929444045d0522ab24e94a7dde3d47d5bbb427c80d9cd677a65ba89)
(br 153
(br 85
(k 8 5 12 0x4648c937a0a9a432d44c8f222e2622d7ef517e2dd6a5e91917ab735c040e944cb255859521fe2cc2c22ca61d28b21add6a11eff1ff0b12241a5680add7a8900fa8b48ba490d24748831175790ce6160e94488e2be89898891845d41a2d6e2ce339067d14244cf50f625cbe374481ecb279419d552ed0d611d52ba4fa3c8474ba174fb1108c9192e964faa5459414a42cc444f9a51208b8ea5c7ca720ba6b39a7d02096c6d029f0b0cf4d22682cc44baa10d223659748692e94950a9506c5132458991326baf84497552485494ae4edd)
(br 65
(k 8 5 10 0x3b46292b1b0a920ac58890b236ef76994376222442ecb444b760a2249113942a7dda25445bb44a9d51eb711942d2a9091b768ad484ed1227b11991895909d51ebd0ef8d88b3bd1e15a53521b0a3e020b25b0d22c9526511912a3cea4148297474a0b1b0a6a0b1b2d9cd8aa508f49c9cd7c1c51b44af44aa76f99e8f915fa0c6c7ace47c9db6189862cec3e52962addd224eed1d2892368887ca9682c51d27c931a9891838b78890e0a81)
(k 8 5 13 0x9917b071ec219228f16e4deae83c142545360a889966e20ab709f56bbc91a7e472fdfe534992dc52b5cbd4787796eff0e21331d374476423895fa6af56e8f35c0444477bfdba24448974446024748182ad43e8a92531349e3add5b82152d23bd46ebbc6eadd3223c38a0b0b08f9691d6e815cd68f80add7a892262848f9b8829054cc1c749494ca3c8e3e496a449893948a649b87b8da7dde11ea508e39a7d522a42b87523a4447429a7c6e1943a91d228903a90d2223b216ea3d6eed242416224156e26f051cd4a06b52be44893f291074469615a88a94870540b14629da399054089122420942ed46448888c14bac53d92118a3166f058394944c45a24dd23a9c952ed4c8751fe524ea79071478ffabc9c83c657ab3)))
(br 53
(k 8 5 14 0x21695d5c4087527e16b518a93819bfc1dea523285a65fe29499408feae314272a562d4e36254a58d749e532125227d02b55bc4ca29493b64e2f4b505ea256b3d2fe363fc7a83cc752a7509523b01908c5081628fc80ade26a52321cc56a062623a1451980bfc5251980a3e42bd2261230b238475ff015ba66af230972256a12e44ad427d6a49c38a4e8948c6e26ab0814a89c92a48e36c55289d9ba4f673535b8952944aa044adeaab045b154a48c3b6a71b4f92327a91c6d6e5ba284aa7c3752a3b5575e92703f6296d4a730dd202bdabaa68f15339aae4241445a028f25a2164d82a044064640af41deed8daad2283132569fe3bc8f25701a2847ba519256b70fa9c9da0faa580bbe421572b4647495711f4b908812dbbd22c3)
(br 133
(k 8 5 13 0x3fd530bd948a50ea8fa9ad45f85f9df2176c8c3a69e3fc40a449b9feb5a587d1db212523fe9a3dad56e17a9117c528448fa818e83ea44be6bcdc2442447e751499bbb48effabc4c58cf627c76a441da912431dab96516224b539aac3a875408ff31489908811027b4887f8ea910f63aad57a23aed08ea06963fe2622dda914cacc4a8955b9052544a9d54a3143eadcbd1da8f11244450a958a49c8f225daab908ed1da7aaac5284a672e929f0540b152283)
(br 43
(k 8 5 11 0x11304851f6177b0c568ff5e9322f632b31562b646133237785312b135ba2c55890a6423c8ba2ab448c90ce51e49c7b44d560f691c4d16917789723c77a4404f3d9167d48c4d6eed18655a460b347b0c76aad222ad6a37501202405864055721156b50ed5588f61a45de244488f6ef0913daac298759e891133019090135c3b6c22f48e9189a2d6e8912148895246264dc398599d8fc408e7055280fa8b52c4d56c5)
(k 8 5 15 0xab52c3d9571316a47afc2262ae369715a59859a7e267b09f5ba0c4a5d21e53e2dd1e5ba2816f1d1e4991529fa28949f27d48c4c47afceaed1de37427d6e30ddeed03dbbd56bd48877a5cb35aa245e9232dd6a2ac6513282a3d220de8b09bc8d16419947317a82a3c822ac93c757e0fae92fc2dc5e902efa296c3988355890a0d6e11691938bf1165b08354c849ca45de75768dd09130e6e16b013745ea443297646b70c34c6422ac558650c39baae725d4885d0ab2ea0a916e8ab5a848c4d7aef23a08355c75ba48d7a0bac311ebd106ab48c9d120ba2729140a0c49d3b7482e88174cec4843dc4e6f0545a940ba2854aa9c8506ab6285bbb4598893d8b72cc4894aef45bfc31522264ba8108b4c956bf0ef508ad2d8ab048ced299ca058a20449c8bbbd22ed44ba6b643))))))))
(br 98
(br 73
(br 142
(k 8 5 12 0x112225532124254bd424341a28ab45e5ae916a2d51728a512be4deaf0512982d0cad8a3331d94d2ad21253070ae15367a1c5c9ec16b22a44b65e90bb4516824a4938d31796ba4a892d486530516d8439952205572f82567d5abe69a2242e8f95a83997cf5448e28b26e3e6a29ecad56283215143b4f25ace43c9135abe4ea4f5431d27cd6c9e83a93c5f54cde2e5908a348f99592d242ed169451132d09716e5a818b8488f4ea153212b448653591212ea242a6421ace644d12978289ea544a4f9a28954f6429f1459e85d549cca22244a9444868648a7b051122a2f94a9d4f2525172530503d2f939a89135249594be56b4b)
(k 7 5 9 0x46442ca4f92aa45e5a4e69a7c82d6722fe674d0a9418ab958ab2d6733d88bd45165225f451d32d127a5ca6aa1e488aad271063a521a08f3459cbb4909fe4b495ad44fe529193893cac5a54489ca4a9cb4a09ea576532b122252957f92993d569705))
(br 85
(k 8 5 11 0x13782ccc20aa90e73799cac26e349f23fc5d54c14e999890d0c9ecac3e6665a88990a7cd71d0e22952e5144bbfe6612e6b2b27689f7fcccac88120a8ea24d629b21476662d3987f14213e423fc150761117535ea7c84e4bfa6820eab395367af58887cccc3d5132d1421fd13210e996d54889d25164339768a522c4b86b2044494d3e5149eadf211527f45c4c908fe3e476c8425af5a1c4ea24dc9bc4e7a17caf9171311623cde667307f4f80f67a9f4492b1ea1cd39909ac268f27f50a0e3a59)
(k 8 5 13 0x65508f94156a730750ea59899fc20626226ed0eb111ae89c16a63bc76c86466b2521d48e94b94a0a3389adc166224e5da2273911d1ebe51912aa93a9130d689cf53382a94224818e88103f964bb117a87492b1d7c84b44bd05121d52d03f976c72942c4c8bba4508a93a8752487aa24cb2176876c847c8818eccc226423fd860a12f1033d3ac444a63af923a4b91d50922224216429f244caed24e4a63a25e6616735d0ec3055b854cac74d14d72463992b939ac0e99e9ae0b6107aa9a5f399d24e44e5da0e6518ed7c88a5a4e5db4d359654a83)))
(br 118
(br 65
(k 8 5 12 0x15b15a47cdc909ac27d5a489fc5b8b79989cbbcb7358399a4489bc9f3f9949b877ccc4f9fec61fcb70c2939ca144fe223593797877be45063b61216260ff1d2823cce4272ab49aa642750e9998913f8d61bc51c44ca5142dcbb2f3ad54518a32722dcb66b8887f0d61acb25b8e822ee9429fc8b9d21b5531d1528bce642a513e3591324e4e432a7ebe2b68b979ac4893e935b891294508e9529cc288a13a9841bcdd8bc9c7c9d244672853f8aac5c74a668bc742ad77214f3110249d4a5af88b4455626e24e871d8bc8552f50428a50f6499d6e29f12212993d7513555b8651cc94c9c448ad9b83a54a9f3989fcde4e6f26e0ec748ca9fb1a14fe283451726f0eaa50693fa144283797275a2ab4368fe1266d6ed555305)
(k 8 5 13 0x4f8ea2514a1cd3eef2dc3a54a5b95c99945486464756e6b13e375520893dc7450a7c8294aad899fca2952224ae15d1e27c1d53e51672ef3589f13e459d66625a939743760a8926ea28a92848945c7435a4e17d5249ca2aa4a65ea7e263bc779ac3691211c5f3accc2e85d3e817cea996e9fce6ab152152e94b91e23c1d63a48adcae1233f3fb0c6e8de0fa4f3588b5b86b778894f86b23c51652ef14a828dd309fd5aa320a28a752443a88548c9cfa0f26ec751e50442b743090a2151f055689913217d227d13223e8a8505f1eb5d4482260a91aa9212432928a1e6ba44d3eb98e8dd0dd51642ab23aa9a3c97ae672755b90510a0bf390aac15294e6bab92ab1d3aa2452a3c3782e60a533aab55293))
(k 8 5 11 0x1274abe427d277c87d15a5bd2e3ab52421525b0a99fcf65649c93cb53e0e6388711748354d9c23ce6485133e4ea174b71f2714fd2e3a23c8512a89add6a2142b9721be4e44c4668a93de50a7f12a2d85da586d4acbdde50aa92aa28aa99595115242d167e4fd2725a6f2ab4b2e94b1028523a3dd4493cb429952938ff429532bf67a5d153e7156c144a95a4e4ea2264c56a755b8a2cac0e2a9a28712a5132eab41c4da1c49712a73a289716e6d296950af92cdaa990c760add)))))))
(br 97
(br 108
(br 147
(br 118
(br 96
(k 8 5 10 0x24c1bcee1de96911564f93b27c478ef37488a327c3ba44fedd0aa8791244c1075185c143767e19caa9ad064dc86d54ee5548af4978915181bcab39a2874aaa911de2a25c4b92f94a45ca7d2724dd0620d3e2449e9d23ba3c20b378592106d90ca4d6832a88f1567c9dc3b89f37a0cfea510611e858acce1fc82a3cae4b835a263751e912849e1ba3395425dfaa120a415564092e834f88347ca089723c4dcca912260ae5041a948982d5490ce4ee75)
(br 116
(k 7 5 11 0x971028f129438fd0db0b3489aa24aa9520a4a519b3a76a51053fc3688aa0d4a23ea53fca67e4a4455126f26a9fa7615ece6922a4ba048c9293b93f9da96aa910519bc4bcd4a693b378979aa0d2a14d46e321de53672533b52ce494841aa60a5e9052831b4dcb3a247ea5d2a253052424a41bc6929c7e0a20c4a9062548394d7633672854a9f)
(br 126
(k 7 5 12 0x1bc87a5d06910873e82192e7d12e773aaa443c728ea7d8990f41a7427d454391b8290f4e90f27d133aa844f9152274548a8c4f4828973aa7d4223767233134eb2c879ca2c4e527a91658588db0b1629e8b182cfd068f1558f8975e91f23c47a5d5647c3791f489b63695)
(k 8 5 12 0x43c150f46c9f89d0ab8da553ea322a1154ab7490a6a282493fa244a90544dc53e4150d72b2c3b87712a9f51905052decea770a53aa7d9624c1dd4a2cf1f4a8ba9114a8f81a4dea551a7e32086c152f3acfc3754a0df1b4aa8c438374c2753b90521add4fb2cff4d25e4ec75162a51069585821dbb2f2942450e40a54b12a89f9ba3e66a952c636435450750d68186d9c3590e3753e0d67d1ba9f3acbc72844aae772109f2060e9091b8ca541953a1b52ab11550d7074aa428587546e32a56587d102891966ea944487caac55c6d294a92952a7c4494a6e88cc6d294a90d2ea454739))))
(br 110
(br 130
(br 63
(k 8 5 12 0x13e5d11eb10e5588609fee50cb7fa7cba25265bfd172527e89f65d6427d967e9f49487f91e43cfe87093aa543f51e27a13ee5a89744792a174aabfe2a7560a441563bd05ca23741958e509f4ae6eb0d04869293a92eb24a50125223d299f8fdac9d66a0e69526a0513ea7c32e3f67a092f12f3ea7e524907d26a958092f728e59f90d4fd4447839d653e257552185b0da72d444fca44fc567e757fa6417566405460eb01282949dc3b9012dd153228c2da665ea5)
(k 8 5 13 0x10d244a09418dcac7f90d72b2cb7aa2435ca8f04acbaa5448a1156a8975220eaa1106a5142242a544dbd9614614b018d95c2c480c5d9650555839ad1f6112b4183cbfc570ca396ae809bd2a13e69282a285d9ed651223d450ab4fc729767b512de46d663fc3b9be6f4148b044788f3e8a11429123c8ad14d62ac55dac256918d8d66fb78a12369584bf423c3a8d223d7a8906d9e8e594a64948ff25ce616cea0cb7fd0ca1cdd3e9517a28c47cecf99ea447f87728eae17494bfdca7e86f27b018de0cae1d4691074faf447ac49aa1a1f68a1f497b9652991079593f183010a5bfc879792948c5748effa18ff83a7ea2951358092f4248f3e67a2ac48d32305cb3f13260a0e9fa8a44d625c588659a47e9f52a4d5294cb9465a3701095609fa3fe0e9f12b17a6f3fd599e91b9aa463e71))
(br 124
(k 6 5 9 0x4d4255293b84ca442ad235b91c4c2c66b0d0739a9350eea526a51602953f8b14790122691d142c46f2a92b350913b9124a5013fa95471b13b5289cd668a13ab113ea6a547f895acd14e307)
(k 8 5 13 0x254328fd394ea4a52a992f4272b17e92a1d50d21a0ea5547ac5ca5d16212a732367728a729c5322ae9ea642db2cd616212ac194954808b128729729c6b7232722747121eb16581a4ea8dd05fa254b9a768f11e6b079a28489d4f1516b2391661ae1e16c97c4cea4a4ab89dd1557658871ae5f01269c44488f3a92946d2a7f4ccd48089526b5728a5866b016590101d43cd60ee6b25602993fa945562a809154360e0ea58cd443673296584552abd6084aa94b109513b0d58b2c50eaa8ab0487846c3a96d2b410f297cd602394729741dcea97ac61a4a40e69fa59d62a993f872943aaa543a87914b4fcbe0226b0f09cd35ca751761a9911b4d60213e3a9ae1abd10f39652565359cac4e2ff)))
(br 114
(br 130
(k 8 5 13 0x10d23c34923869132e848e023390cdaab044e7f61968aaca61a6515925d3227a8acdc7fa2a993e83e91e9726e5665a6d15d94c54a0ab2a29417fd352a5140db413fd34b5a7a2241f4a69522e837f91f29a95117a6a0ce76704494c2ea0ce73b52ba41de6e1d45dac90926f0b91886c8ce91374a9755229aab2161fe9b594d49ac8d3223ea906d3a82aa2e754791744aac5493e29b370e73b85a0d4acb0aad056108fb7a5d560cb399d4a0a641bd1f9d91f3aa568afd0933486923c224e6654c8771061a46f3bd2d223f4aea24369197ea44ea2b2399bca6bfc7ea643fc3fcde6da69fa754a85306d3a91c970ea8f156534ea7703fcdcba42cab37a0d4ac1)
(k 8 5 12 0x1151d3371d253495609412bac13aca43684a52a6d74ac425f0d9492f9a9352725665e8aca65a4bd153f68212d9aa2444a6a27f2f40a3c44858c8cda7755a643b92f0fa956593b7489495d3eb044a6424858274a0c32e424065eaba0889b044be770196a944e8fda284bc34466469d3042552e29a95748e90aa38a969560a06522a4949b4659154aaac1f5522a48ac044a4da9555d0424d359488722a45552cb1fa95a0995321324a89720d61a0bf494ba5621969d1634d50cab94d3fcf44a8a965c5427aa96592b0113d65cb43a6531952c5c9e84ba9b5590897162658689929b09748254a6a66521f54b5513212e95a694d8ad0582ff))
(br 116
(br 130
(k 8 5 11 0x2ee2f4a58490b50cdca085754a8f10b0df454a89b8fa3d529ce7642c53616a5508a910b34a5424ece0ff374a676a50935152afd052c2ce61150b44af6aa830de4acfd328419b5fe46cff21c8f9430ff3bc1d55a886d2565d9d9a52a1063fcdc5087f7f84186f1dcde7a5d2525086f419b54a9105d54838849418faff44814ece6f2247f87fd0ca632cff8fa5c7f912991596089abf41434124cb63620c5460e41d75fe5d4a8b325c389357f8499c45166a4927a9abfe6e8923e419fe252ff839454258215d2e955e88311b4ee6e7f10644af4418509dd2a47c399433d8d88fcdc24a0ca17f97439873249064dd4d4f53b95847cff452da11b1ce3f37a2d9ca1b89f54a9f)
(k 7 5 10 0xaeca4aa83ecade34d13e4d656a112ba685550c5c4d62efd22a1071725652129205064a66a4f62f671e251a529a94d8bced4ac51269a8894ecfd859094d43f693170277699bc266b0b958a50e251a37350838dcac2952914af19ac2c419214481e612891e2a59abfd3ebd))
(k 8 5 11 0x25cf91462b71b12f2f25e39c2d321471b7ccd44beaa10f21e715fa64979abf4949fa1f49d07d8a88986a0f2b07d4493b3951b1452d15599f24bc4862a432164bcf9969c60e45413f3b83c2c31636f9519234d423c675992f23d2e9109780a2623e5e45546810752ce6a506262ab0797c2dfa3fc8b835a7c83cacab451137e88746c80a3c839acab1504b9a4a7d660213bacc06b656e3697cd532bd10197a2a2032f07797cd47fa27154c84065f0b4d4958894ee2e1fc772266ac51137cc5546a5)))))
(br 139
(br 126
(br 154
(k 8 5 12 0x24d5345132549ec9f9562c51e9728a328b32a443e9221e56e1b515892b20c7140a5dea166911235b0f597a05e29d14329ebf0918aa8ec61952f126bfab8406b225e5e8125e4fa469253ca322a2457e2feaf01ad92b74af4978739ca1e1e279488871c487922b347945145809ca3d4926b3b8ab25c82939898f144dea4e443cf5b2ab6f1aca6447a3623e72b13a8404f13c8f14e4a29ad3d47a647aac53add097488abd9d136e90f7a895a5c27e9f4cb768a3d48ab763695)
(br 156
(k 7 5 11 0x47c72895a4e5e55d45899155152a1acb2cb523158872547512a933f8565ca7515648e8a95a6b74156994ac44049dbd069521a4469f156e8a0a9b6f12a25646551ba254da205233a84acb52311edd2ad65cab1)
(k 8 5 13 0x11f1ba4a9ca788e554cb41bb0d9789529ee50e543dba2a52a991e287af65a4b080a82dd4c8dd12ae55884049ed05ba99089a44b2bd12a2548372ac4d6202dd1158092d72d043b845522a380af455e5ab1ad8dd264bd1baab27a5897a9d8fc8c2c458a745053aa9728b1162dd2a45fab2f1058b94a94e88acac91838b1656bd7890c6e8759d8dda293d2b2bd809ceae292a68f53c6a22f5053acac255ba5ec0636931ea728ada5c80bc439495968e98ae34861ca4bcb474c563e1ac4e9ca5f404749547a9ca4ade280a2a43a083bcbc39a1e4b4a325687cbeee4322614da8a82c55165e5925ae95e89529aa091587bd44184acb52ee558a044ad321333d8a91b27b15202879011fe9a21e9796e152b11)))
(br 110
(k 8 5 14 0x874f5111cb2920272c84909e22c5119c95c2f642485292644da592925707788e50754c99e726b067ab89d41a764053923c9c91e673aa4c21f019c83ca4ca29ade2254aba976d1299cc841a52e254d70f8890f12172901ab83aa561e97202265ca274d74b4e5964e55b0b1949459ca4e373514a14495a248a8da4561e7285d4f8438ba514489f4acdc43e2a4e4f1b39ad321744c89944890c14992722462a754acdc4860a256228360911222b113a0f2829446b4c9b490890c049ec3e9614b010bb119c84861f112462a954781ad4a8920a1cca54a61e163159c8b1295010554a89ba554b0f88a3c8790f4367221c9f1dde20ff2da943fe1e4c53f3f888958da666a7f)
(br 114
(k 8 5 13 0x2470d1ea91a74c1074c547f12f1960871122c14e425ec18ccf41fc7b4d4a939051464e2cb4e89117e1458c9c5969d9aa041fcd23a83b9d5224dc0e71f4bb2d522ad2f18252e8697cf422a913fd3448d96465154b5d2690e2659d52b05024cfe126a996a55d2b110d9c8774089d9a9351dc4351e23cab390db153f963255524d46084aa4d358a8e44d486ca67e48ce648e72712529c905086359de1a0d6779183ec14e98aaa4ca3fc91d6c58a4c1ea654ecd4276465bcb13b882c7cff3eaa52e992725852f233390e6264ee39858770734492d3bb2c4550544ba5522425d0ba8f06b8583a5eb154790c9c880adb395193722a9fcf5d3353f87d0fa4ab2c3fcfae94b882a72a907d4547390a0b0b0921fe322972d85b048292120b351b69a156a94642ae433b9eba506a5)
(br 122
(k 8 5 12 0x62a5c97aa45367a1428174c549787d74bc49a84e964599e3353f87d0fb0554c6c255f252a2a2a4adcd532204791e254a64265e22541453b217f9c60e45485cb43fa95820a12062a7d18a8f9022566b2d74d8c264fa5350da5883c353d1822858b4d8a8abc2ca893511e834a88162ba43168a284f92c4a4a96ea3c69a1830b20eaf07968f91463db14828f194a6a4dd074547c937449e4836292d20b0d1d2415066754a4c8684ebe47518274a95060989e546f92c91507d499644a89524cbe835884fa944f52b3120a14a83a592d78d366a7f8dcac0f73529552274f11e3313f92d8583e52a21b4b5882566ab126aa59e9354c9fe3612f3512a52932a913a55d3796c2d9622a7f42d830f)
(k 8 5 13 0x14d2c71b2363f9352a469489072373595cb413e73256a99e8a106750ce54d13b12b44a76ab9eaa41967213539cf50620c9eaae767f8aa9420b494e62a272256c627cbe1e44a94aab9dc569a4148acad399e92b22a2ad12195222ac4890737959a495a6a4a8974e5351ed228196b1446e6a4d44b855d6512c596862cf4accd4a68a59514bd658a52e332d95af48782cd222fc87cbe62999a83e9353fa8c95895d34fae9528e91214be5a4a52b8a899087a026547a9495ba66a24229657073a4ab0b07fa454314696cae8a2568787543e36749ec4984ccadd2b39a9c57a56c97848a56bd969c483841ce29311bb18f3234891b2372b1592ece5f209f3ea4c26a5b9c89ccd53e89096a26761dcca9152a8c08152cad7a25207f419233b52d362a1121ed228196ba58af1)))))
(br 131
(br 130
(k 8 5 12 0x4a4609bb2106ed4e424543b4fd37aa636932527ea430b10e7f843676859bc9d8ff4a67e954ddda3f5ba254dd1298588c982ed32cec4bddafd065378717fa3f1baaa449190d9d9154b496c36164b5153fe3e1532104cca62a1c526ff9f8224dea912a730c58a871246fd14aa937a4e369f13747e5a3f49b8a54fe92294c594cee2a31450ece938d886ac49bb141c4fa1c49986aa454a6e21662d661b2d18a07137a4d531b7a84a9cc752531b276a0bf5bb2b)
(br 118
(k 8 5 13 0x48a3dd31508acfc8aa3d622b3634884ebd55913f78d8d3f2d16227e87282f54e8831e259ced4a454ea2633713f32a5b154ace474891ab90d0a597bc67e43c911065ec549792f25ecb4e9d42a68f5889111b37a7d464a4455271b74a947f89dc7ea6968a9a46ae87898d4c37a4e3695238b12449c89143e5e3aa743b8a33a5224793941a948792d2a641ba62a21e72952ac6420d7a106bd27e13ece874e89d23f392464ed229c9968a14287083588206a6e948cec5251e24662bd8a8a2942bf21f2f3a84e4eb1f27610f9dc7d2e47c4f9ce62245318a92345673531271b4abf448c4ecbcea4edd24bd2917c9491b748f558a0cf6a9)
(k 8 5 13 0x1f30d0e23a8accac28e57457cb14484c57f89f838a3d3f95afcb0cbc3a9332185af424361859292573b629554dc4cc2c4f86f95a8e2aa52ba25e32163ada7d8a08f0674f89f9f9f6524dc40cfc9bcee9aa513baa865548175029f62c462a3c5fae902c53a274952c5271b9490d0f12724ac6c9c8654cd153a264979d61b29549210ea9b83a9c53f296281c672bf10ea37c8295d21d52b3912d918949fe74ce63e9f13214329265d24b42927d94c55623fca6ca52b2b078d362a14b5914d4ad628396d5c2669a2763e09996d0462d362a1032d14674d8c5362b2b1d24b6b223ccb0de950dae90dea352ce6533f85bd484839ac425e129594843cd695889fadd)))
(br 135
(br 67
(k 6 5 9 0x152f53942562a3c56625c9dc7c598b38585091f498fd8425e5ef176bf48a82b33747c2d064a88f13a7f0ae8f84aa64ff3512a23e974ebf5bb11)
(k 8 5 16 0x1f223ce35325e3b4f9a98f944532959ac7c9da25ef5484911fa88a755623c375224ebe42053a4848dcd4c1cbd66ed3a9410f3353749abe48ac45327f0ab3f85867e76ce495bc51e39422582ed182bd1ca9990c2c3e5e262894a7c94b0458d3e4ad292ba641bb2912b3565982f909f8894fcd533111661569f54582ed0476e9824a42562a455296ea646eb053e2aa13f394ab74254ab9cbd43c49565cd4c57c8952654388841aa2c176e0cfe3d432d3e1cce33531423e22222cb4f91e3e0b3329fc6f0ed608e525af54c99c4f84cbd4ed979e439896b04cb4f82ae5a76ce4ae951154cac6173709588894a54254d3119a98a11eb1265fa0ea9531452454eb28f12b3b7ebb47e856532fd6ec463e97))
(br 127
(br 155
(k 8 5 11 0x44c3fa16c1085ca54a21a4a6267f13e2ad1f0b60850485d352b010ba58c353339196749291d3353152e47c6e9ca47d8a9720273ab91f0e23052b2912947ce2970c588cac6e90b3163e3965277a5c2452e5e285d20ea4cb750189bc4988cb55d824049d1e2a513a5e888a752e719a92b3c476ba44e94a43672cb5485557a8912f4f93541a955162c849f86eca44a8954fcd43aa26abc2c13f297aaa5965054b1658284fb752b292964fc2d8315)
(br 75
(k 7 5 10 0x41ba41f5d31f08f9f44e5ea16d0d729dd114c84abb499415d2a902247d8fa7d2b12144d45d2c51ba7887d12a692c6fa09fc14dab120ac11ba1270548490ba5ca99a88c57c8a188fcd53af509e484b6e50ee9c9e2dd1ca6eb04ea71)
(br 59
(k 8 5 13 0x9ab2e47210e59093d111449ee3f4b14b84ac61e32faa90543448626e91223fb05cb3f0a57487f182732a60a1cca90fb290cb52cd5ea07f52952e9305da41460af4315e223ee95ecd4254c52f512142e952cf4828bd789356ea46c60fa9ab2c3a5da95076a94953fa0c1db294d6962f4ed375e291aa897b76031b0992a44492954a94536364fa55ea25452b044be1a25f0d32a65ca24474a0c55519535d295768589d4c11014a92f72a644a8953a8671e2754c84ac046738cd5bb391d2216e94a82f632f119660c54255da1c5ba232c15e876d34349fc375827582d5522294bd1159ab76021f2454749fca952bd41193aa3c91658a59d52aed1119ab76724c447a0b1f4843fb05ca115a6bd48ab7444c899f5ea25e7f6e99c1c5ba2f49ab75f29117a0738da6a7f6ec04329356e94d1fca924b953357)
(k 7 5 10 0x12346c9ac04275db390e59189314c609326b978dd1071b11b4cc8e6a2a5114667367121455ca4bc89a6422299978ee7353017b3590a32f1aa854c8d21729114667225e4be1614acb41d548ab943b535908ed4451997ce51f3f))))
(br 143
(br 75
(k 7 5 10 0xf53944159688b747aa74658e5748cb3a5113b66aa907d42452a460a294a2869529f5ca122e90754fb2c74aa5db19097a7c2544a4a67d4fc45d2c51ca3d92f445661d6a6464464eb392628cb9480c442a67147c14864045fa0a75399110a9b2dda196ed4e96ca987b0e589a74ab918cb13b1ed4576a74abb38ae7efd)
(br 67
(k 8 5 12 0x4f8e5415334b13f13a734566a4649aa642cc89cfebb0b7284852daec2c3993f85cdc52e5a1129572925dacb0a9828ed8a876c542a60a152ed8ad8d3e26a891378a915ab8256ba650ca9aa3e7f0572ba40c58a862c56c68922aed22add4fc442527d72828e7e27d33377a8dd7ca222cc32ec2564f59bc2c3a92b1909574aa5db392024f95942c5092b45ae8132dd28a7e2a3a455a027b548e544451623391663daa6ce2ac27c9155ce43d8e955aa419755a289f558444a29f8a89112aed0f69d54dde7e2743d850bb5667520a2cdda2ceba911da559234062a5644abb67215228533231662c33f91ce6fe431da3a89f8ed50a44758a8911da9d54d8c142b33a9ceaefd)
(k 8 5 12 0x53447bf4dd12a60bb42860a26b1b2c61bce3056e8fd3744ace5da911faa2c0441501328a520aeda2b9426add8d8e54658212d4ac6c2a54a910b5cfe52e5748c11ba629399ac6df23a455aa414aa34ac65da25e9a9da6ea7e223a4e5244728ab54a72ed1394c93f117ed9c8daa627dea2543a53f5982882aa68acb501088a36809e4e6719a84f85b11ee9728f50a37ab96733f8589f27e4fa8d8a23c399dae50fa9c862c5622424ed3149da581f5d2a98d851911749448d893051ea791114eb74fe9f2384fbd44faa7052ba25ee522a9f96911808e91014a97a7338cd47a861968610c284ba5ca3b496a26e59cc2c46d1220a1865e9f2e8a53942e9ca890a574a4546c513e729052ac992441960ae574aa4ef37)))
(k 7 5 10 0x9117a890fe91aa51115226288a7672ed1113d6722544abb5ca4d5118d8f1222395da7f2462e88dcd552889397699eae7722208174a443a552274fd76b967e3c43b4e954b95390ed444861fd675733a1c1e275252e58c901888788f1abbf48891174b14829c52697)))))))
(br 114
(br 139
(br 88
(br 126
(k 8 5 11 0x23c41a148f95980ce44e8ab54e735710620d0220c25532ab10681ac8852743ba8d9224c47a6a1d4c5acaac4e93949a0cf73f07acfd060ea99254204ea8f5592d13a39c844e8e6264a996d0470873b7ce6a64fd513252d2a29fd061b2323e87890a3ede5852112a43533019385b8aa535619edb40ea995589980d6672dd16e2deb62a2714989555854a0c908e19c939536aa1c301a0c8c6ecd53a4d50107b3910a5bba502204a8a9e1d56e3a45740dbc16e754c9d35b12a4e5030111d274f639c7d1e97)
(br 116
(k 7 5 12 0x26e14b614dcff150b7277374a62a6d0a352a4e26e20cab4dcff152e9370b7325034d14a286737fc14db3d040adcda1b444e529b9954654eae1026d47e6253c6489532adc6486048f2de6ec99ca8c5593964d5e2a1249ebfc3bcff2993c744bc97a5c94c9d021243fa3c518ff29498419fc174833fa5f3703d51ca451842a8c7ac59a89511f4a88336a5c3f92e8f11e2e88a97445653399b9956f2d)
(br 91
(k 8 5 12 0xc98a97494992811928f1929390f9885d12e998ac744c4989fe1e21f4b0a51ddfe5b93c344b83fa653707f4cca52a24c94929309ac40682948c28a9fd1edd10a20b2db4894cb494c8496da54a26f0f08386c9e6243c96ca4948a596a1f0d12ea59292665a23a7f25321938939ae1e8f6ecbc8684ba3c93c353222a811378aa8d92146596431d25b592964ba3e25d658e8f58a8b7c7c9ad3e5b63019515a79fe5b2794d34115a5a1486929409b5264b44091d8597c249b52a05f85924204ff153293592985a554a12b1f484165062563e6d4b88123a86a4c8f6490126e94cb4989470d1461652e26ea38a91f98c74ca25c772024551d23a49aba543aa030d13223f1d287370752663b294a9948084a51f979d494a3e41a564229464c742c8a540463590b2553fa3dbb39)
(k 7 5 12 0x2da167711e95a4c558934b91d6e8b61bb0f9bcd48790f6492943c94a434d27486a52478ee2247796a1e65429231de8e8acc2e5a892741b65ac50fe275154282158a4551d8597c42e3b1f9b8770d6c5898a518b1d38b24b08c94c66e535de1034d8088ab241926d9fd6531869294dc62b24409267b1327796d9bc54899df318e99672a3))))
(br 78
(br 126
(k 6 5 8 0x4651f4bc7412a970a09d67b2354b8480a3a4066a48d3526add5693f27226b3997b749747a642c3219387347e7210aa32329cc7e464e5bac9)
(br 101
(k 8 5 13 0x224a689770c043da3a1c228aefa6ce60247c8fa5e337d28a4889193848c9d0228d212a49cca42464e77d35322435723f3970c8c4e68206e6b07b35cfe5217f3914515cd648ca64e05f94912732529ca0e165a490a64484d6514a58dd061cd7f2977821e6b3d842c54a3290d62157f415487b123270f6a94bc24f2f94d6c2a4852af392425d41c2c3991e4bc7e32a50714c8bf549291471d21e4e5464e4a3a0c0477c547a1531521e8a9ea3d6d3290a2d3489c8e028e877a8e2a9925247e5ee13289c933011278987b90ca5ba2730b2b6243578fd144b8f7298ccd41f6423758327919328a31c321146476435b10e44885549aee62731929a9daae2726b70c863e0e683264a0c343591e4853908590a4e5d41a9444e6a4ed3524f5b9e9278ea26161cc2ea0c41aa62ac9)
(k 8 5 14 0x1131eb3721a6ec046ea431f2729f90b12e439097c4087f648dd439ac4acce3c4c9202e1438c9374713846e9c28735a244dc789ad924e46525ce247c97112c970a3c465299f8648c947cfc9e4a48119452a42c94289a935102f5476964769a894c446490a24be479198091923b0f94a95e24543bc9fa42ab8acd438c8c77a8a8e94591a24899232acd623a89203230d6ef0ae359fd7e813848c9239aa520fa5f858890739a93544840cd4d67f559291418cc0409257409fd7ea511e23ac589847c2c47d0c8ec7e6ec99ca8c988f628a465315168697ca5064a4911de2526d1ee2626a7b979942447f808918ab75324641ee33394bc91a0dc2ad)))
(br 98
(k 8 5 12 0x650ca7747c25e9a950954b9fb1d1064e49c91f8ca5d2a2448a8429b4369e34549897a9a6d48ca55a12a977e86d0da4b93e910974a894cb52225a8912297ad89512a7f2524fa462b1d0f14f91525eae1ec9748cd5d28112197a3249d399190d5187b090a4e4e23e5b28e732356b84498e9242435fa434e921afd9f8349074d3a62a6d4883fd23211569bc543488f9eb29499212ed3493a721f642499231d10a435e2087949b5d25350d4748aa9a4563a1963f379ca8d12c9)
(br 68
(br 116
(k 8 5 13 0x2493d93a947a896d2c91939b49e89196bbc648839d855d561acb67d06d1f532930b64a9823684c9f46d2fa044dec6a587d7883ebc44f4aaab51a95de1565d083245e255a95520be23c1aeaeef55a644aa0453557779579a82e357535e29bcd676a517e276779b855c9b352f84ee6aa541b24ff150a6cdd924a52d4e4329150a39fcdd927f9a8bec74499579acb44a52b39296a6a72c9778a53fd531f24e90890ab63d6965f948f522b5b0a3398f547d2e6e14a81418915646491582d5c5862a9c87f5667ea5558a5cec55c144566e0fe9caac4d4fe4ee42f15297440905419b69a2529a93b3240fb5b78cd64225672a32728f2772719245464ce4272c9becd55614a14b1505f3ec86b73578d5c3284f4cf5b6483ba8c32547399b9354e45188326a5fada95e20ca7147d2e3b0b)
(br 101
(k 8 5 11 0x3843bc8f9cd5c54a63052b6ab848a3dde55dc32106d48c70a042a556a5219059a86d15736bbe9a294076675290e716ec0413590aaeae0baab4883264f5b8e927273570ca91a688ea5456c9ca1d333513f9490f9bd649487342a0c294ae358e62466aab96c2c56ca5b08a5243439484c9922666aab4a464a7b3916139a6a96a6e48652398594d11db08a3121939cd57351574b6624c6d22fc90a6652a5779290a5879cc9e85d48aad5315)
(k 8 5 12 0x14b09532c9c2a878c36b61b47fa68a5055cd6721aca5789fdbb0126a4b49770c7c35905435924e54d10f2ea6e1b51f2d32890a944b5e255d5cee0a6ca50d3c4d66543c2c1ea6585a02255c24a49490f9eb24649950a13552c044b54d4c92d0e54b0b7889688ab261a5523e899deb28ef9a9f4558ef3290b0ca96bbe2b1d0a29b6524551f8ea54404e24066a55c8ea1a9db242f8552c9019aaae16a59ca8c518ab3f83ab7440cbc91836aac4799502a39484ac9c55c2c85a642c35785946f122a93b763a474dd1ff1f1570b1fe3bc97aa63f3112248454a4e8a08f1fdbb21acc060ac1)))
(br 73
(br 148
(k 8 5 13 0x1d217d6e8a91547a6425d0ea9027de244c8ed36727151883143282f1ad839c74859b69a7174a944b96e478e915974a272d41b0452838a94d6454ca3051506d3c4e2a5384389155b91942d4a70cb506ad0b7408712a54a28c53dea28e3ab72a62a950735686091f1d4aa6a11e13932939479b4d69910ead132515fe22b6911d9c9b4ca955bb7474982304ea2548f5b89712eb73061a17e12a7552cbd153063a454369955a25c4094a454709b41b4924aa9506ad12e144855488ac847090e6d5694b10a6d4aadc5b86d4ab06ca304991d253d1e2b6bdd3d6f4d183390a7a1d6e2ce83255825294ba2cbe5b2729e50eca152834a8f13d43a8a99ea4e4c541b290b2a5279683297ea37acbeb612b431154a9fdbb3f)
(k 8 5 13 0x47ba4bf14a3b17e4e4765b2b6a32732b12a358dd4788f1927fadce1908c144c8eb76734b1461ed021ba714785fa8c5fa04215fa9ca3cff3f0754c9822733d47483528a3272ad0ea32a641a60ac10ad23d06a58690d1d27d0ce2f96c8c869135d2830e92ae295d31d41b05e30b1821c54a15932a644c8e2a512e81a28b71211ac954c87552ce5fe03fce532dd0dda68a352ab5e2146f10f141b044d6867885b25486cbd3226aa6a647f8ff3986d28ccea59c9c4e118256aa6962649095a4d4f19c9fb2312a2449512b3b56a9421a8382b064f0103eba5e20a578ba42b6720a59abc5d2397786eb04478992554628c2563a8112affabce4329062b42fcb65d2772778ba4fe12a788954d502e92961ba5d243397fa1a3c52752d5a3bc47672dd1fd1e1fc81272ff4aa647a9396e922c95b885304e912282ab441a555315))
(br 128
(br 63
(k 7 5 10 0xcaad1522b4ab4cc544a87faad3215b1549e0ac10fa2b60a0da6b2542567223d37a1bfc828d61ac714a9414e4f12dadc7f873ac8877888f2c67d55cd532dd106204a32428acd478899243293c55adda18265baf115a6e93554c3c5f8f19a8994a5bb279787345478d5c78a2a99a69150faa32fd1f29b350ad4a81ccb6954cb7672a5)
(br 58
(k 8 5 12 0x4842442d9ae1aa51234d122dd29a25c24653273881b51e6b23e1b51ebf9c88aa470d21687aac8c86d82a5cdd4c8ab21625ce73d1565fa0a91c3552cb091408264d6ff2168f14a14a5b9c92f3d3e88f21c52a2a23e1f61868479ac23c9287a64a69fe50d0f9ba55bab712a43c4a944a5c66520db278289912b296e8991329512224a72710996eade9ac109723e95708359ec9727289b74608814bd14a6891ce5ba2b7459aaad32fd)
(k 8 5 12 0x71569a456aa42a5fa2b672e109ac9c8fce6468a87ec9d394552a810fd328ad135ab9fa12a89c7e72652725954d4d49ac9dfaab918ad16e53456cd6963fe0a651393e952ab8a891ce44896c9390d9183e923459abf44a8651e3454394125f2925f393eaddba99091938e224e77aad322ad52244265ba8fab84786e6e9c4204e66ea649493b4c8348dd064a4949c5baad1062643b8ec78a04b6b7a185586ea3e1e6121a375328c9411569194c9c568514b69986bc455aa65e073a5ca44cbc436bbc8a84aca4c2b7a68b715a951022a53216e4cb752a5b12a2aa8c938ab859b672a5)))
(br 133
(br 58
(k 7 5 11 0x23c65a54489022ac55cbccb013c3a672f9968f64a64414915489bb24651f417d928f4c9392723d69b294a9270919a96147d5d392ae54c1597151e2398fd4a84a9cd963f4ab47895204174be4784791d2fca52ab741b04978b73587723c3988a9451ecb6481751e4311ec10aa978d6254e6cb558359212fadc4d4b6cb18226eb7a5a544a895658952ae369ac8a86990860966725f5ba3d06a5)
(k 8 5 13 0x6b20c95137a09023f50d0e19ec1592991053a55202cc75926d05964a3c3bc3c478974bee95596e7d4c8835685d0ca40a152b151324a842c15060d2832589523c1528582a0d6e1568f40b042fa422527d244860d69923a4ecfae99a82ba6428ce73b10d1d3294c9f44563a0d28acfc9bc3e7a2731d0e687cf4a28f6483a486671ac24e739d851cee6a77244204d63c4e9127948b2902e98ad84863a46b2048abbe6a8f5589f0e6479c40965bca5e24784a5d28fb188f39a14788e90baab488789a4c92c617e7e3d6aee947cd506a5))
(k 8 5 13 0x1291ba990ca264c99089920a41cd44cb74952d84ccdc95518a32645190247922c9a6adc484591f55616f056e8988ababc155250c266c2a394b041bab9c7452a3b4dab97e254a532455a66422045914a4d4fa991320cc811951f23e6ec951ce4548d217c55c338d32d0f4beab4c848a3c50e0a655b8286739b87a97d1e6d245924d43266b3d1b44d4caad408691462569483d9aaacfa9929a9e87d1e2692066a8f26a9386926a8f41adc1f45f091ada0e6a0fa41d6d5650e6f3b5284099442ca52ae9))))))))
(br 147
(br 91
(br 88
(k 7 5 11 0x21c6b1150feff4a86ebfcd62044b905a5c34989baff4190b10b42a94415093a8a614e3e9747cac4154a106811d21fca26e8e93699442672194dd0da6e91d54ce4ea1daa93a60aff1ba3764209aa51fe3a4ca6d376f7294a9151154a9b422aff368ca5644a6b31d2db753277)
(br 74
(k 8 5 13 0x12b0a254994329031d0dd50e0b01102051549830532c2c549ba908991960a02db753305808834043793f1541482a3a65859d422ae98eb1422a6932bb425d8a095a651f0580d148a9da1daa5115769a48a88aab269769469a1214554d3488a9955341202dd3a91522b1d08ad0602dd4c8548b62653f150ea09f2db75330122aed82bfc296de5052d9c90ba690142d0241882c2d1d329ba2b43fcdd492942490b528aa84a042b6424162a454713a54a3a474a9475609151d238a9420e16c1409bc298538fa5c43d5a3b4215db1f4b89113305609944852f0fe1dc7f21e752dbfe02dd4f9391b4a52021a4a6a44e95287f608534b95c4b9fe24e3a8114d7689391891609942426ba181d6127f7fb76cf29)
(k 8 5 13 0x6b11e27d0621b392cbb486c1440a2a48d8a6e9290b64153f23257154992b1fa8ac04233058aa0cdd47ab410a7f8a887a15821c5150ff8287f8a87560a0d2620c3fdda7d4baa410e690cec9a69d21964f23c4359222b2b41a4c858389dc9e0e921ceec98ab14214214ef3164bb4da1d47092b3a506c54b8404ea7707547a5c748ed25275829943b840cad268360a443f515304ca10e650b65160a7d6e8609943696c3f5821fa8f4b85b03b96cfb056ec04ea0913b9290da8f64c543e8750b67d82847c75058ab74fe4ac959c44b82dc8d1532c0526991213b86b378e923d061d24882e9c532771bc1a4b6074ca4929fada0c2e8489dcde15b2da7d06758588f106a0a7c3f8719783ba64b62048f41bfc4847f2468625c99132a97f891286a912e998692b47c1602075869dc97024a14fe830491f4694f9addaa5)))
(br 116
(br 148
(k 8 5 12 0x1fc2b90b5986b40a44134fe2447f5648aa4d2b2d09744915276b312e81489452f74d304ad8b14b88ca058367162408c1485273b4ac744ec863152e56c899bc15dde930d28991d77b143fc85a7ec93f93b23a9fb26429944848a05827d2764ecb34c9fe30477a4411485608ff215664c9fe0aad13d2a34d8589927f1f2773d0feac841b051549cb60a3bc24d62951822c4a18c133a4dff670c990cee3a6d0de4651f49a9a24411ee77b524a6bbe3a324cb1de89913a4a3e9323e2937b8eac6ce27f051158ec8676a5)
(k 8 5 14 0x29a2cd37adb1429452cee331f0adc859214d52c85e315052ced961de21d5c0ef3b329fc4ecca1228727e6f1333505348b243b852cee8a7344c7c8f95747ccab19b838a242250e2c592ef26a9b95f26a1b487265928924e3e58d451f050979b60a8e8598245935ba6c758a2e2058d052a3251253b3c7464a643bd12545310ba5344a92624bbd1357298b124cc929a64d451f058fbfc7e8c18e858c245295744c769a1628ecdc8ebc50e1619a89f2c683378285351223e2ab126a1b5663fe42990b1418b355e6f05a892b2cc95a04598b39a9379595b4bc22592cb90bc6770b))
(br 126
(k 8 5 13 0x10d22621a7149939216b6c512d86865a8a64cee3e0eb2f13a96cec5150d43acc4b61b2380b84274464ea973384e91e4bafcb18fc744cac20933aa3e3f050b14aa2656cea1325352b550a0a54993b9d42c53212a4347cfcda0ea8f1bd8222644d66471933b1496482a52b4f19349a09d53a0ce9d064a74ea8f1c227490b251eb3152c1b08650654c896aa566e109996ac42644ccee422c67248646133391593a9332159b261b0b1620de91648750971dcea67548c915585ce42ca599c8a4cfd13649b41d552974e9390c13a89712e7555aa45494164a448790f5f8c989a768aed)
(br 96
(br 118
(k 8 5 11 0x43d4d086d36ee4729a3c6ae6f10d85aac9d93b85886c2e9a10b3fa1ef12730d2ecbc52d5725f0f065429fde2296831e2892ac4288f9fe9a97ca65b1315748a165cca0cb452d152f9489ba0c20cea429fd52244930ae98a1424cda1dd01489d41bcfe24cda244244ca80bfc36a9b453a9ac3a975130526ea284ed23852f34511e5dd3b48d64a8cbe5210685156419d41bd5619d066b2b25d4494d1272914348cdc1ac931d51e830833aa5c3586f48aae8321)
(br 130
(k 8 5 12 0x12114a4aa0c0da99a8a3c8c8654c856ca4568ffabd64d2911560ce34ca49936891265ba25494a442ae9b2109919e5757859d4296868c932132b08a97fd8eae3743a8d2558a2a64a2ca5baff036a6556a509f488a94a9be022526f15227e52a51324ee9aabd66167f0d6202ff46529388ff2424865f294a92e15249216296534b0ea348e28f41a4c1b43f93d85d6522435264a457214d62543490b559b44b6aea2995322ac8586f12b85aae7a6d21613e951233d196418cb35d86531d0919e93dab92356642dd3a87fc7c1ba5555865aae168fc84ba89)
(k 7 5 10 0x4540eb218ad34283218aa02a510f8694d29541908a6c5490abaa6d548a90f3ab752b290ea456820eb4d328abd3425e7f78ab32d054a562a0593a956ff90d054a14b4944c951e27523e4ac3ca4a7b2194c2c264ea1fe2662b212e8878ff150da9315627e521fde30b0912953f2f1497f8998a8a1d26524a5bb21358a4a326f1fe3fd271f21e4ad0f9b899376431515737c2d2b1d)))
(br 101
(br 118
(k 8 5 12 0x8543c844ee431512170a5c4548a83fc861b4d649412171f9c9b4858e144ece42d159da241394a50e514eab4bb9154e9210b6416435904982898d5eb22af15a4a42894e66e5349dc5482c8652950ae1418fce4ea2145fce4da5354121610b290e68982a333b9088320b4555c8c890ce6174124a94075859debe324970ee894393b156368e11d477449ac9d9fe861741d50a7721a429b43ba9490a5e5e065242c986b840ef3b449fe9a91)
(br 133
(k 8 5 14 0x4745b4a9d412a753b84a895549d52328c5410d4c8ab264eb233b87521ca090d32b867e6d0a92e9134e92f414ea1527513a7341acc4553a0ea9f3387d0da54aacee0eeab13e2b8eef111522a774cc4c84cbc1dd321563ba65e3212e8ab9943c6421e3214fa750e14d485c2206535523b2d4a8995349dc841533555d5e0a890991672f2e886a2a36a6459894cbe26913a83e9c2771159e91d3b875489751213e1cc11cda830ce892ec85134eb244484ea7e5209f4e91e762552f2af053a8419744544ec84ba8910520c735986d0da8f3b9d592033bd9d5212421227533cfd56a5)
(k 8 5 12 0x515212435b0c924664a4410f4baa99612484c9868971932f8cb84449922826b52c743244b9933b849298c89f17ea52ce3a253091ba14add84c742ae54cd443b24cb0544c7c2766a26a9d25b1f448ad59957918dd48c91aa46e828b513fb766a48646990ee4186d20e76448611cc6d3aa960b0127a908772fd21b78b09744850e1ad214fa6410e5b788f191bbc1dde2a92429188fc3d529d0873a84fa64325335190921242f11333510e5fb26767f8e8779b44c91d246950dda8ced132112a4caae254990ef9bd5cea27c599099a89964cdd299d9fe0b15)))
(br 86
(k 8 5 13 0x1154c95545652952524250124284ca4dae10b2bc63243e2a21b3b21b19095b3837a56772952bb42da421bc3599cda2547f92d4ad9d3b52929252932533b8a839cec151869fe9337c8c9dc54948ff3fb76023fc5723c3e81be427d2395293086c64923bc379de76a576c14848999090914b212486d080d5cca992529da96162166d48d0924719233217093d0493793b2cc8441824a052aa576ce4869214f6763c6a223c2188f82acc4ca94fe2429924286b853a274969244e4de849b424d198289313ae137acc1fe0add0d62661e435059da9602087ac9024f9094653ae1628f12429d101242859c9244790d166723c632a57688492d86a0b3f2264e89d12359708a90ca8711e7f9fe0ab305560a6f3f87fa7c774a8204f1a088133a7c7735a94828a50ca59bfcfe4eb76532f)
(k 8 5 11 0x2827523b5743cb388692b059f9190da329c513598359c43591da4bfd3a23a9323a474e247692ff588b114a6b21a292ff589fdbb2909f12a7f6e8dd24355243598686b126b30862a2ff49c8c246a228b0d3fb760a46487cb491ab30d70c0448d3e598a50329ad3e8903a9c67e8f27a11e7586896c34cab333880a244fcda27d1224d666543894cb4f1296a6c341e33d808ab82885193394f4a5adb65869d489852cb496996022ae0b571561565da68f11c53b86c84ef0b)))))))
(br 135
(br 133
(k 8 5 12 0x156a5384558a54189947d245594a2ad3a3855a2ad82304ef4cc849592b558c118297bc4779fd326b12b1124cd862a2649acade2a304cc544fa743bc9f33a2427e2a27c4fc54ae95658994a48ea52f123a891328e8a5c768695608f112951a7c968f194b04b325a1e2894ad466797cdc464ea28e5647c54cac4d61278cec9909ed749ea6e9f97ca6d2474f108f9e921768838e9d432a6495a5b296086b2528325223d331d051cde869f26e94cae2ab70850e2894788f265662cdfa87)
(k 8 5 13 0x95d0c80a4294a62e122a609fb1d1de629fe3042a582ab768dd1bafd438406568f3844a53e1d48523d82277438abb44bdfe7798a252a525295252ef76e5d6e6b059b062a405c240480a3dfe25a44d66fd25ac109d5988f0ba47accea525c32f7682b5da599bb6723a2cddafd4389909916713132958ab2c80a522869f8e9292425d76b0480a52958ed0baa959876974a333cbc62851a5a1bac92cd0f2f948c958477a6454b044a582ff8a8252a959cbc4f88527cbac176e0e6e1946e89576a2a8f2c670cac2663a22b1d9d8a31464d4dd2023b5828397e4e6e9f5b9fc484ea4644a9668f8e95f09da8e6a4b96f6117e8eac2e165854cc423d62974ec13aa9a48b32dca4a32979dbb49d98298c75fb1f))
(br 143
(br 91
(br 165
(k 7 5 10 0x1630513b82a3b151191de264854fa8c829829196ca408e95498973e891256973d8931213ea7cd62449912add29a1629928a959c994eeff13e3bd821930904c96d2a504d7157f897cb5097089f2b63fd154ab1442e5ab1182ad9154aa4e3a81109778993843d905454da64cad2642484bbc829318ecac6ec85628f)
(br 177
(k 8 5 10 0x82a328f0c1829012a7193a5023a482a14dd25697478872cf4d0b14bba6532d252748c9192911ba95a6931374a69bc649ff81429052568f14d82bfd2f211960c14f9fc1fd3f1d7480c5a9d85d31d4083f9922c499b0c1477bb45892e1fd32245931d479212929ad35ff1512e8aa3a25470c068a40477858a65471d9b876a174d2420b28f588c9859d40dd3fc767a3264247562997f860c2c70890ab4dd95c065339)
(k 8 5 12 0x3b4fa3d82063a9512ac529a70bb477530e13a885a54d6244f6ef040502255ff673b93d216e91264b5150be35a151f05778a915a4788f438d73d0c58eba44c8750ca998e9097094d76a56a60a911e3da29230953a933397f9dc3b92a1c3394d51eefd590c2a43ea5c3bc7782a444b849bbe0a374773aa5459e724ba65fe59c93095a9c541c251a9a5ca99fe26e9ca55621335342c4bbfdd37f4096c2c480d1502a3)))
(br 75
(k 7 5 11 0x1c21231d8cd2c2260a13e9d11305548aba7448a72ed8c855d2a4fc8136a24a9a0aed21227f230eb194a91990a75c2cb0958e84ac760a252938cb049a8998c8abc64266af2f2f8997f87d1622c67e1f553354660ae912a12b7d464ea1967096c75a981eceaed10a2aac51e48c97a6b011528cbb44a9393d4a28cc753a2c521163232924ee32ed0e948ced47c167efd)
(br 155
(br 81
(k 7 5 10 0x13f3907d9f89fca65af527e1cd63090a54f81f5d3290bf099f9bc11574cd4c53b8c518232d2d3e293630e63f962dd77c74778426173f13e43bbcca3bc749de3a53f63109b5cfcfe1bd2f58c144fc27e3b398583bd2d396293b13e4167f0b10a2252f28b16dec9)
(k 8 5 16 0x9d4f896c2cef4b077548515214fa7421d66c5a58ef2130b1238090912b0137b84438a94a84396480924caed9cab44a921828e12171315d47c14112efaea56ae1cced0e6454feef1da20b153fa7c8e039c2e7e9502469d28d35c28a85b58d4b8e84a9fc8a9152974d4aa260a27f2922a4fce14ad2485ce5da650739ab749f915b1882bbe96c943b2c1fd32949da42c48bb485c747788932a64ba22a9914d4ca02ef2a44f8897ac2c85c752a3bc34c8432a6497ca425a65abaa60ac108296cee42cc51522130b409de960b128c2414c8739c167e42484bfc9f8ef13e6f153358a9621bc511f4264919a9df2d1617792f4f91c3e82ebbe2a8744c148a91554931262a9448911de954087794c8f588b14cc74ca45452ce41457791f3f828a5123158edbc1953e415de244c53d9f592e9))
(br 67
(k 8 5 12 0x105133612c31525a454a944a16e910b4e864d353b76842c16a641448bb44a9cca9a2bf43b51e3d8731ec8585576876a54b182a3eba275523f4a3152174c977a243e839a251f0b7484f612e11d30b09513abfbabb5973f1217692b0f632ddb3ba280fa89aeba41cdc2cb94859bf432824592e9948dd202fd4e9ec91891ce602a32724e53a7082666b2982b2ec61ed6b0f6ed15b44a322770176a8c9da0a09194d353909194dac84d4dc2cba5d9c14723959130ad9c9b49e254c232c70a1475a99232cc385262b5da4f0934a9844fc3d9c501328b320a7164d84748e12c50a8ad4d1e1412128985cfc8aa032b089c8e7e4745fc8e5745196424a97e92305165c65c222acb262fd8ed4d3b57)
(k 7 5 10 0x31448bb45fb843f5daa34bc628c5af9cc304e99f854b044498ae93d8e91019a90162ce54697ca4044d1672629ee96ff20a5891513277a0335202a4bb4ca0ea511fa7b2162963aef6483a60a3d14b01202ed09562891769094049cbb47a2548ca3c75384c281a284495aef05b0d34d4a924306a245428a14fe3050924c149c8894e5de25552750ad9c83bdbac13aa65ff57)))))
(br 127
(br 91
(k 8 5 12 0xed0eeb10ed9b9fd458ece494a7a5bd054e6463bd05253399bc544a4c962a022c5679c8854e44e646c923a9795832562264c98ace66f210753b7060ff438289ca640eeb676cdc7698b2f8e8858951224a9dceb4d193050ee2b6029922a5692e3c4fe0a0ce62a99adcde422c40fa5358a5b4993c1f54356e02534956289516299095a6856c05326b859de4757159908534ee9511e4a4eeb18a92912aed27e3a3b44aa6e5358b2118a5892135841a94c529286a4d3f2997895273213145358a1bb0912f2194a4e562440ef213a8ef254b194a0c32b04ab8919484753277094c74ee4a506959bc56174b)
(br 171
(k 8 5 11 0x13122a3b6433924284812616a52428abb6734d0a976a2b0520a4bcda484a68931d6285982266f4d24c744f54a145122544292a89112ab3baa32185ba4918ef90844bc449912a98e84bc860224482a249bc849891d9c91d485059b9fc4748ea54ea224938291d0ad98c14fea98a9234544794da0c851d12a8aa3b3785b043763a908772a3390ef1dceb2185842e9b39058cd6172312f21809051baa4c7482c862a99)
(k 7 5 10 0xad4d60213960ca5534b0ed9c8a960c8c4353d4c8329fc2265b3fb05da4a50d62cbc9f84ca432f4fd26414828c590cbeee24c89a0258aa44744a96d52c13aa5c989094a52a828991329d242ed9c882a427f1213fbb44a52b0b60889b1452456d4a534daf594c2dd2099c0ce44551d82890c552ac1062d6e3ae9b18b13a46291e589157790c306525243d65256858d44754c9dcda474749834948c2e9737)))
(br 119
(br 155
(k 8 5 13 0x129123306022b4b0b2c41a144a9cd4b76c84a1a0b090a30c28f316131d1d215a51d660a2945290ef1a4959968c92044edd2890b15b93b2c5d2a50913ab0696149a1c164628c16dd2572b240d343c69a5265aa58ec2c2b8ca4889c84091265a8a1d462deae526964a6120fc1d4cab70ea11343908a9865488559dec783ab95cb09822ad6248aae2252984c2c304ea196992a6b1ab66a0ee730ba0e65774aad4a7f8289495790b0414a8982894a42574a89cd8d4b43b2c1226932adc9492a2af053a8329a56e06694c15833176847a64526c21d532cb16e2b65f2dd47392b657ca32f8c55bba440855a24991324252a7565852932671b436ac4528ab2b9fc4c87f2c683528f14097dd212b0521612a65549d423d62995bd5e3b15)
(k 8 5 14 0x11595ba616a58e91da9325222b29b09512526d06d1467d94a428974c2e7e03dceddb3f1197e91949c8ece87017dd3158e9da133153242553923aa91152963a564a590d86c61158e89ac5643637484243a6fb4319c54226bf3951aac2666a1f43e922c907d4ccb44c8eb1d4482f85f9aa76e952bc61627245449d7e871d0752bf01829158ecac3b64228e3a2b4c123ae914390b24ae4ac76c8448596574e8a54748e94b4d1827526a2894a26b1d27a4d63ae9448accb5829978c2ccf5710109374c560a4563a0658ac7502949012731511518b3978d6e4609990a86a5bc44563aa5a5648490a3a991833b78d5e16b7))
(k 8 5 14 0x10d7089558886a248ca55da2c50d1da9d3a4cb19649ddd0e3f462b8444dfaed09d8cd6c4ea4d2e1d297a5884c744e9467089d102adba43ba8e3ac50953a94d78881103133f8214ea9d1c2cb4b88f27489bc410e2a4ff134ebf4ceed0ed1db61478548a58c9dde228ab34ec06ae47448e323163a19295c261681212465da20b21466022472b85a3c8e8528ad9dc65da1924c874c853b06b80a64769d54a7785bc48c95248841a459220c60a5502375194c8c1242dd0caa38292123b090ee5187709742a3e430d588246432921a12186d6e3a976280d6a578c6421c324650cb5b3aa44ee3585f1e28349c35da1068121a245daf104092a5b0f190a0cea9f13725290a0d3ec185d2d6f2f)))))))
(br 120
(br 118
(br 135
(k 7 5 14 0x485295b92f8383765f079f92f2dc839295ba0c12944cbd6edd1391fa8725244adf264bc93b760f834f9ac5b84091e7512247aac47cdc879f8f91462b65edd1f219c339e5ba60894b7546204a316756b7423b065e7ec9c1d42d99506b7293374f9212362ecdc08a654893b7ea1d667f2424be9220d0e9b92f1493e6734f0d641adc8ea5f374f93726e4858a7ea1d670b)
(br 147
(br 66
(k 8 5 12 0x9f2b2a90a93383fd34a98984c616fd3c90b1bb2f1ba48d2c1ad966ed650f3f0899074d8c93b94d9c988b706b37a1d22122831ac873f86b51be451a1a3764220c9094775b3943282aca7afd9f8659ba197214b8cb37432e4297b393c659fa32cfd9090b43cfd2218a570a643b2c0deb73f642834fd8c41883b390b4a67e28cee13d9db2c50449d356f130a389ca5121dc9ac6df218b2910e5f8b7315473583949107130fe871f24192944a7c4391e5195232c89489de2ac9032c6a6b839494d61627ca50dd438574f8bf529244f841b25354ebf43745d9083ba94d61ad0e912a90714689137439216e8917cab4c1146a55b843cdc245124ba0d8a2fc7f9233d21c488ad518dd20d4a770a63a929518dd43a7cff39)
(br 86
(k 8 5 12 0x9f0a31ccbc3fa1ac121a949298987f5185ea04f217add27cab450a2924fa53451ca5378381ea4c79205f2c51223fa7e3e5460bd37a445043fd35f29f1927ecfe261ba9124ca105127cf2b790c549493b27c4fa7e9dca4338419f4814f924f9358408ef67040523193bcec40be546a50579d81fa4741a742390108e83289453f58293202485ba8f2788087f22b216ea3cee1e460a4ca58791834b809bb73040696836088a9fdbacb4f9d4278758593f14632caacee7e518a8274b2cb10c6590b1263f6166faccfd678381f4aac5455f214227c9d20e7ca44aa6b11508e794f9fdba87)
(br 96
(k 6 5 8 0x1f31d10d5365e25f0189d145097a069a4a843b9261bd06a93abf44f820d3e755489f13f13529fc4f9011129f3287727d4aa3)
(br 126
(k 7 5 9 0x32d1309147b24549421932144d22770a92744da4817f0b43a759613551a440faa964d2448b2c87071064051e0ea8354841d9d151674beaa754e94413ecb5088f5e84928450add8a0f33528447ced3a1dc4bc979deb7492dc5f91d50b2c3c91d5fa3cea97)
(br 156
(k 6 5 10 0x9dc34a326a22596112cb3a89707743a24a362a44374ea3f842d0f352d29a8975f9d46e9211130b9aa44438dd4f9fd9659c374fe4a4cb3551a746e82484f92642895b84a4ee4ecdf0109f3fb7546a5)
(k 8 5 11 0x28ccb25c64c1c549541acaabd041a5d22448913e489a2546c528a4b92214135a7d120dd97a451e659d43767e25e6b0de3e912a34fa942a53f14144a0e9f8a91546c51886a26e29f13a54c766a2162754611e9d1969121c1cdd16e14767558a93aa26aa059418f90ff3f47a7443a423e4dd8ea84ab90d348a3324fa0dd9ec844f9bb418ea24448f94e87d13a892a843a253f8a821ca63e8cb4793c32d3e893aa46ea5d11527857628c5197675b93d0eeb7374b38fecb16e59cc514ab7488529dcfe83aa8c544cdd216224fecb08324490d24ea25ca2a2444a458a146891462432914196a0cd64952add3e514a2a8c4f84f1dc7d0a383b148691115658cb4fa75934d))))))
(br 131
(k 7 5 9 0x2162b6aea18910ad54a4c5688348c2e7f191fa2154a9492964afc94a169d8adb164625b2324632d5a32d2319ab83250ab715baca4e36a309d2b44ecf6a913b392729884fd56b2fd09d8bb55277394190b65a46332f)
(br 127
(k 8 5 12 0xa93155a93196314bd1dd4c226ad32e420d6ad8c91b4bc2ad972147cfc226438c83f8cba1ca6962b4912a4429016295c9a92214aabc09fe3623aa125e29452c064207556c86161018dc843acbcfe8f10a42d961ba0d66f91ab57a91ab9dc3150a18a853c8771f47960a5cab8ae14d48c547f6583fc54856085b24c32d223fcc43aa971d1532f18a65c84ba1230b08f3a9fc456ae4843ac54fecb080c75524543ac74fec13ccdc13e9626ac5272852963615a44a4c8da3c4488f3248cce50a1126b52d34a21ec97a141a43f9dc429264fa5c4c648c9a6a5e6b948ad25c46e5e8f1bb6708ea332f1154869337a5a369f23a112a5cbcd61067f086a58f6918988ea734b22a898a52260357909dceab7)
(k 7 5 11 0x89a1c4c597399f832e620ed4a152529de03191960fd3a9deb71dab885314a515a44d125111e11e7f42cee751228e94989843a3b13466ce476a66729a14d62964564ea43c761a24448d645690b310a33b8914fa96334b0ba4f82260229672772892d948a9d5c4490b4d0896290b2911e7549c6d6f2f)))))
(br 110
(br 128
(k 8 5 13 0x2b4a5146124650ea4f0b335aba644889091ead244ea2252f21244a8d4a14a6b13e750d628e1a16c359e435a8eb6b713e13a5e5688f3a8a3529fd3327167278a53f849ab4992956e132264ef570994e875568c12b44f87f9aa6448d3e67099a2852a666a849de5f2709f3a95a0ee2253f2f5287514510f32cd65e494cadcd613ead049c768a9581de972f0d60fa9f3fc3d399aa64f2ff0ad2744a55b1d3a8ad252715e89da4c16cd67504bcb66b3ac9c1e52616c7935cd42ca759c89185f46d2665126899d6821266512b4995716732d14adc9cd72f9abf41e526069a2cbc479e4d61e4935683d1e4358b71d3aadcab9577e86b1e53a1e62a0d28f3a9fd320feb70ee2af274e8710ca9956834939145122245b30c8450545bd830a269b2f5b9ad4b17)
(k 8 5 14 0xf9294528ff11f21278424ea52c9d1714b2127a20e539ac3cd613ea5519c47f8ff26aa39cbbc5293d878a589a3629452a1e6b7f835a95358b9fc4be2e9081ac909d687170f515a878b9fc428acc5c32c753221427917429d55ab7a587fc4c83a8e36930995b9353c9072b4bd908545333524e49e6a5ecf42dd5a5e8ef94c4dfe10f44b044851e1df0949ab4bd0a3146935b89f13e9591b8bd2d131ff290b73fcf2ad1de23cf2753fa663b15))
(br 116
(br 98
(k 8 5 12 0xb30493e87d48cd45993b90a7a4a62a4844f6427d4493d16683bf4224fb2948b2449d262569313542a7e0ebd14b9482bb3b56ca54d8a85193b13749d3ea3949567d0834faf66aa517a51440af652122ad2362de42c91214291b4992ebd9e8ad9a41fe5212ea49253e7d0575227d94a044a6561c48ca42854faf66aff04b94f22739becb5220ce7d2564e441a5c97a727b3ea466a09359ce4a8879a6c5424cfa891121673914da7c55fa91648971fa28e6a48441d272d0d2fdaaa7caba0f2b12e25e56812422049396ab57a08951d2c4fc845ea9a2de161935b2932924264a16526534d10695af6eb350518fe9f3e93b56c554b17)
(br 138
(k 8 5 15 0xa12521269bc5e3a9903e9fe52264525031724e27e246762466a7f8bb25fa851223bd322159212254c84b73be3a2dc90922993262e2dc9fa64c90999096e77c7447494add0223b4d64c5cfead0514f87f9589d96e8324e7f4889d9de9912193a4d5a28c3f8aecee52ad25213e5f5193729b273fcacfa08348adc959ea4dc9f5b937257359d9fc4ecfe28c7f4f9f429b4b24242cecfead8b81066b5b89bd6e164ed372189152c549f66a1212faa5264d42776d218839ad5ca6877204123299b994268ba48a0c3b90211f37329074d5b8a6881b2db53b4d4bf4b3fc5c8ba6e4dcb0a87179a9170a39bc25352168324448a4c22e832f9feaeef0552d9294882ea649f107170ca1dc9a41a256e26a598991f6564f85d1f448935121227f1224749cdca287d24642839dc9e3aa5)
(k 8 5 15 0xb70913facc49cde1221ccfe8cc5c59ce29dc9e96a508da1642106712372b0adaccb62e1ec2ce4f451321bc9b89fadd2c8ba4ec138a963abd117a18a1c5d460faa53f827bfc8e84494d465b83e90aa53fc5e96f520e598599c50a085a5a4e715287f0b332af4425224dca185ba64ab170838b89ac853357b286f26e49e42133130992ad962f4b9481f54312c5c17aef26a4d50717266cb5722e4a6772749877132b7055a773529b09abbbc29a67849291de973714619ce62875b055add5d399a8b7252a326b571570be8f1425056541adeb655a5c5c0493893b41d34fe4ed3526b17adc9d12a58e8122c959a1420449e3abd3285666a90c1c9ec9d0a937e8b323b171323248ba650a2564d63a4d26ea1a7f29529fc4d428d378bd2e3a42894a967f55d070a6ca63b173ea25eb0b)))
(br 98
(k 7 5 11 0x12b213279aa7421e85a1e6a5d146256c990a5a8a894bfc5ec5cf642484cb54a45c419274a612f99cab490890a7e2a48d29569090919189143e52ad9e9591232924222546a596adc9392324f151431275b90b262efd)
(k 8 5 13 0xf6a2c8cf906b28c909474d0992528951c056ea510b4787b294146a584cb52660af426a9d8b98221cbd13a93cd646fd0ff5f8a924ebf8e87524248e7a9ac74484af3711da8a1d3212951c745551d908808c28951d3487827e1627e2e7f51b054a11f0f147015e853e6a4d4aac850a9907909135a6493a4d7ebd08f4e92b2ae7b9a8418653dd0d531d7e88f21c4c899a6c844a48ecf61e466430b2469089194c48ec2990eb098e92311715cf743949f29d043424998e8751659ba7df244c4c9e40f63a96493d2cf2f97f90908794d0c8e9f21d4872dcf451c4d024a44fc4c83529fc22654d14a53a88e945fa44d213f67e16e8ea4f1304cc74b62656f21aba4d5b15)))))
(br 126
(br 118
(br 147
(br 141
(k 7 5 13 0x12a4b864d5491d6d1e572322548fab8955ba4c8ea4607fa0a7a9523aa112a2552e47d2225497549d4b6a69dc1e52613191d3d2e2f454931a69d5829f12e10a48d14ca4b5c24b43063b4509591cf60227b8141c47e7a978cd9c23d261fd96155a6a563f3f0ad27e934a8c93a6b632c93474246b2a08bd74d552f35)
(br 162
(k 8 5 13 0x1829f192304ea9306b5683ab053e1d4874baa4748f226a6b41931292c512e525527543a846087d4b86510f339927d11da49967520d421f53907d21aa41d4dac948aac6497a4048ebbcea20c418bc125de4185195cf28722ac95685727e6490f476927550a3c386722f5d215c87af428ab41d4573c90f5ed244ee3e2b6262862ae9065c1d5b3943862ba539a689c9426d0772b6271564a04106a98291f7483ac1c8a102a115965c1c8a93f989450e3bc2f6924513e505de878796725f2309f83c3e722272313ba4c559285107b39676491d19257ceacb0a4c550eef4057e43c4d52625e1e834065e126c95b5010a33113121e9797d26269d)
(k 7 5 11 0x4c5392629cbbc89d243386f408910f2952bd9c325624b8a93251548939292834acec0af1da4952106c564a84418975494912a3f90c4a8ff1f6583ba5c2984350a44ce0a621ddc8ec7d1e752264541d4a33156a024c6aa4b48a9678390a404cf415488ac84aaa0e20e2b41648978e14becf559c84ab84aacc4284755faee4fc70c765f070855de5e9da5c4f9022a63a475429dc56929d)))
(br 141
(k 8 5 12 0x4190a510ea4b90a6510a8f1527f0a913a13aa92eaccb73fc3c9aa327492d1922763b3558816f31b68c94797c3a874cc4aa96335c0a5a8325a568429a4794f8e926aa98ea55270704aaa44aba456959aacc66a08f21e95708c910f3250ae11dd4c41d0a4d62a9f5b91320e9516e263154aa7c153590b7adcc52b5525f013b832e32950ea4e85b8987509ed4d9629a795b95d2a274204ae1d56e95aaa7c1e5114ac3c0f6acc643a94d274f34509f56e9f2197c052f1f)
(br 135
(k 7 5 12 0x2272f09d3f9eca48a920ec29782fce68f8f8779139aa771f3da1c4e91d1354ecbcea8591f12257d0144d3b8fd150eb33042542553aa9a989cc752d2a64ecbd3e2a49da8c4d6d6a9afc9d82a69335a9a563f071662a719227498f8a9afe7244c77889a85536120f5317e44ca9afe931f9ac54276872a6bf2770113555e93130732745ba9a563e97)
(br 159
(k 8 5 12 0x10e9d13b3924226a55c859222aa2a1e46ef0326a6ef478ad4a877a3d222144faaece2a49f276c91521b498a73590daa9aea444f9392a59248870aa4731421f4a24e596594e8912cd2311532596564aca44c977ddd1f6122223d75778a927e4632ca90ef3d8e9524af779dd150e196951d2aa8204b69d65a7c2152a9192111e9512a919dce52f1f13e2762ae166b748adcec9d8858293e498950b6931399dd6e5f538c97512224592ab123451224ec2c82ab2255d224663530ab85895a9a7c4c556274ab85855aa455a735909155891a2ba446523759da1e3f07)
(br 171
(k 8 5 14 0x3241d62b1d27224dd24e459e7259d5364ac423cbe54d2ae98e847456a5527538c88ed144ea7224cea2a5934911db7856a4ea695a18cb126c904ac74a68958ece6df6708f5693564c1647070e92a670d65222a74928aad23a227533be0a919890b3bc9514254a44a291948d5459b267a25c9122a08742b25668f192326929d19225e0215a8f2442b62ae9779661dc5facebe91d141d2acdfd5a4c5595263a20e48a14ef0e12750a54d2593539a8ad3bc3bcbf8aa474512e3bd22ab0ea909de5142152e43966ce9d0731de9155a56731f226a992a2031354d2e4054923212e955263b53478b32fc429653a1428f0751527f59a74cf2f)
(k 7 5 10 0x153672761934d2cc59ceec2223231231527c326ba54ace8a2732306291daece646ab0fa59d16ce5349ccec8a93d42d144894915a511d62b535bc7c9196617f6123e4e6df674e859e771d20b2313991843ace771fa2891275190df1d273230b14e9154787a2c4bf98c7ea707))))))
(br 110
(br 88
(k 8 5 12 0x10f40445d539a9d49790f9a8938b843bd420d0e8bc56229d12b9aa22126838288acd49a9fc938bc6c559062544b92a558b9011d4f35909d7a9518a846e3e8a89726cc5513a8aca76e123e47d2e8ac461e22a6d086cd48f3a88b9cd2a492367980a641d5de0ea8746e3e2af3543c4e9ea3aa1f3d398a1106479d42aa762a21a41a843e9061f4838ba741e4d24d51f3ea3e4ec913589a2a23e7d21e43d3a2af1f55c542ae3e2ad32958884aaac55c1c2766aa9c3dc2324950aa3063f9f4554e8ea6152b010754ac7c9590d2e943909114d561142275070d26a4d4f21d49a964aa8fa7c562f39)
(br 128
(k 8 5 13 0x11f0794c9354ec9c8d8ab25f1b8f89d46e1f112364b44e66b2b12f2f8784889156d1426a9d4bcbc9d95723767398479d52e958f88f10d0a29de1b2f32a6432827d1fa2ab66a7f28a06b32a64c910fbcac2799aa7426a8f5691b4c886cbc86cd53a750f2aa8ea8f82453e95cd416f670b7b38ce6b1fa29238da564ee119249834d64794784f49ace4f2e10ea4d64250545087a29453ccd64e5142ac862ac94e84ecd40d32f9a9943c9d5220e616e1a6b0e6792b493a263f9133ca744ea6b1523e4d626122872767946d26091566730d4549c91f24f131d8e12727905691acd14d66521a274aa93a5b2ae7227455a467a46cf213986c9e26754c8930752451e2dc3aa5cf2e11c249858cfb39ac84b1fc933983a9b5561fc938da652b17)
(k 8 5 13 0x13d13d56b842655b0506493cda2b4c942821ea2ad398c922e9699445d92326a7579fa3c5160e1756e256b7888ad13f82a149770c6c58e6a2272328b359c89f13ef511342a1c878794fa5e22484be926254878894d9189746e5f0922e4391b97a64139918a4ea41ca9a22cb4f846e6b27489e5c241d1143c9eac611384c8e8a4bd23838a290c90d6e2e852429ac9d929d08f3d5262df21938276df234d446e569a94f9c86ba08ab09f2a6871fc19d56832a97d11f7748a7642c98b8730fb3f16e2de2f1b15a4a9322650f5b91b08f4c92af515a4a957218b9fc21e2e033a1c858bc84aa23f3b43c87cfca34ca762245c569935715a648993267e8f16e256246a7458385bcac48a83458bc6c15a952444a922650fa8f3c8691218ba4e91648a32567d22e9392728317a29cc3a8913eaac489928f4c9fe0b15)))
(br 112
(br 128
(k 7 5 11 0x1471755c122559a864a3c8fd8c868a911ec9a2c9ceab3149102659a884cd43797eb3122204ce2c51e973aaf420e4612e5bd67279e864c5c1bd664bc9c93c365e23cca22e97acc9795b43a5e8a2ae4e5578ba4f2311f97acc408419c5622b739514f2979aa74518a98b939277275593d8d84ea3b2722e2048f2de4f6f0798e96e4751e49e1e20434a3e2e570ea1e53a8d91b5b8750eb1747c7d2e95)
(br 143
(k 8 5 11 0xad10a5095a752ac7482f9b456a151e1c4b62643a51ebd0e2ad398a48e2c923c95a22bd24238ab6361d44fcfc41ce620a83ab49f9d487451531b4aa4c4992e2f44b9d41c61f1b42839aac5495627f1b0979ad4c970f054cae36754aac42165e245664d43266b215689aa5e41e727522e46e42c92f88dcbc8389790acc878ea4888549d928fa483dcd4aa9d43c8ad0f6c942c84324a99a92310b3f9444baa4324af173acf5962ad350deb14bc24448b2cf31712183921242b39ac9c588659e53e97388a6c1c8e93e9723b232474513b48e0e0e29f21e514bd5427248c8e2e09f93aac8e921aac241cece9ace60e1c48bc8c46ccb4faad2e7922e4295f45cea24c298b3a1ca26f56aa52a9d)
(k 8 5 11 0x39c6c46e4e46e2e8311b4a8974e52b3a89cc8c498f591a0e2e9d15a166ad3f841d1741a156255c34c1c599398ec5c588875683fd648388398c150b273a80ee6d41a555624e8706a20cda2a50e752f48b92b93921163410932fa641d6aa2fd335983a161a2a53112a32c959f89daea9536833a1a20e42659d567270959c9394bd026492f073b09e5671723a93849e5731475395888f5948ba7eb2a140eb393785f54a5642193212b632692524599d6ab271924c64f0d97c1d3b0b)))
(br 116
(br 133
(k 5 5 6 0x2441ce2ead15a428c920e4e9317a0fe8342ac44c84ac1cc95884aa042053e4ac1d8aab)
(br 139
(k 7 5 10 0x102ad2aca48a4a4e85648a4c766b1b12a3244295a734793b12a2547f39a4e8f292a8a4e2af1d9ac6e2a930975e847a1423b394a93542c55061468389ac6d398aa1592b1122244958a8790d249922c94288ece4becfd2e106950952eaa4c91154a83397d2e815589f10a4752a5d13e22a6948b244b89796a7a5262a8125a2a42fa5e3a9e93d5262a324ac992b32b258a5d15a8a4e36c5)
(k 8 5 11 0x12b15a649dcef09595adc958951933f9dc9c4ed1e2af358d85bcadde4ee4e24e77ab42b5928f19241c5f9589ac1d3f1b8fa4c25e4e1b4aaac6858a93f26b0707d83a3d92b1097548834a9070834a9741fc3dc7d22c92568aa4e5060e938db1446e5e4ed6346e0e17b671933b16683a0424d7b1b938328c156d945487aa057a41d274aac4489392a73b17ca9d6c4bd53409569583897a7281245274bb163e4e4adcec628a99ac50ea7394aac4a19459d82fa6636930ab9c847ac4af96f5795bbc2550e5884a8f4659628f5b97d2ca254ef9cd7ca49499a8b798d4eaf1f16ba2942192c59dc9e2b1d)))
(br 138
(k 8 5 13 0x54eae931962467eab8c51d64eab04a9e5264ae6219ca193a3c27d45508ad9f88113aa2c7e1e2b454e5667ab82156363049962799ea056f1120a2062612654d3140c4cb5882d4d3226a73afcacce54ca6d5ca98b1b19328f5b8ab284a2821d0556a92822832154c8e4f1d13d4e9352864e41450e6b112f68a204852f447d265e8175472b51622475459aa744158a5e9a6922fc4aaac8891d4f5629d548889233d14995a3b531358e86d5887f24e7d4eaad320feab28b3d14f9a849df68626a8ea74abb1c867317)
(k 8 5 13 0x6d20c8ca2e21d535312a0934192764c8d1e8527e4664e4fd0f1536188864a72b0c8e2e9d1275187315a17d2b45408592b4476b22b60b51087399d48e8873a9e482b251e28450d8c4e6624757a48ea68f127479170aa5f2ae659b52aab5883995215377152ad1530f3dc448886595ece123679fc8d2726a91c5d3b1f0909cd3a2f44a8953fc45822f48c854c5c9c8a3b3c7c273558bdbd2aab1464d6c24e49ccd62e9d11d11d36ac52a53c8ed553a2f45ed553519214155d54db1db0c9e470117a3b91f4ec8f95377438a3828735145150aa111d3c9929d12b3250e1dc9d80faa94ec7eee8788cfcf61537f08739887214f22c672a30a19cadc14554a731f43cfc20d6214c64c053a204a323a9db0a8a162951929d13a2754682d8445e734536c9e46c5))))))
(br 132
(br 110
(br 138
(k 8 5 12 0xafc6c9cc742a6c919642c16a213f4fc1494d466eff056c744fd5b296489fc6c56895a4c74608b3b9ca4eb2715a94894bfc95a4c55855cea7f7fb060a0ea0ce7549ab63a13b3f25757272305124e88f1264f8a360a249d13e952f8a3275433788bbc2224ae0a7f4288dc1436c443ac754224c1fd3e1a526ff0d21a4da3fa3d5a2b42e8adabbfc56a571b13e224d311077d5dfe4ae362931b113573ac74958854f8d21fe7f3aca52ab7)
(br 128
(k 7 5 12 0xf255c3995c3aa5d2aff13a4a8c1122ff08f4a8f63a6494b270ab9784a8ad379d4a59387724ea50a6a75927927a609379594b3684e6aa4fc9e5212b30ab54a957f9fc56895c3c55dfe226371d4a894a548f0519791e1dd2b4abfd4ab713b1932f4e84a449cae968756848d3b553a89308dc9cde26f274fa8c2524f63a6f257371dcc227b1d0cb453893d1274534ab491893d9e521dd1e48c8f3cadd2ae1)
(br 143
(br 78
(k 7 5 11 0x8749be441eca64896a8d4a252325973d095192cb3f945ff27276649fe14b5527639a1e22ef1922b4c99788792290d5426f6f4fa46cb1228f0913787149ab52a1272106b8384ac1e426f03b64a1c95cbc9cbe465a5e91cb50a246cb24690c1c32ce23249356cf4eae1)
(k 8 5 14 0x8290ef919628df20cbacc158246d4a41d1b1971d25665c1465882b2e6e41653593fc5652b8e92b174ff2af5982b0482a94e327095d642af4582bfd82010aa59e95e1e10a9528d3f3712a8788bbc43c75478969e52b428911d495a154251439d54b789f1b432a46b29190f2e89fc3c9f88b2c1ceaa46d221953e854ab8482895b841c25d95cbd0a3fc693a86913f0510a20a8ed2eb275609394ac3ac6c4f8973abfd2a4e5051c41d4d623eb21bce28552adc27d2a0e70556839ab50e11e1ceaf110e655672470c913942ab62287779290754291e8711252e5225cf615c8747c444a91e28b21121a6a8a516ae9539c1c27e614aa7a2568a25e0b1b70847a144f88f3aa548289511e753088f42ab56e93))
(k 8 5 12 0x75389dea51de2945bc14e209f5d3aab428c23ddead9b8750a6ab67ee1838838ff88c6d6e95021ce7050efad9d55a0ff5bc443a8b734ab4a595a714a9b423cea3f8751fe23cea955bb04398ca1d51ba186d7f9054b432a1dde256a9a5a52dff373f8ff0697f9eb1b5ba14958757f87fcdcfe12b3b2232f4851b1464a8256ab110de554ea434ca4e7070735889111aacdcff0f708c913f0ff0f4290faac4452a7608f4394a4ad562337778a6b85230eaff1fe3e52313d3abfe7223c708a33fa1593652422424f246b6a159232c38ae6957fd547f86551a964e9d))))
(br 116
(br 98
(br 142
(k 7 5 11 0xbd1fc9728cca52d052ea2493a5a49d1f1c52e47c93cecb78a8ff46c386aa4b83a544b9279d88747e0e0feb12b61fcf6194cea51272b7373f9057f856e6e7f559751225d1524eada0d2aa90972896649c0e66525512514954bd6c2551254cd68fc1d7a0e62e94623f454bd6ca9a3f0709741eb695709e48d97d06549c6dc291)
(k 8 5 12 0x1573d25a5ea7c4fc892e855bbeaa10b3d5e89dc544aaae5b2b08720ce62148723e17b2d9bceccaad052cd55a24f355e851cd4958ad51cf48f9628727a163279aaf4e60a595af5570b25646c83a148391b48d6d5a0389119fcde56892b4919e91f2762b539ada3e5551f32cdc27d12ab96b8428d2d9395115b1f9f92d13ead8a89ac544ae7a2af0b9a8ad28e772707756c7ce627c7f12b41d5d56254490abcf64f5512209283499378fab6370504190a29616ad4ad7a554a4c7e0a17b5120ab7052c9c55e4f378289f55d567aff))
(br 138
(k 8 5 13 0x4ac4ae224b44acdb5512d3687f2765b9b6ab270ef34a441fe6e4de5a9f0aacad1b938910be8d9fcba3bc4fc9d262c56f1d82a542767f398ab09f3fcdc77877a4c9d9fe6f5509f3f92727d234d2e89dc9c911461fce61fe7b2b3684de767f1de3bc77cf6566d8889b9050abab96f3d95bbca68b34fca4d349da6b2b9bc9e160e65596f0726e1756f1f0fe4ac5194d39cdcda32d22ef12b2dc58a86ae0b26d51c9e3aa504891cd24751f14628c9123953279d8815b89acdc9ac6c418ca690a51031d0a39ac164f3b12b47adcfead)
(k 8 5 13 0x9736a944757a049ce66d95c1424f5b36c754a831ea4f496a549397a49ca327b1b95895112bd0b74acad269f0a54dc52bbce6ad828e11de894143060aad0e12b60e1277f944733043be8abd44962951124655a113054882c52f1909747ade962c489089b0a8c8c84fd360a7f93a963b1f16955dfe224ad127abcae6e2b454495cf50727095a9433af6aeab04f67ead8f89f8a114251a3e573d17a29676abcd64f378285b92b3692babcbc4fc7dea24ca13fcc11822ce6abd0564b7aecde0aad8bd1133760a5427c5ebfe6e4dca927a95c7c2869a5e83ba2556ffab84ac4fa8e6f3b2dca193a963b0b)))
(br 112
(br 98
(br 131
(k 8 5 12 0x655e8954853b2927e4fe6e5e8329c53a0c91955b37a8a4c0e66b5689109f388be9325e90856a1e4e6b4ed6c2167e192a9cfc245937f38a6e4fc0b132cad2737a887106538ab44e890a5f3f438939dcb79ec9da6a7148b26b70d10e1475b0ca71448710714bc7c9b962933c8932364fd6c9aa6e13e711ac3cd445fadc8410f5b5196d87cbd3a07590d6ca884e91bb3d5eb76d48848a8c1e41e8f2732de49a429daa9c52b1d)
(k 8 5 13 0x49c87af47c8bf87ab70d0835089593d64cfc21e3b1f4e93f1935b296adaf416585cfdde4bc9787cb50b11091214ee1575710f2b7789125a89216285f2878791d4fc94a5a56e3b392164e5f30f9b838a24919238ea7a9d1132912244c3464893918275264ac75f24d44989f38c75123250d42c6c245429691d09d8e8959ea85f33993a8c90a021459cc7c4e4e242c8f9431159ddf3f06f969f30f4388721ea31f28fc6c909f23e61e978f92031f43a76ae284328918f9dc4467a82843a5b393b9b420a913bc8c8288fcf672f912243ace6e0c994c34649433d17a4dcdf2d121868bd96c8c8291d1073d9cbe41231b82832a450eb393ab44292d4b896c8c5191d90d0e4e1f2ad0f291c742b43caa71d7ca46578d93509348c8c7cc6c91cbe1ab7))
(k 8 5 11 0x7111b9585ba469a27d1d39c7c1238eb2e6f0b10a8d8c9167550fe48cd5964bd0187843d62650b14bce27514614e1e8583a749b849acc80a6b2f328a913b1925e6510e9aa16a13a824d1f83d55194a92328683cd4a193f83a4c8790f2ce6b018687b28b1b1de3e448acc9312f9e9d66f0b82ab48393a44497a968f2b52d8f82688f8fc1c8fab4ea43cad2229d4048395a759a849c4488a8c8cab4a6a2241d4656cd52a1944d656b147c44acb0b16286885c44ad968750abd))
(br 130
(k 8 5 13 0x4548f052c2d1f4b23a2971f7f88aa168352d3423a6d4788f0da835893747c54a4f1d4487f26f0b11f3291593915a1a7c9d82262b5d1592b9ce6e1378a975062771f0ea50c1fed7372ec564f1d4ab2c14a951152ea4e6e0ff3709ecdcbd8a8b72858a679584dc9bc7cca8925a9e8a38ab153e0ce9314ac564c4427b57958831065d26f0b0b3a4f2d4f8ea42d06953f8651ff270659ba4ebd055e16754193749d7b2b44b049493f23e4220c294e6950a519ce68fab9292873f1820e6579bd5c195462956f11eb6ade47ed65d9f86529a8f3fe4e23c9ad44a18a1bfc39c2d1e75abc54fe1fc1a6163f9b4508e62dc48bfcdb15122a506d43c458a4a40bb6b88cdc7f8758a8aa947294554b27115a19150c25d4791520dfe42c3ac5467216c939d5d26ad)
(br 142
(k 8 5 12 0x4d51f4ec2852a28ccf3707918a7719e224dc549d49e82495ce73b65a249c84acdc4aa564f676730a3558abadce58a15339cdcbd0ea56b2c146ab62ce63ef9139272b78f8a11467b2f43f9625190b32c85a8ce6a59bd344d5629e92d156a996f3d8f9112de5616c7316e950b73c85f47e24556a52f6eaa30b732cb651ac66f1516288810f538fc44e647c1573dabb16730f0a17c850a8c1952a51a944b52a2769d62ce55a27a56c542048f368c92864227d464ec2ba763267a8f8fa959727)
(br 138
(k 8 5 12 0xad26b370c1253399b89115a815bd2cb285ecb69a257379ad5c4a49ccdd624d494a14404db4d528bd609350dab114daa98b4b5b8bd083aba6a101a687f9ad5e9652d6e9556bfc4ac5595a7f60858d541ccfead658b709f9ba749692da596e12675abab672f912b0875694aa295b51cde7a14daaa56568b5ce4bda285acc59c99c21cfe4ad42ad12a4482ea74be2744e97cca9f51cdc314da56ade9629b2d0ce55ce42b85719d7b2b0935eab6af11)
(k 8 5 12 0x94a944de16c114b9b8832b6ae2b69a194ad2170f94c440cb0b5284fd4b9b8ad4aeaf0b0ad4ae96574a5c2e1f2988cd43fc96ca4da4d4a3528ff5b83255b3f0f257ca9a75295696e0ce2ea8428652ad9abe6724a421443a76960fe9d106859fcac4e9573fc52a75061fc871067b55d544293a126852ae9d9581625736ca42ac35a1cfe9d9f83993a7b52b24569571933d9589085e99e97371464493719294cfcf6874e864cf44f67f291427ca1c4ad7e2568932af50b350bd4f895a14878ab959b41b50ead0f64a93b43d12bd9f92b1fc95055a8e6e2b6de73256a90ce28e6e20d3a27c41d54cb4b52cb622c5)))))))
(br 118
(br 135
(k 8 5 12 0x47aac359126112f3aa1420cab4f89da448da5e55a7ea337090c54d657e3e1125320c6b4fadc908892148a88f97956925996e10a9f25a17cbd2ac834f9e66f0b10a3a90b9692d273215b8428b7a5a5a4ecab909e66eef08920cab03f9fe5d299213fcd642d45419d53e157212433b1770893fcecf33777c9c3a86b868598d6757f8839d483a7c83a249755aa42165e09f5b86f93c7c6e9de9796e7f5181499091d3908197c1d3e4eddf2722a4291e1533b52c51ce5de0caa51d43fcea894fadcd729)
(br 141
(k 8 5 12 0x4545ee04479674487d2ef3f1129f044c166e259dceb1f0e90e994c7e8a23cda414b188b1f0dd47aad220ee911f2204668f225465720a529121450a08548d46ae9b8890ea910ad4f5ba8f10a448893281e60aad23a7c418a528851b74a555842a7c32a44489244f92242d460a4043297494c14ea77939fc4867213e839384994b3912134c04a224c8088aa4c9f131128a8913294aa3948489dc41891214ef7b1069f083429e480841a7d0a89828404f7294e45d112122a124e3e9f11e23d26375ea4f3aadc4490a485421a4754b8730fa49cea9715627cea2429f2ea263e0494f9d425c4b924eab310a1a47524a0c9b90583ab5264dc4dce941c9c238898083ac143aa6f27419244faacfea9)
(br 147
(k 7 5 12 0x11327f0515b4d0cb47841ab67e2b5de414829953ee9056ba51e3a5df5720a2aa13f053fcfcef748f93bc863a4f923e9f282efa58e923af914b7cbbeae91106142e947941534a0bbd221565de5343050bfe9294d353e244529cd4b06eca4aba1a7e3b2113e4ed120fb4d7c874a3a910739f9dead1ba5696e7ca7e8a3e61a504488dd3fab41fd5aef1022055a44a7e52a3)
(k 8 5 13 0x4dc3fa173129a2dc42d22194ff37a58f90ab548f907733d266e1fe631dabc4c9894394c142a64615b579b8294a09d693578e9371d43cade7321156157579b823e727520aa5a443a87548d4c3f9052d9fe9f5bc7c0ab41a3ea9a29222b465204296765583ea956f4523a5ba45d21226f12d9fa7cb751c1c5689129a759ca263fd394b51333890a3d131219c882a451f1f5b89f145a69fc9ca445048faa68a08a8f0ca20c89b1a7cfe48c143a94313ead5484193144a7ca0a44ba2442ae229f3c941122ab156799cc849091f5368a10685a3c94a169f3f90b083b185f052732948ba66eef))))
(br 110
(br 138
(k 8 5 12 0x9087fa7e0a21e7594a244893991894ce482a45fe1a47d3fe22ef0ea1fe951467d1d532297210ea94a543e94699498478674c83ac4e52266230f03bc74ea868571a6532108899532a344adc4f84a87555ce6262869f8b81448f3cce43385bcad46546261e4ea45c45d26731173aa3c1d4e689bfd2a998e834a7c46cee4287fd0c8ed05014a898d0d01bca660a20b3f12ab2c5cb288f4cc3c559fe13eab13e2fa1e999b834a1434a243ca3c3ea644ca562eef0d254c4aa3d32b78888311e50d7328693b2d2a7522649e0a690b9bfe262dc2dcee758289f08e8474f8c4b6754aa66527f)
(k 7 5 11 0xb716f05093a460a88895add271f25612a25cea570ea938b9394dc9ca0a4e4914ac5cfe1d499146264389d52b2911dab922122752527144a3e2cc2555d94bfcff059387511d3aa548292f49e3a9c88ea565a0f2951968a995bc042b2ef88847c9c7f2dc1454c9aca2a5652ff1320d6955bc46030f))
(br 119
(k 7 5 13 0x14498a665a1fc98922653fcba25757123051065352a2ac55cb4559fe7d35c0410a73419052ac42a0e5a1193a52a650ca55a0cba08f8faac3a62e42a0cfa7f52841c3c296af0507ca952a1551f010697c820c950677fa3cf2f93a89f3a44dea6730ca88a3c23cf2ff828654b511204ff1fe41c9e523e5451f24a4caff11e3a4caa512274a062e7f56895d5c49cd701088a7e8a4890580a257b15)
(k 8 5 12 0x20f454b86f93a94083aa9c57a16612a718ec9e0b2d0952f4ff2460a17a7cbd45e9194b52a4893756c15271f12a2460a16e42d4b1d15a478a98dc145b8b77c84faa4b782c7c28854cec48be490a0d5a1cc28b057ccad4b270b63c840a556e54c5d262dc29556f914a2953f12a52a7e6e27c47a956f05122474a2194912e85d1291760a40cec82841c152612a732e902f9568810a239902951f47c87d47a0c2b60a6552c9c7c84f88f41be447927054a832a055a1a4950fa8f08348aac558833e95a6552c5cff15)))))))))
(br 107
(br 73
(br 126
(br 130
(k 8 5 12 0x3641e6764d65eed12b1f86944d1d4c66e3b60e4844860ee1859cc1ee6e4648c992ef26240a2e7626cb69028b97870ae429ab970c1e1685276524afc866e226b777c545c8a091707558b96c8ab17b157794117331709171bc55513a08892666345077a26823649dc862a42cb798cdc3c8a1a766f8c89acbd0b98ae5db271562e48bd35b2505174d49788cd76a69703395c4b85d1e4f69fa98b90f60f6b91b4ca7f8b9cc3250222e6e2644ed46c93fa15da121b2cec649722e6767f3be2b3f)
(br 112
(k 7 5 11 0x10790d4c10a4b9472186ced1d17e4845e92e9f10a90cfc216424752b37888b947490946214f22657e28721328909952b3f8bbb44285f8a34fe770d938bf8e8bd2c31d1520ca3cd954117a6d93cfe2f0113193a7a214568ad3a86b42c1c1e489262751129539886a24b6a1a7926241eaf5542af4448f60d67372856d5c794a847a245365656d5d0ab990890c1c4ae0e2147547c9d7f0b)
(br 118
(br 139
(k 7 5 9 0x16f011e3210734b572a2af45c8b985a4444de29089aae57a2e490bc5234d26a5f8c91438eafe920d73b50e43151324a890d4d92364ad25478c4d722ac55c9c0f33d40a14ad92a1e49f2b4f62265344bc58a1b2224b691455533f)
(br 159
(k 8 5 11 0xb90898acd42a62644d2144931193139ad040cf3522e268c8254e657888bd46488c841e4f612f2112e1e50abd45c4d3f5313515ac98a919ac9491e32d29a4b531ab8f645546898985dd16abbc4bbaf49c878a262615b131226d8ab26433b23217288cc519ab872a5d11bb8a284ea652f139a8c92322628c8b29789a748c88913a978991364bc50a23244d928519345045a772d898338830ea9780a42918cbc58a484244dac90599dae5532f)
(k 8 5 13 0x11d2fd2f119978b798dec839cc4be3a3989c2b6169d84ba3a988a0cc457e3b498ac4c4ba6219255cee2b2122a1fd6e959b85691398a1462a5c4b89762a04aa919728ad4b8ad54ae65e8b11d4552a09788cee4212e22d0b3b89bbc1732f4593b0b79dc4dde1cc90c448593742c4e9a10b3746418a853cceca989fa6cbd2e554aac2cb710a4ba7c8ea4216e8551627370e59d85cced538cbbe624ec4f85fa149da9cbe0e2fc5e931afa92282b790cdc909725c6169f054d851e4d572ef8accc1f5462931509acc49990b1544d048ac756e0ad90c54315e25c9a48389bc862b411922b4973c6431d9d9138594d3241bc978989716716b929212f1990bc65e0c542ad65f22611344d7de2227355cadc4bd0a4c41ae6ab95baf44b895838915e8298bef15b9d53e465df27)))
(k 8 5 11 0x22e419728110b211728e8654c9ac1d4ca2a5078ea544d65e4abd411332a158a8a9eb110974be66408b78a88ed242867990c562e1172726286cbe1654c80c5c2265a1cdb23662f1377af444848a2642a893f8094318a8902fd7d469f2864797f3f8a84092144d5b158e89f854cfe5e6b10d32a4f1729299c742730d1ac8bafe0f0b093a262e2670b21649e2e859e84362e915fc55ea314808a9c4d8b4d08ec4d8b1115b62c5ddec9))))
(br 120
(br 118
(br 91
(k 8 5 12 0x2523165b4d2730d12d1e69b150f64de421ec3a906918ccbc418ad15a1d5726517241a469a1173b8ac1c979360dc9497d124a84f9d4449943a890a3a893293510b454762b891f83d81bae512750a4d14ea41d2b713591510af90912d9ed5b170349ad1222e890f245cb690cbc1a4b7070f98ba0f394a95a02ea45132f23a8b0532485d2fa7cea02ed36268922e3cbe47c891a68c9b989556e2c2434143512244997ccf50b2707b095a587b1dcbea757)
(k 8 5 12 0xb92a42462e9b10a3e4fe4658a25452994529f34b101a5a461edf2c58b8144cab929a45d121ec89a25920faa52768b92d89a24ca0f717144f2c597a8c8a87d12e651d65e464476271512f2f5491509fc5e267b3f87b1f31710b1322715649211218bcdca9a825292913f8bc64f6102f928a40b25292ae48c665f1362ab42969216d152764eeb20ba7d1e65e65099459d5724a417f1924e8b37cec265728c84aa066a14a4c8a5a48d90fb595cafc8aa567f173f82ea544aab4488f2c954894922a30979ad464bd2328b1726d6c359172da558b07))
(k 8 5 12 0xa329451bd455e1a55e0e1cd3d09ec4e7e6b5690d2b55751b141474356c5497854a960221451a74f501e5474b979354fe0e2de030d628528a0a8ce210a9f4ec1c2770709f9dd3546ad8ac5c28d3a4850108a9ace2a352913226a507148d13a1c555b1d1274e54a6c91314625644e333b2deaec18a8ad10a28e2e49d6e22b3b24eb7abb04a58b712751aae120a393cee1a103518bce49188ba8ce224f23ad8710d649e46a315791a5224f234ea566b0709d84851c26b655c55caba8e13132af199e909514aba6ea327e45c38aac19ce2274d67951d6c4b956d986cbd8af9))
(br 114
(br 130
(k 8 5 13 0x10a466925256245d2716d2a45e2a0e2b16cc1c9187b10b458431a4fe2529537c55da484a4a423d92791c2c719788b88b13f4593b848b941939fc49cfe58b643f8e20ed589fe2f15292117439688b4b50a2c42b5da8b8a93508558c844f9db2da59570e29f07139a2d2393c2e0eb9304989823bc869015c89192385ae65a6542855c242d8654585890ba1d3e5646646b98a84a6432f1218ac5c1842562a454c2b94fa2f430434db21838b976a524a42462e55cc5a5b07a7ae62a65a59014242c53f290c15348ad0e2e075248ba950fe7d4fae422c45bb5234c92148c1d47f5160eed40458957a19212453e91c55722431548d2f949944c85c8994ac5c861326d45aae4eb7)
(br 112
(k 8 5 11 0x7323a4645ca83239f85c8b93da833f8bafc1edda1552ec861642ca38c91913b8592f21a18389cca310212385c84e33962ab4214ad43458a8717988ef2333915a9cc9c95d5e46b71464ed235881a61a852769f923999ac9d8bf919c44492384893c25398e93f48d1790d6ca289d909398ea558a45c8bc8c23cb95fc644e8bf13ab128295ab86528b4193c75da2b30d25422d190da893986b21a6f42c841fd0d58847a548b9742652a24f2b2e8fc274ca184baad90ae61707)
(br 118
(k 8 5 12 0x13b1726288ed9d3f77c8c0b9b2afcfe1de8962c5c3d87b8987b0b6a38c85113f918a928ca43fa8e2a06f28c549d8518aa2ea39c91924f292521ce427b11777ce58aad15a25c4ba64a310abf8c9524340fd21429949492989ab58b2f1162555a16c2da8e320ad8aa555245c4c9bc8ba8c45cca23d2ab13f88b13a8510a939532e4958b9fd7e10b392731d23a08951c76735b2558b071214286515b1912fad8b136c5e6251451c644c8a3428b141c3485ccca289cc34ba4a963278381b54d2b6526908547956a90b6272a6d9c41d2d2a0c27f58ae62ab7)
(k 8 5 11 0xb94243a927408ca9913360ca4195228e8652153321042c8d724e4a98e8a90ca56c8456a5f339486d20e36995326b20210ab9909014855649cc112722e6690c565207f3ad041b5214c8751749ba0aac908ef41c308b91a62b212188b8db430db07a59963a9510a1fc8f21a8a8991326f9090d6ca7445e2a0ff2b45cde40a143986d3d8a0a2e22469a686937c350ac58382431d8388e9867224e5141c45d1f152ea54919de4562e4248bcb57254c2e47f4d45e1a850268fd026d14b4294b21b3383835a6493ca6462af3322e16d2d99d2c4a63a42c862a08541c3440859949331d369956eb1))))
(br 108
(k 8 5 12 0x1462ac8b9571588b148a89acac4f6ef2d2171505b5bc979682ae7b238acfe22bd04365b17838a1c5c0e67183896c1d2ab18292721693c1c3688ba7546ab03e8f32797851a74a583b140de5d4a882c2d4ac17cbd425458c56224848b0e6ef1de043329852aad2384ccbc7789f99c453622ca326c22f074e883c9d3245c94c4422b3f8bc1d2a7f5f84e845d2d5a3ac648cbbc56aa44a8f611785c148ba560e22c88a2eef0c21ee2e7f51cb49790522eef20e7f519191464ac1c54a5d5b270fe778454a8379fca18a94ace454c5c47c2e0e21648e7eef21650e7e7f2a6221fc8b22e1fcca950e71356c5572ed)
(br 132
(br 112
(k 7 5 11 0x25a4a6572312910b4d5e87924e2ae732362adc2fc811d49512b0b5e89725448d3796a158b11146999231633509711f5b328614aca57a0859984ecd448963293891d21a4366721ad86d1e52b53266216572362c1c31642415921ad2e41d6e0a3aba66adb14939119f9464aca64612141657233e616ad)
(k 8 5 13 0x2c4a318b3f18a2c49f83ccc09f8ad344fca64e26eb7a9848d3c163273153f3324e2dcbf94ce64614d939224dccc49c4aade5b290856494528cf2c597be4a68ab9794d22e9613f4d11ebd60c2c4289797cfa2ad4d7c86b14d7c9f5924549b136c15e8c515d979293eb24949438a98abd9fc445b87f88897d444bd46ab62891c9c98825a714ac9d472f0714bc465229b2713793b061705064c2d5a1135e8b144e2b0b23a368c1c5513a6be4307159b84b6ca11e8920ebf15a1c144c447889ae34d3cc56163141e62abd0bd8ed4df3335b85ed7c628b14ae2ab71922c48aaad8a0f939ab73d44d7b0b17a51cfe22ef))
(k 5 5 7 0x444254b78b93385890a555516123ce279a4af408f5ecce162f6460fa81147734462ef9))))))
(br 133
(br 65
(br 126
(k 8 5 14 0x13d040a247545d2b53027e83338a85590d3ac1e5ec91334493593af43d912225720f65c9ac83a42486671d4156ee526e26a8a915a4c5d3a0aa9d429270c98bc5482c1c49e0a57cb1c5cd6324ea8f5586511264a753e4cc369138a95325a88a1512951126493196a449896f4489109ad4d2a899c8911e445a2e898a86b144359d552ab24e21f158b9619991d12142cc6a68f262899278283e8db15359150de9544ae56e45442890d3d3e28721215398bd8cf6ed17a21499af4be2441ae429d06f4bd3aab13a4350a9f838275724bd7a7109d90841e6643642bd4fa151229f6316a4f498c853b3904e97321b1a14f6e1)
(br 96
(k 8 5 15 0x8a9099eb1499a1af522a2062e4b60a4143e91f1577a945292d6288129a94be62a26f4d26f570aba0687098288110d4fc5423c894ac5c88895a891711f3d8a88b20612750ea47c15ea4348ba1a7f11935902751721334fcec548a9998b94f9d4d61d48101ae9649204eab94ac74294fe27cea0814f9d65e3bc3f823a4e75a0a2a0eb2f54a2c4e67a16b3d93a5e9f3586b22a8117217341a493322a81a1921979d52b290a5d0e5206127cba7f2422ae91a563a755cc15cab701951309065a5b665a10926d12364f6810953aa3e2a4cc45aa70f0654ac248490925484994739b93d86a25eabd)
(br 91
(br 114
(br 130
(k 6 5 8 0x283270ba4fa932d5cc1c96890cb4c22128f0f6b94287f12952c6448935abc244892d42ae62b4329a4a42d69e9f93aaf23)
(k 8 5 12 0x2e49111747842bbceaa518a0815ca7c248aaa53acbc1ed2f5a83eae53e2472f5487524e91a7cab10d3a94911793ca69a1da599ca3c4a64e8a885455de49d179ccf4239294793e91cbd4a6b0ea5487f9c89cc845ca4315768a94e4a9c1c9393990c8c45556282ab23cd24e5094083fd05235c9763a0c221236d2d2d8a974174eb2f24e8a87f52ce41464e121939d47f5295d06ba4c862b4d94a542725f779331447b4f8939338a91536c248bce422e619c92384d4d024744850b4d23a4dc8aa4685a6bbc484ba475074555214b1d2a4a9cb673174792148c96836ce62b170c24b4a24843dc74ea9f5c92113e852e425b3b16b17a9ce4296668b9333aaa61a58c4e6662725f93c8c1df43434ea256724b47f1df43424bb151234f899a7eba23a8b8f50221b5d11f153fa94328814d9b652b1))
(k 7 5 10 0xa497a0d68955bd44b442d5e861a4479d4ab0752ae2a6d11540a256a135a1c558a5ec4554b3aa3c28689888a5513151ea057a41475091a54ea52d635309ed4ef60da510ea414914497516ab17a4f89f0b544a2e862d52325261a9a05eb09))
(k 8 5 11 0x5d49c45e724f956e1089a48a111747855d0d1740c7445e3a52c3672b120a484ed58cf6254751ed56434388da8114b4347b4f92a42c1562b920a7c94a11ea52470d24e96c14253153dbd48a91e21a4f9c4283214e9edcab9588969ed7ad914a8a92d2a6f53d88aaac3db14a189b3d94387af43d842a257a25f2362b845595d0ab99cf5921ecae953a1cf44290f3d9f562454879ed7af5848bd047c55135e9ec53e2a455722434f13654e430f3dbb5b311))))
(br 57
(k 8 5 13 0x8aa2eabc14709c45ea545a870c25933917a2f4e13d877a42c908143cf6b112abd848bd3b5b3111c23d57a4dc9bbd592fd056b64f613eef5eb046086c9834b3d8d90de7ec843b476ae64f058384847537c1c1bd122b50520a951051ed126576bf4c14c8ad1c238477a42899d62309090a153220b373d62afd649372430f1829f1b26090943c76c85138883a9335743dfa7b5ea2c116c50817a9de9b17a5a889a1c3e122f44d972ed6c932266998388a91589a0420b3540876c844b5da792df054484e9165cd0c4560a22e2737ab8ed879ec22505709c43d8d64160e414838328ba6f36b9572992a63683f3841f8de22c8f431c271448ed8a9432b33318a2e5db8d18a6f1db3583a55faab)
(br 137
(k 7 5 10 0x24e729dc779ec729270f6e57ed8c3b52a3b56e24ed939532222979327758cf633192304f610584adc2de12abab92724e4d6ba49e62293331521f55fa4d5e2b3712f5e8a94c896cbcf6d976893bf4558ad112995cbb5ca8b)
(k 8 5 13 0x1dabf22254d7ebd1f21c62ac91ca396a6484394769444490a72d34ba45490a14ea8f11d84a2a72a05deb717a30494af52a1db270ed4c8ed5ea551e0ed508ed284be5d14a3d57a95978809722266e6512d45582314b584bbc9092a255721d43f4ea996093928275169a785c9a44a9d6af218a8a50eb1d12a52ca44f5ab956e8b0454cefd958d9262fd1377ebb49c9390da30c469e15295339193f43895c77530bd4a9621adcb2b478a910f47c55071094843aa2a90bf51e571154a895368b90ea9572adc424fd388753646ca64408d9424f9279c5ea0754aaddcb2f45aac252b71b272c044a56e953b8b719222a9cb956f337793749c72a641eb0997915b19ec54e1254dca2522c66e9cb95deb721897a6c5265e8f2a73303aa6f2fabaa6b718ae10a9243399580ce754ad4cef5b92b4cb94779574d92f4cb655723))))
(br 91
(br 118
(br 120
(br 81
(k 8 5 12 0x7ca0c0b65e8b95b83a4445d9244ebe3087b1171aeb6831fa45c4a62f4ba6c4cca89098c5c8b994ba45c8a91590a633b34898ced21264ee43c9aaac8aa633b1e4ae2367cae4454c23e49ca248b1d23a44e6221f2f7ccf42adf21dd124ecf357358248cb1727c9d9438b8798ac84fe950ae0f53245c52e72953087b1fc1fd0761132418f6264209074d2524cc7676433492712916d7c3d93e1243d8d74d41cbc52e620c3218e84d314ef3b0539085f1831fa366ba588ece497d3455dec2ae634321c5d12a50fe45c7f308993584bd926bb58988ff173d8229dc324653b9ec3b9fc3f8fc1ec7606980a267a6b12fab9168bcc67685)
(k 8 5 13 0x113151ec8c89b9ee425d045cde422028b3c95c52cf27f12218b5d0eb31508910eaa1978a1c5c9485c9748a912698b95423b438789cc86a623b0f97d744be2f312528b921ae91545e636f4a88ec5c8ea633b1223e42f9d4f22631720e8791741e364527245e63214ad4cfe49c2953d45cec3f49cbe52a1524e49f52c84731718a48494c1d525350f2725251b4e6b643475a6c854a11d9ca5a95b889090aa912f988f987a567b5335a0c1ac3594cc5236a54488b9eca548845d128d9ad2a4ed272971725298a1f2f045248fd4f52a1faa6c9c8dcbd3e6b2764c62e4eca5c5e4227c8d91b989f2499b8428eaa118a910d23591727c92a5a69fd064a537055c9d1d44937a18a52ad37a6d7c2b71d15d8aab48ebf61f3b09149d9212219b24ae1f231636c935cbd1713))
(br 114
(br 81
(k 6 5 11 0x45441e3b3911742842cbe322c48a890cbc41e1e8cced0a83348654cc341f47b20e961fc951f6722729507b9c9f62ab912a29498996962967229a951394aae487a462b29)
(k 8 5 13 0x23c9b06932a2ca9a5e7b0b9277218a88ccc445a43159395c1760a7f24214d978b934c1c2e52b15219154d87d11d3aa544a94d1199c9854a4662b2155ccc163398b915a18651225d2293705d3d88f58c5c9391911e8597d0c45e6353908989443ac7453cfd5c9a4215070d3154a867489742a6698b89da5f0fae91521a5cc5e62b1ad89cca49ccdc2e56241d3119c5c4a96222eb15ccec8288f2e56220a58c54da45d4a2c44a9155ccec8645c82ae60f4323216290cc62e41e1f533f9271de2e5173b0955c858d3d1e94c5c2162e2971712f87a3c8a2543e90aa590d4cd6243190b1435191628c8f4924648cc350aa525e4ee1a8cc1ca0935589352e4ab9c8b9a6894ce42e5174d9dc566683))
(br 153
(k 7 5 11 0xa990c9b91d64832c46424ee268b0c9459275583b9ac1ad16b99da8c26aab3b88d9373aaa43263685a9a0c0a79965e83428a310a834de224bc9aa5f272768589d34475552788d9539bc4489d150b311564d485418939a5460ea832e65f0713e5051e5c89a9444de424b459462a535131b0a6a8b558226c9484ee4c516ab14f4491d1126945ae67715)
(k 8 5 13 0xef26e3be0a43c2ba6544a2b374ad0482889416cb172421379da2e8245c534f9fc4a8954796b8da4e2a43bd57419d9ac23d0a45c4ed122250b0f4a84f52b1b2370713729f1b42cc4fe2e447a5436834995121a51e852424be0ea935d4c2a482a152a4dd533f87f0da27d1249cfe2266e950fe913287f1123fa7c5489f8aa557222a7f0f643ca9a9c6c9a99225527a692f49e624dc87cee2ab9458939271181ed12912373517d6c44854cf2891278dcd52a6b55c4c284f6989359386d978adc9c2252a4d64e3242f94d80905899ed0b2f2b8969358ac3c3384c9f66b275587b29a9393b49c28cd62a6b0d29a9fc8e9074551b0ae919aa5572a3))))
(br 138
(br 81
(k 8 5 13 0x475fa45d0a214fe43517065389137ec7512b5112214ba0d2890ca6b4f83bd345151245d0a6b14544826d352255d3d42d6e46c502acee95a24949562ae875f5a88dab7439188503593ef14496a3c50a5d0712c5122827f42a062ef5156112c114f0ee8144bf6b613542512ab058e6a8114f44cadfb17173233591b48c7ea527b252571174494aab03fd5e124dc55cac3eab723065608c31744a05eb11162a58955c83dd7d1708108960994f62ae8955cad233583e902b910a4a4dab12522147d5c8b9ab9fdcb0515795a663158252d270a13fb05ea16d2ed35e2f9)
(k 8 5 13 0x122e508b3d622162e58295c8885d829fc569cb33192888f1a79117787ab24948f164d0e4e8d847bbce5202f149c23cef572af1b358e599888bbc2bf4d779ad331e28b8693e49ba3dde4355c8cab9f21ec55be51616a8b07f2b69af978c4c172b1728c91cb050fd7a91129b2934a54b18b848b247cc4c185021fb17888f17ca5472ac6b63d413f3b72c143c64ef912d789ca26aef3d5fb1709f14af9a58f978c4c7293e1e51146dde39478a7eb723358650ca9f0b14f8fd478c90ba4ba1c5c27e5245d1e0a2951d460a7d72e50ba535f2f13f8c0b15231628f3966683))
(br 88
(k 8 5 11 0x88a24834c62ef504a9b5078e84e529ada0d3196b846294d26f578289688ec8e3626c48d36791231e5468586b144e63646e5211f1d8388e92d94cce46b57090d03ea8e368887f0fa86a8df33d24e5364649c7b418610ba3ec9d47297ac243d87f215462632923a53652950ea358610c284cf4ba8f25a80907266958eae427e4e1d5524249f25a28e47011094fccd0b0d41891ae5271235ccb484cf4a583fa0e4e1ad2724f3197ca60ae5)
(br 128
(k 8 5 12 0xb596c446296b0f424998c128e22254c1044d6d0aa38bbf41172f9680d72f42af410ac5868b52548526c4b5362d4855191d4a9de672384825f1b51a14649561e44d48599a550626b370f6444792ba15461e41472f8da169a897eb8420ca304a4f61eccaa38ead51222428d131d31646f102672f10a45c3cd72d0215072f999470d529394b49993328e5f0d9188548c2665f0d085534ff2d13627d064bc9b25e6b91c9e0ae5)
(k 8 5 14 0x5188513e4165e6b4184fa0c8ba8eb7110f91ad0648444aad470f27a20e0a4a42855694a8df22872791c242162e49cd60ab4482b35b55a263a0ca429762ec951bf4267434591d5181e5470d1124cd2aab09ec9cda868a194886cbc97d4d061467924e508714aaae66f90aea19279492d272ab99c8e12e1094be61e4a5050b7ce556f984828d131d0a388840c469b390c9a685720451d6e22857ebbc21a2555733156a38390d11790884aae4e6b097a0e4e2ae735b1194190925f19aca5b3391b944d446d0651d061a48444d0651c3490a525da684882e8d289246b6a38390d1de7b0ad9491b9e9ac436361ea5161a895183b9070d48d6e4614b8994622e832731322c52e269f0e2295121a50aa3adc3435a524a61e8c8858690f46455c3506045d7e9b2715333a9b291465061e12a6babcbe2608c9465f2791cf5f2f1)))))
(br 85
(br 126
(br 118
(br 153
(k 7 5 9 0xa0c74a0c542a6424c63a2a45f94767153218ad848e91d14713a289cd862b3511311f155c84dc8445642c91274485d112c564a8e82484505464790f8ab263b3b1521724a9cc395528f4484e92a4c9ce6243c9f09b399e41731d3388dc3c5cc74e6954b9594660f53)
(br 53
(k 7 5 10 0x64c562735013eb98aa8c2754628e27459ac9c28d1dad8a2d262a106b944c1e27b5ca27350a344a6a3dd6e7f17043cf7634188a9158bc3c8e91d9ac9c315125749ac548addcf6224c9a0cfd473b087cf42562e677889512a8f5493f2a46289f4b86f54c6e2612b07172991134e93d4a865226b94cd6ce753)
(k 8 5 13 0x8bafc54e6e1153da262f2110f9da8c4489f89d8b9ee420fc48c5c489174e99e2627e9da75476122e54cb1c5e4246d4646c28e824ed173dcfe273523a49d3f9088ec3d272433f5191118a5f8339ccbf96c3ea623c39c84147458a85f93b51c561f1d17e1553f90862974bf0aa9fc85e22fce67b8b84ac7428e2a8e8454f70520e6f3b11290851c563a4ec4b57a733dc5ede430890ef8aa448a9b4629e6420ef158297e22e7b2624c49dc55221b4629e5125304f4e87b48d862603eae4f69922658d3f13a798b87b4ca2433a54e64ed2707b112c59d9770f6439fc5d4610f4593a7b1213a92d5ca642e5224545f9cd1222e7b2a62262e733789dcfc4ee7f150cf279ac4c0e7359f91d938b09b41ec7744b167612a62c844ef024d43ca4327c49542258b1b8ba8eb657)))
(k 8 5 13 0x48454d2f44b14204c528249e42898ac5c54ce212ed9898a1c04a1c5493c4e2eef11751851a2444cdd2f1162254628d4d41e5f1d06b4181ac868951c5d8a5041475b44b14a189123e4222444b142066a9d51c545a8a8a2690a2413551a24a659d2baba762b1d78943444a688f8bc8422410e9b1d3db15dec923a25e25e714bc2493893cbe12bd9a92f2764d4a997c1c4d6be1953593a259204397a5c12a6d5185a97b2f17a6d99cfc8e90f24f1d9d86492740cfc206669797a7499897ccd7e192654e85fc9dca23a730bd97909399c4475355ca8d2a8980b8452656524d65064e1029728c508a3449ec1cd2a3d95c9da7e8a8f64ad466b62873117a6a5484ae5b305))
(br 136
(k 8 5 11 0x146b1064c55624cc4cebf154d8a362bd4979074b58ae117a2f5de0f27d0ba3887d3ca6c83aa423d7a4145e8975aa3c1b57b29a9bbd620ba4ab841cede2268b25a2267b5377915224e15a8b11de54c5745a84da7b12a07d2568a6b7789523a5d1f56a0649ae7a96ce477c54daa362c2427e8a9d49692ea51098a91b213159ed344d9c422a755882c4d71541a3d7a12eef05577a6c4b8ef8aa3c908ef5c85cbbcf64c9d44ba268ca944c8b1549214da55dad9)
(br 131
(k 8 5 13 0x70d0cf10f151b1462c5c3c4e29488ece48cbc5db530bf0b570ac51517eed398e11c276c8d46097cfdc3091eaf104367ee184ac43962f1510d4867e0c9789c6461747b19d46c508aa8e7691a2e2fc5faa41ed46c578bb4875b2a619249e46192a397b86123d5e21925484aaf48ead5c3095883d592a38a878a7c56cc93844a992f138c8c93a2e0f978a7c78a2f5b3884ebe4485ca5152384b852aa36288f13aa30476728951b1428d7e12aa362bc5da6b09d979627a83a9c4c504e9c58af91125e838a7438b161ae18487326449d15a6bb5cb33)
(br 81
(br 151
(k 8 5 12 0xc50a162c244d61a4d51d5285be9aada56890a54e90d44c8d8af118a3164e3149a94a50e47276c9cb0513a1926d2758a1029d14ac56c8d9038c266a11943cd7353e93d2729aa961ac578be4629622053125b3f1eb2b4e88689ac653b3f2333309d8cce5ca2d48ea5423e72b112a4b420d42c9369331428b13391a544149e4ceae4a44d6f35baea24bac5071050de6b65d0a1d6cba6162848c4364689b0851abb14abad64e27f293949193548d2ac59ca7612e1)
(k 8 5 11 0xa162b244a8b54e89bd6c58c9d8ae113e13f3576b6449d8a29429512c564bc4938528a52568962bc5923c5da14b6f3242256a4ad8af108962bb4af17123628a18a528a898bb15e24d51d10196a3b3b101267358cb94395359f91d11eb191c25c23d4365eb273844eb242469fc248bbc4f610d52bc41b6b221aa59da2c78a54aec57c87322b3b27e45563232763167e3bc9fb16df1726a1f23ca5450c908d73b878295067b8ba258af122e8c8ef103155cb65db39))
(k 6 5 9 0x21276a2e3bced918ed9994c649e23bdc215291c2562415b2152b11535311d8bbc5da152ed99a0c43c48d1d52c0592404266919b602e1728f5415b211d52c044866a25572ed3663699)))))
(br 79
(br 81
(br 118
(k 8 5 12 0x7e9ec8a8be950949eee29d1fc1f8ae224571995b3d9942f8ad3d84e9ecfe1e2892b9e41132932896a1442a25fa1ec17e6a890a548913449942948d91b94a24d68378b144289123652672896283597c454ae0d6551945f9a8789ad8a42a25fac911d9987d1ee322243d889949958a6c899835a672732893a7593350be99a15fa11b35bf43b889328891068dcd420c91128892445394d2cd6c578cbc4ce728c845d0b0d27329629194cc41562796c853d170be16d2a12b1b48cd4295220cb2d4490a57adb15e323)
(k 8 5 13 0x8d9ad232460f75140b64ef10d4ecfe1ae5ee50ba2b4c56c8c51024cd8ad9918a524e52b642767e214429cc8ba74bac57a8c114a13d2ece52a41d1224e8bce48ba1a4f682436972f139938a58b9fd06c578be4535374342ea043f87f8da156221a916283fa140e31b10a911372ba262ec57e917086a4f1b5281dc9a9ad3b177e96f09da766a215fa17637173fc5448e4e14b0d9789da7413593a74858ac5dfb0120e0a3279788d9ac144ee0a30729e28a531b35d6e4610d275060838aa74adc348abf5126b107c187aa246629a9cdbe767f8bb15e2c90894e88962890ccc484727b252a51a44e6524ed298c91980a056a1f383086b14f62028120ec9c19ac2d4c9c1cce122d442a0ec920f3b05a9ae7e2742750ac944c05fae1))
(br 65
(k 8 5 12 0xb53c43c6771517ad90f544862c5462a259270bf478a2a3b4366763c49f638c9097083bc70b16423856b1b1ded9888c93b43b497a9c6c708b97693f416e24fe7b637e9ec84a0a7a8c50f123a9562d141ce46d97cb04709e21e2c98a8f96c8e17e83c62ac90d28b91b7089d3c592890ed78a9483be50a4351504fd1762975e313609fc0a2b1649c26c8a1a75ca22477b244853a0d72f83b85fa3152320ef93bc4e91b868869815ecd486c1d11a9b84e525e4bc2370764a75c227aa7d349d25e8c94d3243c912bd8d91983d4ddafd42841d2f7abe58333)
(k 8 5 11 0x44b2477bb4608c25a9153e8ed46d0b051da3d472bb60a7f0c93843f66eed19270cee423f4768ea1cab932532444c92e4e26b97ccc608c9386421c309829b205f99bf499cdc82c1dda73044bc5921394bd8af17c8529fb1b14a7eccc7b0919792f7291b1e24b8f73f7ed4ddb13182202c910178bb65e58c405931b2b899304314bd609db2f99858b24215127eb8472c34728f9568f960864c046cbe61a21421647150d94c8a142a248bb0636570809db1b35bc4a6254c92c43dbb4728ed3dd0c76a0a1b311589835311121642324c18dc8ce69b)))
(br 61
(br 145
(k 7 5 11 0x115147014d9dc839398b8e11118ba6d1f63202609b21b3051c24dc04ee1dac51db35078b160277abc6c3c4b13258a405c222a88ac4c94d8b13bc6490118b3770a8e36570ee0d988b14e1b182758ae11e3178d88b917789da5890764b149cb844be6e3bd5c11752b15da4e4a18799c96ab170c6d475b)
(br 151
(br 53
(k 7 5 10 0x728e51930970884a7ae1588e13044bc444e97afd62864bc44282ccfd92fd7685eb0427592fd05ebf5db1b89a0c435e23c506252c539562137092527eb143f60244d8af164840b9484b2414b295aac42d4ba10b3f6490d72b1410ac98488693aa5205ca1e442592857ec05c20da10a895fb841a48932b144db645c90a28b3f1364fc9ed150b1b64bf4449323f494b159246c52972998bbc5daa3)
(k 8 5 12 0x1eac91e22f5b3351217882165a13a859fbb57a078c4e7e2161eed64bf43b484ac494a12c951876884c35623c592a31da78c4eae3c484ac412e76bf506bd1da4a6122771378b267ec5161878b1a98ed23a2d6427e8551cb2987841862ca4eec984a748482749162c25930d51b842056a3141fb218091362b25e2444e53f42329d52902275faa3708e1146c5086b253615aa312228ca2c962bc413a8510abd02ea153aa39fbf5db6f27e3845ecfd16192132f176bf47897a3c592c5898f1105ae9cab10858487ec6d8a404c578b24425921fa84a145a88564a76022d56210a13b3d435933f21ae562b848698a7e8851cae1878a508564bf63611250b84c53641c29d42bf426dfa41452bc58b1bb7bb54657))
(k 7 5 10 0x5fa14e505f07f78a1546159728e67899572ed1b260939404c5359151ded918a9cbc48084ec05cae10e14494378841921a1a258aed51a941bce636498d8c989b25d1fb131157edbc2231b778853bdfa6b41af48891d2031b70880cfc94a943589d314caed0b5868ed5c8e141c1dca1e4f92643e53a77a0db2b1)))
(k 7 5 13 0x324e517ad91150d6ed1db07649ca8516f768c5408853f834ab64be0e8506b3286badb1490c552218a8a974454bb491074548a854e87144c389b25d0baa9ade9110a9513a429ad7afd095628f13f8955eb043f8b1060c6d2b531fce641a6c5e8d92f60e3644ab14bd60842562202895ea14c1359171b2609623b4c13c5331b0e57095d3723)))))))
(br 101
(br 118
(br 91
(br 120
(k 8 5 12 0x3f53ea13a84a53ea14282890f4b0f223b455087b4885126e7b90bfc284d6286861447f8dcbc1d53e3768727568fd24f291fa8ea2c2d9fe4865e4bd0720e08a513ac6cfe41e1753156508a223aff6e87f23b21214114feff42d13434aa0c474d62649492f3137450894a6493d352e265ba6507f9489f0a2973c88b1e43c9fd321bc7b1324b9293dd152315568a10ee990f20a73750bf4112534f8ee11643a1a4452e529894d97a4e49ca9c543f53f318fd14ea4ed530f94ba844be9a22a7764a644dc4fa531fb1894c7e967b10144880a26420b2510ea9f56a2d0a22d0b1ba3f63e1d52e4bca69f0ee1fb3d8f90b93a5e13b7e93d9095cf94bd161212bd748fbf52f29ab4a58329fdba1bb1b9784c6bb572b2fd8fc752b13)
(br 114
(k 8 5 13 0x20a414c986c9cee475de122ef132649dc8e922245928b069a68fe94956959d848994a114b2914a8f9784892a6d156a514252d1f4a852e325362a75488a12e48aa0eabb2847e2a7d8ecec8fa4247d0723a1d5728fc552b5321aac8a11f4254649d5358cae60e52cbca7331159b88b23b378387b22eb9172a29d44862e4b65f5b22e21a5cc5c4657220f172430dc1cbea66ba591521647461afa3c5584c4c2ad5c84fc2c48821a555a42d66330721615b4b838a52770b1e88f12914b019dc350b2f9984a972690979490b5ca7c41c64954d2082c2e6e55a54a53b8b92953f3328215d48c749f12a1455a429562a2544350a6b52d0e4e83)
(k 8 5 11 0x45c7c50d14ab0b14752ab90759883260b373bc2c4469a386a609ea126a25ea647e3a955589116227e0a7d0978ca2a27c4fc660e1233b93a557253042a5e7a215354c5de0abaccc60e59d4f22b370a9c552a2b31d9b9598dc1ec613942a3c564658dd347491f1509555898d757221442ac6361733b8cc1e6623642d729f20a988b91de76214912ac9f85cce4e830a9a2e3627d3b26eaba37538a93b237534b84f63e978b96b22d1b06bb5a16b919242d228faae4f13)))
(br 126
(br 139
(br 88
(k 7 5 9 0x1391464f95423d9293c1428417cf28f4193f1509cc8eae3d87b055649274fa1c9da4e838aa74125122a64ee2a50e4f5522a93c743696f93ce506952a29d87dc6935236898082b9c3610af539c89ac04236a327e6a8ab24aa85)
(k 8 5 15 0x15cb72312e2b4a139acc74a5a2cd2e48c6b0d65fc2e733f02268691d6e8b2704b9d6020653ec85ca4b63a1743906b89a043951217c5f95d1e4148fc4d2e7d5c88cc9c72a4e8ac75420e5a9c84e91cb5713572c4c4e5ca4851385c9c54d7e40627450831067328874d6d0220c899d2812ac753a2725747c93921728e520cb9c9e730b115a191fa9a4e486371d4a92147ca29ec5562a21e4f0b2264d4978d8a2a16a350e4f1d48aac4e91e49c47acd0246c2483aa0c728a90aa122a2e51244cea9137890a8b154e4273454495c1779a9cc26a9d39d5e7644c456929cdbe4f0b020547459393b4e60e554832448f8ae2b1d558509cc2ba8c9c8b38a82ca24a393c750ec910e919455187513a532162612d51b851385851b8489a5ca2c54d62cc4b9ae3610b1310aa32726b0594e85f5cc2e4e9f))
(br 79
(br 147
(k 7 5 9 0x4d40faa38d8651ad012634189a248fb04164b128a3aa14a610a5f5183eac43aa749c93182ae455a629c93990cdc9ed16672323e2f8a1101789d43a97cb63043a964d62e48aa748551855ac42ca7478a1443a84405122c89d429d5070b)
(k 8 5 14 0x80cd5e217245cfe262674f8ec8c44442911a2ccc9ecfe4777082a3b15a990b0ea591e242885cfcab5d0f114cce131a999d4222d5ac110a3a8ae9d67e859ee26085a291d27b453a9058895d416624f67267116154b12626ca1c98c14a64141d516873d9f6462363313c573844c5238a890b250b050366c6f15083aa442a95cca8759cdc4e850c14fa4151d10ae14a8ab46e265993d0b945c4c9e86982cce469702c5058acdc4650546d2e22b339ba0ea622a2e6668711db393d0758ed9e669711210e254ce898f875242a6c5498c16673791bbc47dc205b9aa3246e3b59419152144547f3ea0d624dc47dc31b0952ce3e0b9a4d1444973318a91546d1942cce0a1c22ceb33f05cc166333859671d45150b0546c10b0598931a2cce4707))
(br 85
(br 147
(k 8 5 14 0x112a1089b948f5c836b2464d25427d11372844e6b2364a74286424153f9d90528c6b0ee456cf332324f64622b679990eee4c5239ad045f87713948646ef3e891081439063bb249a94144dd4919e2bf1379ac853a14228512bf3a8778ef9195c5666f770aca3678d6d3344883272915ccd48aa671f4ac7425542224226633310e833a84853710695c7cd4ee08322a8f5c87f0ec81488e5102c9509f4518e51155099d23908729927389a7448c22af1b1cd50619c810d636a1d222432372a54448959e93d4183c6ee4391935899d67f0b08f64864c145cc550620cc92831b10615593154e896a24acc6c398d642c27eb924944415b2554734123b1536a0d2ab1)
(k 8 5 14 0x1390c9aac76ce9f859e46978d8c90b19cc44489071509539c6c448972183a88936a3d1b2bc8c0fa47a3723276b1aa673ad873454ff1d9bbbc9182abc447c541be2675488899ec899cd3a42d392ce48ca4c56a71d4a8475424891d4ad744483aa25334a88f6083fa75923a491aa66f48c5459e6657647399b8950a13a94699a24456ee508a13a88a93991c752b670b3ce515448915189dc74e6ef0c9bb8509014894e4622ac95890122651a448993144ce67585cfd0e2ca2e63a9fccc9f93f99c8c024a54ea730891cd2b338ed4d2f1f08ec6c22b3b42d3a4a87322ac958cccee262566334123e8aac499c2e7e11945666a10e61cd3abf19223b154e53ab11239a8de4893311bac97f313a9ca48cb10e66f9c83a9cd1b8ea56a707))
(br 67
(k 8 5 13 0x2029d05b4cc8fcfd2e4cc9fd164e891024a93b3913a4a8b34cc8fcfd2e22e4eb92324fe2a1ee7213b3920e82a2685b0845d6c8a847c860b3347e6e227414e68a0b32b93f45c7de2c910a474854553a255272a27789545c55722844a92c1f6668306d4eb266eb1096465422748580939077999159fc1c9bc9d064fc4789199a3ab316210a815095948a2c419391cd1248e7e13a8599bbc569e2509594884d482b14ec1c1e25314273504244b999a24215467f348ef4cc51c7c77901998a38fa2445a0e7f8e81cd3b3758c9d933b04ecfce659a0e4b42560f3949d7241c50ce73f1222463eb39b895073259dc0f69d2167f011239b87722b3f83a0d630b)
(k 6 5 10 0x1053bc9c9df3717f0713f8986f1ed6620ab39b8bf139518a38e9be0e28c519123a9de4f0b10564a0e1df152153a12b370959cc1cde0834a82626d41a55730710650cdc10a8104e9d839ee16b1)))))
(br 120
(br 133
(k 8 5 13 0x519534c88fa8d3f0724624659c7d3244d150395332d89c7e6e2ad630754c8fe73132b383cfc48c9119e7e48439a54ee5660e54c90a7444e7e750ea224ba8e93f9ca563e1bc28d22274f73b1134e8456267b489d42267d41d2223f1323f214eaad9214d8a95c4e66a9088ec5495899213e48ea43152424aaace645521599dc4067e10a4855b3f3986515a7359a1c0e589cb4ae13d1432d89cfc898e550896c4cf92aacd0f1f0b34b633074cd5c096899ccea4852302ca245b898405132144ce6879f83a8b25b0d62b90c4050a1647343c4c216462450ea33b8909cc274ea8307527a1ce2699098a1532a33b95d9210675246898baa473551889b94754c93d41c3a907354a9dc4e92aa689ea434d41a264f53991cfd5616c53cad8a90b4d25a484b23642fc86c68312a5444e97e6a42a8d3f27)
(br 63
(k 7 5 12 0x11f1cca30538994613f43c4cf72f11d1212e81de3b3741d2b53399190f621e8b0110e54cabd462a1d52b1d89bfc22d464a51f2456620ea31ee5e0f69d49c8ea2b437fb243b8770ef13ab8a327e878f883192a38393b1222434322aa344d3a2269d9dcaf4108328cef1d93aac167398d88ec4e5e2ce6a8f852e2a2ce6aff9b929464979f4b328e0e156a311b55c4e4e9f)
(k 8 5 13 0x1d5210433ba4427e693983a88e8b116732ba64978a1ced161b33b44e3e871ca3253a20c8f87535a44419dc50dff7b8eaac0dd35cbe26058e5335359350b4cd4d6999790d1331b9e93990d6e469f20e475074bc51a471f438f941c2cc2196c9dc84ae15d176f116a995391c7dfe12e991134749e9111f8ea7493a0e15ede122f94fc48d4e3e955582552f2720e4b9ac9e92351c7d3e2269d0812452e952264fcb38fa1c4e859569b20beb9489d43642891d48e3e8724f214a890895489753aab08f558734396621c1d5fe91a5f071fe48d3f271011d5fe44e47572d85597c97c1c44cd697115898b38fa1d221ed1f12f1673b8fa5c15c4f8cd172790a64ab19)))
(br 114
(br 133
(br 147
(k 7 5 11 0x45c1662621a3a96e467722ea12944e61a39b244867e4353339890cfc2dc4c4fcda4e889cdd12734c93f2b30d508a121aa541a1c4dd123593726660a15069f11782a42244a6c4d212c88bd449f93f41a675920aabcf6ee5051320a89cde6aab)
(k 8 5 12 0xb0cfc324ae12d1137d8ed0d47571338a84e50f338ecdc478de13b214e5924e5211664e63a8f25a9cae50e14b134e53f9bc7c4cd398c843957330264eb4999c162a0eeab13555a8296c151f15613333829339792d216b3199d90d0e62652f3d85590c5650e59ae86725e9d25f4942c64214264e65cd64b784ed75672f8ccfc0eb6f97ce5c20fb395663b072760da8aa54569c32139890b86864643bd64e106f70d0d4610c8ca42648874c88ca06de73086224991334339839cf452a1d0a5589855cb486a1413b21a189d93ba1c862a0ab4493b40b043b992434de4f48a99d57439ca8eaf17))
(br 139
(k 8 5 12 0xa31ac8723e20e8535886a650e69042a0c35a8e6289a7c484e647cb67b11e4e61a10a916487b21c3d9d425e5a48e72574c828d1e3ddbd575706ba99294387310283264f62264a52a6b2262e672754fd2c89923ad87d44c44d0c2649520e871d5588995c8a94a10743ad9ad3f270b9265460abc685b4fa732323a4f89f94d0e4e28c1ad4625d069f10613a83286a5a29ee96ef0419469197842a849fa45920aea348d321072328d0e24214aad1124e54a4949cd6832d60cea59c8aea34f815e422fd2121c8c4e5219184b88f8fafd4339cfca2a42a184ea42a50429ad4b4341d2cf6e1)
(br 147
(br 85
(k 7 5 10 0x1f453643411df1d14d399153f93f14990d36824863b3b2423be462324ee2abf14d8ac86821234ec344a4ef9ddd491a663a591b236686434358ef434182b8efad90e461dc83a7cb38950ae99132593b93ee128655e3a182834f9566777090a662a2647f839079c88ac8c4f9549d9fcea4741fe2b2144d3b35)
(k 8 5 12 0x514552ae2d9060aa99b29a424283a2ca28b2534c9459cc74349122890541d063bd01488892024b14c80a0cef3329a264aa3bc9199824a2c2ca731d21a3b8a5a09398eccca63bc2551d4c8bb213648391d2944eb24ef3339877ccc9cc742835999b25073b02ac364651444a4429522246461dc96531c224480a249e83999331fe272f10d0cb294287f0a52aa6a233294350b334193322ca6a625ccd62612a551012accc35880956668322a4bc32c84aa41482d1482ca6673508b252193292ad6e4214cc920c298839f592195065599a16469f))
(br 119
(k 6 5 9 0x195062671582cdc2af058aaacb093720c9cccd0f3b02b92d4f90e57498a166705133a4c569a11f4ce2b674de7323)
(br 112
(k 7 5 13 0x91a664b9ec52842cce468711620a974c89ece44bcbcf62024069699acc96a7e2045c8b982cb52e4dd2d9cc8d0e2944b83aa5d3397acd3f1f26a20a7b99842885254cf334f8a34cc3dce6765bcb7cfc142bf869724e93e4350f339793b16f99cbc516de438854fc163e26433a7497aa6958e89d21c2560a2557e25e7bb7984851722ae958ece64707)
(k 8 5 12 0x99a1c4f89da8c51c8d2943c7c4c9352644cc7c4ec52afe670d4392354c22a42c16a7331538fc753e4ed6f2a64fccd5707016d2e7b26687529052461ed32122b34fa5c878f89917e21aa50d699979ecaca464fd3397a1c4761a264339d5729f24626b539f891122872b29f99aae0e5510e0b39991d4fc39a844de2a8cb26768709fc4c82c566e9f8f8829cc9b89ac5485998834aa7c9a851cfcde274b31599f9cc435461cd32690216b2b32ae33412724c8b3abc750f3b2a6b7843a771999cbe0e7f))))))
(br 108
(br 79
(k 8 5 12 0x14344a0c8ac7c22a837fcdc54e370725a8b8833f91525c97c1c9cc5e6220e4548bce4ab2310e45d4a837fc6426f1b11b41d4c1d5568dc8e2223e91a5e3228c3594d14b3d0d74b30c6c41a37398b8a294c4dd174aaac1474f918978bae411758c6e4625506ff8abbc969112e42e62ef54844b60e2cc96a8e2f159f8564a1b09591731558c1e670b08aa24bbc6c9c8f2553594d4e4374aa7d99858bbc3a9120898daacaa21c7517d6c224ce154fa21a5597ccca6254990e90f54e976ce893040aa9986882d35721d2994e97c8690d4a646dd1ba283214488a9dc3bb752aab5187514a870a508f437f82ebfc7fa96b66b2320aa7d91ccc1f455d0ca1a25fe7f1724e94a294e92c87513a5f9ac2d0727)
(br 86
(k 7 5 11 0x97a1c8aa4e8d8910419a6429512f48a1dfe4853b2868712219c3295d2a47d0eff23c64458f61648a8f66524e48e3e466667524e585194ee665743bbc4883a9bd2a44c831de7343839906952221ce2a879bc2c13b349cd0e45c93a233b116484f2484a9c542bbe4e6ff22247d217f9edde1cc8a8a1a7315486a627b5344df2ff2272f3f83ba2f210cb39117508871de27150953b87721e265451739c9e1699)
(br 156
(k 8 5 13 0x2444897e750910ff6ea7e7fa0874bbca2c5ea645d213d8751275fa433524ef585a744543a95e3222a7513b96a2e1ac8aa3275adcd448c917cc7dde1bc90c9ca1c5c419024dd1737a44185f24099c49c8649eb27585a543787f25f0b7a8554f597c2cca2470b0736e8657795919616950ab0ef0b9989abbc93c2e46bf3aa640eadd97953121919538b835a0f539d9217f9ec43821a04de3acbc21e5e41e762ae4e47d2f15dfe478c81ce42ff23f370418e66f4a94653d572cc519673f43c1c74a4327051d0d0e304968eb579da4e304749649d14351aac518ca41ced271cc5e16a5133778909fc2166d4a8958abbe6e1fe4cd0f190735281cd0ea54e8998fd2b0b8385586d3bd0e6505c9b63295216a5938a52772d49c4e9194abbe2eb1)
(k 8 5 9 0x49c8cbbc21dde93c8c8a91b8ca4eff25a1d3373fe2a3a64f0b1194550e46dfe25a4462b0b223198390527442ca1bfdd28793ac442d2a8d85290b8aa1c85a3629421a562b37778a5217592cf053064eab093b06463bc1edd3197f8a32267522a878586f21c3790ef91ec4388793c2d32226ff2172711942e3e42e4e3b2368c8991d4ff21674a1e2aef5592f0ff8abbc4bdfe4bc93bfdd3192b2a9898c9dd30b07fc55de1dc870ee4350f2f93852a1c195d31585a648a90b4663e4651b1d24b90f157788ab050b93aaeaa91))))
(k 8 5 12 0x1cca50226cedd51aac48cf28f8770f27a94a6b48841a95469f0a649c83d4ce6215434dc25305a9c1c41c9d3e41c41ce6ff141899ff27559fc4854a23e75074995023ad141ad2280a955611751d14a294124488d167a7524e25ca649d175184852e6b41a9420ce9a2a153eef10b1fd7e42c859fc8583fa857e758e83fcf6ef2267f0a337c2d2217e9b8bf4c62e22c917fbbc90a6e4160e1ec9ba0e6f9f9377792717e24547398bc2d4a294890ea41c20e2f210cea3858419f44c9d4ff3909951a4241d1785883a3f53132770995f9d4ff1d24220c898ecfe45c1da94758596311741ba48ba8dde915591d0b341c2857189967377fd4420c99a43234b8998b195e4323156839b8a323f4b8bbbc99899c160e48456a8e2f0b1d2898fe2270b99891923298ab41d8c6ec764220c3cab448912dd51c9d3f15))))))
(br 112
(br 114
(br 133
(br 147
(k 7 5 11 0x14a7714a2048929556142486833f43863c878389d529de667304f0ea873b90520a90a153e1567727c1029d15a873b864a153f07112438854fa96668307525486438495584b512435425b112ab9fc8c41489528909cc1b4ca8f4c827c153e073529d42660a569944b6b2294e686a850eb3)
(k 8 5 12 0x1067b2721654341aac2555651c3c47a1a1de7b4e89d26615d3b192554a4fd566729a4cd4a51a4653491cce3a2cc91cfe3e2528ea545291205744cb50aa387cdc90906215461eeae2544cc8553112a39f84aa424861f432723792187a0c2b8de1bce61029d9ca8d4b1711f9d94123a95ab85765f199f90d2aa1324a8fce62547525e9dae85753a3acbc51a7d0b199989d15d97a5497a3a474852ad3aa39c88517c97d4427c4e1cd568904a2b4ab39a76430727a1214ed4d5125a45e7aa19f883ccc50a8c41eb24ce0a07faca433fc09cd0a25291cfc586673721a4de3a1d448a14aca5f3f8cc1eba08fcfcacc1ce6285667f0529cc499e87317295368957e9d483884a0d4a4251f91a767287))
(br 128
(k 8 5 14 0x29667270892964e87052ccd0e47c41c9e0ab71054b8831670593897141528915fa0b275592724e8fc156f3b12721cab89d2ad13352dc4350e10e7724e8955a945f96e22556439992715b2ae4e14d52a2d6e6b10f448890ab5b9ac3696e8752ccd064e487518a51068709743c7d672f097da44f8b747d6c73416860ae4f93aa510e8951c5c9aa1a4fd0528e86112b91533d7e845e0a2157f5723efd139999058f93910f3f8be24f610f1f1fb17055cf6df271fa4357e434b9439d410f279ea76824fc96ccc2ce5a2134d558ab4edbc5b952938a310f339f93a4cd3d3ac365f23)
(k 8 5 13 0x27c5293e43cbc12d5fa962e7312e25e0a12f059d90725c4169a9692e8797acc5f9522452d3f50a2048ea64de3f50f231378e9218389ac9d5355841c9c93aa48389a94b3d4864eab9d8b7c841ecee282419de4eab09e2264e77a1e46212529672741c48c3f95c8494152884aa646779390951486aa60eab1191778cd74a8aa60e7b21e5e1569dcdd19286294a8d3666112832ce764cd2343943123a6c84a1a672f0912ec3448a5f1955c9c5581dd4b3326e55a8e5f0f0529ad064e457518571922968222506919ad0e28a9796f909454bccb3f02964343ad85281ea95128335d2cf717949174844666694cbc909921ed669f0909fb3f39891097c896758e525391a1e3e9d)))
(br 126
(br 133
(k 8 5 12 0x42411287399ac49d92e92462a51713f919662cecb279e9d42e8a913e27ceb279e82cd0645cf28174893c8d62f509f4e8912129d4392704ed567a5664e274e6873a883d4c548a94f9d60aad127274759c883a746f908832848b88393d72509bd624cc3a53a415427303cc1ea220b0750a8d0e274811124e95986a0d3e850b147e6e0eb5993917162ab15a879f81564fcdebb0f10ea9c7c9095287a3b170ab10f99cdeb247c9ec2503274487308543ae44485c9cd0e5d1461069bac4ab399bc93a7249d1d82a060e1d48391fab8b141d4c24e5b4389155cfe4695)
(br 88
(k 8 5 12 0x4ea373510b1f0a893798df52a1ec39a02419c427d0f2a9ba959a813ea94e6430704aaa63b1fa9aac404834e839c7c3bc3c8787793a0d2a2148396324e83ccd061c493a54733511f9ba0e6f4fcec8d91b808509d44c49ac6cb941a14145729599adc2872711f393a84391b41cd53a0519be7f014289f08f275ba8347d2b1724e16ea912a2556e43c9e6621436a544e89d9a9d67213b271522a53b1f8e84e62e4253943a745053aa6a1423c4fe2ea342893a2e6b4ecd60323)
(k 8 5 12 0x8e8aa8b94ad9e0e8724224353918f5153233d8c9155b3a77414764e3a4475524c64f5f87aac1bb359384287954c86a641c6492154c9e769f1164153e244c955a4639923246b712d82a7d0a2ac5b84badd1b4f90f27c48a1d565310e4255622c5594d3317254d56a98ec8c2a6ab8e9cd2a23a1125322f3d91a1c87a3a4746ed9c9fcee663a48eaa4749cea61531d0f73d91aac25c9ed25124855225c90aa62211321648750799ac85669f4ec7c9390d4e92721b3d5b84f9d459c34192488dd42a7e4ea39d85c93d4ea1c4eaac9ea3b5b05ca1d0a4f432aad3b5527225e6a27e9aae57f1f919270d2970e69389126a979e891519ac48846d5a6b236759eb74918e621d7e22546850419ad3e5053526b23438912148751a762f01)))
(br 78
(k 8 5 13 0x484ca7b107358a35987b4ba7c4b91f838b3c7d3326f2791a1c8c8a94fe5214b27052ca64353558c90d620566912870f094ccd530712132887c854aab9d84f9d494a8ac914313e15a9f42aa6665c50f80cd49a8571ac3095333648a326a5489796cce1e0e29712232c9e02a5978770cf3327eab0a9648a9a1eaa2c4a9aaca9a1e5307918528b39a897d5e47011625592310e1d523433d89fc8c9792f48d0d4a59ca5ff0d1439783fcf4ae5291f48c418ee0d677a2cbc3ba94f649ca322254e729508392b55a9c84324d6192a2cec3ba8d4a20d2b2f55828e5f3f1fe1934397c9c272755165f0113f91c7d0e12f2f0d628e772704864f4341966444529c464a1547290f31f049d074e4933b097249392a497a2cbcd60a5839ad9225e9788ccd3edd)
(k 8 5 13 0x2ad132727c918e62dc38be49991f38c8d622a72385c743296625a9f58824e8f9eb261649c25c6da687b27c9109721c7b9f9b4e2429ac458874f9520e30136828e5f0f2ab334050ab186a943a92a0f75747c399667c893cf4eb3782893bfc3b9223688524e615284f99438cb52f2f13ea310a2af237f82dcbc5292d35c8e4e8712e25cca1932f25f459ac7602ad025e0a9f2dc16f538e8954faae664fd059189713e79041cbd5a8715a750549926b97893a7d4628aad43a149381dd126113e4b94d3ba443fe7e184ee859784fc9d463fc8f9ec1dcb651cbc939238fa44244d68543a9602dd))))
(br 91
(br 114
(k 8 5 14 0x748534c9b44185c8325728b21ccc9989f0b94f9564e839dc144852f090a7c4f8a96e9fe872741897d5cabcec4c8aad0e425ac9c2d64e759187d05cd36766b0b9a6c7cabc9c27aaac9e462ad4a25291a65ba0eaa91295497285264ab2f99c041092e62a7502851f053a9edde29486836a662a7f1320ca993592941d2a753b9273bc9f09c93799c75de75918ef2469f0857793ea50da27e4e1222ae5ec913f05839fc2a4212a5aba3dde10a47d5e2e27e4e27c24e812953e5d979172d47ea84248490494096e4e8aa950e28494dbc50c24479728513e2ae127eaa4838651730799884a3d17abc5484a2e2a45296f91cbd3f2782813377c5612414726111d838dab927a4760e528a941eea49097c8d1584ce436891aa60afd4a9d5070b)
(br 110
(k 8 5 14 0x28a9f82bf44baac43105458ab416663e44fc16a221311272c97e89f13db1c744e56af978c8c3e50f27e120ab9cc441b556c97e9450ea0fe951334535c744c9094a89f13e672d63af978c4c44d6a43cb521e0ceb5389a63a4c86d0ae43c43a0d2eb52663fe867ea129510921d2e4e50952d424252a75266221332ec7499a7c5153efd82917121369a4414db4564844cef0510e1948388d4c27c55cf43aa55054184aca4548a9156998e88dd9e52f189bfcff1512e08b4bc44ea1137c9ad4a2b42d4eb1d07723cc242a7a47d2743a941ad0a10a9f56b26122251f13f1712e56c45fa11d569d40d7451567f899239aa65e301094a2e762547f92a8b8987fcec46d2a7711b35c5d06243271171b1168fa3c21e1a1ac8347c5c1928f8a93743673111164188347c15fab1)
(br 116
(k 8 5 12 0xb512a833e43d9069f106107050379071d2529f82cec418834fc2d2a3e488cec245070b5ac545292d5a84ed3e64c15fa0a582c2425cab3260afd998a514249c93a0dea27c9994b1d82c249896af10b53b8b51569524f31898c91339ba5506fd8587cc4c82a3a788f1157057ea541b53d87a0a4cd294b5f21e219d177ea4592b50ce9e848a3e12a58aa249e845d068f117298a894c4517968f520aa51eb5323a0a58ebbc99933476175341a3c16b0541bfe121069512a1f445e169541a3dfab1)
(k 8 5 12 0x44515266f913b20a2d6021b62a6b22a4c5152dc2c4f4a98d895156898a8454ea5b85d4d06204f911213d41972b185c544dd6a648b17c8b54f4b127b0b8ac742e48ea5283588a6ac6764a4509ecab9928f0b7cdd1e8385c1667092160838ec2e2a06b8091f19321106324d73d44c756af10954c60a09f4a99432c15339193d14d4f63e54d069517248d338ec162a22e8910a23cea27d13232764f647118089dc1411e5cced924756a27d2b23262153594789540a0d62fd))))
(br 88
(br 110
(k 8 5 13 0x474ae28649d075b3893913a750952595144e6e20e4f293fbfc2272f878ab2272f13e87cd4fe4ec1eb2355c9c9993314355c543eaa6762541d5565862b232964e9f8293522f111178887f41eaa831119890e21ce227e7f11e559a8838e2255310de7d54ce50603fcfd073507f41d0d3f150d60699a8959cc5e861dc8ba0c1ccee6b5488355ca88e7373fc3c5653243e860993b8454aa770beb69f91855a7c4f8a10ab2ea7cff6120a21c9d27e1f6c22c26b9189d12c7fa1a7e52712aa9a9350fa752ab43acce507277fb649d89d44d0e8784d627370f54fa730711b418a34785593b334f88a9550f279181564e9d08f27552938759ea3f353d42a93e1b41cd272aa750e3d51e4e4369a4f541c562e098c8d572727649e7b1706cc550e4c5079991715298c8e4e9f10e8b8a1aac49d573b23e276ab47e4e7d90b260afd)
(br 116
(k 8 5 12 0x559278bcc41c4ee2eeab85888cf62f1515645e332d1151272a65ea58e851c7c8dc9d3e2549d1bcab88ec7ea6871334393e143338e91d87cdc20c276269f9bc9e160ee832ae8713e23aa541c15ff09054653274f849d3b3187812a87195066d12952837ca61e4f9f62a24e9f1274f87b0f68387cc5fe1fe9512a1f54a9f82b644e827d0a0d2a35a8858fa247a91f47673158b9154cc5363eab11d55a4e49d1d8ba0c3e91742b248a91542a7e0a146256a64fa1c156958e89523a878fcdc3b84ed85062753f27192106958e88349e9a2d4428c99bcd67e13e9d272c92c3358ac5e16fd)
(br 119
(k 8 5 13 0x7fa9a4cdf2938a313311e369c48dc466ea913e50dff2752c24444da2144de167f9b54a093d347fc84a3529f53e12942d0626f4d99a959213d7fd5cf910b9ba4f4d8ec143e55646c99a7c10e6b09d559fc9bd4d06ff0a1bfd060219d6aeff0ca9f051a0d564f91e6e2aa834cd0f0b848478535066d55c2c1f43ece506ff21e10e6d41a95b315137418b58e842a0e2e49d1111993d5493cd411e2fc9d3ab507b465179d9330a68793a16464ccab12a8bc9c8513e7b127558854fcc4419334f9118bc5411e570b98aa7e6e4550e26e9f09f98cf64e2633710ab999c8e0afd)
(k 7 5 10 0x14a267294ec2c5587d85c9c4e893a0e3da74e2ff1724155220e8305d85855a0e87150a6106a983c6dfe45427506a9081518b91fa96a75073f8b95105f9194b050199ac4c9d64614a5d41bfe4e9f0835484f663438b94a24f418a8730ff39cd5f22ac1fb153ba4e4562e83095275561fb438b9ce170f))))
(br 100
(br 114
(br 133
(br 78
(k 7 5 11 0xa32267b226752ac8a83fc555615c908f683779dc27d464cc2acee4fa8e1e0a133a8c4488f0f408adc75df371194755647642054cce333b97c1c224ee4f90914ae9ae923246831564f87327e7f1313e9fba5032727e54c44aae4254c90a3aab7489cc75431272da7d060813993f3f89848a054717)
(br 58
(k 6 5 9 0x15377c651f11e15ce717109948b346441c267a4ed33253278684ce1b0745cd72f083ccc8bc56760ce3bd1f57848b3166a125f2993c149b8464e61127355cfe2e0b699112ab1128a9ce4f13)
(k 8 5 12 0x47d3f2ad0522a264ae7723e0f637ca42154682c7d668acdc509220de734c8214ba90cce5e2a48521aa106f39a660a1b4428a1599bc9f51c1c39966558434bb330ae42ace5f27137879295244de926d8a8519de33cd5377891f1563bc6750cdc27d470745e722676109f1b507b093c2433bb0c144cce65993ee9938adce493ca43be6eab2670510f9b93e43d56a313951ad423b3710f8ea4e737493741c74c9e0a7dae9270abd766e93d248390a93847a1427e7f1749dd33511e157073984788f9aaae4f21083749462e67627e2e484227359fc5c47a272755ce5fa264ab2cc41855a0e42ef2422963a23e0a6720a8ea7e4edde23b331665d0ae33a8e1f37037c85d248439a539342855cfe724dc9c8daab8ac5c36859a6e6d166749f53211e5d528b32043ebc53e22e5709f3555c9e7a89)))
(br 78
(k 8 5 12 0xf113283aa493a3e24f1f7e841ce7533f841c9c4664f337793141c519fe5e872661fb3744e3e8391f23e1f64e43e265320e1fe4e99a0c839faa1a8e7649d3141c99907939fc93a3e99aa65e9f09b9cc89aa61e2964e2129f20f5309ea661ea98a88ac9c51898ced53399fc4ee1e9387797aa666ab17e4fe3e49c5755899c9c9da3f074f827e0e8513e40c9c27c5621c8142c7dfa20c8f90735a7c839ed5213e94c9ddf231024f84864641a7c93c751f7789fa5e8310a41a7d5317)
(k 7 5 10 0x146b91fb1320f2f0d649d4a25eb344cfa9f05ccceba06d32ace4e4cd35978b91df311df210b33e90afd0b08fe6559c9d3f0520a41e3a4c5de41dfb232727789f13f397ec5c1b63a252856e899c148ec1c938b9828bf43cec27c789ba878f93310599a7e4f230733d66e4ecabc767227cdd151adc7653173884ce0b0710583a7c2a6a10a337a65564f42e9d406f8ea65566d82cecff15)))
(br 110
(k 8 5 12 0x107087415661378290f51a982150ea124e83a1bfc43850dfe7f4f86b24e870439adfe855282acee6b54c042869f1ec1d506790e6877f87b24ea9a0c5592125f334f91547c97cccf72354a74274ab0a39d9539fa1e3e4ec8549c51556839459dc560a49c0aeabb789f0daaaaae4280a0e13f28d0e8f0559c922ab8fa242ad5327cae27d2147e0e0772baaca28a62ac9dab6669f93a7646145a993e55043aae8249e42912722ae271f0a92253f01127908738991f28a0ecd741439271ac2994535c551f4fa762efd)
(k 8 5 14 0x10e7c957217332a4559115483da3c4ce4f4d2ae2a6666b9097e2772743a754b0928a2ac93c8449e02875abc423ea5abc144f847aac82a164613ba684fc6647334e9271434eaac9dd349dc440874ed6e87170854786b4f9272aa78a1c4cc99cd4ca9f2ce7b4ec8e02fd1562167a22e2bb3785cf62a0e67d07b28c559f616b57884893f170693d45dcd2878bad423e2e276ab14644d57175ac7c5587711f1707bada850a23e47caba27358baad6b0b7e8893f42cc4d67a998583ea0b0b7ea147e843aad461dc28e3e878a84d4ee4548fbf66eab85ad4fe1370fe7785a2e13f2723a13ea39b89f93c2de31524e43d565353b49e3e47c49e873b8a88f91d4566eab8582d5568fa2447e3a11fa9a4f1d4388ec6d3f158bbf53ae9)))
(br 85
(br 124
(k 7 5 11 0x47425c2fcfa758a9050a3237158ea2612a514610f39788a387855d120eea387cb61643e0221c8ea9a9523b058aad41fe2a47c889fe5a0fab560ba414648a545a9fde2dd10f1fe2471526f3996c2dea4e44ac3cf11467f041a544a9b65aef5a88bcb45192d0913586b6084190e6d88cf62aef5288d8f12b3398fa540ea99246262648996b358f9fdbad9)
(br 130
(br 114
(k 8 5 12 0x13591a0285bbc54891bf4a98b9170b9c5dde8913741851c1e767f8a8a6c8489cb4295194b5df5d2a628d377784849dcd686a38bc54254249d483cd424a95064b646a985d5c548a94eca48dd099549cd1911954d3e6b1583ccc848dd909352433b252a9999353f81326d2d48a376436f0a997ccc608dd979fe0244c22935b1a0c10691a7ec62643762e6939891912530a5449ccaf6f1fa42443a0cee535154f8fd10ea0a9a9f9d8771bb2121d4d97ccc4fa5e7f6c8a0ccc4cb0441a128904f9fd1384a0e45c8f1134c91722e4fd64eb6160a0439841d5c9489f3f9b2758a93383cd41524a6c65be12834fc8c16b3d448833a9138ba961727)
(k 8 5 13 0x93a5b012d4858a926f1512e0e6a585850d4a7fcde2a758e81fe871593c2414698a563a22448d1f8ea562afd16a4cc21d338fbf4a511d7e8a52622963b178aa0c21610f638fbf52a9f44ba42a6a62a47fc9c1ee664ed27b1bf53e24f090e260c741464f389523fca92867fc9c93aaa2c71f88bf4aa9f14227d8227c7313341c1ea67f8a9170eb271fc1d64e9928a1fcd2264daa980b7428c8fbf4974f9270559392e9f7a8a50a53a87f34c9c25c4bc9cd23f88aa5d171453491f27075939fd3223c9991e991410fe99349b5521cc938e66952c044563e9989721d177e8919066922a8f929106ff29b2335d8e4e287152133312f9a91522b33918a11fd07273aa7dbad9))
(k 8 5 12 0x254a1d342ae93cf686a513a0ee9511f93a1d12f103ad0e1221c85c4414393a1d725455784c756a4a4484ee990ab91d93d0e7b094ec5439a3e4dc9b9dd3a1fc0e67787c2deae910b4a9550a280c842442ea0ecf3d52a1a10e3da7409f9ca747b94a044f89fa688bca427d121dcf7354ea6444cea8789ca7442d3b2954a95ead92261c47f2642d6ce44d3e1fc939563b1f1454c91d10e49d3e9110e7f3ac05e250c9fcf51f0ea5287343c061207338c74991521fc774c91184cf44a63a4c8a91322a34126f292e9fd83138a844deb392267125e3fa844fa548087f24639c9c8e1ccee9908dce446e7a89c0552a527a8d88dc5d37a193f44d4313f373fc45b2dd)))
(k 8 5 14 0x8ac2445509998a30a33fe2b373fab48281762b374aba45184a946f13fb7428cde0573a9fdba106ff21a7fd2c3fe6a48e1a75041bfddf1556841bfcf14144e66a2728125a8385bd49194628cfedd4ab646e822f4580b044f815a8fd5e0a7585c25de10f47843ce5072d25a2ab2d949378791c4390b123889179ed162aef6c84fe031513746e3a10f01043ad51285c76861278a935476026b0e70b41c2410f0b8481ce1693c253ae90ba07343c044e89f21e032724624f29808711ed3aa984b742842855a2869b214f64613d36a1c1d50e2428750ab4e60673d85d0fa651cd0e6b42d0649c419529f82874a7494ad493a0c899133587543ce64a5064722e1949f4e89f07b4ea7b3994a0aa97a841a7c91a5e8712320d3e80c140f64fce6520734ccf40b69937c4e0249e0aa96eb65fea5)))))))
(br 95
(br 73
(br 114
(br 112
(k 8 5 12 0x1310e33f24238838a07127b5051d0b9ab8b94b88690d998b976858c3603239393512a4d57286c8c80ce40e2855ca5c215721d51e10ab94b90150486ac6472727221ab1202b9428b91db27828851ed2f3f8bbf45c841573237e80f60ab9869394852310d90ccc113453fe9a20444a8e3b5b08939890bfd0a952422063a7162895414abc8c516ce908829369211e694abfc09521d727382a125d09140a92205720734aa049cae4e22c2abc5d1f1d08f4a88b117335c8a2cfe2efd8f88105c924ea890d6232593a912a512a408958e8206728b91a2ea314a205720d28c9852a8f10d2f8ffa48874aa15db07)
(br 118
(k 8 5 13 0x5cbc4c5143204fe62ce42165e2e50262cfc2432f44842d4515069428b9a1d5c3e834c050a206969b0d223b1344b162e4b442c1482d0c3662b4122e0d2896292f45cff4d22a21497c060b2193b044285cd5c4ecbd2e4fc44b042c48f4e88f2768a2db3f22d7323172214ca5168245cbe4e5145cc8c62a5c851393fcfc479013068b278bbf44e840d4d720b7534a89cc8c3e8d240ced462745993b492550a1669d0cab92ae59c8c3988e9f58212b0542d4dfa051c566a1b3538c87d10a95ab8c19390d12a7343cec439b29d8fd0b940c666608521a833f22e4f2f262163352a331b98349f49d5c92a28c98a1413b317888151ae495abc5cfe034c350ab1085588852fd6c7888742a558b07)
(br 100
(k 8 5 12 0x11525f0522a22a7182d5c172abc8d0afd1664a4538a88a9ce0a4a438c165e1664fe0b2f0e2214691c562172850e671998712150f237ec9c12962cfd0a474c552de2112c527f290715cd04389731d9c88f23ef1262a893177ce4a991d388f1adc5411e4089e2a1e271add2c23c77d0e42103291e2710a6ef43c9dd22747a8f5b0a143887523b519c90ac52269fa731f7ec5c3992797855c547d43676172fd1c4276322e49cbd5fb1f2a654cbe38b16464847ad6c1fcfd5cc7c38843573310f52e4e62e546478e33f3fc562e54c7122ea9d6c9c8c5a5a4f1f2960b99cd5e2e23c7118a224e25b18b4ba9c563b07)
(k 8 5 12 0xe90c11373f8ac5c1d3490ca8eae4ff070897e90725e17c89379d440642a560c9c4c51f4765a1b62a99877ca64e23c5f08786ae442a545c8b993825513430b9b0c9e3a718386d07147a548492a1cc7f12790a63335ca15fab109d74897a3ac56088ed2484917a5c544e88982ccc949299dba4998c1089abc562f4325e124d252505167158e929117949a4a491794c75824140b72f45e5367105599072ce833b74c9c428a2d0d3394bbd4a0735acd505099c16931f0e282a73171122b689279054b877a1c8b99c744562e24e6d4863a12a484e31d62c1d62ff))))
(br 126
(br 139
(br 141
(k 6 5 10 0x9122a29b451272a74577c565649ce9544a49499a8713ac563a038c9e82ef80af44758a4d62a2148ec5692314f124e4068a8518a20285a295c5150a93c8ddec908e92eb516295282a2a1602e1)
(k 8 5 14 0x8ec54b115195945475012024050a891758e84ac7482d1657150c5328a6977791f74af43c63e0be9d8a8f12034577b244ca5e13b3544c26d659aa5f458091326a4e6a697d159256cef2e41fccac91369d3146293a25d327509913b439a9432923be87159c8be3aed12a14191c050a0ea4abb491c0672122649da85828ed247010858094d434bb847885c9ccd914578b15da247010e22d6022d5733927280a5dc33f1627090b488a4c2ca2982ed8e8a0af40d349788c5a2bb41c5914288f5ab860229e708b176c8cb364876bc4868c978cbc384c92ae56a30e118aed8e8b9588b9b5885298bd3b65e972f848a56bd22a50c5262b1d5e901089629a592ef2022765e5543be87498e89cdccd91128710a9778bb41ae0225c8ebb68a2168586b84eb27))
(br 147
(k 8 5 14 0x16246c8f8e845c752ae1101162c9a0851c54c18ebb4286a7c7480919bb842b141ce3a3f14d0ec977858b251d1928ea7409a8fca389d05923be3b450a32f85f9f843c043eb2516b97681a5928ebb42d63a2d6362c61b0170c8c488b3415920854b97c4860ac908090d3a46442c4de275095809924648cc04c9475e28b76cbc534a6b861a21ae111f239f84296ae1202eda48789237690d59cbc5e992192ed3867e17ae938656a306cd6e7f072f8651074150ab910b0d0c95e97321d3f56ddaf145848af42767e20e8b1931378bb486b84eb0b)
(k 8 5 11 0x3b4405db2f064bb44668aef428ef3b62a262ed78cfc458f1478b31721728582b8646246ed1daf197d5c808b97087b514ed778c5172e1ab874af445825a653a0794e994a2a160223ac123a89a642f86b42a74ea4058aed97a5c5889d1cd2f0e697c146484e97e630b748ab27497a5425e9926d14c91318fa471d7687308b5c92a11e75166c976891073216a6c999c8c4867247c1d66248c850a173391922461a8599c2dc307)))
(br 120
(br 118
(k 7 5 10 0x17a90a27271217faaf1909512b218ba6c1d5f2528a5214f67f09893142a2c62a1739648a50ca42b2422592c58ba8c1727f8b8a50fe0fe8562c5c3f852a8e17278087cd5c1f4fea5040c5cfe758eb04939b2365578c87b14b1907b8b8991ed16b922e4ca54fe4650b2558a22a9928c214ca1f4be4c865133155c9fc94929ad88593b159307)
(k 8 5 15 0x11d8dbd441cc140502c52524e84e9c63a4742462a1d424a463b1b77a9428c4cc553a3041de9d519832b6284262a914754af9132388838a393c2e1a12eff12d948b58ac5dde20f1b11b9acbc4d65a2cce23bd8a8f94b9491b28a7b8ac5c2558a4b515389171158bcb5def9131838e993c2e56314971274362f1b809172641ed462ce8a1e42875b46e2e939c44bd1496e98eaf41fc2fa764e485155c459840cec8a834cee6a710a53e9154e97b4923c9e162253b26239af4a5aa6f517a272911fd1f24f0b528194fea54ec741027f4ec562e0a58ec5c2963a2258a85ba5dec9))
(br 108
(k 7 5 14 0xf993bd43d64618422dff6f4c62a4fe4e41c9aae63223285c1c4c92a3e44acfc4c972818ac5c608caa08c18bc9cfe4d87b77bb46285188bbe53ac52c48a92e237175188bc9c9774af44b9327577cac0a393be5ea3e5175ea446287b07b5ccb47f89ea83158bc6d7b01)
(k 8 5 12 0x1c63ac513d4892724e910e2488ff2cb163a22e2772b23b1793be62aa5171a983c90b5cc5cfe49c9b22e7f294938b949c3c8815cc5cfe758ebb4166a50796289d2faf4588b14e9055280a35b629e44d87962d157a4b8e8c523a25e0b4920aab488b128c648bd4748ebfd2f110ff9389a8871b63aa52228581e6b6c542e3abd2c825dfea548ba5de47442af47f842af4a510a9199ba4808b5889d2970f9628f92d63a244406471d25e362169111b5ec75d327021592c52c57a25685868a2922c5122a4ad495038aad1b458972731b09a4aa8ea218a4ace63f238ec1dc309)))))
(br 85
(br 114
(br 131
(k 8 5 10 0x40a7470a54518a391839d4d178e890c5dfe4744a912a370d6c414ff27f17218ff459053fd1723a82d4ce64ac3f9319fc5c1733b3fc1547150fa114ea23d2a53516535171179fd4ce60fe8b03f9be833f2b69fc5d460eaa68870ea2fada2c2c6b72791bb423ca63d8c521ab112a731628b7f9531fe1ff499aa242a4f61fa9547ac60a089518734ab15c20491cd0f3f22a1f5521622c60b234569a8b22a1fa8f2329d88cb84fd989ec4e525150f719bbd4ddb33)
(k 8 5 13 0x28ac5232405c208b1b4896289570cbeae1ec4753a7f044ae4fec98bce44e8a362893cce9a23c62a262e226938b999ac43bd0e45d46c591839843cc5527512a8f1498983faa62e2320ef3334c8c44a3e4ed98286d1279192248d2b0170843c8d0f226226664748e9628f91c9c9191d9c92722493c8d1e50d0f16248d1d44ce43e89b3aaa4f71776bf499862a1e764ce5e087879cdde0a6ef0c5788a313513465205467f8ad6e2e0ff1707f8ba960a1231729431444bbec67310e55e93337fba445c12315a6a1b27948549d43a9134db163a1745c8ba23d127510226d298994d226fd3ab644ae2e49ca997c060a2ceff21e0de891df4d045bbe2b21ab9dc39886518404c2a94791511f5322628489484ae7b0a9ab9731d3fc5c3fe8653452c86661f48113f5ca3c8a2668b45c52543218ec9ddac1))
(br 118
(br 126
(k 8 5 12 0x12327f1309959647390a1a9c741ce3f0f09599933878256460ea9d8e91d2671364c7c4aa270fab9dc44c4591f338fa1622c80cfc9ca3b6705cb2517573be46871929983aa3c8b1928c9318accc4e92a459cea614c515527b11d23a953aa2e470727a4d4a36494340448d929cd4c398a9d26c61cd358793f809ee8a12a7313a54933450789568aab850c545caa4b184d54d145c8952abc687352a62744e932752568612a7383ce63b1722a4ce264553340646404c908f919936f58887282a2a8ca091521e8a8b08a9ae864546f1658a9df43a2c5c77939a2c8e3a22c3a9164f67f2344c3b8c58093f338a12741dd8a8964a8e1727)
(k 8 5 13 0x55cabc7c2258a2bf6752c9c8e9018598a64c5ca29278790f1fc45d4ce643c8bb2547070e60e7179d89d748f917c74c3c4c42061624ef92aa8cce950873d891ae4a9c3cefab8f923c4c9ee2e759cb645c87d4d83f8ffaba0f1515285885a8de2a54c87f24e0f532d90f61ccfe54d1785891a65df153a844e3e771360aa4d44d12264b944cfe591523f91e09a479fd02a50892664249d338587b264486ae83a2d521cd133f9d48f8a2aa62e45ca3938a385bc63a294899d6020ee7b1528f22c9b03bc9c93bbc47a948e9272731d44b147a33a8ca98ff3ba4f1308abd60e0eeff93cce1ec1))
(br 108
(k 7 5 11 0x1f21f23e6369987842cda9912d2266d4c946f99cbd482bf43a652256223a60a116c128df2c522e3d65e10b9cc8d0d3a5fe23649c408ef239cbd442511959099a93586848833cbc8984f2740ce5eaa37ca743e6563e64e26a2462a62c5c8b8f951a3e3651495a4f1524f0b7e84048a8f691ad9152c47b88bf4256021031748a8dde45c7e87362c3dd2bd)
(br 112
(k 7 5 9 0x4d441c36a8d4228c8390b51c743885d3bd470f44b1482893c16161470f20e36a1d8a0919f92d85a8e02a523a48d1e17a4ccf26751a54588809951211d879cc9912728d230b12393893c6ce64c81c66b2751c0424e8b36839c1ce212791c049c8829b4e71f25ac52afd)
(k 8 5 13 0x1227fc5414b178a93562a72123175ea8c8992751c240ea2e9fc3f87f8ba462a41448cf993a2d8ac122a5652d20323141283498e92780cd6b621e8940444887254f315888474b7917aba24ae2457b150ac95d2a474eac5828276470112310ea13db1592fd22e8a864bf5621e2a31f285864a8e76192a38bc548588ec5e2a1cc48c161289528611cc7eac57a26c8b23e3e61e3e68a11707136fd8e88ec7c32553abc1c889f30f9d838a249b7f9cc889052e93621e710e68952ccc164515fac944a8d8a3d515071246528aa942054a07f1370f8ac75923d443d1f52c75fe7314a044a1f1785c548aa171d64a8c2258a77a16256a521e55dde99c75ff0923a85821eb61ce0e4cc54eb739153488be28c45d465f95d262b1d64bf53ae9)))))
(br 81
(br 61
(k 8 5 12 0x43ce51cb2b202708c986ce4365da12b40480c358b0970984f11da39443566ed4d8ed70c8c768d93886c89178af472844bb5e2c962886a1480842c061ac521aed7083250ac518ae53642330d72bb438c7e4617ad9192e5094b15ca21ac53f5da2148dce486b9423286a15caed0999c884a051b3250b0170cbece7711b23b393958a6c85cbf45c94ae5768449dab90915eb6432433af65617a38ace96f18587897c315c25910a628f176b2438512214c564b943954a36532424d9308bd7899e5f0710b8083fbc48584d8fef142c3dda38476922c110a9c8770fe949a44a501709de8976b948e9222af2f23285ce49791d9c8993fc3ce576bc54a1e257078b6532236fd1def142c04709e20f180a158a6c964709e23c58a1015162a4358af16ca457b17)
(k 8 5 13 0x76ce47eaf4192ed9c8f93244c592ed78898b24ed8aa64768112e935891408e5e2a50994e5fa3a4c98acfc1ea2662a44bc59222b2906b8e8815ebc54a4b4fd4e5c20ee992944e52f78a044c91d78b25db0f1ca1277ea641e5fa3e4816c94b39172275330110742b95da2947ec9c2f57272bb439891529cac570842bc421602e11da18aed7889d9fc0592bce602e172a9406b34a15c26c897a1497a05e21b2812c88aa6a41dfa41d8ad948af442846e3a9d74893a5e9d12fa2a15da0528bf5b8ea7420e85a0b144e87f40883cbd0aed7888522a4a50ac52263150a40a7421436a75727f72b262e214fd12a8e83061b3f9399c4290186b84768e184880bb5e2a510713a27543277e85298a2053b270814e9074f50aed78b26166f))
(br 89
(br 118
(k 8 5 12 0x8baa43f5523f542e510a215427491722e22e857891ea922ea17eb243d90b7891725c479d437a7426e2e0db014793a897eaf4233339791544870bfc9a4b50f2731942de2a50752d9172a499c2c859d63a42c4da167b87883bd49b1372316f54deb0b10b408ca1371142c1ee17172f9d454a1642d0f0f6c9172a50b215077886d40445c42cbcde9d20e0de07bad97d133e954324ab95796c76b689994404f6858bbc5fa99)
(k 8 5 13 0x15b2521be3a9d1220f69112236a1e12c53e44749d5484eaa6661349d13b333892974b94021e767f8ec5c49eb649cff0b529154f58a42c1be167f12f21d22c57e91d23a78ba44d60a0e28f8e8877e91d56ca49ff078aa2410f2341d523a486cbc83c8c86907919ec3d8a68f72124f1d74bfd22c572b2441c4053247c2e9ed22fd8b893cd495c1e1610f4ce3aff1e227482bf65e3f44b8977ed6e2e2529595c4bd6c0f31d21693097fb148b887127948f71787b64788814d8fd2127ed6d1224e26484a06932b6c8574ec2dd2bd21642d4a1948687195a02a544843a942463b071398d89ea45fee9628439b447c7448b15ca4bc97897adaf45e886a1c4bc7cea16b1b025cea895ec365e047c9cea890973aa36b58bc045ea4e86c2dfae1))
(br 77
(k 8 5 12 0x1130bd5ca5e3b42243b512fd39af4df230c191860c8ece1824744cc56a7330ed898c9999eddeff1da2e5fa395de3a480b8474b14ed9785cbf45ddfaef0915c881257238093f89cbd7a1df110b5394e2e90e1888879df114291b4cdd2bd7fa5c3043bdb299918c122611685bb6469921642d925e99cdf271827e88dc8c6091f305e23062a87860a47838d95dfe2af130e65eba41fd62e51c21cdd20769b4af151e31323e76c8d32fd304de11b80c8c7888f2e5fa3c6961130f180a15821e275226857ed8caeed0ef10191b845cbb5fa044bb6736320a1733f8f9cc7f8be77ba5cab10ed48c731018d8738fa5c919db157e8fd3a487887a15faed78af4f717)
(br 67
(k 8 5 12 0x10b3fc1ecfa7ebbc4096a314b2e912a205d24cc40cbc3f572434b999c8e0e26a714345a8dae97fb947c9fa8389974af41fcf6444b97e88524e8690d58c8dca0fab10dac574b24246662c5fe858ff3150b10794a1a2c5fe85ccc16b1d122389958a12a7388c8e124750d21a1c41b4e34543646c5728e54044454d80c34214991ca955c84c9ac0d63949b2f99c36032304aac6462028586c2dfae10bd2672f0755cc445eba49987850b8415333435fe3fd2358a15ca1931313307788a111364a148987d919521949504ac8e2a6d4cae41ee2685bc5faed)
(k 8 5 12 0x8632501434c132ccc0c999c061a8fc8c3f4e5af8e51cb231fa39464cce030d1ca405da40646386371f97d5c7783f48f1e232c4ceaed1012987ec4e3e1ca751ca3b4e199c3486b11fa768ed8786c847ac5fa433aaf65e970788ca5c9d5da1d423dc243552e51725dced4ce461d5b30b0b51c2e538a1a47423c86aa666e529cbd62314651c4709da3a8e148ccc48c2c488977e9da6cc8d7b0708617b1b47c394589326b86d5e4632464bf44050b7e8fd769cb23938858d9768388b94abf4ed0ead917235870ae63ee5588fd1fa913b4d95ec8e0e6f014cb61e63a752170f1072aa26f11de788a912c9787b65da40472d5c728df27648e90e13a56b0904b12a978788dbd4ead909610a99a1aed7087b548b5414e24250f142b5093c152e6d1de1cd2f1d74b956247c70c44366470704d39ba474883bb5e2245076c9bd7aff)))))))
(br 73
(br 141
(br 126
(k 7 5 13 0x14d35a8ca28f10b1629e34d8e82d4c58ec848eac646c92564ca2e48c16290a263a226c942d6d8a26e4ac851316244aa4264a2a267a2c53d89844ad47944cb14b8c954d4e3e051cde838323b2380898a3ab12ae55855aa68b3d8ac4428ac942921141a2c049a89554c7490945216034d44888d14a6a6b1318a22f212c5131d4b83ac743a9578e8b1aaa5c859891d1314f8998eac447cf2569318ec4e2aed)
(k 8 5 14 0x226c90e138955948ab9a9292b5f2c517a4a4174894faf52a4a5622ab3d15a12a795ed4c55479a992a589b44fa8c5e94655557272534abaad4e7a58ad6222ac4cc55f0699d54a9a2739a6ad499a6e95af42d626ad7cc5429b3d7083fe734d7c8254a3aad7c988449b456ad67b53888518ab15a9c95695a9c462a444709137c8ad34a1413cd275256569390db11a996b2b5137ca5652dd1923255a25d6a157351573917a1c2b1a9ccc62ca5f215aaa9459c87154a55ba2c4a30a9cf4a35e9e42ad7a4a45ecf444c452a51b74519539c8ea222955e8bd2ac2f6ce556aeff9ead62b1d0dd4562e25c4b855a5e7ac517a4a8c515b134888caf56b152724a96add7f9372533122b13282949399aa5a1375ea7c9b8e2ad8aa55f219490a544b8894a889193235ac040e3132b522123388229c52abd5183e66a9ea27575ac563af1))
(br 153
(br 126
(k 7 5 9 0x48c649c8c511339a689b952871532191c741d3158e93b1531d464a283ca263b154793b2771d2631911dae952afc4c44cf2a9c5572ed1ba13f159893123f158e9da4c646464ae95db7cec47eaa409158991f0e98aa05235fa28c91228122a46562850856ea2a28add9d8428bb194864625145163238c9191629590d757305)
(br 114
(k 8 5 10 0x94832c7672b120a90ab42e67617321415fe32612851524e56a4a612474e98c9652c494d648c82eae546852a60b3110598856ae64253e5212b05ae94f24241c0432573054288fc0421d9254cb970c647facf1d9cc8c548153294a838a65631d7f8429527b3fc5891fae90b4d82b74476be3a491ae546273312431d20c474b958d4dda2a49ece462d1f0920a20aa6a92b932d3e16162650da265294e4ca908845264212b4d24265abc2dff15)
(k 8 5 13 0x27a5e9656e9290b951d562b05102949150952a4ad949c25d6ec74b282f6af658ac2c8e9054a42c6af013024d6af1d8abfc15b45485fe2beaac166220cad23c568b52aead47c2e2ae9070a522d5ff1d7c83a55a54d5747c2cff1635f4a62a384f90752ca2b1d1463e48f3fd2b296ece44757a4a5ba2b47fb74ea2c5210ad8590b90d0e0a07fcf51228cb2b5252dd9c82f4ea2056a59243294b847e02bd11ea292194b742c51faac150a3e41fa7c479fe831f223c36a04949ee16ad10244d2e474f2bd2a64149554e1657c3a6deabc2d1e081a9a3b3d7f91da1ad62b4d)))
(br 138
(k 8 5 13 0x4c482a631f10b4152280cdc8ba624c5cb5b1f21569185855c15cb2b262849f2769318f9454c62e23f0122ee5518f93fc22dff1f1629e9ca51c5eb7832421ae2e2e45c9db179884e5325b0a92dcc5fe1ca98c5d0b788146895ccac2e45b27a4f4a338d8657113fc4165a445052c2bd20b2db2c2e1343272424da3967a45ce5589115149baad1774884af49c87fc248fd9dcab1088c256a273314ccf42b622446624ae8ae92dd4c4b51642cf99cc4c4e4f18f8b52ac82ae45abc66e47c74bc6b6156e907d20556e595858ae482d842c60b370b182a6aff16a4f57a4b60b0b1315044884cbfcb63b27255a8e2e0955c9d3391fe831061a49936aae16e50b527abd858890e290ae4e924274cc62ef1a186725a9b9b48bac53d09155ba416b375e9171337558884ad67a1cb2d26ef122f397496ea622c17b4351bc6271d)
(br 120
(k 7 5 11 0x484c50dd4c97b1f17a969396e94126b6917b3117add2c92d25a9ad358a0fd9ad6d4d80c5c227095e864b15130b15a62862c5c4258a212ad6ec7e72f904baf5d22d475898bd518f95752a27b3915a4f5134d8592116a8914656d36031d)
(br 114
(k 7 5 12 0x2149723209790c060a2628f3163b2b121162ed2c92d535210a92d9ace91217f972b14b9213fdba1ff2112e254b19c8ff42bb663172622a4a3242484b18bcc5da16284d35c20b96ed149ea8b5d8285dee74d4c44b858a5ee7214e5fe3a49aa7a748ec5885cac52e4e5bb7328e3b1f090ce4cb0b)
(k 8 5 12 0x1351219abfd111fe4f63e58c144b90b0b14bc756a12a30c744b63b010e9969471f5e88fd760b4d1058fcc42232b628bd2565ecb616192ab0855acb45ac75058fbe4358f23242dab4c23250a20aad1124aeba950b5a9a5c4792b4aa16221d4959cb748c890b26260a990cec8f9391032b9e8c918b2b58d4c98a762b4568b164ced1713888aac852b25b130ad11d16374b15489eb751327a9ba275db5c7e0a4048312180ae45b1565c8588b990c05135b18a19c862c4c53d86b2a62f68a812e4a28bd5c9652e2e464905a29015c90d0b4d064d163edd8b9170818b8a925c5c9928b9dc4c809372271f9c8595dc9bd3c2d4d64cc7d014bd342d6a626e755491376cc63afd))))))
(br 81
(br 133
(k 8 5 13 0xed1562e6af131d24456a244b976cc49891d23a8111535aad6b0f0838a94a294338a2b54493929e12a58cde9715286522f57206b52d0ca7ce44891d4556a20b1d1220bb438ec554a3e48ec542ece447512474bd308f99c9658b5755c24609da0da851da875881b5631508fa526958d36121ec409379993791ce455884aad8a284b90873b4da6558c563ae521248cb506955e86a58e889cb40f68222b1722e94994238912523d3083da424306e6b2eaae8655d09a6c742725367a811a63ab5449291295ecf41954b2d2529684a54b435ec258af1)
(br 118
(k 7 5 11 0x14532ca41acc50f6651868b3922e56d4944e1e9992907ba1a0c3da45562c68913222c4c99e1e489f57315062c4e52969012792911644c041ed12831129f30941122224c34522ec59c93914a9f0f6918ac6c3c84050a7b3593550428a3b31263112b345448912bf395591d123352d73926a2187b3586b3cd3c23a9ca2467335cbf43d8916287b2c5720b92653935c5d56e5)
(br 88
(k 6 5 9 0x5ac8f8f9222dd474d71b23a23715295023140d7158dad53e4a470c6c82c7ed709139448792850a13535c0453e2a82b7572fd0e93288eccc474cb43948855c9c2e5)
(br 98
(k 7 5 10 0x23af91f2c1094be66a8ec2430423b372268534bf6223f60a6521280909728f91357cc3c829f28e91d8fc24c2246e121256d0943be67210988909396ae7b09cc468b4121e4acc1a2895d5e12f912a10d127289bbf4e5ad9018fc762aab14d918a6aab2d1fb4921f29a293d2530922620e9a9eaf5f2f1)
(k 8 5 14 0x42a941ee2a8fc1487be44150a3f57a20b4d48427d054a96b4504cbc57a5ac762a7c842b948dbc54b170fd8889f829394b5c2454f18ec8c424849e31d5a82d63af123613e952169b096e90921e2e4ab156a584b7491a5687895a1e6510f27cca9942bf622254912574b2145cbf60a3c41e2818ead5051239c87b2834542bf60240440c744acc13f5294088e9234fa544c8609953edd5c8dd47501559ac2553e375824044ac74609425ad150211d95a45561bac112a8ebf5731f30a375820ee8e8cc7b408915c8b93f647330fd8d8dd50e1e1ec9f1571d1723f6c214a7b475572b0dd3d92b4d5570f358fd2b71d0fd2e61e294f6672969f8f85ab04218f22ac3d97285a2bf62e2829c941266431d27b451ba27e8ac111d7e8dd27afd35c6e471113e3c446e12ab52889c3c8e86784a04f15abe62a89)))))
(br 65
(br 133
(br 120
(k 8 5 11 0xb52aebd242a525a3a4bcc8454c84d0dd30f13548686899358bd5e3a095bcc756a8910fa19294d52d25b0925aa5a594d3249185ea450f94c544e61e90a473d0911124ad5d4a5ecb6f21d2810d226b4b7ca843a4d291a4430652969577c8e95ea54b6c513d8e9824f62a14b1922b31a5895112b526245495a18b5232a5a69748a94aad29a4555b4b9082a62a04952c74bd98d0e1e14a4f6a71914a2955b2113d08910d57218a93d0f313a6c76ae75)
(br 114
(k 8 5 11 0x25290d2c4f8ed569422b455d631d1e90942ccc9492d54890ca6962145490aed2428ba52b1b49292a5d24a40513ac85fe85a6a949692d94882cb49ea5aa91db395590540b0455a6e4744f6665be03391559cc85ff2304854a75a58296434d091a1ca4d22ad291db395490527a484b13887fa5321a69a40cab19caa412a8f13e6558ba63a50c910b14d6722ac4de0b1da1d5c3a94d9e949589050e2254ba755950204a5d14d4a937258d27547cce1315)
(k 8 5 13 0x2c4ab8aba496be42f5214c65a052aa557210a5548a590cb5da2a681242ab09b55d5c1025d156bd1d60a20a9f2449ca3c48aaddb318ab047c939558f9272ab2ae4cc35a3d0a22447cc42061ea5a5af66a2f4558a5a057a8914ac596896d0c9b81656b3999d363a4dc8f143534a6a066f33060d0d1e50c60aa557578284454a62d5462a444452d9b875479437fad4a489cac6de252b10309f53da9d3c528a1d369212ac11b4b5448c13acdd0229a526de534eb3747ccca197123abd1134d9985b2544ac145a94a2d41b9852a8929a12b4d2b7060a2799a9d50207d2eccca1c14476862f4a4d366650c699a9d51e59425475b28ff9aa268b55d5e2b09)))
(br 153
(br 138
(k 7 5 10 0x2c4a6c8c42562f914d74835ba474a733105f2a9cb1dafbb494a8a314aa1225d3f512232fd9188913ec126f651123a582306ca4b2525169658889305d35376994448fd4f9623a444c2444d14609d32919860b147eac42f5827ea24f63f6462c2b1182c520a550a52d612897ca044a4ba2b60a20add2733d2e2529435ad344a96a8144825d0c44d357a282525daa920b290ed54ce5caff)
(k 8 5 14 0xfd1fa295ca214fd5ed34c11ca7e9093f57a252a6b85053fd3e535233f682294fd8e90f7c9ac60852c76127ea249192170842c4df21fb2312372b85053287cc3cfd08ebe61e475ca6140959484f9246e57fb146e8dd475f211b7fcf450e7aa6c142d6722947c92eb5a6c7612374415ba6521e152194da91894ce5baff8ed65ca1ca42c8c40c15fab127626ee994929485538d85129a98d4c5350a2628554e6e652361d5822728598a3dfa2324650b31122c1119a9a3c8ebfdcaed))
(br 53
(br 138
(k 8 5 13 0x47c442c54b87c5c3e56a7893553c7c8b578d2d2a3fe7a58c6c8e9174763620af920b17a291126a72c7438be5572b109948e58b8bd262e5ab8ab131b2d14ed878891626d2aa58a2eb58d847957090c1afc144e61212d622726d3c5ff1bb7d0c43c78a364d428a25574f55df246ca7aadda135a7aaca59f27b0f987e0ebe485ff131fa7f8255570916ae98893923a44e6a3a656b521e1d32b5ae0df21fa94852cf48eba5564f4c103d4a9846d40c447893936bfc44e1e1119cc6c9ecac5abc72ef9448204da23c62c6c3ebe56b0939495a368791d47bf5621b49abf496a530f22652dca29e9ac6dfb9776d4c7fa22223457e8fd1faa94e4ff13988d16de4747fa3b3d2c63723)
(k 8 5 13 0x14b093f4e521e21f1d84895a7291c45fa394214d298bf6c28f20a4252172bfc8b8a58492316a91885a6a2f117ec6ca18958292143dcb2929a1fee59088dbfe1246c5657a10b2ba6c5dfa43d4d7c8fd8289712ee5212f9082bf6476f8e9452547c923729847c8e542484974c2ab12a2432b84bfc14ae112aab14aff848a694d42c45fb1b226485fe7cbc67a22ee5226287453e62ef114a3e582485e31b1f225cc1888e9526270f94b1455d0f72909414486aee53e9095e870c3c78a3723968c1157237e88b921242f13f6774d304396565348e93d78bfe374312d16b1d78858ce5ca042d9d2b410b1a0c75fb23b7c042d823cd33b969431571329623cd33b9094557ca58bca5c8427b538894b9895f89e5e3629a9c8ffa5c5c485830f7291713b60c3c98844964a921535b3931254a92a697a7c6dfaed))
(k 7 5 11 0x78c643b4d3210295db4382949262536934314198bb62a8e898876962e5a1c144c5fb11131b1c7677371da25c8aa458a1fb4d3b4988e534a3b154a91d253153f5623043052b010d225672305faed0e98ea5a3a5831514d9088aa05fab1b1c5c22379a0888c766e3f5114e67a4e4ba23a7e8f123afd44a56021e2215fa894e4476424f4a0a85fa5d62880a433911540bf56323))))
(br 85
(br 137
(k 7 5 12 0x1150ed9d95d0b18a4763e192c50c59cc2e122130b4762a8b11f26ca0a3e8b48847d4b1d23a10ba1c756a0f99cc7dba89192c578862c8c98a722a5921318ebb5231f7ed8c3c592474c962826b5b8e992fd76c6c3c56a6285ac749cc5422ca60fb1b35b15f225445a5d151165286b2426288a894b9298ab05db0f)
(k 8 5 12 0x5ec5c90b94969c24b6b70f0893d91625490bc6c63a5211214bb8427311968a52ae978ed6e1ec51d2516424751711d54c3dcaed21e1d30f21eed2b8484ea45e3a8926a44662254b91e2891db618ec3c8616b653b55f4aca08bd8e8871ad3d7fd6ec71516a2549cc45057e9054e4ff04dc85057ec74415fa918a939272f11c2a6b9417b6534835a7a9ba08ac843ad592898ebf60219212b179cbc44ab944e4eafd62890c049127a16a52c74c99088eb74a2b1672f120228495628e13150b9cb944a93988a0a244505531d8a848d045e9114a9a4909594ac76022226928434a2d8afd21a3723))
(br 77
(br 137
(k 7 5 12 0x13116aabc545aa2af110f4257a3c47f9e2755a8c90954ba04428970ce3ccc52ab93c5fa4e434bc61613e8113e27dfa8eae45e96af916a4e582ff17a5a8bd1e2b5abc2e2a890b58484aae51b7eac48d8854f842a2b292e61e32464d4c8e93154e2a21e894bae5faed)
(br 145
(k 8 5 11 0x25521142b192125672e511b3c57a25dca46d6a242850d29522e5347499842ae48121d3dfa2424abc44f5e24abf47eccc23a797e8c9788fd9994ceb010bd0999c9334fb741029fa290199c162a2363ac74dd789110bd88a5427e8a99c1421905a291b133214163b152222d6422369ec452b017ea244f51f9c84cc762a8d88ec548e97333828b513baece59225c5cc54fd05c9d60242cb339105406ba8a9fa42d019cccdcab1)
(k 8 5 13 0xed23ab51da5aba49884aaf44ac760229a35a02bd2164844869b1d7fad4dd4485363ab558c2480885285da1b48e92943eb3312424e63add58b945a8b92c60a4750f29b450f664ae5da1392e632eda9bf45a9623a458a3c58ae5da11d7290956a3c4b5ca811623a8a6c24c19bad6164a44057ac1058ca672dd08ea269a60ad5ff152124e458b9592163094152e22531374808b184be4588b1728fd405299dc149487523b45233537e9caed47882b9482bf42b4f247460c6677010fd8c87ea561eed5c8b512f0507b25e3b0111d5aac458992162b59086d072dd3b63ae57f83a5221e5da2b41f46d2bad5f28f0ed3cae45a9623a41b5d28f1621d4f2b976d4c3daa622682165589d4e507d4cb049bca6720bac125cb516abd2023b4f24756a89a6bfe2a53)))
(br 145
(k 8 5 14 0x132f928b111454fa034d18a3fc8590b60dbe42264b98a8a0899859c30126ec523a1531d404b2b19cb945a872a661626602324f96284764301202c90b514a2b4a321a7c2e9af10c508096299adce4225328fc566e12a65454c5a28952028910a27d398aac57227cc526e5cac48c89f0a2b14289f2c5531f8293720a56d22c51130120278843c7672272a6a268b1f64bf47f87fc069a4dc27a757f87b70c046492ac50597f91d64899455bab10b9a79499b8b92b60248495628b2c748aca46eae5634d72858cc54513e8e86b58ae42d63a153019b8c5a284ca1572c97eccc2d45ac84950e15a93d141a7b25fa6b808c94a4e162915325631b)
(br 137
(k 7 5 11 0x27a8a92976c3c2958aad0dd448c978bfc222dd14af12988ec162a152fd5887ea0a65122c96289f3b46ebc5fe7b064c15fa32505a5a1e42482bf56244484ca4f16289712afd76890bb4889730920a21cc976bf462bc4a73b252246ae15ab98488a8898ed3ca1a2a968ad19d2de30b)
(br 153
(br 41
(k 8 5 12 0xa2c151926f1d23a8c88eaa60afd082c766e4757294c249b98a2529f13f451731d76856c25f3150a98e8e54847cc55720ca72c74f99bd6c7696a29b290c132bb48cc75ca4748eaa5fa28a5c9e4948e9a28b2c84e98e9942d68af98a92c6285298b097c83291d5cb95c23753122a1ba89478dd5cc2458b9428a7d8a88954bf60a7b16a3f60a1393a91d4e68afd76876d542c5cae9948e129b050dd475ca415fab10fd8c88ece61eed5ccec4069a1d2610c130c063e14b5d0952642cd65bb3919252bb63a14b1d1219ea3ab114d5a92b4760a23b4d1f3396ea26122942a9d43d8ad4f84cd2e7228294c143b8913ec8582ed0c211d5a9761212c4cb9672b111d3883aad6722948ead69a2449f1db210dd4fa030560a262aff)
(k 8 5 11 0x4046eaa4535ca1128184b84589925363a5345cac5ca47435962b97ec1474835ae5ca43d575148c9622c5318eae5faed29a506020eda6c16421ba54ade4b0caed8e86ea2480963211624487cdbc971d8491d1ac9c8910cb2160bb4097658e854975ca2d4751bb299cac44756a20b1d6e88ead69a1db212030560a262aff1da41448bb62a12a174ea244a94e63a1398e9d69f150ea115a6d3e0a76b05ca314e56482b69b15109a69098ac742134d8e855cea2269b098abfd6b0b))
(k 6 5 10 0x13e172b14bcec3b5ff1d1fef1121ab92925262c446ec76df0922262874a42c157ddb0f056e0d632b8abc26562e61e2638358c3dcae0a5851d2c6c143dda2ae5949ca269612e6d58d6dff15)))))))))))))))

end OMA.CellHier19c94f85

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9.H3 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 noRed noBlue
  have hn : ¬ OMA.CellHier19c94f85.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier19c94f85.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier19c94f85.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier19c94f85.AtBit] using hbx) with hq0 | hq1 | hq2
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit10
    · dsimp only at hq2
      subst hq2
      exact lit12
  · intro x hx hbx
    rcases OMA.CellHier19c94f85.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier19c94f85.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9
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
      exact lit7
    · dsimp only at hq7
      subst hq7
      exact lit8
    · dsimp only at hq8
      subst hq8
      exact lit9
    · dsimp only at hq9
      subst hq9
      exact lit11

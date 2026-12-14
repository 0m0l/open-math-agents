import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

/- The bit-parallel progression checker is adapted from Michael Siebert’s merged Green14 certificate; the search tree and unit-propagation witnesses below are specific to this node. -/
namespace OMA.GreenFiniteCertificate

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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
def rejectOnly (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
lemma rejectOnly_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectOnly N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectOnly at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma check (g rounds height code : Nat) {s : Nat × Nat}
    (h : rejectOnly 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectOnly_sound (by decide) h

end OMA.GreenFiniteCertificate

namespace OMA.GreenFiniteCertificate
set_option maxHeartbeats 0 in
private theorem block0 : ClosedState 218 (0x2000000000000008800a00006000000000000000000000000000000, 0x1fff400000000000000000000000000) :=
  check 7 9 13 0x5ec844f8bd2dda213db5a7d7e344972dc628b768cf56afd26751186a8c1416ed118ab50c1bbade2d6d69f546234d1fa61a420c3b7c85a33505a93d68bf551888cd44662c9009b2d4894fd669afd0bd69c84243650a12d58b59bbd462230cfd34466c45219aaa4aca4ea895134cb6c346898627ab516b51b0e1ac54069b39

set_option maxHeartbeats 0 in
private theorem block1 : ClosedState 218 (0x2000000000000008800a00002000000000000000000000000000000, 0x5fff400000000000000000000000000) :=
  check 8 9 13 0x1512bb414d4cd2fe242d3336ee4d6b6282a34d6d7591a20915bd04b92422f5325758b5915590b258243468a2359136344ab2e622c5122519592c622504b109b4f8b74ed66429909fac8b5b458a506daa8d259b05097a0982242d10a4a8e82cd546b2344525a2c529aa0ab35149c54642c1828a8c9e4b012da5acbb8994fc85a256d7f1564fdbc30f554f5a22d667772aaa485c85ab1692a999d94112a915a5ab045a90519e59ad732cdb284fb4468dbc4c96a2d58acd9ea636b8882b2bd2925eb245ae9299b3c428cd22552c55ac4416a66dacb9c4d2724e8d0c513613ea962ad45b93ed3acdde2203ddbeb2069ad66759bbc467ad1a6890931b5a644696fac85451a572a225eb29f4cb4434468c4cb5cc5329d155939a25964212e9998b3e6afd

set_option maxHeartbeats 0 in
private theorem block2 : ClosedState 218 (0x2000000000000018000a00102000000000000000000000000000000, 0x800000001fff400000000000000000000000000) :=
  check 8 8 15 0x1055350d050cce2a2acb186d644e8bd8ad1c4eeba16f73564acd442c6b33986a4ad122a436b2c913e2549f55846ce5360d146a6d121114daacaf5995113f271495484f9ae4eab0c9a896d46a6d2e11aa912e0e2a96988722aa9559f427d0e12e21cc926943155489f59ad449472d151931ab8a310e44468966b74d88939844b448aa7d46bf0bd54488a62a98a85f9531517e44536b33383ec5546ab0b12dc4ea7d12d32da27e2a13ed313f0d28e112b593c56929748864a5cba8ab34d7a9d844afc4db4eb31599b342d62a566a222aa3091699f492a2ab566859c95a303

set_option maxHeartbeats 0 in
private theorem block3 : ClosedState 218 (0x2000000000000018000a00002000000000000000000000000000000, 0x800000101fff400000000000000000000000000) :=
  check 7 9 10 0x5250d1228684bcee9221d32b115e10eb94c89aae53e27cb7069ae6b2994e9655b563211624e8b12dd672904fa459a2dc66a7721a48c10a31729f90b3532292a315da4ad5215894d5744db3427ce2a6b058a334a92d4698acd6d6a1575944ca68904d552976685cafc9d60a64aaccc56ea25667256d1226d9a16b392dc9960b161ad1

set_option maxHeartbeats 0 in
private theorem block4 : ClosedState 218 (0x2000000000000008010a00402000000000000000000000000000000, 0x10800000001fff400000000000000000000000000) :=
  check 8 8 11 0x125125aead4a4b0c5cd466999228d9ab912566893d756ab12b2618c3132812b33d5c8c530edac10aeddc26d2752ac458c0d6a40455b1440556545ea8d1462d521559270cf514bac59a3353d177628469866d38d7582d112768881b2458b45a61a29790861a4429586c8a85117e87eb145b962af17233cf690b444389b2dda6c30a33d93b28cb76988728c7b5fa6582950d15a8ab156b516a55ddcc37e92716e439564ba34b16685a9a30316abf2bc81846a1d2e4ea6582b3

set_option maxHeartbeats 0 in
private theorem block5 : ClosedState 218 (0x2000000000000008001a00402000000000000000000000000000000, 0x10810000001fff400000000000000000000000000) :=
  check 7 8 13 0x34c678d34e867ae53e13e912ad62cd026d2e55bf4182755452e2659ad3ac85cddc25eeed30acddd32c13d880b4c2259a225a6294a19dd24306b228c565fa17ac19aa5c5cb3512994f82c2979db3562d11fa5255b5f8ab3444f8f661ce6c1b794913ed11354cb052e2f49933c5c93567a7c1a73ba4ac59ab513a34468ab6324acb46ee97699595b4d305f13ab94ba6582c3

set_option maxHeartbeats 0 in
private theorem block6 : ClosedState 218 (0x2000000000000008000a00402000000000000000000000000000000, 0x10811000001fff400000000000000000000000000) :=
  check 8 8 15 0x146d1097599655195633cf625562b512a34d6254512c31465e8a32449b69b1444d6aaf18a2a2f51a6c3608315fa950971569512ac57ecf5a35916a4d59a33432512b5578cd09169b0c3f52a29f4d4d495a7b594fad58ab915160859d65fa3144b8c143b266a991a627cc95a9471737154443992cd92866b442ccc966c969b012d62bd7a2acc32f4d36489f2cc62aac3153f5905ab4d633b668a6d3c4f9373b1599e93b8894f564cf61a8c9d8972b2c54faa22bb3b40d62b50994684bced6227c9d956b192b35a23444f89b4bad43459a09940a7c9b5ab4e0349

set_option maxHeartbeats 0 in
private theorem block7 : ClosedState 218 (0x2000000000000008000a00002000000800000000000000000000000, 0x10800000401fff400000000000000000000000000) :=
  check 7 8 13 0xc14846296a2be9e13f4f0714f92a5bb44688b761e0eb21a25659321192ac8b9a7c469a30464c445c8d1336f7591729289d619255cf37319a890d6cb8e0cc18d1bdd656da3bf424359688b134466c968e888acdb45aa4a5c52519ab58adec5adce77011332b3111594ed3331486022b29ac449ad1eb6f5

set_option maxHeartbeats 0 in
private theorem block8 : ClosedState 218 (0x2000000000000008000a00002000000000000000000000000000000, 0x10800000401fff400800000000000000000000000) :=
  check 8 9 12 0xb526ac12261fd66203214d85ad648188d5499c8189b54a1d46fd13d15290bf49dc056a242fd68854a02536ee27af54c9a2a312a486029b23dcc518f624f011213d965a4bf49e89558d756a042a8f1207b90d66eefd68901101accec80a1a3f59ea39989abd444cb94ebf5869716292a9a12ec34945dc68a5c3458630e269d9084bb453380d644b8b33dc9dfaab13906d58c86b222375273599d868d6451a436d12156622a3d6dea2774913a62b245b6424ee227d2236f04f98735988d116a346ee26d3ecd90860a7c62b0cb7b4623597e84f85ece5a35914627caca1b6f1eb839982c54739097d1c85a23264b4d1924e4815c42c53e345377baccec7e9878a825cb7336b258b46424ec9dd84588f6d192d1e02d3

set_option maxHeartbeats 0 in
private theorem block9 : ClosedState 218 (0x200000000800000a000800002000000000000000000000000000000, 0x200001fff400000000000000000000000000) :=
  check 8 9 12 0x26ad1167153f44b8b58a822572274b7877ea8c41ae6f71465656a25e422cc3162a16cc57ea8cf70fd4b862ad4b6a15c8f753d2522a7b951528f716b15acc045364b214ea7c88a92182f73f6e65242e622a88bf94dcd6a584334c57bafc4fb4e4a1ee7edf47b96621d47731264fb4da216b6d06896dfaa3051b156a1737368851b34d69fc3e3c41921242bf24e53cd17edcd4666c2ddcd5e34417da327455a6b71ea86901495331f292a02b91470d2f625ca151c9c3460a2db5b20b51868832db3915982a75ea15143a8c5bc165321668868b532456e665756abd80d645ac141a305c689f1ed6b276985cafc3d99a222b54d8a934547010b649946f92e64193687242234406a2305a7115a9462d4235a25b15b5fdad720f6c50c5456b301146f92b7054ea7def41

set_option maxHeartbeats 0 in
private theorem block10 : ClosedState 218 (0x200000000000000a010800002000000000000000000000000000000, 0x8000000000200001fff400000000000000000000000000) :=
  check 7 8 10 0xb109758b445bc9c335462ccb54bbf43456a5cd825ad46f7046b46c61fb5db9868ad68ed318a57906305a628cb334d9a09358b464234e4e3b20a16d5ad6c146835bc16423242d61a82a8c2d53610f0d415476b7b901105b9adda741066c064a82ae723

set_option maxHeartbeats 0 in
private theorem block11 : ClosedState 218 (0x200000000000000a000800002000000100000000000000000000000, 0x8000000010200001fff400000000000000000000000000) :=
  check 8 10 11 0x2d6268d111ba8d1596b2d319a346420cd7ecc63a3448316a4f92168b343153e90abc908cd2c5a2d31dc1428ca0afdf22d49996a971920fb417ca8d9a25c57c16422fc2a57e830b543a8d057b8b9c4ca79a3597e8d12fc418f608551b4562571734cc96649117e854a4da2b769c34a08a1829259084bd65130629f46293aaf4189d4bc15fa28cc527341415ee0d158a821ed6b0524262921829597e890cd6a21a27b5ac05a761

set_option maxHeartbeats 0 in
private theorem block12 : ClosedState 218 (0x200000000000000a000800002000000000000000000000000000000, 0x8000000010200001fff400100000000000000000000000) :=
  check 8 9 12 0xc92022bca327c97828c95045a8bfc960a416830169c9c4d6262d57b0b14d8b15f96abdc9541808c582bdc93a728992525e0afd0b5a88b5ac933266c17c8ac92529f5966c049993366be6aa1f37344c326b2d32ca2bc972e6d3bf85ac042d50ec90faf951b36822b21335968858b2414ad358d264acd09cd6464a4b65097b6d6c54989a8dcd9a5642a2b7bfd94a8dcc649620af731cd6da74190892c4c4069e1f29768d644faea324b519ad1acb4dfa2646885b51ad42d868a6e66518a3b98d1106a928ef60f681136cd2b2d15a88a89b66dec2259b73136586f6126a9b9b45a6571f2485623456a1369751c15ef0d

set_option maxHeartbeats 0 in
private theorem block13 : ClosedState 218 (0x2000000000000008030800002000000000000000000000000000000, 0x2000200001fff400000000000000000000000000) :=
  check 8 9 13 0xd11a65bada0b75cb46bb57149ae8b968b342dcb326d9a1365b2b2d31620b12bcfb6164db6bab5097618ad688b12ee58b459b2117e0c14b9cca4acb0353c2dab9315835d4c85296e3052ad3618972dc43acc888b8db462d8582955abf446868b4d2e204b14d8b112e9b438b90d3668cd68ac4e634c698d35cb3556f71a66882bb77acb4418ab9bb843b342e58a1c4c1d25635db6832466abab1b0db61a19a58db5eab581c8c5760a7a90d16d66c171a3d4589eb6d5a886b4443b046692a1a6cd82a4482ad5ee3e466bd64341

set_option maxHeartbeats 0 in
private theorem block14 : ClosedState 218 (0x2000000000000008020800002000000100000000000000000000000, 0x2010200001fff400000000000000000000000000) :=
  check 8 8 13 0x91c7491c5491bdc243555f92741caaa671555b3461911207492925acd198a459a34c93c456a5b44bb0c6695969b46430524217f4f0ad16a8968c76925ac69d3e6253c688225a3491a7318284e8cd25c9d49b457f1d1393158619262c456b4daabf41a6b590857682c10b569c85a234531099888bd11ad19886998af716b93d76829104fd2527888d1a0ad449d9568c859a40d2315966a430515e828a8abe46998c161c55f216b4f12e57dac30eda30c2fd5f11a7d3429466aad6b4729e049afe234fa68c311169a0a61cc68f557ed84a082d59ad39082fd52159b2afea303152f712115c5052290a3a5f498bdd642435536a3b774bb4da2545230214c555d4682f77c82d5932151ca6d3dfb0d

set_option maxHeartbeats 0 in
private theorem block15 : ClosedState 218 (0x2000000000000008020800002000000002000000000000000000000, 0x2010200001fff400100000000000000000000000) :=
  check 7 9 12 0x90a672d24f112aa556671524249d2e3e468c84e70524648d338a92124e97090be4e22d521579ce0b610b19087cdb488aa52f0d1419082b642b10b756c24d3233446ad6c349968226b759089acac34990b445a92d68aee1a321868b512d4bb456217c25e427761b260ad31216490d18a5852d66c148288d86d043998a9910da0ccdf2f7105b6857c1499b34d18e91d26305889110b35a92768c16c25361afd

set_option maxHeartbeats 0 in
private theorem block16 : ClosedState 218 (0x2000000000000008020800002000000000000000000000000000000, 0x2010200001fff400102000000000000000000000) :=
  check 7 9 11 0x187214ab24918a0d6e0af91f2b6905a3bf42c42d56234d9b416494d19b419092350432682f728261a5df2282cd0d353672c127234e82c928261be4be187211655059a2d4a0ce4acc86da564a0ce4acc85a6f5222fd123b084b9f59a4142fd53417b9114b5faf94a8c9474a0abc2db4196a0a5451520af73f43e970fd8891d29ec9a0ab21fb1129e445a359c7b4eb70d

set_option maxHeartbeats 0 in
private theorem block17 : ClosedState 218 (0x200000000000000800080000a000040002000000000000000000000, 0x2020200001fff400000000000000000000000000) :=
  check 8 10 13 0x80a444d5f21630d3e49adecda1cc2347e6748c143e6921526525c398ce2bafc4048539a7d23411019195b2b6b1cdd23167052a234d7224c48c49d05526780ded2225301415fb2520a0d64dce6f94f87348cbb838dddf24953f05368929729f0a9218b10e2ad102b9278b9173414fbe5221315f8a4dadf257030a55e3b49564e711b5a7c5aeee4953f057ea642f497162235668729a5ca4e3149baca7c4388d3388d27e0afd888a9141548d69729221a1c10d0e4b8fc48c869f80882c94524ce80846ace0b6b94ad45667aa09519b931839514b541868b6d04a08549934196d84b1941b5cde0215b652c2b2cf53127b592ca5aeb31d062d6501b5d35fb33

set_option maxHeartbeats 0 in
private theorem block18 : ClosedState 218 (0x200000000000000800080000a000010002000000000000000000000, 0x2020200001fff440000000000000000000000000) :=
  check 7 7 11 0x274a7a644861a59b0c4f62224eb33a9272f6a2b50aecd58a4b61a21c4b4ae770a095c4ce824f62a744dd156289128e1aa9618c508321a1aa93ebe4a0941868bd152a5106c59692d4844366a2a52d62cccfa15d2d29f051530d4c869af41f622a92cc414fa25d7b515ac0456d0e5995b96880cd6ba4a4871665acdc3e50d3896d80cb6d6444acbe48090154cb666fd

set_option maxHeartbeats 0 in
private theorem block19 : ClosedState 218 (0x200000000000000800080000a000000002000000000000000000000, 0x2020200001fff450000000000000000000000000) :=
  check 8 8 13 0xa0c556d28299c0496a6e244fa4b49138c3453499c766e2b721a0a472521a7e87ecdd4148c9194e4a4344ba95869d2d6436829194121c1865b179412ba7e2a0674388786a8ca8a264cc5fa8e1b371258ac8d522830d0409f6c29196113ea3a0c54b596b5190d9ba47394e891a5b251413b8a95f8b94f8bf4187714aa924a21a7cfa041cdc9d2ba7d32a314148c91a6f515494924652a62a996ccc5c8369112199d5215c26e65418a94390c5c96d3eb5808989254088751be488ab22ff33cd96111d1f4e61cd32265465ac448894b01b5cdca6cb5fac5

set_option maxHeartbeats 0 in
private theorem block20 : ClosedState 218 (0x2002000000000008000800002000200002000000000000000000000, 0x2020200009fff400000000000000000000000000) :=
  check 8 8 13 0xa90acad62a4d50d90c049293db79252431766bf47e9255bd3519aa7ca6032d15512f0d09358b34b7bf494a620cdbaca6932d2925be55a24a4b0a9b01524a6c569e2423f25a55449d26425f1a2b709a9ed329f92c145065a5542359a4b81b59a7725d376108a8c986d3535b1ade58466dbe824d4b726ac90b73256fa6a82cd969ae0240466c85312631d1725be0359192406df2d7eccc3992e10d445a2732f8d11dc7e0bd54c84fd334222d13997cae445410a0c8552d10d13997d6e33422297506b3212223453e2b38949468a7e43050cd5beb2334aefd2790122b4108ad056f0523a4166a4b54fac96129f73a0c3466a82c7ca73f5b

set_option maxHeartbeats 0 in
private theorem block21 : ClosedState 218 (0x2000000000000008000800002000200002000000000000000000000, 0x2000000000002020200009fff400000000000000000000000000) :=
  check 8 8 11 0x45426b5530b5968c8419b3545eaa13968d56b2fd2424069e4d51504fd6672fd8bd841275592905ac8d124aa7e3e6a22a96d662f0d09b586022aeb0c14a4ac30196c8c908772426683bb352e530cd0db0d3b9614ba6e0240480c74aca3b17159b7cb5fb33155506b2313374960233466a7e0a44575165566830d8a92530c4d49cd661a122739bb44b2addfa565290b194cb49a93792a2a13966ca65b011153366a9490db684e6236522296b0eb2fd08925c66c96424548a96d90b0c9f9a868a7c649214b5a2c3ac9210b1b096390b465305c78a096f051418285adb468c165a7eca68f5b

set_option maxHeartbeats 0 in
private theorem block22 : ClosedState 218 (0x200000000000000800080004200000000a000000000000000000000, 0x2020200009fff600000000000000000000000000) :=
  check 6 9 10 0x3e9329abe51122f5d2b7472b245cfa25cbd5a92524eb5b291116a92c34f62157118a4cd127d7cb24648bd13f215a9470c5127497cdae4b050a9628971275aaf49492ea93e5932d

set_option maxHeartbeats 0 in
private theorem block23 : ClosedState 218 (0x2000000000000008008800042000000002000000000000000000000, 0x2020200009fff600008000000000000000000000) :=
  check 6 9 9 0x82a8f2524a5253768882b44d61a2b520b7fa18618b9cdda29f4be6c12698b4546a384c5a2a34065a0d15bad4972023445f1112fa7c97ac8d1a6a8e6f6b

set_option maxHeartbeats 0 in
private theorem block24 : ClosedState 218 (0x2000000000000008000800042000000002008000000000000000000, 0x2028200009fff600008000000000000000000000) :=
  check 7 8 12 0x1ecc322b4322b3328f6d187130c9688d14748e992555a9470f911b31474e62345b51b45264ec145dec219a4d6febb97f89a3b43688b7d645be234d17b1d998b2d649916f416b299a1eb628cc9192192a3689e443a4c648f968a76d73711316b1d1495a97cf9688f92935b1863e6d70d0b54492186a036d16a51c4d932d

set_option maxHeartbeats 0 in
private theorem block25 : ClosedState 218 (0x2000000000000008000800042000000002000000000000000000000, 0x2028200009fff600008008000000000000000000) :=
  check 8 10 12 0x4541860a2224a97e6ef90775faa44a8ee1dd7ecd15d5be0a43444aa43e4c32fdbe5a0fc9c9598b826672c52b3178897e6ed128e265133364a0f64ce3da256499186a911d92b342fd2d3d905c1b441e2f015be6b2476ff331325b82dede950da8708d88a4c88a25a23e468a223995c1724f41a7c4f84e93da2284c9345128710134444a0a414ab11628acb45925f15218a3b6883b1124c50166a541d89520a932db44be19d7eb79b829553751f231552c9149ac8c5404895487cade7230b4913d7cd644d6b33920244aa522d196dacb7866cd6c6485599987cd642c3597cccd923145aede9913eb52b666b44344b93e59a5aede7d8294908982d645ace48eaa42de3a80b141f35bac8a999b265b7b

set_option maxHeartbeats 0 in
private theorem block26 : ClosedState 218 (0x2000000000000008000800002000000002000000000000000000000, 0x2020200049fff600000000000000000000000000) :=
  check 8 10 12 0x14982c443889b0814daddf3331722229ca34b932602b51f2405494889b2b448d522bd370199854a725c9411536188c056a9703ea548d808ad1628d7c89511a82a7c31682f9889114746490f4105e8b99c4454126ad488a9a839f43e9265fbe552a32aa869474d517b987caa4b0a028399899be4498937c9474a602a90754a8f94e895222d149933266f9504ee4953322af91f3415fadeb63e43460a415625ddf3430c97c888b45629b25243486cb5a228d3721a80cb666264f9a0aa52e4b48ba82b9266929253e8b15a892d1c535f8b551e5b0116e9aa870557c844960a5064220d6a53c9ba2a454a125250cb45a91d68cde022e4f982dad4634489a5aa0a7c3e55a264b15c851d941fdec90946484b9bdac5a3052c6bdc052f27

set_option maxHeartbeats 0 in
private theorem block27 : ClosedState 218 (0x2000000000020008000800002000200000000002000000000000000, 0x2020200001fff400002000000000000000000000) :=
  check 8 8 12 0xbf09b9ccdc2f488a52f590889050a3b659ccddfad1068ac4485a3254d8b157868ae49ab247ecdcdb0d282406de4842fe4afd5c861a04929b61a25286a6da39b1211a359868b121ad14865a3447a92168c3449cb4e644492bf41ef1d92c044049cc444b9b6b2273598eb466e44486a42c912e2fd8b0117e90bd41dd364348891186c84888bf8ebf52ed113e3c4d4ca13335566c2136b5869312055924b394b66e5fd612034f1119ba1b397a9415bc4d6b28e92188cdc4756a2c51d55e730d68a7c8a921398b5a085d4a196b465347

set_option maxHeartbeats 0 in
private theorem block28 : ClosedState 218 (0x2000000000020008000800002000000000000002000000000000000, 0x2020200001fff600002000000000000000000000) :=
  check 8 9 12 0x25c4bdbc30df2b925a9a8a8bd6830d0d186a5ab78c5415060f2a3d54a3adf295f898c84b7d6407c94311b2b4673839b851d6a8324a5eafca3cb55e1727325b0d26e44e1b5d10d96a0a0c3aca1ede2cab7d64ac96567c766ed14bbf41824f4384dad53e28c4d992b50b364cb4ae2a3350d19acb44fd044b5a2734b8265faf917e9f28241456c3586c9272273657e8fd1fa4366b59c7b44808fd26b43688b31fa3f5024d54186a8d92b515d809018e95d15aaeb44878284cd6565575fa594b2c7464db61ac19b8c93e52d04fc058a28d936f15968a3a82a82344e6972b2566e24d68256462dc63a2d451b261a2345e8b528d8a9f82cdd3af7

set_option maxHeartbeats 0 in
private theorem block29 : ClosedState 218 (0x2000000000020008800800002000200000020000000000000000000, 0x2020200001fff400002000002000000000000000) :=
  check 6 7 7 0x1594040dad186c848e939b292992bf4aca423048d80a7c948f7469293695909394ab31d808d13f490c96238f

set_option maxHeartbeats 0 in
private theorem block30 : ClosedState 218 (0x2000000000020008800800002000000000020000000000000000000, 0x2020200001fff600002000002000000000000000) :=
  check 8 7 13 0x92acb112829713563eca56482db6829990117ef98ba8cac965888b2b34b7d663a444ae99b291a33110e3259e182c90da992b857599114e45bd65a3650b78286315c5bc14da45cd14150e264b6b04c924542f91825a9a2334d118268c14da264cd50c75462f45eb44a11a28d13968839b459f1d4bbf4669a21cc8ec96225048ed64608a928d8a5a88d5ecd50d11d5e8bd2cd9a2f6e24d47ea1b595a931263254745ebf543112b8acd04203595ac34436b23345a95266c9498bf543112b2146f961c150e26a436b2304cd2d63b011825ac14205f22d61a3349ac76028d23a26325475422628ea84acc15822a3595a85f9598293c7c9598293915d427366c453ef7

set_option maxHeartbeats 0 in
private theorem block31 : ClosedState 218 (0x2000000000020008010800002000000000020000000000000000000, 0x2820200001fff400002000002000000000000000) :=
  check 6 7 10 0xf910d416db410a1548c95b64228e5098f8baa57e4843262e5aa0ca3afd5e182c34b8cd0c1628a166afc59a5e0afd16d90861c341829980aa45899a2c60a2837d14acd86b465ad3

set_option maxHeartbeats 0 in
private theorem block32 : ClosedState 218 (0x2000000000020008000800002000000000020000000000000000000, 0x2830200001fff400002000002000000000000000) :=
  check 8 8 12 0xc33f5011fb170bdafc15d9aacb4c6697af7808a33ddf3410b761a022f59219b153f40b68343bddf305121618346b2bf7c87a9a3392db598e8838b91d4d430e424e51d7e8c7c760359aa9211ee41d7ef92fe34f122d4d32b2b121def01a0dbc7c890cb5fa2d5ee5b432464abd6b151f25abdc8e4e5590cd7ad042d47aa42cd242fd5196f57b242268221c60a7def05418acbf4cd1624868e10ecd64d04809651a359a389ad64324b166db6832d068a1def054b8619dcaca423f0cd9a8609eaa96193547440d055e4955947466cd4325ea344909eac31cd0706570f79aa82a49014851129e6dac8f748480a426dc7959183412031528321c1a7da70d

set_option maxHeartbeats 0 in
private theorem block33 : ClosedState 218 (0x2000000000020008000800002000200000000000000000000000000, 0x2020200001fff400002020002000000000000000) :=
  check 8 10 13 0x50441642345fab910a3d552152d14985ca747aaa454b44563d4d12fc34a0882c842747efd5c85c86d68a4c0b190b45265f869cc56468cccbe3fdbc4989d2f87f3b8242d1acc34485a248652274cd86c148695920b6d90d0476445013f66f831323d44eaf57e283210a990b444e8e65f17292a82222cd13afd68afd261417a94192a4c668d17a8669b61aa30f54d61b15186225a228c51cd61a4766efdc195c7a92134526242d14b8968619de0a30c4861ac17a86d20a86cb5a2242f59ba8c7e495051378e840552b510558b46532d25286a4b215be3c928d1588f5a09413f4283015490530d5968cb65347

set_option maxHeartbeats 0 in
private theorem block34 : ClosedState 218 (0x200000000002000800080000a000000000000000000000000000000, 0x2020200001fff600002020002000000000000000) :=
  check 7 9 10 0x3257180901b0cd458592404acb452f0d12e566a2334c909f5fbe47ca4a21c9f80dbc2d6b22b2d14bc366b0516a2d8874152e28c92a6a19b6d2b36f80a7d7e325051f31524a2d6036f1663353e0d1aca7d2f0d24a242b31a2b586d4737410ad13ebf10d21b59968bf416bac917e32566cd9a82f66b0143498ab305a885b592a316346a1dfb37

set_option maxHeartbeats 0 in
private theorem block35 : ClosedState 218 (0x2000000000020008000800002000000000000000000000000000000, 0x2020200009fff600002020002000000000000000) :=
  check 8 10 13 0x14120af91f22ab332d6024b490d05eb6f17eb90a36492f0d16e4a54125215e82b51333093250505282acd444fcd56b3728e3d66a1eb57a0a6683141928809f31722e7aa02a9b6882d64b9d06a22628bdcc8b8f592e3e6abf518b1113a88b6c166b4126b334b8b71355056a13eb55c8b71730513e5cad5065bc4f8810fa408ae9aa7d72935fa8c2a53ea489aa7e6613ea311a4fae56a978ab3408e95988ad513375b9175540e621aa56f375f8c305a95d932d1a2b7c143265a82a0c23a855b8f949ade0893bade0a1671520b6f4e8c119ab31f223aa796b0154cb652bf11d5a931262b33e57e16699132c923ab5ac8f90c17ca62b78285b652b710154a3ab516f25c18474f95fb342ab597cb262f375190d1a28716a2f468c34eacf0b34c905688cf89a3468c752efd

set_option maxHeartbeats 0 in
private theorem block36 : ClosedState 218 (0x2000000200000008000800002000000000060000000000000000000, 0x20002020200001fff400002000000000000000000000) :=
  check 8 8 13 0x183350bd3248d8bbf48a8254cd99a2ea8c5646f92823256a3e64b0512520a8d3e66a5c48a96f598b92513345d471524af79189728c29eacaf62ad308ad64aef7a0c04648f9556663256a3e4cd325331925bad52a484c92823f62ef9b68698d39cb443367250642c91417bbe64a3f4504aef728e1932525c64a347bbe66a036b4e2f55acd8caa951a0ccc415924d4495f36d058b4e2e5ad662b2380c34ac89712ef7a095922e23b7156603552022c301acd06676f

set_option maxHeartbeats 0 in
private theorem block37 : ClosedState 218 (0x2000000200000008000800002000000000020000000000000000000, 0x20002020200001fff400002040000000000000000000) :=
  check 8 8 12 0x4945b68333141a4a7a404f91eac95185ebe4b54b82826164b34a4be4b293522ef9968f5a0843be480c5d4191a8c2aaf99996a9760c549a935998bf17eaf1019accd923043db2490ab365182f92725f93599abc68a669796bf4aa939a795519335928bf0b180d662e1a341282a4c0450497292acaf4a4ab2c980c56462c4a09415bd7a68e249096da0a9ec9246a0d2666d30fe4b8974387ccd65a0d119a812bacc43a5ca4cce82f7

set_option maxHeartbeats 0 in
private theorem block38 : ClosedState 218 (0x200000000000000800080000a000000000020000000000000000000, 0x200020002020200001fff400002000000000000000000000) :=
  check 8 9 12 0x92be45857f011a280c348684ac345fc059b29094ad42a3596890d16a8966afe022f427c5b48946bf7cd04668c13357e318b1a5c689821825b88afc4e39866ca44359a435a29743c1425b59688c17e828e92f94a8acbf62228c96cd4aca4a5488ed25594cbf60211d19a56d648eaf622fd135ae8bd5263a19a6bacc056a27ac50bda4a3afd25292a6a504669f2bd0b57ed263a4d6b30150865292b52930d066bf6522366a2cd43010d116243532cd948fd162cda4c14829fa62901508b12033366d64162cd82db50e4e45a9652d63a15ab5acbf48883f5f273668fd222a0b347ebe5824447cb052a564acb456b0d1fa4684cb04cd509495a8cd19aa119a5febab5acc053f37

set_option maxHeartbeats 0 in
private theorem block39 : ClosedState 218 (0x2000000000000008000840002000000000020000000000000000000, 0x200020002020200009fff400002000000000000000000000) :=
  check 6 7 8 0x10119b412023344b906c37cc1425df28084bbe501a0dbc5b89aa5df216a2c4f941a8c7ca5d9a0b5193731ea9766a8e830d

set_option maxHeartbeats 0 in
private theorem block40 : ClosedState 218 (0x2000000000000008000800002000000000020000000000000000000, 0x200020002020240009fff400002000000000000000000000) :=
  check 8 10 14 0xc9404ac90680dbc192839e97e304c923a7ca0c52992bf51854ad428cb554afe03292921f35929f7316a8314f94861ca4f9a48d1acafd460f960db468d652f0d2623349714630d8266be6530522227d1d6693d1f2cd648acc0414b499e8cdacc456a2d53d223651312bc757e45c8bbe53119a7cb048e9354c57e4a4b6be67a0fef982880b24405922cd82b723acd17e99be6b2444c10a96288d16ef9609f4608a588ad69a650b564932304998e8cf469393464a082d753218d4abf1829c90ac97c93c468c618b1115268afcae18a574c8730998895d9e324344e68d1421a3598695c2cca24157e675ba45461ccc120ac913d1fa742748d64a1c324f988828df35920b3168b3d2f37

set_option maxHeartbeats 0 in
private theorem block41 : ClosedState 218 (0x2000000000000008000800002000000000000000000000000000000, 0x20002020200001fff400002020000000000000000000) :=
  check 0 3 0 0x0

set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000008000800002000000000000000000000000000000, 0x1fff400000000000000000000000000) :=
 (br 141 (br 155 (br 122 block0 block1) (br 160 (br 128 block2 block3) (br 130 (br 148 block4 (br 144 block5 block6)) (br 95 block7 block8)))) (br 157 (br 183 block9 (br 148 block10 (br 92 block11 block12))) (br 149 (br 148 block13 (br 92 block14 (br 85 block15 block16))) (br 85 (br 123 (br 102 block17 (br 100 block18 block19)) (br 105 (br 205 block20 block21) (br 126 (br 87 block22 (br 147 block23 (br 75 block24 block25))) block26))) (br 173 (br 61 (br 105 block27 block28) (br 77 (br 155 (br 105 block29 block30) (br 148 block31 block32)) (br 105 block33 (br 123 block34 block35)))) (br 77 (br 189 (br 78 block36 block37) (br 123 block38 (br 138 block39 block40))) block41))))))

set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000008000800002000000000000000000000000000000 x.val → x.val = 121 ∨ x.val = 159 ∨ x.val = 143 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x1fff400000000000000000000000000 x.val → x.val = 106 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 ∨ x.val = 115 ∨ x.val = 116 ∨ x.val = 117 ∨ x.val = 118 ∨ x.val = 119 ∨ x.val = 120 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true → (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) → r (Fin.ofNat 217 106) = false → r (Fin.ofNat 217 159) = true → r (Fin.ofNat 217 143) = true → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h121 hmid h106 h159 h143 h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply closed c hn
  · intro x hx hbx
    rcases redBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h
    · change x = 121 at h
      subst x
      exact h121
    · change x = 159 at h
      subst x
      exact h159
    · change x = 143 at h
      subst x
      exact h143
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · change x = 106 at h
      subst x
      exact h106
    · change x = 108 at h
      subst x
      exact h108
    · change x = 109 at h
      subst x
      exact hmid 109 (by decide) (by decide)
    · change x = 110 at h
      subst x
      exact hmid 110 (by decide) (by decide)
    · change x = 111 at h
      subst x
      exact hmid 111 (by decide) (by decide)
    · change x = 112 at h
      subst x
      exact hmid 112 (by decide) (by decide)
    · change x = 113 at h
      subst x
      exact hmid 113 (by decide) (by decide)
    · change x = 114 at h
      subst x
      exact hmid 114 (by decide) (by decide)
    · change x = 115 at h
      subst x
      exact hmid 115 (by decide) (by decide)
    · change x = 116 at h
      subst x
      exact hmid 116 (by decide) (by decide)
    · change x = 117 at h
      subst x
      exact hmid 117 (by decide) (by decide)
    · change x = 118 at h
      subst x
      exact hmid 118 (by decide) (by decide)
    · change x = 119 at h
      subst x
      exact hmid 119 (by decide) (by decide)
    · change x = 120 at h
      subst x
      exact hmid 120 (by decide) (by decide)

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := OMA.GreenFiniteCertificate.solved

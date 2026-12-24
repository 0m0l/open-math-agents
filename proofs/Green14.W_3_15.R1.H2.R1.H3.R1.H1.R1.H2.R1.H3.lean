import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Certify the Green W(3,15) branch with red sites 103, 108, and 110 by splitting on colors. Four deterministic splits and arithmetic-progression propagation close the remaining cases at each leaf. The 512-bit lane encoding,
the sound propagation steps and the tree collector follow Michael Siebert (@xor2k, upstream
PR #61848) and @minimumnz (upstream PR #156422). The blue-endpoint argument follows
the merged sibling Green14.W_3_15.R1.H2.R1.H2.R2.H3 by @xor2k (upstream PR #57885).
The new tree has 141,751 explicit leaves. Each block carries its propagation round counts.
-/
namespace OMA.W315FirstRed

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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
structure LaneBlock where
  size : Nat
  red : Nat
  blue : Nat

def LaneBlock.Covers (v : LaneBlock) (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ j < v.size, Fact N c true j v.red ∧ Fact N c false j v.blue

def LaneBlock.append (l r : LaneBlock) : LaneBlock :=
  ⟨l.size + r.size, joinBits (512 * l.size) l.red r.red,
    joinBits (512 * l.size) l.blue r.blue⟩

lemma joinFactLeft {N c b j a r n} (hN : N ≤ 218) (hj : j < n)
    (h : Fact N c b j a) : Fact N c b j (joinBits (512 * n) a r) := by
  intro x hx hbit
  have hlt : 512 * j + x < 512 * n := by omega
  exact h x hx ((join_lo hlt).mp hbit)

lemma joinFactRight {N c b j a r} (n : Nat) (h : Fact N c b j r) :
    Fact N c b (n + j) (joinBits (512 * n) a r) := by
  intro x hx hbit
  have hle : 512 * n ≤ 512 * (n+j) + x := by rw [Nat.mul_add]; omega
  have he : 512 * (n+j) + x - 512*n = 512*j+x := by rw [Nat.mul_add]; omega
  have hb := (join_hi hle).mp hbit
  rw [he] at hb
  exact h x hx hb

lemma shiftFactRight {N c b j m} (n : Nat) (h : Fact N c b (n+j) m) :
    Fact N c b j (Nat.shiftRight m (512*n)) := by
  intro x hx hb
  apply h x hx
  change Bit m (512*(n+j)+x)
  rw [show 512*(n+j)+x = (512*j+x)+512*n by rw [Nat.mul_add]; omega]
  exact bit_down.mp hb

lemma coversAppendLeft {N c l} (hN : N ≤ 218) (r : LaneBlock)
    (hc : LaneBlock.Covers l N c) : (l.append r).Covers N c := by
  obtain ⟨j,hj,hr,hb⟩ := hc
  exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right _ _),
    joinFactLeft hN hj hr, joinFactLeft hN hj hb⟩

lemma coversAppendRight {N c r} (l : LaneBlock) (hc : LaneBlock.Covers r N c) :
    (l.append r).Covers N c := by
  obtain ⟨j,hj,hr,hb⟩ := hc
  exact ⟨l.size+j, Nat.add_lt_add_left hj l.size, joinFactRight l.size hr, joinFactRight l.size hb⟩

def packLive : Nat → Nat → Nat → Nat → LaneBlock
  | 0, live, r, b => if live.testBit 0 then ⟨1,r,b⟩ else ⟨0,0,0⟩
  | g+1, live, r, b =>
    if live = 0 then ⟨0,0,0⟩ else
      let off := 512 * 2^g
      let lo := low off
      let l := packLive g (Nat.land live lo) (Nat.land r lo) (Nat.land b lo)
      let h := packLive g (Nat.shiftRight live off) (Nat.shiftRight r off) (Nat.shiftRight b off)
      l.append h

lemma packLive_covers {N c} (hN : N ≤ 218) : ∀ g j live r b,
    j < 2^g → Bit live (512*j) → Fact N c true j r → Fact N c false j b →
    (packLive g live r b).Covers N c
  | 0, j, live, r, b, hj, ha, hr, hb => by
    have hj0 : j = 0 := by simpa using hj
    subst j
    have ha0 : live.testBit 0 = true := by simpa [Bit] using ha
    simp only [packLive, ha0, if_true]
    exact ⟨0, Nat.zero_lt_one, hr, hb⟩
  | g+1, j, live, r, b, hj, ha, hr, hb => by
    have hit : live ≠ 0 := by
      intro he
      simp [he, Bit] at ha
    rw [packLive, if_neg hit]
    by_cases hl : j < 2^g
    · apply coversAppendLeft hN
      apply packLive_covers hN g j _ _ _ hl
      · exact bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      · exact fact_and_left hr
      · exact fact_and_left hb
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hl)
      have hk : k < 2^g := by rw [Nat.pow_succ] at hj; omega
      apply coversAppendRight
      apply packLive_covers hN g k _ _ _ hk
      · apply bit_down.mpr
        rwa [show 512*k + 512*(2^g) = 512*(2^g+k) by rw [Nat.mul_add]; omega]
      · exact shiftFactRight (2^g) hr
      · exact shiftFactRight (2^g) hb

def laneWidth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n-1).log2+1

lemma enoughLaneWidth (n : Nat) : n ≤ 2^laneWidth n := by
  by_cases hn : n ≤ 1
  · simpa [laneWidth, hn] using hn
  · rw [laneWidth, if_neg hn]
    have hh := Nat.lt_log2_self (n := n-1)
    omega

def laneState (N g : Nat) (v : LaneBlock) : Nat × Nat :=
  let M := tiles g (low N)
  (Nat.land v.red M, Nat.land v.blue M)

lemma laneState_sound {N g c j} (hN : N ≤ 218) (v : LaneBlock)
    (fr : Fact N c true j v.red) (fb : Fact N c false j v.blue) :
    StateOk N g j c (laneState N g v) := by
  have hM := tiles_bound g (low_lt_512 hN)
  exact ⟨fact_and_left fr, fact_and_left fb, masked_and_M hN, masked_and_M hN,
    land_lt_of_lt hM, land_lt_of_lt hM⟩

def keepMarkers (N g size : Nat) (s : Nat × Nat) : Nat :=
  let active := Nat.land (tiles g 1) (low (512*size))
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.xor active (Nat.land active (diffuse 9 clashes))

lemma keepMarkers_sound {N g j size c} (hN : N ≤ 218) (hj : j < size) (hjg : j < 2^g)
    {s : Nat × Nat} (fr : Fact N c true j s.1) (fb : Fact N c false j s.2) :
    Bit (keepMarkers N g size s) (512*j) := by
  let a := Nat.land (tiles g 1) (low (512*size))
  let d := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have ha : Bit a (512*j) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 512)).mpr
      (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have hd : ¬ Bit (diffuse 9 d) (512*j) := by
    intro h
    obtain ⟨x,hx,hh⟩ := (diffuse_bit 9 d (512*j)).mp h
    have hx512 : x < 512 := by simpa using hx
    obtain ⟨hpair,hm⟩ := bit_and.mp hh
    obtain ⟨hr,hb⟩ := bit_and.mp hpair
    have hxN := bit_low.mp ((tile_bit g (low_lt_512 hN) hjg hx512).mp hm)
    exact Bool.noConfusion ((fr x hxN hr).symm.trans (fb x hxN hb))
  have hd' : (diffuse 9 d).testBit (512*j) = false :=
    Bool.eq_false_iff.mpr hd
  change (Nat.xor a (Nat.land a (diffuse 9 d))).testBit (512*j) = true
  rw [testBit_xor' a (Nat.land a (diffuse 9 d)) (512*j),
      testBit_land' a (diffuse 9 d) (512*j), show a.testBit (512*j) = true from ha, hd'] <;> rfl

def advancePacked (N rounds : Nat) (v : LaneBlock) : LaneBlock :=
  let g := laneWidth v.size
  let s := advance (tiles g (low N)) rounds (laneState N g v)
  packLive g (keepMarkers N g v.size s) s.1 s.2

lemma advancePacked_covers {N c} (hN : N ≤ 218) (hn : ¬ Goal N c) (rounds : Nat)
    {v : LaneBlock} (hv : v.Covers N c) : (advancePacked N rounds v).Covers N c := by
  obtain ⟨j,hj,fr,fb⟩ := hv
  let g := laneWidth v.size
  have hjg : j < 2^g := lt_of_lt_of_le hj (enoughLaneWidth _)
  have ok := advance_sound hN hjg hn rounds _ (laneState_sound (g:=g) hN v fr fb)
  exact packLive_covers hN g j _ _ _ hjg (keepMarkers_sound hN hj hjg ok.1 ok.2.1)
    ok.1 ok.2.1

def splitPacked (N : Nat) (v : LaneBlock) : LaneBlock :=
  let g := laneWidth v.size
  let s := splitLanes g (tiles g (low N)) (laneState N g v)
  let cut := 512 * v.size
  let off := 512 * 2^g
  ⟨v.size + v.size, joinBits cut s.1 (Nat.shiftRight s.1 off),
    joinBits cut s.2 (Nat.shiftRight s.2 off)⟩

lemma splitPacked_covers {N c} (hN : N ≤ 218)
    {v : LaneBlock} (hv : v.Covers N c) : (splitPacked N v).Covers N c := by
  obtain ⟨j,hj,fr,fb⟩ := hv
  let g := laneWidth v.size
  have hjg : j < 2^g := lt_of_lt_of_le hj (enoughLaneWidth _)
  have ok := laneState_sound (g:=g) hN v fr fb
  obtain ⟨j',hj',_,ok'⟩ := splitLanes_sound hN hjg ok ok.2.2.1 ok.2.2.2.1
    ok.2.2.2.2.1 ok.2.2.2.2.2
  rcases hj' with h | h
  · subst j'
    exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right _ _), joinFactLeft hN hj ok'.1,
      joinFactLeft hN hj ok'.2.1⟩
  · subst j'
    have sr := shiftFactRight (2^g) (by simpa only [Nat.add_comm j (2^g)] using ok'.1)
    have sb := shiftFactRight (2^g) (by simpa only [Nat.add_comm j (2^g)] using ok'.2.1)
    exact ⟨v.size+j, Nat.add_lt_add_left hj v.size, joinFactRight v.size sr, joinFactRight v.size sb⟩

def packedRounds (N : Nat) : List Nat → LaneBlock → LaneBlock
  | [], v => v
  | r::rs, v => packedRounds N rs (splitPacked N (advancePacked N r v))

lemma packedRounds_covers {N c} (hN : N ≤ 218) (hn : ¬ Goal N c) :
    ∀ rs (v : LaneBlock), v.Covers N c → (packedRounds N rs v).Covers N c
  | [], v, h => h
  | r::rs, v, h => packedRounds_covers hN hn rs _ (splitPacked_covers hN (advancePacked_covers hN hn r h))

def rejectPacked (N height code : Nat) (rs : List Nat) (last : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height+1) code s
  let v : LaneBlock := ⟨z.size,z.red,z.blue⟩
  Nat.beq (advancePacked N last (packedRounds N rs v)).size 0

lemma rejectPacked_sound {N height code rs last s} (hN : N ≤ 218)
    (check : rejectPacked N height code rs last s = true) : ClosedState N s := by
  intro c hn fr fb
  obtain ⟨_,j,hj,hr,hb⟩ := collect_cover hN (height+1) code s fr fb
  let z := collect (height+1) code s
  let v : LaneBlock := ⟨z.size,z.red,z.blue⟩
  have covered : v.Covers N c := ⟨j,hj,hr,hb⟩
  have finalCovered := advancePacked_covers hN hn last (packedRounds_covers hN hn rs v covered)
  obtain ⟨k,hk,_,_⟩ := finalCovered
  change Nat.beq (advancePacked N last (packedRounds N rs v)).size 0 = true at check
  have he : (advancePacked N last (packedRounds N rs v)).size = 0 := Nat.beq_eq.mp check
  rw [he] at hk
  exact Nat.not_lt_zero k hk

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


def prefixLookup : Nat := 0x86413dd2ee8564f42698f2e546860105d0ee6b61942398c8e4c685c125d1ee7c62bc24d8e4e5168580f5d02e596503a258b0e47685412dd22e8363fc2558ece5268500fdd08e686513a358bae48684c10dd16e7b61bc2498cce4d653c0e5cfce5664cba218a6e456848139d28e8564e42698eee546844101d0ce6b61742398c6e4c6840119d18e7c61e424d8dee51654c0e9d00e5964dba258aae47683c129d20e83639c2558e8e5268380f9d04e68650ba358b6e486834109d14e7b61a42498cae4d651c0e1cfae5664c3a218a0e45683013dd2ee8564ec2698f2e54682c105d0ee6b61842398c8e4c6828125d1ee7c622424d8e4e5168240f5d02e596503a258b0e47682012dd22e8363d42558ece52681c0fdd08e686513a358bae48681810dd16e7b61ac2498cce4d652c0e5cfce5664cba218a6e456814139d28e8564b42698eee546810101d0ce6b614c2398c6e4c680c119d18e7c61dc24d8dee5165440e9d00e5964dba258aae476808129d20e8362f42558e8e5268040f9d04e68650ba358b6e486800109d14e7b619c2498cae4d64fc0e1cfae5664c3a218a0e456
def suffixLookup : Nat := 0xd8bd4bd6bd1bd7bd2bd5bd0bab9aa9ab9aa9ab9aa9ab9aa9b7ab5ab6aadab7ab5ab6aada2792392792392792392792390fb0bb0db09b0eb0ab0cb08b369319369319369319369319b89b39b89b39b89b39b89b39c7bc1bc5bb4bc6bc0bc4b69b7895f97895f97895f97895f91da1ba1ca1aa1da1ba1ca1aac2abeabfabdac2abeabfabda2c92b92c92b92c92b92c92b9b09af9b09af9b09af9b09af9cfbcbbcdbc9bcebcabccbc8ba69a49a69a49a69a49a69a4925a21a24a1ea25a21a24a1ea22920922920922920922920907b02b05bc3a06b01b04bc3a2f92d92f92d92f92d92f92d9b29b19b29b19b29b19b29b1926b14b17b11b1fb13b16b10b5c95a95c95a95c95a95c95a919a15a18a12a19a15a18a12abcabaabbab9abcabaabbab9a2a92892a92892a92892a9289ae9ac9ae9ac9ae9ac9ae9ac9
def expandTree : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, data =>
    if data == 0 then 0 else if Nat.land data 1 == 0 then
      Nat.shiftLeft (expandTree k (Nat.shiftRight data 1)) 1
    else
      let rest := Nat.shiftRight data 1
      let first := Nat.land (Nat.shiftRight prefixLookup (13 * Nat.land rest 255)) 8191
      let e := if first < 4096 then first else
        let next := first - 4096 + Nat.land (Nat.shiftRight rest 8) 7
        Nat.land (Nat.shiftRight suffixLookup (12 * next)) 4095
      let tail := expandTree k (Nat.shiftRight rest (Nat.land e 15))
      (1 + 2 * Nat.shiftRight e 4) + Nat.shiftLeft tail 9
def chunkTest (parameters data : Nat) (s : Nat × Nat) : Bool :=
  rejectPacked 218 (Nat.land parameters 63) (expandTree 511 data)
    [(Nat.land (Nat.shiftRight parameters 6) 15), (Nat.land (Nat.shiftRight parameters 10) 15), (Nat.land (Nat.shiftRight parameters 14) 15), (Nat.land (Nat.shiftRight parameters 18) 15)] (Nat.land (Nat.shiftRight parameters 22) 15) s
lemma ch (parameters data : Nat) {s : Nat × Nat}
    (h : chunkTest parameters data s = true := by decide +kernel) : ClosedState 218 s :=
  rejectPacked_sound (by decide) h
lemma pair (p m a n b : Nat) {s : Nat × Nat}
    (hl : chunkTest m a (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2) = true := by decide +kernel)
    (hr : chunkTest n b (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p)) = true := by decide +kernel) :
    ClosedState 218 s := br p (ch m a hl) (ch n b hr)
lemma lc (p m a : Nat) {s : Nat × Nat}
    (z : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p)))
    (h : chunkTest m a (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2) = true := by decide +kernel) :
    ClosedState 218 s := br p (ch m a h) z
lemma rc (p m a : Nat) {s : Nat × Nat}
    (z : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h : chunkTest m a (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p)) = true := by decide +kernel) :
    ClosedState 218 s := br p z (ch m a h)


def rootR : Nat := 0x5080000000000000000000000000
def rootB : Nat := 0x2000000000000000000000000002002000000000000000000000000
lemma red_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 103 ∨ x.val = 108 ∨ x.val = 110 := by
  dsimp only [Bit]
  decide +kernel
lemma blue_bits : ∀ x : Fin 218, Bit rootB x.val → x.val = 97 ∨ (108 < x.val ∧ x.val < 110) ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel
lemma bridge (hclosed : ClosedState 218 (rootR, rootB)) : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro r hr108 hr110 hmid h3 h15 hb97 hr103
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      have hne217 : a + 2 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hbd' : a + 2 * d < 217 := by omega
      apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hbd'
      intro t
      have ht : t.val ≤ 2 := by omega
      have hct := hap ⟨t.val, by omega⟩ ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases red_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h | h
    all_goals dsimp only at h; subst x
    · exact hr103
    · exact hr108
    · exact hr110
  · intro x hx hbx
    rcases blue_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | ⟨hl,hu⟩ | h
    · dsimp only at h; subst x; exact hb97
    · dsimp only at hl hu
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hl hu
    · dsimp only at h; subst x; simp [c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g0 : ClosedState 218 (0x5080800000000000000000000000,0x2000000000000000000000001002202100000000000000000000000) :=
(br 122
(lc 130 0x1195d8d 0x11483155ddb7a2727911d8f926ee3ce5bf527ee89cf194a111435f61674506da264b3908626830438e3ba28372a4f4420d1fb96d22f49e33e5345a08b2cba169ed684391659932f6e044c3ac0914191884bba3738634f924a29d7e48cfd2af2f0b70c4643dd7362609bca6dc8ba597ea681315fd696ddb465ca974da8688266d21837d
(lc 83 0x1955a0e 0x7b1ecafa9597bc6d63fbb26cb43addf5a8edc4ce61166dd9fd5ee7f1304d0cc31cd08748d510eb0837a8875869db4755daabee5b131ef476e116f78da5d67ce68412c23a86972a96ce68b0d7d128c5936aa27b70738d76a10e80a186bce766432115745c4d748bc2fa0e289af020ab6e1722fef7da1ed986b2b31462c8b5513db985b4b3597d2dcb
(lc 90 0x1595a0d 0x8a24e8f934c4c72eb14736264939dd8a37309a6cfb93146d1b6b46dc49cb9947572ecca786dcb27118a3cb6dea946e625841b39dd570fc03d5cfa2409dba0873faeb6dbbca32be6c88d6def4fd1fa1a3a39abd9865bf6ce8ba955ece5157667b097ed05dfad2921ddf70d9ef9f6d1e5d7fe85748f784b48d3442ee7194378fccb32eaf693bc2fc7013ab9a7ce178262ba4b9c3cfcfd9e20e59ccf4341cdd4924e955e9784725b1c9ef659b715454b74fbeb0f5b2899768790f5d9e9e59626bd15a3c3
(br 88
(lc 144 0xd15549 0xc8965a1c7598ecb174ee589827f61ef25c4c8acb438fd0d09bba372139cc65d3c8f8eea3efcb7e84ec95
(lc 151 0x111158a 0x20a342643cb11bd6792191abb13cb7d0862314e426495df90fbe7ac41f265131f51a4287975abd
(lc 131 0x1151d4a 0x7e93acb4dbe8cb975a08e770cfa939a6decf419e09771bfb461465ae6b2443f4b4974dac898dbe7a2283465dacb2e581
(pair 146 0x15559ce 0xbd1976d15c26841ac215be4d219da4d3469df2b38fc130a8ce32146811e514660b0d6a1984461913474d2b5841a4915d0bf57a24735909996a309a2ff584b445d30b4da9fe79c3beeca791e6c8a6923cd8a7ce38bbf9743cdb653409cd9168b774f85dc532d25d96c7bcd84f2c01115e93e08e490f4f90a7cf5f57d 0x155d9ce 0x1ce48f7084bd69f44286234e759f67237aaee8e6c2aa286fa35f648ad5ef9bbc8c0e73d7ec1a31d6a6b43b5f43283e65ed2701eec0f5edc4690dda6d42ab9b7021dd14f6a4c802aa79875dad804db869af79237a887f20126cdad8fafd4d94b6f5416fef7dbb0710c55a793aefca4396df780f00cda1c9c6f2c4c73086c2857a2d81cb1d5b753faa750860ddfb61b1d76c7727852cb22925faf7f51dea88e6583c6f1fc9e5b7658db812695b5794621e5c6f5146925315f73b8c7ed23b6c7710fe3c3adcd84e2389e6caaa38a0dbfdf85c9f08c8f02078d91546771b703ea7fde0c84c6713a1996fbe4698132dd5f7ac1c43e867d10fc7519eaddd84309a8eec2daf4ca8c36dbc3802a39211aaf16cdf97b8b))))
(br 78
(pair 133 0x159960b 0xa469fb152903d3e0ef29071b4a4aa69565b4d94ae8a40775e55534f863feb6ed34fb69fa9b695d7b1ec770eb9222a247f6722084a8e584611e9aa56c8c2520e8228996278404a49c6590c46ba75a6cd292ebaa4da772d7b862c5552b275a1d96135ee1fb06d872f50fbffa45ea4f09a446da4f827acaf5 0x15d9e0d 0x24a8924e6ea5b047acdb7a21a5bdbef70b3db2dd1022ceee45c4bec2ebacd954bbb78430f52dcdc5a189bab04863d57d9da6ecf2c4dd9936f6e5d6013af2ca76e2649156cd10b744469224e58b744af7b997967445a23132cc11957da2e48aae6cb2732f6d0c234109c5a415d599669b44b33dc9231405e6d2311a4d65d08ecb7ccbdb68821a98b1150c522757086589a18866589893910f8ab5f34b6807abda70826d22357a36610c2736ab0b536e424f6b4c24c8e427562bd845a184e6cbb997431fa55160401610713cb022c753d2f2e99558a0984f5f5bb)
(lc 76 0x11559ce 0x2d13398888b43f91975c965892734d84cf279ab19cb421968557c588c088446b50c2a912abd8cb4c91faabd0cf28b36edf2e8839022bd5abd130c8ed023247c8adcb1dc7df96230286fd1160f0028717968a7932eb9210e525855f2cb4286223ceed11423d16b6865f28b5788bdd15200f91768b36b26da1f80e046d7eb8ca957f79686108f403db7f5c7e4e31ec52caac86dbe5d19300debeb456a19ed7a265eee8f306489
(lc 104 0x1155588 0x23446c3c1728b1ceab8450d7bb32288fb764fd4116f96b6db6884779a28b43
(pair 86 0x155960f 0x108279711827d66c4b82737c615dfa93662cd968c268e02f07258651ddd075467a5d8b946ad1cd6577976ac39acbb4bb567695338ad0de58baadabda6cc3d56e5c34027662f9742861173391710cd7d92ee5ca37388bb9c8767962cd532aae7390ace6cca42644b73142f62e9d33909c6d242e71174632a397f3043dc7bcbfe58ee5dd508557cb0d31d214309c6af66c3232dcf8e07b32883396d3214387db859a35b7ab9e5b70bc1c923d698a35d4907739760d9e66cdb99f872728f49a697275a473a334a195634eaf36349e4db4d64d3db838684d93c5558275de299691569b8abb43b93b7b 0x119960d 0x169845051a4bfd1b7d3792346ddbe58f2a7aadb65b34420feb6ebd8b098da1d1e427d79b72e5197651b2fcc581433932da6471b7c887640b8caad65d415196d92e736e596dcb8cb32f24736fa40d1421a72d1435f636ef344368e81b790742862621259659745c9e9fa5936f9744bb808730690d36fd5d8b28b93d032c0bf50f8e2ce436f97c60165fa98f668a193))))))))
(br 128
(lc 90 0x15159cc 0x7589914d546cb104f7a5db872129decf0fc36eda739dc29b713e64c0911f965883979441cb25759cc56de742084ece58070ba55625dbe98fb51802a36b22a385d2518cb7205bb3b37092ddb228e5d2dba50999
(lc 123 0x155d98d 0x2aedc53baedcea866c739412e2612219a1126665549dde4b51ad04232908c235d0de6c3d26e45a70ddc52cae4eb171471a186e3d6ea8846358add1ad11ba86221b78b8e8846481c70f456dba900e7a4d210a69f6ed224b8c749b9709b7090464fa2d0c23dd0f51645a1933694111971ca52d122cda24ea81da5952c918f84564d8ad088bc20e25ca63b88f64d562555a2d878cab65128776005c9c651bb4ba4455dd12ad944c6d5db92ca6cdd715de54a8421c1093993cb
(lc 115 0x15595ce 0x7d80ada0748b5d105c03dacda0432814df109a31c8da01495161e21be9116c3a46bab9d21893c4caab430dc72c255b20acb040ada872c39a328d9aed1160ad66d033a1e8e7886e528471c5829c95671c5829cd123e4cb02d506746f27245a9a556512890c242986ef54ea2eed345ee6a2ad0a1e5c5
(pair 116 0x15d5dca 0x1c6486a38e9aa9ad14a1768bacd7a344f6e0af4c761ba8dc849b680536135d147ce922ae51dc3c42502ab3f6498557446e03ea7d77a9dd44f9 0x159d9cf 0xd2039acc277f2255dd44424abbc9aa61221246e04a585ef4d36e613dff66dcad296136eeb6581f2147975c99e76e6ddd6f2f792620c45868b776e7735a512649bde948e516e9a5572e0b93d008066dc6524189477c426c3483b3f12987e1cb4d100f77cdad39635a9c3e72a8cbc3f64eb0987c8a3076e94d25228f182e4f69c09edc132288b490852289355d787efc88da70904a75a6090f2fa84188527452b910948779701f256174e46de5c5420ba95450f6e396deac6dd168896484780a9f04834b963722a916477a493715088bcb45d22226f4a2b90c741a5a22ca543dbf1d3))))
(br 90
(lc 127 0x1599e8d 0x69b2f13eb09cc3a5969698510609e23d8d19de4eb963c9e88d231eb88161eb09deaab97661964e045dec7c3ad6ab2d3226656384d41c70514ecb6adb64ab65034469a32c2b3d21af91372806a6b2e23cacdd306eca643342b5d573349ae72cecbc3de3e4fb6d92d0e68f591ef963689905961ae57bafb9a58da26997a23871914eabc8cb6329404c68131732b3232d898246a39e9d4ae65bcbdd
(lc 132 0x11999ce 0x83136d7e85490dea80e32d135a8eacdc9272392d9fb568c2601daf2ecc457212e586da2fd5ed1812adcb6175c9aa09918ebbd0a82fe87ed147930fa14a707c473be6c87da3c047212f7cb28c01c2aceed1494a04eeaf6286b3b059eb7de759db6884d91af0c980dd66ae6b8fd3515b235253976856da202f1b828e8472511850d2d013843a6981cb3f5864ceb981189eda0732c98f6cba4a8592d34816ee5b91d6adb2ca36d13e8999
(pair 102 0x1559e0d 0x613ab58040251f2d60341d15552853082b8e07c77e4e45165e15dcc20e9de56b2db9994e61b71fb9051283d36aaa57318fd2a1f5573147273091cd28dda24172eb8b46259212850911b08477b8da7651bce126b5455a34b47c8dd4ac28d28b7448cbc55a6555eac1cbb259250da4d4b244a2de5ee99 0x1599dce 0x5939bc824260271b4f0459bcc16109b592483619b907a6756e82d94b9600a77e537b2730e6f725491074c6bb3a332b4c03d6d913cb01a8b96c29c72836d16eedf9bb0c0144ddbe966e3565f34479a324c3a37306183e50abdb59e4796d411bb0d956cc8ad4e88de6f524fa1348f99e1f4ab90d70a5229bdca08dce45e236d55fb688465173ddb25b142a514a3a814930d16b1ac0294280a0402f54da230f2944d79573592810b04274c4d80805ad1d9984c294f261123596d2c9391c8da65c2546d614b44ce9)))
(br 127
(lc 133 0x1599dce 0x545e180d30a10911f68fa65b2f111c14e898641b3cf0e86c6ee30200aac3305871bde81d5d817d1e783742647220918f4e53ae70d811cc8b1981bdc309425d2cd659be641cf3ed7a747376057bc48964bb1ac6b97871c4ae1efb5768ad70aacc883542da512a1499939e583eb8b0dac94cd65961a99aad164abb659902860caab2c331c9eb2fe259617d6a5eb2c6632e394e2123284c392b9b2cc253e6be384aaecc98ab5b458abf38374d1ed91b4cc43b902deb9a100a846e712ac161c593daad40d89a421b87558df28078c8d1
(br 129
(lc 73 0x155558a 0x4a827de8257309924d860c272d85596eef4215c65f7cf1cc9d10da59fc9d04ab3efc18ca6d2c685b4b9ade890d6ee614a3eaad852683a4d3498d713062ac4b0ded1
(pair 81 0x159960e 0x3e96863f555ed9eecb64bb84c5b6618e0e95cc36beaac246a61db55b2d9d21a89aecbb65009c71d6eee2d85629f8dc56f1d85952990656beab5d421b8ba5a097a7b1e944e8735731b45b6612b502e17ea7edd9831c6b3093985ad44dcbf8e35929ccb6ab45ae8dbbb98eb355b5b21902b52509e5aa34f6d1556552dbdcab04a116b5bd 0x119da0c 0x1cfe1b328e936c26d8216788396d84e7862afe982f062eb8cd65db98ebb7646d839ac875eb9807dbb38616eef8eb6745f0c943b071622f129f4350e69b2c106f0e1851f5da1a9f56d94d60461ca422eeca6ab66b03c4242ac4cea0a0c353d0f5d60c087aea820f41d94ebea078d938d55d426cc4c558fa61e317156b6844d26654a30c1d145d0538e2c748b917865d120e84995150c1d3014f78049da8f7b298e25aa13c1f555ed8ba7d7691604f785d7d018d0838b3bd845d71837b4d3ca841ec88d831868be5dda2ac7636ab981e891d0171b343))
(lc 137 0x155a1ce 0x6a7334cd612785972ba6e2c69cff846d52990b32c9acf7c5c850c35a35f4a774c32cc5ce25a714304cbac4d7a7df0471bd622cd327ed78422dddc4c95a990a564b25a46337ad678acef489843943d7a5ae655c39b90384cef66d316566d78c7bbb53235398e638d90dbc5ccb71c11b1ec9cf0a51a60ba44d3cda7d8e4fdaf086d3a6b36a3518e368b72ca235eb9c3d1
(lc 101 0x155d98d 0x14f13e3b5f424664e710070c27b479efa2113ba3dba8cd162b1491b861ef16b11bc4844df1bb70c256c9c9b1f482038643716b7b9913626f89f4cc38a109db0090642e34f07b31a3e84eeaed28c264b316848290867c5a966175b415f5c5ac12913d0f5744225843aa0e3a565e366880b83311e20435f06117116ccc3d71b206349c4d80885a805ef865913da2e8644a0f7461b881bbeb
(pair 85 0x159a1d2 0x8b1a66bfbc218b759b335980b891f4448ea8662b45833cba611b516c33fe7b50b78ec3079b3209719a7a52610d3ec734c4b084ba155e8de2935d0d335e26b57f3de73cb4441a4da4087d7bcea661ef19b9fdcb3b61068b19e98234183d90214d57304897f67ec7aab9e3d91a0c7bff9efbccce325c7a7b29079b278d191f7813cf7de63a5fc0cd82be988b279bfb86609c08d31a5709e6f4c8bd483b6c32d61c521c634ce6c1744f11be87634ae074871cba29cae616d568b0720ccc071cccc5b8ba4cce399161b9b270376398277d49cd8664b95c1191a577d4987d2ba0ccc084d83f072d8f69304bded4cee823b234d0f11ac938108dcc32abe55d538b4d57a4ab26d68a5 0x155da0c 0x22c37ea36d0f0b88d57648331c2b652d0ae0f4c32371c865b6738f669e20998ba6d36f8cbb80ed22d1d7dd31c6698c9690ae8e728dc3daadc8833ddbb204e255a4c4b4cea3d3e96d085d871ec42271dc815262e9b4fa05646d374b38fcfa85c88dabf9ff06328146ff3e69b2d396c8c1b47b8fe0cbbb29964c5d2689c755d57306ea780ac83266b237c03d934d8e56aba700f846b9ec671c6163d50a0b4c959e9c748054f398e78e8355adb5)))))
(br 118
(lc 67 0x1159609 0xace68ce649049cd1c5228981a3b290358609c5ac7b86be29346133ec538c2412dd7dabcb
(pair 77 0x159da0d 0xc21e95aaccd758ac0eab65327186d7273e20f5c86b27808efc4a61e8c7d1ac6d017d7226398c8ac55e965eb06de2e68c863589dd81ef7195a79ad517a9bd1118e2a3a2c254aaa30ae60dafa52c2542602347efa54376aed653236a34fa1f49e0a369f5654fc7ce2d70fa0ae63883f671f9689d05c8c27d2a3de270ddcf5c5 0x1559dcf 0x35b9a2bd1188a3a3735c1d86ef3846071d08ce61b4e7bccb1b1271bac05e83c6fda71cdef3f51426e37595be836f17203a7513ccc55ac5665360f587ce616d1f60f3dbef5872b2f6431cf1a36a1f43384a99bf60a1c4c8aca82a1af41eeaaac499ac235d566b7d6d30c91eefb1585d556ae414f4fb1ab9e34421d93917487c45747141938edf5df6a6e985c52e7bc9056650d4777a40f7b57d7d82d11facb7d1326ec20a2392a3165f41584653704b99a20b7600b6d1e9248da597dbed10465b0cf1a2f7106483735cb6351ab98a56df4cbc6895e0747a268dc7db6b2f1a39a3ea8898927a691532d055ae78d1c52d))
(br 123
(br 129
(pair 62 0x155958a 0x7d0d71923cc906e0decec324db40c120986048bba9449f11e9f586dd72593de1ab5f5d95b28c72b597165d21b4840efa59657356596519529ee57c5a22885de3a79461d928e58aab13 0x119ddcf 0xe5f45d59127e8dc3e8f4486d2a4b8436929ce54096b567125c970d112ebb1762b7d6a2ebdf747d654119789c59689f7d070950762b65c8c3e456940e92081d43e2c310cad82048af221beea775e06907af53bef140d53e92a0a425afbef54c7158a0e6e9d7a1a9d364d8114fe726e1cb6471cd8e6ecc72929d97299b8a65f4bc88a8626bac1209c81cab621a484332f94ab4c10561dda1281d22db8d9780e5a256090e637a72180e52fa36acb2848fa862609596573568421904084995ba6bc253f71cda505b4304342fd2be27d82121ad0dc70952cb993)
(lc 132 0x11599ce 0xaa471f4372b6509ef62daa99a6c499f4820fdc67ec3a1984c212462b504a984cdb5c7243d9a9ef652d01b957184b28cc74837a868f91c614a3e2fa70e8117ba2e408e488bc94425ef64733ce6afa5912091bbd958a28a1136a2da15a8817d09291328a2c2155a3e41ef473e998ac61472da6ca62c210394be848da5b13c6e7913d1784ac906654c24223c4fc05a85677c91d916339b43bb
(br 72
(lc 130 0x111998b 0x514a51bb0f380c90aa1c582d9304e64c873cc58e3410e94c921a5390e5289bb5ff2bba3542592dd3cf444a39f3971c887440e5
(pair 142 0x11d55cc 0x497684c83b7fc9c845dbf05d5bb6409788ae54a22304f7c5209071dc8a25be22bf9cb8a2926189c68dd514a495147f385b718af27304b40f739aed0d04cfc84c8d63b97581 0x15619d0 0x2ece69b5df8603887e0e27e1a4faf91261270e3d54a72619850e29552737007453b83c5426aae101498022bb8ca2bbe71ef110c0547f7a9154f904c2a86f215930fa8f208988f53d1a5d09a18f325c5ba43c78b3716053dce89d5c726aa4ce528e4aa55a29412b5f0939c9512be44d34aee1393708c3254f5128b5843d0470c9520e65c2bf744465c1c73a4b0d3f430ebdf4e6e21be3812e6ebc6bb7fa9ee94fb86f4e562822c5d387784b09172696488b04dd4a860389cd8a537d7642963c504cd2939269ed510e61d8e2a5317c8527354c761b8c1c71d1098b7609a4a4c368b4a64813050c82cb9489c59b5b))
(br 77
(pair 135 0x195958a 0x9359159281de183bf526cb7630e1ce365944c0ea2f8819b6e3f260cca84a6be4fd47d235d838ea572f90952446a4098ab5894541d25ec03cae55dc5 0x195d9cf 0x66e903bd847642b94ca1f6aa4c8cac43b596da6438a45ad4ac69acb58ec1cdbe21c0b8e1e5132888ca32423932c9ac1c335ac66cfa4c433e83823756b198aa33ea230749b5ed0064bb4ed493b5c8d63b3d90ccdb419e1f2e1270dc48682662099d9a278beba42a2b3b525b403d7f43b9264651cb85427d72f91d5e649ccf326070a6481f4ccb92544ac43e49abde901a3b1b81c3da4c3dd788239287c3ca942f70ca8d7c70c33e9c4fbd4f72b641330d48961c43f1290dd8655ec071db0f2e987d5e86e6b952900f67b74b493c2259b8b62d9539f25e87585279534a2231384661e16b30cb7b6284dc1f4c2eb0c1d6ce43b43aef823432a8b28b2adf91961cd2c3652a525608d6cc761c5b0c5bb)
(pair 102 0x155dd8f 0x1040578f6d231986d4b078817834375aac9ac8c66dafa2cc588b0d39c029a94da7b240af12ce111537166a7b1dc54e35b738af1c0e367950ed9c9b84e30e83a5dc21786b59c2376caeb9c1c2a1e917099e43fb7c031a2cf52d8a8af1f1170e1992e3c541c339b0d0472b09eb2d694661849ef62b19956d43 0x1599a0d 0x164fa176b4ad1b7351b7a6583c461ad1ad4fd578386261c7e59b16335043b85ba35797d2a61308f43b9a96488b769eb4c594d69b28dc5d2ce98b6d4150763e5e21a9eef365f6881fbe5f5ba73951c62cb42efcff24a38cfa6df23a02f1d7536f1c259159d78e26dc27d331f49acd8bf27122cd6cb85281926e8f2662ac745e5c5d769770be122c8b22f1f2ec2412bc422c8bc7c3e4c21395c62b1d04599f8b8fc87965e3248be63fcc3a502861f5ec561f424a9842db52af616e58a199c71612f2ebe9585de21395286d7139c24aa1d86ee8e9)))))
(br 129
(lc 119 0x15999cf 0x65a2371fa127f4762ee30afa0438bbde92144823e6ecb4493ba0379ba9cd7476fa8c49329ae88dc0afa38d2857bee1ab2d00e519ba531ca376b616a0dda369e77dc272141275134571c6c39e9ba1836a6bceeb845afa16280400e10e839474c02c2830a4bc2e9368a480c6a514b0824166e11b9789618343ca1c8ddc624d161094a248929430d32a14bafb5684107bbc60961c704f59b8241d09518355391ac3786ec30e382586ad2985af2c98d6611ea503be7468274a252774711d61b0835e1e2839355819d
(br 124
(lc 73 0x15159cb 0x32d1348914f563b7249b49f63b258a0edd7f62366e941c46d112a089735a4e82634da4300af5f4a38269092884d1809290eb465391dd134c1095d2704b17ec3de9515a5d60e3916926747dd2562c32efa8d21a0c481533d941efba2826945f2757a1a3ea090eb70f5
(lc 83 0x15955c9 0x30c58294e2ea5a20d315f1429487945d0105a6b8f4052a368c9855a2435dab
(lc 85 0x1199a0c 0x2e9f76daac39e0cd90408cb9b414f4ca3ab50a9b864ca72af6f8e729fb12aaf6cab152ac25862cdcc326baf1c68849778203a0baf3afe2572e1b4f54876b565f38fbdd7f54dc25ded3abaa63b284c25093ed5452a1289f1c1ae20e04f2e09b0b682fdc820755f90a8f4452a2ba7edcda1
(pair 64 0x15599ce 0x7e986048a269234ae934d71e80b8eab9331f0fbd1f2d2bc4a434c6a4d573499eac939726ed204a42a35aaf25afb4428cf64cd38614fcae91a7f65d8bc6081ec99486ab52451d209c524a4d4427d78e1 0x15995cf 0x1368b167113003e5a97fd65e8806d1a8952892f76b08380a24a6acab2ac1e4c517b89b7bd184e2804d386a21ce94549ddf0e427c4c35df12097011ba149d1cb9a6512a130124f0f5a79a55661c530dc8c32aab187a51407e47a2838ad5693bbf672aa881e513bc8babe5c03d69e091479d08f5873a27415dd7e5c6782249de3463a9064f8aac09567b88504e3f27bd52ae6e482a7b88d16fdc59b855a1e349b907a9a2955ae9264d79f0d5a294210d3f4491557042d2175c230951d876e52692c355813ce7942ab89375a755b8ff421c703484aa694804a5740a2134ddfd70d17d))))
(rc 115 0x1559a0e 0x55f4256c056261286fa1baf6a9448612ba20bb57b8630d960f11973d921f416ac7ae34409826d0adf4d7ba3a8ad83368be292a23d3e81d21fb046e07414adc6fa527e99788f4fba469a20adb437e314b43dc57fbc1bb9097a716dd52e9458ab0706eb75469458b149a6af010094a2a6a52b16c5638c1459f5baedd21c686b71557362afebec258641b0d977df017d228e30afc37394f9070f2e43bb60eaa1997cdac322a5e5547d28515a5b51430b4053672834a251b949768209a8a19c638c771c372ec1d2f161e54269359ba7dab34aacc71d34c584cac5212048980be9568a5b4a3eb4b585003f11d61a5053584c71a309b760e59d
(lc 137 0x1155a4b 0x2585ee6a1cbece3411f6db4e6bdbe5d7b875dbe8f977cdbe8fa9ec354e32e93587ed2d10d48294482a7275fb4b477455a6d940b864ca40774c4faadce03a906dc70a143
(pair 132 0x159560c 0x1296e8a0c46d17eae883fa6512c682a5d79a71ca543446e930146d719535d10adc6725d358e8bb05f4ebc371750c0a1b97609f448210e93d744169c798fbdc944307f20e9448656ae1 0x155de11 0xc7150f675da0992828d03a3bd1616cd63773c45d497d0251ee8e7128dbc43dd6ce47b9d8ba95f409c4b6884125c743eebcaaee0abdcf376d66185c201f890c54432515393e8680e438fa5749cf8fa5516fbc782a94871a0a8946c2ad7c6eaf7a231e4ad2144803a5359f429746a428b2e958e8366b3ca2cd635b483e1e90cf28b6b070b842ebdc9427d850c1243dd0d6560a05c2060826af26522528cac43369f4282a946143469285071f7a8c942b524a8ca7e5195938878f355b1b5da22c17b64a35042d61a3a46145e0ab583cfa368aa5a209f738d7850e4ea8348ef10282c2dd18748b42ec6aaa1a2150ae1184a99e3b05296b1670dc398d43458424c27907dd5bb069cc20a00b0508109418170c9a1e5)))))
(br 119
(lc 133 0x11599cd 0x35651c9ac3d10877b72bda30946e7d1f64a8eac654a6a0f577ce0486be89a3d31ffa03dab687a134665513e95b360f7e31e9f40bf5451e4c985199d9a03ca3ada2514b371946e7d3b4f38290e978cc2c3ca048c4a28dfaf6e3870ae545720ddc4cafb3b46bb0c7d6b872a4655846eb95466651a885bd2212e57e80123e54b267401923ed74b29b44922753623247347ce9459a70ce4cfd29ab6d00b444e4b374da18ab7190f0ff9e19c9bea1
(pair 137 0x1559a0e 0x12649938f64a02d9efb652bc7b7d96da6ca0b9a5a0f60a93a2c32da332994171f9131ca4156509a28f82b4445c88665a246154ea4ced10d3a23841c0dafa568968050bfb41688d1c326a997844aa6ceec9c655b20394f6388d87d4c2230a94514a43a4807b20ac32d22fa30986af8ad933754979548a1c5886e3518ae5110a1e5e7180ed3b1f8dd2659617da2a32d2f48d3ea4d868a8c08e35f4a5850c1c074884b746e2542053b6cbeb0c9ab0c7bed561117e469d10eac6822ed21d5ad10e461dbd186e25a22930ed182d27aad0ed3328ca555737554aa3218bbe5c463ea6b2b4d4651aefbaaa8288ef48d16b 0x1599dcf 0x6b2110d588d558b35cd9c652932aeab903336a39edc826adad188b3584419be83f04a6e524fd5c689c22025522cca26c88b091993f571a84720a055939aa374844d58e21a1d2293a31ba08f0dc5848e549a6c2161aa71c9c581dec286a811e384c584737264d82e5b2110121802cd430dc250964dafa03bc6070d5c91862ce473944dc471651b59063bd84e6a8723771ca4404d920c471b16655972656b931f526cbcfb1b46fa6148df2a8c9293122cfdb28fa150d5d14a26ed34a24baf4a2afb0d5e514d41a19448d501d09e39326652a83a7d9308725234dc090fad34e89192436b2ab9bb))
(br 124
(lc 133 0x1195e0e 0x10e4c5a9d20b348c59c84c75d18fda39316a7475a8e4ca325072251af436befbae8f4845cdd1888b64daf2708b49565589de84f89e7188d59f6827354ab153ba38a1f497ac08f49ac3f95528526795677f5d68824526e2127ea09ed189355f19068c1585777f4facfd606484789f1187f15e02291562c150c4121a4f2e338911a313a12e349d185a46f409bd9f7afb40389a6b86e545dab01e30f4e68caabded1b7548eab1b6ed2339021e8d5fa9b864c1af8aaaeab515516ab93fd2d2ac090dca94a3e353bd84418a1eed9ad5f0ac2b56a70b85415c8ab2ad1e13a54bc93728e186aaadb506f50d1
(pair 131 0x11559cd 0x52930468a4dac07e277b15527560a8f78da64d220ad4b8b8c55561ed549a11c4463425ba5594d1a34a154d949a89b298d42128929ab1314e520b54f9e4fc3b30c4631def13291eca58fc2d412b452846ad1288d1aaeba78eb65eda2ac7b2a2a959ffa3a422dd0ad9556d27be896b5388e35a4fcdc5 0x1599a0f 0xad56a309bcd3e8250b0d509bebc8c242bc412850d7a45aa91e2b00d2ee989ab0f625c71c15e08f6240983c4ad18aa0a11f07aafdd582d11f126848dafa547dbb57aad66d5c346281346029b6348213ba1c446362c2413bb4655293dcab560a4a8e351b5839131e4e9e4989c27421b50a4d2ecbab4ab7b83730d68af1c4d69bf07e47cb91078e2addbe7b9040e6b1522068a51c608d4426aa7a1d6984d4cbe14a155d6a350d2956559d9565211f2a534f4a2afcf11f290af68d267c34f08734464d5a3166e13))
(pair 126 0x1159e4d 0x436e8513656fae314a345618132238ad937778ad2560878eacc38b76e451a6dc84c2b3a9ec3ce13c413fbd41c11929b7ee3e10d3d788ab02139b35ae8e27d1f525fa46ae1f9331271a4339125c749c756ab3603381d30e0524c47ac68477471b0f4cd60961cdd18d21207d300f35c98445dd20703c68a514725365190ea302add21adfb449b04b890e9b5dea872630b8e4d58e3a2022b6a92b5894e3441e12811f4af523e49b2eb09acf2fa1235a8c6bea9b9330da60370d27d41c49bb55687a31d7912ae8e49267ea6d1ab7737 0x1159e10 0x69a7dde383b69e3e53d9c41aaa912187c3a301d86f49ab8b0c861c08130f4671210d6e30f26cb47c8da36beb0d465e9d6bdd224912eff6a8438740ab57a44cb446e31e744de5d084a4486af10afedaeb5e84db68eaf6ac0861fe4b9e9baafbe41ba1c4391f210c380b4d1b930c61d1b5038c3f1d6d75058d32c399774e293a334aa9569e32febf89d4f6910fcb541e55aaf83d7dd210c9aad94881a294aa8710f46e4ab43950ce94719300fe5194ad542253a83c4715aa468f92490c7d61ab42892a7a16924f6d1074d452860372b4fa29421c6843d37549d1878b372b))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g1 : ClosedState 218 (0x405080000000000000000000000000,0x2000000000000000000000001002202d40000000000000000000000) :=
(br 91
(lc 136 0x15555d0 0x7984df322158aeb83afcfcad33ffbf97a8e4be70ec4aa3738d24c111c969f2b51a298239f731f7a28aa4bb9da5cbe6254522a48d54695ceac52731cded04c6e58887c51a5621b73759148a54f7baec8a34a3d92a949f3116ca8cd4e6297b31b9122529f8a28af62b984c22b1922553ee7e6595179b97d
(lc 89 0x155de10 0x74e3312b19403fb089db58f70166bedba314b8041731cea8d5b984bd58ad4c08b5a6f2991ee55a51efd623ca615984a62e7598cb56e0098cfb565595b105621d5a6848c6abeb226409f39d78cccd2b7dd2d4623589f10f1e1ac74061eac4c31698d7583d893526a3c118d41270480c433126e351e54cbe037590ceb8ff1c6f6ca6a0747a53246bcea6094d73add4132d210474cb48572db22be21916e4122e44c89087e7847c75854dab48a66694c671f0b5a40cb277d6fa3e8ea066256eb590978190c2192f037162093575bea0990959afaa75a34b6f8e9ee3988d66e973d1e29b8f2e05ad4f7c263db46282b53a8f76998a2dc2dc0dc71cac5b8ed3b03ac3e73ec52de2e0ee5ebf3
(lc 121 0x1959e0d 0x6908376939dbb6c5c7d61b065ae63e6bae83b51bb8af8d72b94eb0556cc8ec11bd56c58b844325a36d96f4ebaddb8a373040ea0b6e44c52819da229d46914324b5a256d8eedcad72a33b48a2723d62455d3b94a232e45565257b03c50aab5575e8fbed81ebc2a43dd18f67da223c1b1efda237a250d81074c4fa03476e519461dcb98c5a40d2903e330179771cac676e291de508d5d0ae0c531a336e235ae7da70768fc41398a4b8ec671e2e0378e3b8bc3b8bae83634f50df5f0e87659ed74194c68660e5dd01a39032f5ae83db83a9787352256b853178b60e368f1
(lc 141 0x1559e0e 0x1d63989719d64d0932530e6ebc578d29be964a7ae2ee75c4856eb857d6edc650901f5d06096ed6b95205c1112c2640922c3d701d6bc0d85bb5b644da3c579f772394132044c75d1a4e7175f7556559aca676335bad5c641a9b4958e60922646a0ed91af169188d7e279efae6399078998a861ccc6444173591671ca5c89052e5ba245a394eac8ae0f134b7455cae0ef5e5244111ce1fe2b74b40c01f3e693b716346057edcd7c43985d46a4fa5969397dc39d20cf6a725bc4eba90336e26b938c8f21a5c2d9c9af88ef489abb8a4c455e5f0b93729566bd2e6d70fbc6a3189f5cc1adcf19ccc58ca5a47d612971812202d6a07c46df8b99c94c1d1
(pair 137 0x159de10 0xb708a090c74131214e2ae464890df41396e1121a08e8226483a4a81845f7af074358abec1f8fbd7de8543a0931089895bd431ed4f3135b8c7b358186b1690da40fafa33490c5eedc86d29a7d34b1a2e623876eb6b21806faf949ce76e1ecc8ebdb844c938abece4487755758fb15ca878c9c95a245ba6bafcf10c1726f5f840eb6f3abd23432dbde9121ab4617b21d162a429313e9a50c47ae16e722421b9a08cdf6720639634651f586e96818eb06be91532b9a4622b2a5527041272095d36406d74c6349b82e4825653a3194621dd2d70574e296b6dcb68f1 0x15959cd 0x5598b98e2c7c346b410318d671c0352e439d58acd6aa2a913dc62037135e9eb21c1252c6092971f9ce2d6e5a8c2366a7b8a4d63b8a5efd71dbd700eb4f735aa057af03091a803db9b762bd21fd79b1a9ef616b2da90d5c7843b6dc3b9b622f5360ec738cedf409909bed6ea905422d67d32aad4523e8ac0c3b913)))))
(br 93
(br 82
(lc 129 0x15551cb 0x13799d827563dca8274f289c8bd73275744ba2e420592f57ad12c60ed1449db450c513992fc91e803abc7392711d92fe5cdd0b21e3caa0bbb0f42b5d138987a2b1ee073bbba5
(lc 85 0x1155588 0x8a032573ab15824454a3bb9856bae21653
(pair 141 0x1555a10 0x5877558746572f305f3e39faba7819d9e4765723685558163db911e8b57cf83315eae9f8f0070b650a73e6dab0498e3baef04bdcf7cfb98d730b72423eac7a0b4502aae9f731a42f883c8a650a1cdd7a4d3140e16152d958c791452ea6e0cd1c1d4de35cc27567602858a693561ea4899ba535df05e3c720149515beaa07bbb5024262b299c938ab8973559b 0x1599a10 0x154a6b7c738cc1799c0b21f3d29f05b9892acb7024ba227692167eb92ac173615abd73c48bd73dfa3ae6e206f9d833013bab8922455cfe77b2ac563768b91cc7bcaa4e2d730e288ac7bb74f5cdd89b03a9c485b180093aaa5f02604242f02605fb5701457d7c0525ce79f13b087f372ab05b9873121329cd8e62105722ac77a6dcdd80e1216c619aae19867573b7100e57f63c3e3b1da12e757710bc8a2b1502c1c92cba89d82b9dec225d0a6f3159db8c5c093bab876c7f03b9c869e345529c514f8b4776a8a9b3b50f3702aef08ed4cdceacfd0117645fbc42d25c7ac67688e673b68875cc139b720983b3309c50b1c82a9e3981747c3995d3a679cc51975eb9b8d5f36d)))
(br 84
(lc 147 0x1559dd1 0x275a48af64310c3dc5229586f1c2a7b1f72aeb7753178239b5c843cab25b73424e93ada44a79ad64e4b2e63909cb358a39d211c2ba7111ee75a5c8d2e4e6d635d9043ca3d15a1cb2c9c8f36d66b99a904d797166f8b6526a3cd9716745d21e90b93c1ac9f055a23965ccb265bcd652f8a66a09b5ca1196e4721316742b00c4bf5e71aec75b4639d223921e94a26de715a46b2973d708e1072e5b9a10866d4b8260996f39d2096cb62bae0262d9d20f0f32a15290d9693a7ae4ebb277
(pair 137 0x19999d1 0x223b277ac75f994fae06f1f3b8f307ba893e68e73591eee5a475f34755973d46742d695d5be9475bd83d1688b994e2b65c8fb121553d939d212bec2c53c7657f339478d174dd7d8771700d742c10c5f0e394b64137c1fd3efb96c1e57046682f719072f1780c57c13f179280f9d20ac9ce92ca11d2e822161596c1e6a5ada2c8063b0dc10b1985dd28d117308a994b580b59d2eba186d72150961e53b9c72d0ac3bc7c13d061e723b4a416d148edae772c75dc8ec078b72c779b 0x1959dcd 0x72296b2d1cae84dc6b97b90c7d97528d6eb0d89b8d12359bb37042ceb35a8d90d71a82358ef9d16cd6ba538a93636dae748029d72b2cb32fa9673743445d08454f5e2ce424f639682ea7528eee5642192d120976772e9ccbeb1786b962ee853a4ea905b471dc8d98fe3306a6f8cb39a2fb19a511b245a65c19d13ae4b3d66b2203406e748ee5))
(br 86
(lc 129 0x195558b 0x104436e8e71e80e0d5e22ee84e0bcabfb927ec5baeb187ddcf01b982cbd5592c5431da7a2b87a8705081593948fa288f859c96f83dad05b18c6291eaec19d
(lc 121 0x155d989 0x7b0896dd52896095702a53ac1684eb0e445af03eacea908ee784485480f177ae03a53b3d105ba144a164695772b7129260a173
(lc 135 0x15559c9 0x2ac0a7292531a2dd5621117255b52aeec42ab81e16c60f4a4c6e40f03b3dd216ab7b10e53dbb142cf765391ef31d5a5
(pair 131 0x11959cb 0xaa92ae9d34a77347329f3833734d94c6bd86ec3b99ba8722d5528e194f74222e609d1f66aef87a53e72df6a9b4a32f427381d739451a971ee38a7caa4016e725f1c148a68b71951eed439ac6291098ca72f21d144b64c6525710949ec1 0x1599a0e 0x413d857136abda4327730e6944392cbf9a5544ae68f9b076f607a9e431f6f7549443055ee1c7d9ed5d316c94e5b552e85b4702ec6b22dcd937154c3ef82ec69bbb25599b8a79b19843338a0a135ef2f4455745c848e6631fdb522f1cf468ebce1749b1d3ba731c6d2b9d5844398ecf74879e73270982bd817ec49dd2195047e97303c2953c0f27491982a39d80f6914e768e29ef6112b0f4b144693905bba45deb8863d75d2cd875d369e156e936878e6ebd3d362e256975e6e07644e7170aa12292e078e318070d3d5d1b0b))))
(rc 80 0x1555a0d 0x3dd657e67320aae5d72b70765b0575f99572eb9aa045b5965daa1ee7b1b79aed6e5e9e63bbd8e7a58b44554a0a8616dcbf7ae75d057a01707af10674563bfa0ace596b254116309a0868e4dac7f1d0cb92496bec955b7cf4429a8c143026a2d6f32d94428b96323a128bcc356e4308284dae49bbcccb3352a11cb2d6f44cb3996e87544a25cb3983b16ce8768fe61b5088d111d0e29e853131945a4f3690b90ec0e43d71da6d728a3d09855d8c7a6d72f32218dfa1b3a14d8c26cb7e9b44dd8fb50d15de3
(lc 121 0x15599ca 0x7f45deb8e68aeb9680d0efe97488ca8eaa75d6fa511c75e4f010d336b401fd2922148ae9a3292e5a29ce6997f50c10732ec52d6d
(lc 135 0x11551c8 0x2c948766653228e7ae2ad4c15b94bc8b584d0eb4d586bfaf558af5e96b6964d6374ca4f5a358ec89994c16d697455b697488ea5
(pair 77 0x1115dcc 0xdd4a28a59b89aa2e6037f413dcae8e68a0b146ac05cb580d512104cb42b9af1d4d1443435e024efbe3aba952f04be28e8250119e4e3b4e059a545c8acb414c946cd687d34565d288ed5b682b9cda5294495c8e494d6160745dab6d15e2c1 0x1599e0f 0x3f5c94c86658ac165319afd7300d6b98211528ccb77339066572dce434735911c94f43a2dfafad0f59707416a2b25bb98978ab511d0175e3d6dad33c5582c572ddcc41cd6e956a76dad01645c7cce2b96e721b57977488f28cdc0ed6a8a69472e06ae8a4d265d5a3a940b3329a18b715ce4cb2922adc524776b973136b60a11c89a735a07b154ce577ae0770172ab15e6957fa5583626535d157340d5d1962b3d012eb2e52b7d28722bb9aa833ad16faef5c6ed68a4575d0aee715ac4d0e7569b059ce90cc3d12f721a0daec56d2d)))))))
(br 89
(br 121
(lc 71 0x115598a 0x5b058b605220e36f2c16b7075078ee1e474a23b354ced3b4ec0f33140ed8b8c51cc64972c41a529b2c2e5
(lc 64 0x115958c 0x8bb62e05fd8197d0d84a4474ac17485a76d395aed11168771695e9e0cb8d1298174f4bc1142ad189083b8fc4fb17007ba95b6cf74a3bbafec15c74fa3d02c8823ccb5399689447874ce9cd8a15d0602a2d245517b659c74e2da2916883a7afab7
(pair 78 0x151958f 0x4aa2530a9c46931478eeb6d4a78a8552a9c773df509c1e26875c4c4eccc536c5b14fd444b61d4a2d86af60786b2f019de900d6e13f18e4f07bac52b0941c079cc763bc50a1d73567990574f8caecae3ab5ead115b8b75da0d148ef7eb3895ab7cb 0x115de0d 0xa2b0a6b62232891ed687456642231ca7bf5839e163f1853221169ad5130f5c4984fbeb3dce5362298538a091b0306ce651e33ae73893d1cf099a2be297bd875e7a2d61e30f444844221e7e17864cb9d69fbe1967474ca8433d7dd121d8e6a2c28f2982d73cb6216a2852e34202124501bae127a9a08f65997de0b42453dcd3af01cf45a15819cfdf7c48478a1be2cb9d3af293aa6b8814f4e34fe1175cb70a5e1e83de21ea8f52b5441ec251739d11c56c20ba439815688bd6b0a0cc33bf61ea2fd9ec4020316c067a018f7ab0809eb5a15f107f5d6fa5)))
(br 119
(pair 129 0x155998d 0x23f347be105fd9957732aef84bbd14a28b10a3e945899f1e32aaf09f465c230e507ec7ce2ef456e3dc32cd4a7d8ca10c823f0b65d2a0cec510c77c3b454ebdc421d9905cfb9ab71ee19430c9eeca95889416ac49944a2aca85fa0ec755a0d611959b97ba8f50892281a31c750895858e5e3f7 0x1d9da0e 0x1a48c386dac640a3dd36a7621611e31eb4171381dd22da14ee6887d6b7488422405c3c8c1330c56c4473b8c110c4487bee8713821b2e2fa8f53e689388ee218e80df396efb84a99137222dc6443cb733e171987cda31441430485b429dea8f1394f71b1d971e277dfc5b65fdd21a3e7187b2110f533142c09ae3c7cee501b33f1e5b0663b0efcf8f8f77de3cb6fae3d239fcfb0ea8bee971916b1ba3a9171847f5438933141d268ce0522f39360a272d90ec4ea6988669d45fbea78d11fe2fdf7c8a8619a741f98f4698befe393a43ffbe8e3a6965091b1c61b313afa6c4c68fb19e669d136669dad51c7a9f47d5a5)
(lc 140 0x15999d3 0x7d4e98a54dca714ea622b1084c56a2d46a3136a35c6266bc7b281c235c4f455f48d623eaef8f79a219f4a8211ef5150551ef79a470ec42470bc8938478eff543d4f9d50fa7a5121ebae1b4868f14c6a115a541a12dd29e693187fcf34c6be89855e2d117d6a12a6713b61ee30ae5821dc0f43e6504989d94c694c9baef8d18a64084da546d5befa1b44d058997587b878fa5412824e3adf54e2adc0cc4dc9ea7c4b7786958a6135bbe90401216a269bb1025dd41514d7384eb5f18c3f97a10689ab
(br 77
(pair 137 0x15559cd 0xae3a946109eb538eff6828e15c4b5b0f3ae74558bf7df0ee092ac7687e6a3fae198562b1a2bfae6e0399a762efbdf13747e6bd9d621dbf29cd66a2690f5cd32909ad1049add60999d4ea597b21e03219d7f772890c2e7eb9f544cac78d0ea68f3934e2f3eca2e6b950a50ecd65dd1087a5516a00c75c5ac9e3d90f73fb2eb1d9ac9c823aea206429af38dd294a827b1243f268ed0545f7a953223bae9b9ac12f7c75eb2b2dc09bbe95ea8424f6129d9a9af29953 0x11559cd 0x15a42866d3ebec664dd4433138a94cabe883f32b4a3b58ac7b359b4fa31adcf71f442c6d2321efedefd5f58d626e6631bad8bdc1f44f58ad6e0ce10f466360a0e161386b1ac9f4fab3dc55bedaf3dc25eac7a2b630da971582dab15b195d4c1d9f6eafba4cd00c153bf9b95bbd62b32090ee1b07759885a516e7bb2aac5119fd82cdcca27352dc38fdd12b0382544675664eb81cb70bbb)
(br 63
(lc 154 0x15999cd 0x38e581bb3bade726a10fa529a658a534da979379a00c4ccb8364521ba1a43e70c77da3a50b65899d8a0add69576096ea88269a1099f33f43d1eebcd8a3ee28074e26baf1e90898f6a7039985f5c6a1de580b351336eb0a255f4275afa113156e35099ad95640ccdd3349c4a3c092787c6de2645714369b1952f5e9
(pair 84 0x115518a 0x32c56c5978646653eb0a4a8ee1b59424e898a32dd73a021b0851a2dcb7582ba116991d03a4396eb6394ca25358a021eb5ace9 0x115998e 0x1650a36ac3ef287babda48e1de0f77566b322dc2c10a35f4429d2dc0c5b89ab0b721122d10cb703ca10df64b8f15793e091ea8e3dab1cb03da3e1e94878eb81909984224a447f5f514a10c8ff65623a8d0ec4953209bec35a3f9d06a971cc83166a5056a077dc3f2c0840f1d766453c65a8acd68ea60ac2b1beb28f0d664194791d28ea374c511abb53095aaef496ecb058525365fdac90f29e6c5129af2f58949b598a255dbad64d61f48f0910f87c8f47130748e47a51368fcd8a641909adc63949b8aa61d94efb0d81e076a6128736eb5b84231ce8916e06416e90d8e50cbb5d64312bee1e04a1cdc5cb27))
(pair 84 0x19999cf 0x351575e58668919ac67d330b14ce3090ba7eb84a6a3dbaacbdf03e13c591d516ad66749d652e3350d70f0851e346e8f4490f5c12bdc5c7b1d8a8cf3433fbeb0b08bfa9aa8a52987aeb866516ac4eceb71b591722f45c5b9a353de395327dc9d192a14c74e33508fa1c7d4e544a378e3344bac6ac4ef2c45ca8f6c74a27d241692108bc87a8744884ae6a941ee6f45d64acbfb1a4ae21126a21ea00c49395b3142d128e885ba75f5eb3cd622f12545a250ec06d69b05773c2ba1a094e28e9978cc331bf3dbad8992081563416e90e2f10d04750acf23404978eb11e5734f7630c90f8a941d6b9d0859715f1a12e542ad58c867dd143b6a958e5e5 0x1599a0d 0x5328bec6b419dcb0f4a50406128961a2292d0550f7dc0e9b0864a9d12172c250a81e9f2ec8ca18a01feb453ac06c8bb6a15f5ac825669d81e26299d22ee3ce4f6381caa112badd7064f68819484b642dcc6842c491a5113634a6542984c50c83f5c3680cad6432538aeb5bbe8cb12c261ca79c0604c6416580f858a656071988711ecb4a4fb202795ff8fce4d3200fe7e301e5e54245758d4843b7cf4796635f423beb58fb6a13d664a242030fb13329bbadf4af486f5))))))
(br 99
(lc 129 0x1999a10 0x1364e478e4c9046a971060e83f7c75554236f281d55880fb70bc4b8e5049e6da0b98fb5bb6fd42e3113bda2af4eadc0edba3d37cd09a1cf9a6beaf5b8ca0a4f4dc65098a5c9d27476c5293d116528a605a95cdb73b94423b7e8db6b8f710a583958813eee1736d28cedc2535ca463c1629dca2529edf7417c47d75ea20c892981db5c2784fc7f0d1252b755b8c6855d51975a2270655625c69765e13d563d1907055f69aee792f4471e5559906cf5cc2b398f60c2b0f456faab20d2ed82d08c2cbab412a3d7c3ae603b736da51d1e84aba0b1297185cc564691a3ac3560c197313c5d1d71612bb143
(pair 125 0x119a1cf 0x21037cf8cf1a9d5b8e40a9df5adc4a0e1b095577b2dc37b722198390dfe87a7d4d13dacd06605e1d717c9ce5ce0daca113dac2ba2ae0649eb42a1bed4d210769ebcf73908d92ae890a82ac836a5c7847d09016ee3b0ec6cc2678715a2634049f44f872b832e775fe7f6e691eb8c20b51b9af7eb835e3ac295d61ecf53a2467b7e27dcd6323b0d8b215ac914bb70e2fa665221c2e3eb8760ec9449e8c8ad883632b743 0x11599d0 0xab0cdf751288cc19c19ad3e2d86d471d74e2c20751cbb70bb9ae88cf6e0ae60455666d454e66462719ac2ea3ecb9194dc21726a5d8c5c828a46c2e31c85c86b8fb74dc146455b6f545237d7c17e7e1b6399ae6b5fd97d1ebbdb8cd35399e94acb92ee653727120ac0ad3c4fcd565098b9aa2cb90ac77330c457c668f5d93884b4b22bf6f6e1aedc5232eebf4fee342e4d79788a3b7299566dd5624647ae63776f061af443b9eaac76321e95b12cf5c3b0eeac56b21e813d47b6a662bdb826b5c384aec56648a1a5))
(br 100
(rc 85 0x1d9e210 0x7dc6f41ede8fbfa267eb6e20a0d6edb8597a83f3ed1cc260e63b598a5b6555992b43a7debd25e8e7ad415b95a22aadf4ec4d0338994e6071d0bc0ef9c3677740189d576e8200795563a8bc831a944a03207947517c52ce901a36638eedf89a406daace932e3434767afda2037887b6dc1d4a1ac70fae4162dedf8bf5a98ead5eb98eb09c0f562914aa729bd10378bec45073d4b64eb7983d45eb03a1c2cec882602a0f862910ba7209958a36e2401ae908987626e7314774f229400d74855a27d782314221657b22120c573b6e85a4788642b2c9af6ed20b406baad32261ce8d0d89986b445c42c53aeb8b6fe604ab391f4226b033ac26764216a3fbd7
(pair 141 0x11599cd 0xb714d915cc7341d5976075c504052fa79c41eb8a5f0fc5b5381d570f8e00b98e66d1ebaf3b35e6944d60ef1cba40eb778b2ccb191cf486457155697807dbaac070e8ac5b2597143baf1a61fa1cf50401b23d6be68eab3e71aeebdc4772a138f5c734515bae5333565b425ed23bc4e24215a99e91 0x1155dcd 0x1568e9b2dbc5058a23b8dcb09babb726c3d35adab41e9aadab7ef07b555a5bbbcc84df532870b065ea1a65aaad4221d37d46b0ac764f555b1b9626211aeddfadb2cbae594336083fbf2a155e58dbc195632db8672a104faf76a61ad64b22bedcb336fd3ae1626398360153b1fabd6e1586d950e5836cb28b2ca64fec702ce6cb16e0727f1962df6f9586e9f2ae3a5e0db2ff471cbcb7777009a283545ed503dcc571415baf0e1615a99145600d1159b5c50e595))
(rc 86 0x1559a8d 0x2cb9c85da5939cd7bb876938b5369a645b16d35cbf442fd0b02bedd3595fa22a353486b708dbbcd1e63e3627548667b5452db9acb25a35efd4d2210c94ecab3639656b5d09aa564012202d493b9c3952199ed50866b3302ce5e784546eb40c5b80b97ad8dbad9dabbb4d53d08675da6dc0f4da28ac162f36e5dccada90ac2b025b2922bcca6a9dbf58806431af9b05b4d878b3ea96dc8bbad9ef6e210b520db3bf32b05aac552da973fa0501948ae26b34bbda3dca40e0bbb6ee3905fe9fba40b453b6b7d
(lc 136 0x11611c7 0x2c966b49b8d084c72d0cad3f7cc9b72ab7b28a75060b694a32d562e3532cf5ef157d
(lc 59 0x11559cb 0x697e86949086a9432e403d92f54c5077bdf9645039d8a44b962914bd9641cab9dc527ae8b31476ab0ec17bdf2293c55d91567bfb77986c1dcf06dfa3b36f6749116eab26c761b037b752fd07695b2ae79c5dcbc9d45f57524688846f48d697e88d68698e3b294d85e2c9f59717996590b69f38f50f5
(lc 79 0xcd9586 0x29b975d5669430aaa5c82a7796ab7d
(pair 74 0x1199e0d 0x15413996583a7be2a6cb76d89423e2886069085dba962feb64db1d549a81a524f3cf35871cd58a36e1a0ea92ae45c75aa52acdbd86fec70fab787d6445d661ffdc5e9f434435e9f5aeabf516e25639675559b3b0649c1955419ee4edb0ebc69ce955548db47cdedce56c13e33f554a889b961085c0f4304e9349d37d729edcbd0b39471b71d72ff5c0f67cebbddec32ca7c57d83a2e9a397ba51b 0x1559a10 0x10845cab725135ef32c9eba0756e12ee93ad34434dd21d693805a58acbea1d88e8a7294880ca1e962f54d821fea79f4e64eb0f14bd75cebf59b0234e3a7d75c11dbbaf5a95ec7d8863b43a4dc77db96bea87d32e75d78b5a225431150be02b9686eb91c95094446b62f36e9b2b515b74a87006e7e174d97727cba7ca6689d21baf142c075758e59d8cbe472704a8589144267aedce4556c66d5c4eb088f5e2877a896dbae4eb9d7270b658da9))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g2 : ClosedState 218 (0x80005080000000000000000000000000,0x2000000000000000000000001402202d40000000000000000000000) :=
(br 87
(lc 132 0x11595c9 0x4322d7629e6576a432336b1324d1a12b1ae82b63221604cf7d540c8422458992695efb2d3
(lc 81 0x1199a0d 0x29a2984cc075b89779bb507262eb08c82becf2e93bda4597467cbb0844435b8cc3c55db18118c81168cbb92206f8e0fcc21845878d870f174cdb02b6da86387cbba2f1c318f488cffb5b70f142272870990609c745fd41afc74b8e4895a43134d08b9723c87267a96c8006d576a67ac22586d8487c37863d1c6d57606044d0e1e9b70e23a9c56b
(br 85
(pair 145 0x159da0e 0x2984c230981d2609b6d6e5301c962c7dd27846c192305b8c26698d94cb669c5c5f1c2dc048d165316e26930579b11254382ca613a7c08992329a4c278eba01f15b615c88365b8994c32970c2dca50e46532a89e5 0x1999dce 0x650eb37726c52b71f743edd98b01e9b3a8f61c28ed7100cae318aecdcbc38ba2b3102e7b362590e13316791e299493e4d89f297bf68a5c4d626cf4cc554587a36a56e4e591ac7b841ed386bb3e351e95eef360af0789f8b07b843d9b3b86e2898db067ec62baf5f7910b0e1304edb057bbf51319a4ead110a3619814a644668509d69dc2c6e8584d1a43e2964c609ca68722d421f144f84a6520bcff73c35e6eb5013202c8a2b1b3f059c7c2520b8a0c796c8ba6bda82e1cae1a99a2c636191e931ed9db4a0c6e315c8e138a1c443dc2633301cc2778bd3)
(br 125
(pair 77 0x1561a0c 0x1f376852dd7675f10aecd1aa992a922a35db6472eb6b0378e0921a7ac80d8501e12ae4b81b0a5b9e894d072678738c6bb73406c4d38cc5b9eaeb185314d9ac2f7dac12c21592f9ac6176ae5379812281a123622e695f1e3 0x1999e4f 0x7d21521eb5a6c8d0949d3d3ec6aed49391af316857426b91af3cde209e3475817f58d0374f9bc4258b643dded76d6ba129c91a8ff4f115768e0f2ecbb7de72671c74f8d7995eb44c1c9ac7a4e670986b5307a67c3768d24fcc04f89a5b8e3415a5397580795ce46fcc35a983bcdf798986b2be1bbe221eecb212eefa8334739273385d1749d7696e38d0f38f4afc7cc34726109dd8e7ceb4082b59cd1f53433c322ecd0080f0c9cbb36cd68b0e1ec4de63349f586b4dd38c67a36ba4d8d6631886787d4c359279dc428bba9e6ba375bda12f53a964d5375a0dae9e87a83021ae0973e39e6cd094b06f1dd)
(lc 121 0x1959e0e 0xb73ef68563325052d810caa8b63207aac3e00eef22aaadf1c4c390326dd0561598866db030f82b1eae8961bc38e266dc988a31c4faa4cc47a967b0f5d4c56c4a41957eefc720ce5ba230e56d415a9bf84ae0226dd2f433308dfdefc121795c883f886a44350661f8a7247082b9ae699a460c0503c18142bbb723976ed819ebe1a5bb50215c8b0accea7830c99b060ce6e3f681ac28a446a1ae57b6078c0c4af2ded01186050e0ef856a2ee1dc9123d3
(rc 101 0x15999cb 0x1ee1915d48697a722c9ae9f86caf9a2b59a15ce5774c2bb340df5e6746a685796e39b28708eb166a7bd94854c14894d0e7875d09a578278d6ef58e6ef0b18fa019f4ccb70b6640622f0cd7615ba90c26548a4aed614a2fea5bd92322c9a3945e9849656e22f4596f671c05d3c253e3
(lc 145 0x159d609 0x3d41e1a935857e20af89ac0813f1fdc6aebc31580d2211b1211861a55c8e11edf549d6310aa0f87d642a4276a7ab7
(pair 65 0x115d98a 0xd664b7008cf5a96d8461180732a4171eb3edb9b0480c095d0ae729a7a0296cf4a5880435ecdfbe0bcc96fe70f4a5f5a8961480b3ed636c8f9b08c0998753d8db2f7 0x15d9e0f 0x16d1e6547322ddb65b65199dc19e6d514c05365245ecfd06db3919767e6adb47c3295cc8cc73641fa50d68e9b0c788c4453a7a6633f06fe3bf591f67c4ea3dd6e7887dad1cc89b3d5b93b5e1ef6d8cdaf0c84783b6ec8ce9e75b2e1ac94c9b764674f7b8c266158eb5b320e7e1cab7523da0d4fe1912f0cc2ecfa0fadb60f461f3e663be1beb29a3cd804a53616fac0fd3666613e8f54dac9e341754df44225274856c136efd54ed68b322ef94652d6a7b5ba908b34f717416c6b13265ecb88ea62ecd879cbbd4c52c87099f1389d7a2fea114580612c2f780617e46b0d6f54d2dec80a0522d4d6619868b325b93a1778dea5ba6d952191996e1996ed4269932e5296ce3964b71cf16f974d06cf7ebc21af4791665c8fbbc6cd9ec5))))))))
(br 88
(lc 125 0x159ddd2 0x29859a7b6fc694a5114e452b21436a629057a4573df98e2578abb03bd972799ccea99a635280a1aa38b72ba76b549a484ed2545adb2e3d610e0d8ccb7f35d8bb1b84713ef987df325bb22f1a1a792362e25ad825714dc44b65c9777185377f30cc4be6e3bb9d021cc3badac8833504ae270a048791aad15c422bbb9b694a0da9a18bb76bcc0888042981bb38c95a41319f5c6bcf881bf319a0b9c18e66a3b84529d935198ac7b8535c38f60a6ae26beb26fbcc73ab9adc46c438511bd60b6515c4366b3b910d6159adedb68a8d870d86933c3a1fd1a8a77431d6dbf1a338730adb1cc6fcc09d69b26c6cb72cf2b534377726c45f2220f3c89cf227078d9e4f7873c807087a9bcdeb0a3ac56a401f0edb1b73f326ce62b33edbd
(br 85
(lc 130 0x1119d8a 0x17626cb1295a8bcd12c151d317b0e1308327d3711064f3694a25336c461eeccc3589b49aa2cbb473214d5aa226b7
(lc 116 0x159dd8b 0xae3dc2878a139cdc5281267a2f17a7b173ee866c7139f553914f4a3dab609a77c2831774d0083e679d50e832f48806369c01323dc3c5dac73234474cf78cbf4c612991e25695fce6997a872b8094d34272944133b9448f137a6023d8d29a508b4c23e9995afcc385
(lc 111 0x155560c 0x26a2e655b8b75bcb252702d96f0597f2c334508339633c5c05c9d9602e4a4f371a261a92a361c88da8d197ae8183
(lc 136 0x15599cd 0x4194955a4a4062fea13e55cb80f36520208b48d5b457872901ea29257bd3465e3441e5a1116348445e6f404f402ed452f47a5e813e99ac202872cd345cc39a0e5a35a444f28d69118a4520a0f2dda23c6a1048a7344385f48242258a65f688f1b5a6169a21e99705da41a0a14681d3
(pair 141 0x11999cb 0xfa6937b3ef8031a937b7bcaa49c1f526cd483db3b84e8a2ed54674c2169fdf1ddef07057b27bdb8b1c64e63ca597142ba0c834222d2e636419088b4a6c38c1d7745825101e7b8a6b874c831132c67516a7321e2d9ca2bfc2f716900995b 0x1955dce 0x61290e6362df296f2c8734cfb963b8b60f8a02e83ab7646884fb96a23a90e5d90cbca5be14d86b2df08b7378f9913164b77a3ad92d9934eecd312e838d1cd9436872ce20da372c5bbba24d84f5b32a6c1ea1cb1dd46c86c4eee34c770af0e4124cce0fbd01c07c2c70860cd995113665444c39a0c2755b65dda609e3838b381599301ceabbcdaa8b709db20c556d1eadd6d08eae7f6d362db6c0eb710f174e372c8a0b7dbea070d9eccbc7c215d44bd271441e8f0e2dda6a4db03e432f6d06171f4db0267017aa4ea25113bb8b)))))
(br 81
(lc 64 0x115d98e 0xaf11b8fa2c67da26964d78f8cc887bc1098eee2410680c4a33459dc65c1e30f9704dc74b857998bad64981846118342e32cb0c42fe7da12c9817768af630435992dd644c082341ed16d161b0f6471b731ee5bcb0662b2daf1e197847f35b738b22ccf1d643991765ec7732dac3d835cc63b9b2fcc6e1cb4f33ce084dd4d48a6b963dbad95333444b382b4bf3fb2e65e5e8415dd9ac5b0d8f75911e9b3f9cb26b32eed8b19964d603768a636595bd9cb60c330ee410688c3e5c262ae44abc124de6cbed02595301b39decd58ee6b25a6584ccb96c185
(pair 69 0x1959dce 0x9731cb4e1b06eb74c03c23c46d948bad2db98641987d06d65b80cb53953cadbb22637f94c69ae98d389a0bdc75a2e9356f9f487196986ca60608c8989f517da2998e537307c80f71bcc32d40d91714141e99d411e2ea3623ebbca339775a20f99a9f56dcc1ad38cf0e8323eca50f27b89fb5042619c7bf684e1e1705a2682641971e67c6b4d0d16e5adb139d19a0b92eed5d06cb713fa096c1e581317e04ca75704f2e08fcf6d696c16a084c2e9d41e585 0x15999cd 0x210b84a4e0bb340be5e1cf26a1ec6d77d21e42ed223ed1cc1870cd770cd76bbc3e3bf1cb413bf7c4e97a88f7989f0b49301cea51b831cc3676a0e584bbb72f1c8d7989d5dcb830e48bb4f2114b8e03d16cb36fd7be446f9c880f0f9fa638d4ecb43e5c9d533ce8430f9e353a66957a759a4ee584f2ed2bb0619b87ce44c2930d30b29cde61ce5d9a660cf29ed662f22cbb8cfaaf1199e56223c63f4a0a5791113acd5d12e2257f98d996f3c5b1107845a9596f1))
(br 77
(lc 134 0x11599ca 0xd810b6016a4e648d29aa3888cc86619e5ef41b135ab4c0bc605ca061c56a34f753c07b40ca9ad08c0867c234181eb8d275d89826a9699c70b29934c360dc3ee23aa68ac36d353d6029cc6623bd46c3c5
(lc 137 0x11559cf 0x1c92a1e66325b8771385bc3e1beb25d32ae0de996e2749ea64a2ee1780bc1c962cb732a45219ddae73af9da578db232ea564cb94cae22fddc5b94a9b57d05b5a01c15ce2bc1bc3a604c39d7e1b284e62c9642f8ee7df138eee78729855dcf07cf316e0f8180e970cfe0f27537a39190a7d642d3ad274af0cd06f40f70acf16949915e53718e7bd9be2b728c4a6c26119fffc5f0ccda2d09b0d9fe653c52abc5a578d1d7a6735e8df1
(lc 133 0x15d5a0e 0x71b4c66f40928ebb2d30c94fcf3ace447fbd021e7b2e163c72074ca4a65539b34f8d0ae730af6a5575af69e118d4caf4bd39024fda0e66f90a9af4597139de8570e74d1636e219de81c78cad25b91cae298cda90409640f016533917da645b9c81b4729b48cce69e2f49c8b6982a39c818d8704dc2427d21f0cc779edce8d08c6c0e98f612b9c3605cc252306e2cfa13522539129ce109f1bb
(pair 101 0x155998b 0x5be165eb4ed39c094c25ea7c6aec139a9916fafcc33da09d056c55f30a5bbe839e324f1aed01c15945b2ac3e07f5f9d6a90f77581e7205e739437e6012af9ddf1001eb653d9293c685693f5f6d9 0x195a20f 0x5314d6c3204030e4a468af0f594abaefa2fd79f7d5745a0a688e19a095e8709f57a5e92c18f3c9c0aca2bccc3381a08caf43d5691a8fd64a074c0a3dc57bb576b629976b72ed6c9c04eb7f0bccbad6d951c5b0b646e72992aeed41342827291617c1f08e1402b615bcf1a81ca4f7a2501d056c41271896852ddf482c78a6bbe2d82864ef95e658d471540494296cb712e56b5aa41b3dcd5941680d046e1c832ee1b2d4a2ed2d6836872aaee438d96c2fdeb98c494e6251cbdb1cac520b549a868e7056cc20d169880f29ebf288317a1a7a2d072d9c8df1))))
(rc 101 0x155decf 0x16c31792ba0bb76cdb0db994c3d3ea353a1473197c7bf6af5cc7baf5d64e0bf05d7aebcd8b1165be7f88f27530af5ebb40a4ae7060c01e32eb535a0ee5786a57c24b996552db2b988f3de280f02ed3a7c64c5aa9bd097cb196978d34c773af4bdec19d68b8b66aa665c68db2b9548d83696de585df2df7ed8296d14528343a3cfbda5eee634dc708cb555ba1e0c83530ca96b7b9a399c862e6725714a352649b1ed2b4e21b25078cc10e4d537e8d0ca0b0ff7c056aa797d1e471285b87c5ba2e1c9549a89712f673519c09f8f35b3e7fe5dd897836d3290b89782d03fae81f0be5f69965b198b6d347eb8316c5d8316d068e1040f0aefb80e4e1d3a365b65731884614b6d446a97135389ae5edde81f3
(pair 71 0x1595a0e 0x841771aaf97c083219cbe8f23cd9387bcdb29942393cda991e294daca51accabbbef9bab4f03d2695cb7c201fc4daa629aca58a2a8ca9f319635a4339af313f08d15eef5fe87b4c5f234a62d00bc2fb6051f01d0f26fcdb6c8f936eadb14d1f8d73c59e279baac816a179b483937d51e5710b68095e195938bca2d08c48f81cbe5832fa1cf4265d69e85ada03c325b7bb6c0b92f1956e581ed 0x1555e0c 0x2dc1436a45bbafb3849b7d05d2b0d96b08325a539bc429d179586cb5173af85dd1cce0f26cbbeb252b80fed623cdd64a5726c35f44a55ddb174ee102291996d94d45db2cd56eb3c6164b7cbeb15e14f2fb2eec2e22f739578d1f735bbcbf33ccf32b0db49176932d5494662bc69e965e61bc216996579b4179e66aba0788662ce27f0397c532c96e5784e8be27f3681cb00b9c64fe6d029dcbf3197161e7b39e86f8c6a183))))))
(br 91
(br 81
(lc 141 0x15959cc 0x2ec579773ee9825aeb295e398b60fbbe211e4325ec8c86255e5f479850c16adddb9b5cab0a756e998dc8e576970bb4eb28ae65a1aee6c223d67815d5ee46796b0e9e9031e74e5b0b384071d5616b1e1896d5e5f47861bbe9ac806c2e646befaa83f2ad7746b1e8f2bc6925b09ce9994fa0373bb220d40fe203d33986a1701cd41e01b082b992764af05b5d6573bb83
(pair 137 0x15555cc 0x3c9e4360f735938c35ed7921991aef3988880cee1b637100693ed1c60361224baec25e1d2e81f6b1862d7e2a61904557ddaf435974da07dac63513e59ecbc3bb6a3c8b00c6c1ee6259b46d2e818c707e9e2b25a0c6e357b49cd7ad72af690312f9b5c66965e0663da033a6974fa66c65dcc4fae6e338ec9187 0x159998d 0x31559a40c6273ed1a4e606319cdaeba613118ce6d71c7481e51c84b810190e8b0d96e902b2d6b061c96a0c4706d0ee4652d1bfcfab4cb4fa601bc38e0b67844a7c630ed36b941b459969cb6bae7e6b201157c3aec8f25dc877438c41a0b95cc19aad845bd5ee60f65b8e87720601a4dc639f186cc998b501bebd2d0335cba438b58b9b6839e1933103da1e70edde100e5b39a3d7a699cce4d6ed8cb2625d989f557a669989f4627da773ed4966994d678c62e35b6d1343a45aeac8a625d396d88a6fa048f9))
(br 77
(lc 75 0x11959c9 0x738d34fb4ed9d21c0793993ac6d21dcd89da0612663e808567dc6448da06a463852d86dcfcc3b9c663d8d4c313eb19c64b76bcd1ada5a25c0399626b0b73279d5c0d4c5
(pair 69 0x195598a 0x650da1c943ac95b41588da0d7dd33ad3a2b191d69741c2a416e9d0da9c23ac94cb13e8991776a74671a9934ca6634e9da64d321dd71a6a533362411a6eb8d29999773afa65268e6ba6bf1f9 0x159998e 0x26ae2b8d308b49625818499157c2033cde439ec406daa6256e9d7e63cf07f212f1cf714c91557190ac1426f2258ac4aba28ce18d52234eb329d1302634a6329df261025480ccc5b21ecc866284395e8a64a606d67dd15cc19dd8a472525b39c69773a0b7eb3ad1ebb2733e4621358849dc6525b109320cc97126d35cba55e4bc13e78a717c531586e1c1b2694c56940faf0a46f9842b0587738c61f00e5b8b5315797448a6c636ae758a68b078522db2c28b29b7528e309873d8ed2d6eb994eae12cd68b52794ee11896991d8ac6164af320e3b30f158f6334934646d06e9ac9ce34558d83066ec19c68c9a9ccc6bbf213ab1d413d7a1c15a6b8dae2ac8e36bf2f3537d))
(lc 121 0x19999d0 0x6aa4e63985390d915266a970893e24d2b2f5267d24f8b6869a941851a69a297b14a4cd34dc7c27d718b82406525e8774ce7cf624d29ab4e1348d3c253050717e39417b176946f101a5c7d2bc53418a68d12033ea55d3ac32eb0de105780eb45b323080eb7ad48980715d1784d70e52e35dab13ac0c468276fc518851d06d6ae7a0de9d60af6b5a356ddee9a4c05f852d86d1e8773ed0673292d386d8bfb44b05883382fa1916f2f369a62d998b91735c59f9f3d95a7728266adb00fc6d5c64392bcee15224c669d690b705f8e4ea98be1097ee3312d3e931cae9279589265d7d7306d6db9c99a9b656106828fcbe6b0e11e2b04caf0b50ebb9482131b078c8646ba5ef445d1cb6330b40e3313eb20d4f881
(pair 101 0x155da4d 0x188115a28eb0ac0b15209fcf39c3bf109c5ddadf4065dd1a62c3c7ac02f1a63c6a999291ae3308e85ac2d63b40d046b3d92f0bac59e6bd04ab3ac5ba259ecd784754865eb1a6273812ba828b98a918e10ad5a8256c696f104db171f6d3ce26247c6b1596fb5d64e04c87dc75d6ae157adc314750379c86c2e230c68035314c2e2f6ca6115a06dd712d6a3a64abb88538eddde73a82406a4d78387bc5bbad4c8a410c752c25d7862a5308eb7533c40d9 0x11999d0 0x21dae1b3dad2138ed030e5333009908d39b1906fa037114dc4e6c4cc18cccb7ed41c99b66ad32369f16f94acc25d38e2e1363ba6c4cb4dd88d04ee80d074ca61b70683664c18e77a5e9958ca517a667101d90dac6319dc46baf6b80c63da82642ec6b74657b0f361ae0f3b465333b86d8c15dda6533638718fc67133167b1a0b8ddcc8933de1db29708bd8b2f61cb2954c543))))
(br 86
(lc 101 0x195a20f 0x5265d908407964b074fa5732294d936738b3d4bb84a72e29640ab39738c0a577d01a4364363a7a6592821cbb3f70f5672ae3eeba3a9702d17e754c65596bd1665b0ba94be863163a0a735c67bc6360c55a91d4f6ba63165b83d9bb22dc10f545a9b2caab0c54aad6c38f9e2ba3c45bdc8f13c6cd990ca28fa1914e2f50df114cb229d6874fa0e0a7bd61754b893a398b648b1602707b2a63125a2c4365491736652ee8eb07212d82827e55e37cc063112a5a2cca90cf12ac52abf3c1ef9ee29be15c43f3c063aa62dc7a20c9cca8a0ed23a19e31a53de43d2754c2532aba75493864944d0e81c5adb24401ce9c807e55336c960d562138d654c5d833d0a6ba4688e5f8d1
(lc 100 0x1599e0e 0x388aa877365de8452db9de8f417da590a7f2165bb2c4b05e0db326356932176b625f2960ee1bf25b0a34de843839efcaa8e869e876b1af59615cc3b9367359bb8e61dd8cc273e5938870ac259c78b2c9ccc682962a18ab29a68a6ab1d41906b7115966a8741adc39f24a8b64658c55c292c1a590da98b65d833d0593dcd8329a74ad414e8ca372fc68954950e0b12d6e20d6e3d2cf0ab8df0ea342914d576965b9e85b193a3d7304a16961eadb280f651be21d71a7714c2d9446aad451e9446c383dec60e1716c91
(lc 81 0x19959cc 0x2192e2ef6977768cee618ddda806332ee9776b907aba09f03f1c62f6b729ccc1479335e5cc337357917b72f0e2c8bab2e4d7cb2ccb313d91a22f2bb154c5d095772e0c0b92cd339889af90cace5807d756731bbab
(pair 77 0x15d9a4d 0x1579af0c877338734cab2d8972998cdd87dcba9d19a5a78b24d727b802d3e7a77eb1f73b8d97719a74c2335933a5271f703e1426852e9989466310b578706c66abbb0b0530e05d3ebb6bc69b9ca4e60b8d005b0852dc1f873890897d321eaf1a459ceecf425bb9d0b6c2872733e487e0ce3708670e4689f86673872350e0ef0e159f99c1ee14f67721e698cb3f13af721fb2b3fb3ec7a900e7b6986a74ab91e078cf9c234c663206e1abd8f8727197ad0e63c5f8d5944595d2f83d2ba6fddc1e274cc0e12e9aeb4b019dcfaa665f298a4674361164152f8f7f0507ddc2ce2329d29e2b9ef77eb4a0972fa9b080dc25ded34eedcc5 0x1159653 0x79f4340bf56d92751a9bd4fbc1b33836dbcd731ccbb065909f129385b4c250eebbf22b5da67d8f7dc296fd42c0300c745ba1db1da15565bb593398250a7b7312c368fc59e5bb9e39960d59d8449854dcd0469dc296e3de3616139a96ee605edf90365bc6ae9e83ba1c2a6cba568ce874a11673c38e5d1cc5deb96eccc7306bca2c1b01c7719e2eef964160a33084bad7b3f7912e32dee87b3f8b0b8362df2c2dfb61c76a2d961727c521b06f08baed63e1f4c24ecacfed5ebe873ad5ea1c1e31438d776af4ed75fadc277273aa2c8b2b9747bc3a03d2f5a96299495e41985c9516f314c88ab73a850650865aec4331914c55d5b43))))
(rc 85 0x155624d 0x330ea539274664e876bd1a38ecf45eec30dda34f467c8c4666d22c660ad1a5ada1a652912b5e6d46916c4742119858f725392bd768dc3140dacb94585d4e8f4536bd5e36b2e534b8c4a687066ef0918a832c8ca2ca79665368babbad9945d3695998ca2c03f9cdbea6143b2e831db29688c2e635c860c298f52e0e9ce2ca5908666bcb848c50a4a6972c96e0cd48b73cbdd
(lc 100 0x1599ed0 0x13659ac13473cab5046a16da81f2c8d69616b00f968b362616e08c78b3639f6d6b0eec716298268b4f9968745cd1a5056c063b9ef1c6bcb77196c29b1369414a6441a29ae2c2391ea3e447614dc50a1e8ca89a9c517152e986101cbcd656984543a636fb50796638b0666c354de5d85079626b70d6d5b6104a6773d0a3b4c865a68898130710615a813a28bdbcb21d161061e2e6e28970c7a14694cca6c4cc79ae8b04450696c88331a50ee5513e5bee4198d36fbac96d2aecf48263a2c970a6e2b981b5dd8c11638721cd4567b01b6323a0e4df715dda99644c4106f8c985341ab5a85647e0f1a81e4f2adcfee30b1b4a362a50b
(lc 123 0x11551ca 0x4d84f873888e13318a6ced11c316438470a58a1170baefa884f2d8aebbe22a3766630ab461e25bc795cc2452b5
(pair 122 0x1555609 0x4355b3daaa6d954de43d3118c5798b 0x1d5da0f 0x66bc8503a1516c294f41d1f43ea690a5c314c2bd18e67b09ebb40744655106b88e1518a21d154955f4f7c8501dc9cd7862c581d6218fdcf48b2b51194bb862a5d320d4c9300c7ae293752acdfd74ab45cb65580d771c424b1352622061df8e520c6525c1c98ab731760d087730f132aac0c8a500cfa1de6ced1678340dcecbc389345f1c9371ca34f2aee18a661267bd77871b0d7262eeba5776309dc5dc395a6d5666311a935f4294d310a489ce2f8e089e87b2602e4d63c3bee684b0d9e8d49727e42926111f557e699c932ada99735eee31daf430e158938be39773debb7612ecf1ce2e19b0aec54a1622ddb263e8f7b2a53a9ef69833dae34f74890a4d2e10173eddda717141172714e7da7dc0e8d9))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g3 : ClosedState 218 (0x4005080000000000000000000000000,0x2000000000000000000000081c02202d40000000000000000000000) :=
(br 91
(lc 83 0x115560c 0x357d06d2b397d13eb1f54c6239189751fac294936e135c65decdaba0196d175e0ad161b5369a882ba3f5808e802e49deb2c8bada032b7df3
(br 123
(lc 145 0x195da0c 0x1aa5c4548ab34ded480801e3b93bd9ca9f4c8f91bae784fa2b3f145ba038efbcd59f30ca3da610151e32283a9373e369c122b554d8abe4c3c6bb84b3e116a3752ef22315ec2bc338b4885ac3e40bc440bec908a295a3e805859f8d1a603c2455455955de2c943
(pair 133 0x119de4e 0xe3619f5d617a9b7593a9f1a09edd3209070a93ace7bb4d3652ac4c10740c6dc2069e1c38d66ab51eeb7d92027625635568a00cb427769561d30c71aed4552308fba6ca8f189f7ae491067c462b1bb403d30779ad5836c68ee19286089cb68f765c86c6699ed48e36d3dc9a211fa3461ed3e90f1f2446c9827224a68f393a4e9bb4881 0x11d9a4e 0x29bed0f2863f61d84f2af75625e10c744e0eaa90c44aaee067db2b10f6ed2abbf0cac15b1a9fd61c6574e4dd3c11dd14f3b7bcc25dcae481decc2a7a9c3e9d9c73656eb2708384ba123e83fdd1db1a7d11ac5867d6e91e069e53d4e4eca55bdbdc4c3eb6841627d7180db50ce33538cc5850c3098e3b3477b64826ed1a84c4548d4ed22436318d5afbf39e71a3e6690f6bda4392f6218a63aa2197bbe3a6c558f2c5))
(lc 131 0x15a21d0 0x125232e9b11a8d35226cdad30c12c327589480d1d642ba6e0806122081a97ba311a443cd14748b75468fd63d8124585e67984f4ca637ae0ac0c24c4768aead32974b40cc40376989da09b3567587597cc526ed092a4628c48a2b1523e58c526bc19d49a653c9fce03471554675fceed01a97b0ed5676b4b4e9c8e1dc4f55937d4d56d148a9ec561af6e8ca5a3d91a7becf703498d763140a9aecb9dd8863968d72a9765c0fcb1d102b1e71af789d1c22e7746a2f6826379620d36346eb8d36a0e181126c6a29b1548a8bac2ba603e62774d362632f75e636984eaf97d
(br 133
(lc 78 0x11959cb 0x983cd3631e615a77afb261e985a33b2e69c6c931d50884d36630ef75ec327ac11c309257acad3a04699aaee49e6023bc8d1
(pair 82 0x11999cd 0x12df645da76d5d10d455e6fba23ee2a0d6d50451c26adeb2350476d1e18239a96c8bb5b6890ca3f7a645aac560741e32b4c3a0f7b7dd12ce2b27506b4ab2edee8d5077ae4855c92b08a4d11b745162c921ddd6a48a494bc77d5fd8dba36524f58abaa4775b52a01e3bd94ee0a83efbeb2763248ad936700a8d7a13c31d7244e561ad69958c26bd51c59b 0x15999ce 0xb1b4cbb76d58d7a29b34d643bb4d663423c681498931a3cc89f7844679a73a0f55ed6da24d8ba9b837b86455588d18c8f8ad34309bb6f5242cfd9c6b3269dab275865488b3c54e89b8704498604de6edadaa75e0209a0b6de88d0884fcd1fac0f3f9e1d079116e987db69685aba3cfd3011d5229c5ada55538ce61b8cdbf6f7268e10a68d25457a194b51688ae2cf3b2453eba9d275ae458c1758ca689da157dc549ad0d7ebc8b4a1822c25d59c0df6bcf0f6b7f096d124b4a76b46192435128911d03aebc8deb68d265c3a326cc6d35a69dec103))
(pair 121 0x1599dce 0x1854b4cca61b2184b44cdd2ba969944c7a6f93c770ee115ee1b0a936c62e379fd6041d9f722dbebd38d470457b863af1708613bc545b1093547775e28220794a481b8cad2f2c984aac456a635ec3ac085614c8c50dd111a4eedbdc308b8ea5a6698a71d26979d693b384aa1b692cec78ebaf568d24ba2ebc3a8ebd044d6286dec0cea69e1a2e12ca5a777867977ad3c5d69a2ded8b6852293b2b69a2cb61b49036051a012901d1ed86e83ecc58201d36ab5aa998744aa6b662822db32ea2539354041ad9cb88f5d813b2b1a6442661924e82623e781eb7d 0x199964d 0x9b0bb95f8fddbe9ba4d80c683b30c8ed4ac6ec9bb7d1309e8caaa30c3f6627d618564e4cd9b66a3592009f64f5dd8a36ebecaa440cfa75e0ac0fb5ec0b48b1ca1a92e5a033098f6861bd81d198efb1530e53b5ec8a94d84bb346353dacd8cd1103316195824f7668577733536fb6af60eef7964c553)))))
(br 88
(lc 83 0x155958d 0x3ac824302736eb6db4c6e5823a3cd7cca22643007b4e9db5044985da687965175ce536eb08546090c831b9717d503bf32b026f347eb0eb30f9d92d0a677ac824ec2dc9114de6bd51145c8ac15f9a6c17e77b1af1ec10170242394d8563bcba73cf4ceb05b2c6db45309a1ae9d61b0a46dd7767206e9df734ca98f91dd70b0072dd773363af3672f369bdc581d9545f98d787b0fc4f09e79c7b96d15e808f32d4dd3db4015ef9825a66d96084f22c540a1e58caf347eb5b
(br 140
(lc 144 0x11155cb 0xa33aea663e54eb1976a1dd71334ddbec531054fcc531a8c94d044da475d4d0fe61a1a44cc8d72cf398a1fe654ac32cade6fa6253f3cdf4369a3ebcc4f32e289c7
(lc 74 0x159998a 0x197298914d5a036745c900e6487f37d94c533e896a31e1c5a0214c34ad16013ef98fafd519b65309a1dde59d73ddd675dd767009471aeb86996eb10ece15957f50d530266546358704c0f413ee58821332f261c33db15d62423c66edd6cb2ed0f21e65978e7b8b9b
(pair 64 0x15d9e0d 0x2f7c8c94dd675f51a6084c21c110ccf8f3298089a2c10bfdf054f303da697918f9c127114a753c563ef9e93ce0d12dcb086a6798fd2d65e9e1529f1596d3977a2c530d957ba20cf9c578ee32eec5799c865126a9b2f5a29bcc15f517999d971abcdd643532a8b7d1d6f332dd70f0b88b2bd5775bb4ca740c9015e55f4047d3da9996eb71c5c90fa2676c5a1af47e9929996e37902ad5ec19b 0x159ddcf 0x7509d190c0ef7522f622d0bb50c79c3c5a4de5c43313c9ec1ecbcbc43f90d94e4356e5843f21b65e5e7787390d3453e5c3d97ac114de63ccf6bb5365c4829b53dd5ea7a9f9a5e66acbc6a27a6e9f87cbb43c132b5aa1f97bacef1aa1fea54eb8b7d923ac5e08397b14d06be87d414d2b43567cd97a1126c5633061e0ad972d466aebea0982bc9429dbb5314c8b14c1a8bcbdf492cb8d1970f11bda47cbe096fe9169b3cbcd971a3b52444a83453f9f8b7d24a18193dc4e6c33e5e621f0f9894fd477996345e93bdf2e081)))
(br 126
(pair 148 0x1559e0b 0x2ae3f1df7946e7c0161fbcab9bfbd463c54c7d7789f0ff782b8f91d97e385e99271df556de6e995afb07a276df253058d80927132185da3530867abd2484c8f0e248124a8d7a57b587c846f6d181e09f1903cf7ae17360091aeb9ed1b9 0x1599dd2 0xf89c76a1c8ec37609ffbf57c8bd2df19f10c543412482c7973f2416fa0bfe1c17062f34dffe0af0eed43134055abd82da5e9db158f73e3e3ae93ebf0c91fe3e9c8f3619f7231f5383cb3dd54c50fb8f9040b19433c8efd3d4f1443cfa6d0b29dce3c3eb1fbcd9dcf3790aac3fbe4479b26d9fa1fd423a0f94d8f38292fa1f7c946e44e989397bb4f3112191c6df55f2f397f4d45d49515455f70415c7c875de5f960da8f978847a43db5cfe3f36002866dbb4d2ecb548d8ed29db11e5275a35e947d629db3b823a6a963824dbed29f0fd4a99621f4fcd32e9f6390f10e99dfcc9e1f5cff58cb82366397781fcb05447dbe0f9d797521d667b4ebc23afb427f0d508f4fdbebe44308e32863f5488f5565f57df2d334c0994feff5ebbb07)
(br 85
(pair 137 0x155d98b 0x2ca4d6895175dc613d081626f2de44c9c127a93c938f5413ed39b29e65cfa5669cdd5cb43ca375c2cd34929f1c30c6c97b1d992a5e926a82c0b6129cbfb 0x11959ce 0x263ae273b0b2ec0a61a2629953b0b3289b65c4da956ecc958d24e024ec9ded363651a89370e28fb469e5c175a42211974224ad5e8ca6c10d7f4ca4322941abd42bf9eccdde136c648e2690c1a25426e355a654469ea237aaed4a6c2a64529b2baa2606e889b1509a0b0c9511efbb3249a6c9bbd5129872094b4c3bbdee353f5dd5fbf27d84c1692792e9f6135d9f7e4bb57f1e23f06eb76f8fbf2f724b2f540b04edb8292a6157f1edbe56bb24aaff930d52a73faefa0fdc990463d866eafb6f8567bb281c3428cae3213bed7757f1e417b864132f71f57ce37b83f90aaed941314f96d83994eeac5c5326cc395c6614226011f79bea279742c3e80f3f9af29db8dcb)
(br 78
(lc 139 0x15599cb 0xc3fa54e5d70170f79157354c65d34844efb298961927699b54098df26594c75158efaeafe8610dea75d52ef5c32ca70f6be1761ed2c60898c25309f52ebc81
(lc 137 0x155598d 0x1f6f6f33ccec29591df9816728765ca7d6d31a6f6ea532be2c958edcd7b02cec371f1f66bfd576531ce5c48f229dec76650f31c76b265fcd5923ac7b1d9922fd58d21ce54ca7d8e7b1dc9910494877e60cf1ba64994f53d56b440b31eb8c735220b65de952f4ed2b9564e1
(pair 135 0x155d9cd 0x3c8ee752b056f2ea5477279e409f5bb073ad91482c1593ba813b0b7c544cb23b69890260e059d8a868015be23549513299971d8a8961920905b0827daf43b2ccb2bc4c137982fb407f41b48f9defdf0c2ebd9ea7905863e7f61261093bca9e60961b2770a949e61a12774f05309b2160684f981af20584523b0094ff5d71347 0x1559e0d 0x3f54e0485b2e022901f33add9d85552db7b196227b27acaa9521e01c705956eccb82ec8afe12aa937b3b721c8165cd3760072c45975e9dc3f21e6a02c0b312732fa9dd68133b5d9104d2597393376ea952c8cb279ef6d7609d76ea16cb8e4d47a26e6813b0d2b1c8e417a2127dde86d31fb099929dd74c6277009f51dd4e3e121ddf7bef0b2f5451095e9dd96abb60d51d969a08e99cfe8bcac0b9cf09a6b68120e73c6a57972490f9b6024fcb08f37fb2ccbee1c0b8476ad303fdfabd43229498d5e8f3925e81ff6a9e6691320a8d3f2d89503bb9148f7a66a5689241639cb892495b8e1259757f2bd4bb8403f2c5203fd8aea89ddf9)))
(br 64
(lc 56 0x1115589 0x4ff452190b235e6a646b429a2a35e4891ad305fcef44779d2652197ea9b2e14a1c64b317bd86cb68839b3c0d914d5be2d0b42257b2f1781
(lc 46 0x115594a 0x211e6770d8a69bad92030119a1339fe43d0af55caf5bfa1da672a1dae64c090406a65222ff27b229fa83e4ee3d8d96d11040b35fdbe63cc176d12081bd
(pair 146 0x1155a0e 0x98d3459a938bc09d11906ef4880937d4cb32e88cb32c798de80f90774df9cd2c4f380d36b408a985b9a1dc4d099639222c83c4e3bd50efb2c4fe68872eb229b1ca77c810888347cefd0444ccbd11cf05c14d09e213bb1ada7845f3a224bf457a4263801c7ec89f7796a4e9c191a645e77a6986c0f2f4a6668f9c45f45261b112d317b2b5e61175790221c8bcd4c557234c9c77f344b2ad013c9cd11347 0x1959e8d 0x8bcba04ecf51368e7975d3d64eb279dc69ae8f5ecd2cb22b2cb40122cb6682e6586e8b92aaec03f0e762eb4dec4d2e8df9805f55d9584f750efaba2f539d9ec22aa4dae8da9865ca57b77d3623ed877f57dcac16c5e2896d3b4deeef2be7183bf9de8563bb13a9f78e8bcbd7694f79fcfe33cee1e8da6967b1c77f71d39969b1b5d0cf28c5e5d933ca6d9651f37de98eb533ee7bfe3958552addf03fe7e4e5ec55f314c8fd69b2c92745c9deef052e689265208ae81f30f44e1fadf)))
(br 71
(lc 102 0x115558a 0x3945659159657b29b0b35735f54a305d68f7a21571f8a3246499622f3fd0edc61dd90164f5a592226d4fa81
(lc 130 0x11559cc 0x3a85993562a6cf33b03bd8a1f947336555391f6c9b7dd941feef31cf3659c84e16768a399b31cc7db4db2dde31018575d87eb7c3b43e0a727ce84063ec0f1081e7681a790e428f0f847dbe63b490e5e2f4d0ef117f956e5e2a89c1f64b4a9e7297e9c63dbd0461e3d15eb4168f61fccbe6810d
(lc 137 0x1559d8b 0x9b0767b2a9b137a6569083ecb5e1d85585669e56955f6ad121698bde5e299345a65845974d16d19a68462311ff21e0b47ddb5b8fc914da6cb590b34e8b834880e8c192ab29b65de8cbdbe01e7b53cabefa873461334c8c3c92c6b4ae029e3f1a2d5d0e779e3e13e42d05ce70da318f835b7e8ca66129f50b61e635a3cc9df653bd3d
(pair 139 0x1159e11 0x2e34f5978b68c51a1f673105d68fd6907a068cbdbbe0982e1f670cf18686be770387732c1ec847d1af426f60ca779edc8ad1b2c042ae7df724260f80b5c9e8a80e8c057bc6658c94626739719654e426c7c824262a03b1c0fd4e63960efb47745e473d85f5196f324a6795189d5 0x199d9d0 0x309858e63a3b4f9944078eed346265efd88e2f7ecbd29478722ea25223d680802add3512973af4c950c9a632d2f60ae98d307a1d4a3e50bd7b5391cefb61e97aad1e94a884daf1c65ac3fa71ba9e67a11ee7fd8c4a46716d6b2f26a8920e195523ecb80fb3ed27d8980f8f7cbd3a9e542983954aa9f6cab99727808baad5563f99d9178c80947a42a95a3db026c701ed23e4f972c23d970783395610134e5f4ccb89df6a43b4979bc85b6c43d949cd3e72c6c76bd8aa5594a36156a88c40e99554944a2a42204efcc1b6529ea72a652782bc66202c251cbe38fb11cee3219dbe0f85da2c5975209a1203a70e7b01f719decf928c3bd9089755a761601f3b28c0456c9472e5b9))))
(br 148
(pair 57 0x19599d0 0x7a7679a930c9157cca3495314ccf9c15538e35e1eb0c9cd0528fa202a3125fabd12021305b24a689918b8c315226fbaa552394f440466d9bd1a747ee1fc9facb8a3f2322ec38a3bb65cfd6355487793fca4a2d2a359f1f0a6ed8f869fa24edc8aaeae31303baabc89b34b224f4a746009eb0c928ff4137b362ae02d328af7c85aedaa0169a8ae9a62f66da6a3e4d35d07ece0915e302ca255e653bb136e402a62b971b0bb178fbeedc61a2a563f7a866b2eebe61ec86d363b93 0x15999ce 0x2ae0f4eca6b42a443d29ae8458429b0969746549e7a6b275c64ebf99ec51e75a022cebb521893c773b59a31480acd1064f40276a2b245c87253a34928c2a17d4d3566c931975d1695f153f47abd512e869583ae275abd3d34d74bd15a26f33d2cae816d29b620a56f9e816bb6734d7a625d2bf8f94473ae84df19c4cd7bcfaebd3d0d2c989514837a669a6ca7aebdc3e7)
(pair 155 0x159a1ce 0xad36615201b3a14ece0dad3d215ed18099d86b095a29ded91d7c3a644152d13a5aa5a744fd0ec56c9480de9ac8934c7ab384a7c8d3e35df99647653076162d69869e6a628760775a7a110ecf437cc9b798f3ad4ee98917675c773b4d9e87bfaa7463ca2bcf4ca4fd0da2b4c4822a5a4b688560f7aea3641de74c3d728dd67945cb8b4c4882ef939a365f45484f362611022e42f08bb0b530f4e323e606d74c40d61eb8889818d 0x11999ce 0xf2615bf5dea7ca2492bd7a2e9ee0ded01e9f26c56ef0bac7ea62a2d177083f67114b4139be3158563b038363b0393863e567607aa056c277c969f9bb21c7945c29bfb1d7219b291326c8b460ee6d962be7cdb4d93ea7d42d26c4c12a604d134c8b9cb83922f27a1ca5cf3db5d1e4361a7e88b8ca9681)))))))))
(br 85
(lc 93 0x11599cd 0x456d8ecdbc7166286c2da465b4d9e4da280cf26719736879271793e7927964ee164e24758a8214b8f1c2da429ea65f180e6b90a88c6d38ac7c84de5bf4a42cd36db2ca7cdd81ae37b8b01769c505206d4cbb8e298d5053440c251628b5ec76caa2b8a35537da510050a2e5707cb48842743c769312057e526ad033f50c10b2a0c70e6bda470a4f486086276b23d075ced1d0f02fb6baad2b0b53
(lc 87 0x195198b 0x3e89916530998cc8c2262a516300cf6287a4de145b8c9b036a4769b2714c597446a38cd6898f6e3630b
(br 89
(lc 142 0x11595ca 0x55118ba9b8cf22604b323a638b890c87419ad53718644a106445a474840c153212cc94c880e1
(pair 133 0x15599cc 0x3a7d210678e90d587b3216044756775e0642549b270fa3dcb1f40b42644215be8fa427b544c05b2c040b016284b7cf61f7a92c03c663aada58b694c5805d0992ce535a190304b39f4fb09c51e8eb555606f4d563a7d1ee582a0636be834cae3ea70ba082a97416be2284c8640e1 0x1959a91 0x15be8fd8b15684aeec31aaea5b6a07bc62415be898fa1271849f5cf5b049951ea2bae3a1f85cfa026384db609fdb55fbbb8b2a84cab6497f03f2aa34fa4e418a29f7ea35149ebfc2afb4596cc7a2f547cd93687997ab775b960ed4d366daad15f60f71cc7367b8b09b27c12fb961da293cfb8bad3ef22163b5f48bfd59e032a84c05a18be310453adaa015b1b62d891a158b844216e1d36aaa66a2ababeab44cac01426d26c7473d6fe7527d554c4245f1891571d15562386ec36c591687115daad585576565b2eec315ecc9564b15e9))
(pair 100 0x15995cf 0x9be0b86876d5f440cc469de86a240389099dda767cd8fd5118cce1a15031a644c68401e9b1ab0556be8b4d36632a49a898e2f2e289f63bb5fd1277aad7e8f66c87228f6ae9e128a2cc607c84da5d062b48873ce1d35580e8baaa2cc40dbd01c46f93d4336265134c4d77f634e2ddcc977152adf6c25717a64fd55f31ab2121e0ca125c56bd9bcb957909cff5a0dc226498844d85170679d8eab154a897bba2f2ec31483459e70a2f20d164f154ad59440ede59e5568a3ee9e6c06cf4191d46c512c615864618d21098680f509f5a7da2c5e58191386a2f2c0415f2197b63870b 0x15599cd 0x5156908871c51cb4506bd092f4d97e435f4c3bbd0c91aed3d2ea19b623ebaf0652c31cbc7d37e8f709e4cb3b03bdd279b11f16c8b27d0bd840594d376435ecad75e4dd93cfee5144aa2c5b3a806971f7b76cd4ea558cb1117ad90eccbc519ca24ab2ac6557c50a65629cbdb44db8bcb04713c565d569bb200d74c5ec3b36eacf61d88785c87f5db2b0da9862da1b427a8ef8e0dbdc5858063d00656282ecd82fa84356271562755149e5c480d699b7a825ec4b15696d70f445b58c5f963))))
(br 87
(lc 78 0x155598d 0xabe684c0dfd31829915685a2915d6069af27e76429ba85a887586c9f98726b973aeec5108519206132aab96f8fd4d898695a681a6bdfa6326da626ba137d4d3297b1311536ea7b0b938435ead6a14d1b161602d366996faa11864b4c1cd3493b291331b1
(lc 99 0x11591cb 0x65121776acb440c4b6a89e9e18f642d5d6ef191728b8a1b6b27b2789c340bab4e4ba9219ce55a4471b1c9d266c55d07da2211b21c93aee1b115d317b123ee3d317b8b0b
(pair 148 0x15595cc 0x6983223a61a26ec97b571ceba24a4518585da3495351164b3fe959262f98196765cab946abdce9301ae9e936459266c478d85bcc937187afb9317082b22c4cc8565d0b0ba2635a22a535182e2b106986f1ae839f1f3ba2c558811920d69f194e1f38399b0d19aa3b2ab9faba24a40993fdce9314955ca6ec8acf469f186c224dd682fc702caa9336f3070f3e9899ca9c2077b4c1c76178393d6bc1dcf5a75a5d7394b18d 0x19599cd 0xd3594d9153622fa915376575673d31c07d8f3663e9bf5c6241571e2b6d572526f30ba522692ad9b59c2174762622c2f8d2615c8b1314e4d84f413b951e98c58548e3292214f74ba19fd1653dd3d15cd2044dfeacf1858e30972d21ebf4a54e8c35ec4bae314e50542d16c82d8a698710ebd5369279b138d47)))
(br 86
(lc 78 0x15595ca 0x1141a4deaad2ace49d8a44cbd1197ab874510325f4d374a7d0c5e4d9109fbe4dd0d31c03d5c67cc949e1
(lc 71 0x1599a0f 0x3dba80d74adb209dee7565ec8558af5d45bde284d72197624d73c389a545933a2b6eafcd11ceab134ba12fe3b18a3d914e6c8591087fbab873aac47cbb1bf68a6dda3d001f9631ed1118a22c7b22c6ad0b12c17f9f18abe33b2e19d97f26ed680b39277cf5e79452b91b24e847fea01d9d97632ce0dd5c0be74ae3b469d9e349a799ee2f739eae914f6cb238a6338e5e7af93bd7b18e47365362f4e62e595f2d1823c6416e7b2ee709c562e2982c53c7fcc7389b6732e7b361ce13a5f928f9f18f28bb105ef634d574b053ab8758c2f2755653427bb214d3a2be61519fc9e4c914adcb04f192be58cc70edcef7946595667ca2f0c9
(br 57
(pair 148 0x115958c 0x1c6376cc5c93841c1ecdaac0baad8c32e62c3e4f74cd31e58b1b098648383d3ab1ae9d4bac4edce2785d61c7174e755cec1b06c9f13da634f34c8385e597e98dc65193627f794663718d9fa28d6f8757587cf2f4443d6ed198c63e3cd0d 0x1159a50 0x7982d8e83b29b010b171d5ef5bb36c23c99e0d05e3094f7506eacba1b23ca6d898e229d41e106d774c4cc72ea6cc77980bf1c36bba6cb46145cf8e65c16bd24a8d176bd5a84074aaae882cad55c3a3d23c6059c756cbae9e405e6a0cab9461a0fd9c0583b1c97c679076bb90f5b1e470b1272c96a683ea41af4bb97b202cba75ed59a35ea0d9a1c75acd3d59933605cb357191af8a43f910c9109ca1c2be68c15f23171c523958c069e8ae69d1bf49b6304fcd8e705fa6167b9cf457751332ec78e22bcfd31ea4a4f0984191ec3e3bd8c613bcab678f72cc25b65c17d463e5dd8bd13157fd61920caaf2c27bb36f3e3a7)
(pair 99 0x15599cf 0x156970f6af490f42acda7c3dfd22450f6b53a2110876747a3ee2aad6c97e84ba4d5b2e72212b44075582ce41d2a4588ea0d85aac8ae8420b3aae670b32d2f5ac68c2ae7a05a162ed66c99b0e32af6e88855b2507961973a47ed8a9976df113ac47a9da6c2c23d5bab2e1110d13ace95f25e8abf3c54bd0752744471d34842755becf24256743b755d8b6411f22af65e89d48c53b59a228ed17d4885815abd24ab23e41e910be30e701f90c9cc503a1cb9f57221e5cc5ad4ed187a458ef4d8ec903ae7a2c45d2ee05a2d3fcba1eeb65ec534196d5433d4154ba1fc90e2da98b656286dc5533b59a55ef66c5379871d68a74ad18ed4e8193a1da25318a750c90b6722dc5530c773a6acb8c84aa0c8e5 0x11561cb 0x8d68cb86876e7a279bcf02d367a45cc7f6f40d4d84417fbc60e7ab80e8baf0ab59aba2e0e7380eb648d2459db214e744445d37382f01ae8761eb4c0e1eb4cedce0bc06c68c511383))))
(br 93
(lc 82 0x15999cf 0x261744cec5331fd67d9d167a14c225de7cb6fd2cebb9e9d8055afd9b117ccca7bca24ee74e344b1367a9df26d8bb145d87044bb150f94439ac99b533cab404f2d7196ae443bc3b656daabad14ad36a68b1d06aa6c78ab91c95822543d73e68b18d334c398b5dc4c3bb4d1299e5368f32f1de28adcf8e799d47be41c19e3a738f7ca7975e773e3e69ddcec6a35630aead2e83bd6a5ea6f3037b
(pair 80 0x15dd9ce 0x2c977e653fd348a656e3cd176e338eadc85be6535d196c7a6b757738c561d86977c2705d362de35d0f40d2ae8f1946ce9a2c86eeb9375648702a1dc78a872b4d37476cda106c8a872b1e96aea9b18458792687aa1d81714378f8aa00e39d95b8c454d6e9772a39e5142b7971e3b3436f7e6d23c836cee32cee3115d2ce5dcd1969f88908761b1df1f0ad95368e9a09f17aaf11dd7259c1d59cac9b067225dc3b5a569a515d531c6f36702fca244ce319c82705959d62a1cb28d6856a3a534ac1 0x115d9cc 0x1570159fd2e88263078ef441cf4574fdb27a0b60b7426d0899e8731a413c8ac167b21c0bf336e4f4210b658c64b413db95dfd0c6e7258d372cbab32c31cdf55b9c63cba11ed1e32aeb21562e3b55e0958b3aeaf41af635d641ee224f81ee705ae70d55d768a9))
(br 78
(lc 76 0x1559e0d 0xc745f01d561569e2b2f1eec759955e6cf6753d80ec4a4abb686556ec510755826fb1e7aaa9cc886895054c83e38a4d2c5ec19513bcc72a7b2aecbbce0bc87d483f56be468cb0ba37ed141d5576866bb7ab5f31f3d042a55f48fbea7f5eb79f1a641d55a2e7f9
(lc 124 0x11155ca 0x6d9d6ead49bcb532aefd6e917dfadd25f170068be3ea79b7c04a697bb537cc14eeed206434422c5ee7f106c7f9adfc7c53799347429b56979956d
(pair 130 0x1599e0b 0x1362e1689b8ecd6d19a0fe060bb0396ebf331c1798bcf1387e2b4c703e03f4f0bceceb32f65ff98bbf31cffda2da799e79a3f4330fcbe93820b5dadb45099a00d68648a988a9b440ca8438cf8b9d8448723f5415059d73627e5b46d3cd340c74f322f8a2a8f7cc79adaa899d95aaa5b22e68eb9be618c582a284cd0534bd9a543a9a0777 0x115da4d 0x5da9bc8532dd5c8b47cc099d9a4a6931ea6adf228f2eb29d5d444f5228bdeaa34b2e7b362179c5c78b0f3f23b2dd12a55c765279a6c33e2de5b4cb058a40ba7c51b6c6aa09a2c54ca2f922c1329c59bc72ee7596ff431fab8ca9fd65b08b4bcc8a7562dd8c78b159b0db162be7ab13aa9f3bf879abe657c3d3c9d6374bce2ccbd26543a6982f04de6761dc5c791d15524545aae7ebcc6be68b6b17b)))
(lc 148 0x1559a0f 0xa2ebc3a1cf9cf3be2cf38b48b681c1cf327dd101f2a46d3ca094c88a68b632ad95b679b8c8f1b6347bd95e757c8ac3befb2dc5a21e627f63be15bcd94f3658a449b79c58a429fb8245b19e6dbe47405f991556a6bbb4c29bce2e33ce73f5b47434c3b8ef37384f3cf9f6d8bad629306c5119c2468744de6da18f4407cd773cb6d3717261d93645b4f1d148a76e71551b16dac4f402533afc2309ed1318d34419a2542b550564c361da3e602de644cbde615fdad536d03
(lc 71 0x1199a4d 0x7e858eda3e4024180d1f31e633c64dd902c455a572652516d86bd16260264aa0e910980f988adb2b4d85819a202b6553b62c8be75be4cb2ac5d3623d979459caa3394a84be336c5f9632295517cc458b68b0be64a7361d628abceb4554d9ce33b9ef3fd826f35bf38fb126c8a9bb23c899b49601f3e300ab4025602dda84055b3645bcfcb13d32de622c7c628bacecb3b4e3656be2267c8449b6532b38f40e1
(pair 99 0xd59a0c 0x8bea8c8a4cfdb62d19fa3c626ad3719c6ca8f65caf91b6165b55758ad059ba440c22c47b140bb21ad535e336b4d7f52dcd8231597954c012987446aaf3a02e334e8877cb18b 0x15d9e10 0xa365d5a7c612f8d167a524d80e79faf90b53616915384137989df379a234d193290670099ea67988b15f22766faef15f9d512f4d10082cfd59e51f2779e4cf2aea30e3ac409705cdf1dad010563eeac50df9876f9cef9a232e2b911768b54ab375aa60619716f9a24dd682213aa9b26e4d0603533d116c9d603e61d61736d2692980807afce2c19c00cee7a33d5a21103e7099a5680b744c023d3cb129a20304f362b22c97d54c73c28a5c1603767555f98bc26402e27a21d11f3844b455e39f3be2cab23e716e13095a5bec21d13197a3e67a0a9107454a744530e877c59ec998e4b1688a909df2719969a2931c6b344a81dad5303a76d))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g4 : ClosedState 218 (0x5080080000000000000000000000,0x2000000000000000000000085c02202d40000000000000000000000) :=
(br 123
(lc 131 0x15599d0 0x3da975ed31af826d189ae7d2932a4e081185c4fb5a6987b35cb34f8dc230b581835d696b0bef5c076c9b4b584fb5635cbaed6235e6b32806a4c364ed6ba7ce87b7b9c43b6394cab356044c45c8af333fe79e6ed6a3cdf5af24cfadb646b003f3cb964c4b5f4258c565172daa16e51dd30f776bd91eca1eecf8eeec34c26351ebbf2c6189f527e64a18e4d97c8122310458dc4e2072815b6b175d94b252e2f62c9b4880bef9862c66a1aec52e655500e5c32b193ed7f47d764528352596b6994f71eef6f23ce38addb1807c4bb1e74e8b2d0194f353180fb54c51ed66ae88d37159f3004444f28067dab0067debced6d1f5458dc476d9075ed4c5dd
(br 121
(pair 71 0x1555d8b 0xa47d0b789489307d6f5f09c375db8f66292a1daf0e72947bb5d7aae9316ca71596c073be94af18a4eb6480ef3eca63e5261f58644c5281 0x1159e0e 0x8af3dd7d482dc36bcf2bb02184044fae49931da45fcfc4eba0101b0968a5d79af011d2275c2d0b6cb8c51149c666275a296898c2a2cb3a931940b0b19261b08d7e9988082bbb75c923e714f526bdc42cc547af405d62634cd794b3e09b1e048c6bd8f3ee88a93229af9f3fd578049347ce78afc7c90625a23f271e498a6a45285ec575917af0d72e27134c4b74c19ff2eb074981226130e980e044ceb3cb108bcd514eb26a5b2d8a759762a56339392fa16d9f157925a6fce72484e2c8b259164b2d83aadabcedc7d5620c3da4b65a8fb92d29dbe5d7264c62930e8454c4bc22d185172ea59ec1562b6035207413eb4f125cf63d29ef88bd127678a7c73579fa83f807da441d79d86742a81f44cbbeaf4a92cb6cc56d)
(br 137
(lc 71 0x1151dcb 0x4b622d130bac50c1525a9ddb1787de32593bd457ce1cfe704c866b88e38ed90ed21c971121371bd839d85da4392e225c7e431e116824d66330b898c987e569354e618cd8876ee24e3d8e945b03ac9c434935e88ace19c4c40cae5
(lc 88 0x1559589 0xd2611ebb75d6beb08ebad30f5cc4627d9d132485bf26a1531527966b6f6d13c8f3eff24516a157b656b0b44a25d61579fb6c91
(lc 82 0x115a1cb 0x148a7a8914c9266ea5b6a793cc922e5d7922714318de44bc912dda442370c97143c7309f436a5de689859776a188f5bb11a26713180dda46ab6486d1df9712e83e35ddaf276aef5439b14c32f45e494b52a33710a44927ac5d3eb55b7b1ce4b30926962d2dc90331543256b93b278e5
(pair 66 0x11959ce 0x1b4a4530ab433ec931af4497584d79308bc376ab0527d8bc3c13e6c8ed75d9175adecc253ca44ab0971944444a73ace5d87e01b899eebc01a5baf0d95d807d9f25dc032ac729e59d2ede4f675e02ec60651e29308bed91afc62c819e735d478e52d 0x15d99cf 0x4ed95d9ec4be365c29338df41db1a1f291217723ecb8c635d0318ca44863e3097d8be9c7909e118c49f43ed9793c8264b641c53cb6787da2dd09c5e76894f635e6ca475e5367d913197616329a3d705ded4da18a72414e4eebb4ba6bc5f262914d9e18c492d747d6d1d7e7945abc9d64bbb1294d77ca2758fcf848f51d6169ad3a75f179d2675b1df5edb42418c8f69246d31f696b2f0bd2d0bf1088c767bce2422f0324838ec4bed931c12ed3aed6c866c7ca3ad96745a23e73b4afe12a6175718122db524c9a77a9262de3f222c5708612e91796324d0c925b1dbef518cc3278eecc21366624bb81b1e54d))))
(lc 71 0x155de0f 0x566baa3281d89c67dab8704b62e39b10e072bdccad375f024fb56652aca41c73adb4d8c91380741d551e4392d30872427948f9016e369e87622632b10c41262d3113df24f1c1f95e2ce52d9e5941d1e1143c78779e4c41c2d0193189a645f70925e53bf24794793a5
(br 77
(pair 145 0x1199a8b 0x29fc32e11d2761fdcf21ed379090490f2b3e1d60e2b53aac90660ed3f24e2da9c2b639eeac2b9431956f63da4c0eca9ff8fe3dbcf498c6520f8f8efe42b10f9ee4d5a1b5 0x155a20e 0x329ac2cb5b28e9b6af25e651b6ad1e0ca57d592c563a0c449ada603f4b158ef9e4bd0c0719f926bbf73fefac19f6baaab00761b56b75826aec9ee7589f0f72183f6eb50c74ceb6d0187055a6d6124ef635ed321c0e513066768b124c624b6eb28802f643ed6b5659358abe1c040324c32ef01b3dad64c926b17bda5276d1496b5409356379e0753a248b67f9f4f7d7245e957dad467fd6041c35026318f31a9d1e4375c9cbe403bad94d648f2fbc1dd73dc9c2635490f6f20e7ba91964a9924924e6bfb5cff73c24a3e15a3c9cfbecb91ed6af10d2626838036bca5df19b77a26ea1b1843e5f204435125b5c7a5)
(pair 89 0x155ddcd 0x3592dd6097104e1f231dd831edbf6786a19953b7601b8f4a67c8775e63db5a8c7a189dd29c4d6b2a90d9784faaa6959b7fac2daa95dd8da36e68a62ddd0d49b8f029475cd8b407cbec98b6eb258c7a57daedd6f62352c54b736759a9eff25685b31ed4ad164b020176cec9826f22bced6a45d8669f915a896d9f1e62c6a52532bc7d5027d571da896ec23d360406562198cea540e61a756fc827d79588fa3eb131e2a5a0965759456c593d8971bac1fc866c725c5bf203766e87463e567da6be89b840a95beb8e4ca2769db57a3f1f453a24f825e86ab8b40b0a8887db8f3b487558b5ab 0x1959dce 0x331eb8016287e4f26b067dac94d7d3c9b013ce436bda5e91eeb3b4534e561515bd938c3e786b03b3f3655e21f6b50d7e235f08187eb80ea901336caf2cfaaf6b8a4b63455276bc2d610566bded484b7bb6815d3c68f77b03dac4030917a8d7b35a93e875fba5aad0e82ab52d9b7d219643b84ed2962da0d51b4f0dbda2d876206be81ab13))))))
(br 121
(br 104
(pair 82 0x159960c 0x6192131472a749d7b815e87715b0803170af62f44c5706f81d7a1d224182d11eb7b815e41c0802b6554b2a874ae9cf20e958f3fc8043af3d5b170a699868b172ced32d5b7b8d07407811e7ab5a55bd822880f908e2ff0c5e9dd6c967912ec3568e68cdf879473d8534d6d1e568468b9ea85b278141eeb097457a778ada1d7cad98614823502419a912368e52088924d729cb6468d516c96014ec0a3907b6f701d2d35e883a462a5 0x15959cc 0x3097a5ee1470060ca31315c8bc7738e9bd85172ba55d1789a78d077117c7e2dda38230d5d178171ddecc22b9c85b05c9e3bbd8a64b81c2bedd3c680c7909e135c06da0b7c0c2ea5e256354e88b5d4ef135dba1285d57c34e164974f84063a5b14251d8ac960ac1f250ee2e545f8574e1dc67c3bde895b00af544026aa201adf4a1692e2a25dbabd126bb0c6873ccff1e0e517a03616d3092e2d8d05b458612034b14a28a16f96b7528768a268ae187701c31a2530c77e608391)
(br 89
(lc 71 0x1595186 0x9324cb411f21871c3645281
(pair 78 0x1599d8c 0x758c302cb85790d3c30e850a94fac19e1f20e56a0ea832f5b54c34a5611f57ce90cf791e40e9075d60575ddcc35153070b6a62bdd75489d630de5890fd3eea63e7b2a14f3c3bf39e71db6751d950092aab52b931e6b4c4443a53c2b12850795ad54c792b31f250a11cf614564ad44bdd764b4dd6965d470c5 0x1559dcf 0xade4088a3b88b2dc3e83ab8f02be4ee0b6ae4bf569f2abefbba215ac4298656a632957909861aba9873b171034ff5861112a83eb188a9c52629e2c76c41e04931940b10745a02454c9d05ead59c29d5d8835c606f10e9670d114749c64c452f7b033f1e4b8896a0ca616806b2e2a6831d01ba2ebd572d18a2b48ee10b675bc83b118897874811073a1a689687489a423ca6e749b8a2ec40802e182f2da25334b8c746947bee070825c777ce05a45c5840ab52f4a4e94d55a4298b68baf0af02450622e6ab2f205ba00f23f1e25bce94e8131d67764cdd16c5e212a8e911116896818e7b1eea130e25a534180959da01419d9a8545e18aa4b8f39e13f23cbac0c5d8845b1eac7050cf16a5e077c7ba7634407c9c6ce16d))
(br 124
(lc 83 0xd155c7 0x2d25e9c67128ec1deb070d497550fa402132ae91747344248e5
(pair 78 0x1155590 0x1ef5d72f4d31a15a4e1ceb95cb81d4e83a98159cb4c57ae5335c35f8e35af155153a55a7d798f81c061d2b8efe454ea4f8da6d2da5a075d1f438e76fb4daf369691044b74d11a708880a8ad494b4a7ba517dd3a3b7580d0d5282969c9141931ca2de7481 0x159d9ce 0x21dc86bf135f54a6308a62461ab8091a7c11038f077944c2b74f1616b84ba3de4d22604f5e6bc572249b4818d4704d4405266101d21178debb4e204b41eff9e6b8661121dc0c882ac2242de229b08b4570fce0eb22c3e785ac22be7c308a5a27c45369817e5c544c6bd8dd0195ce2e30901c511c12979951a1c6064d171fa5c53bce4be8dc32d0473b451201c2c30701914a29d8fc301b084b8afc5842d0b70d848986c3db263551077e5b60b0e0172d61a2adaba4e20330cd701951ec14714a54b42cf2d2af38770c56d0d30ee73896985ef8085ac2710961a78676bc5704595d3f936103e717a02d2971681df97a3699d04b0c9e3c1))
(lc 114 0x159a20e 0xebe30c245f96faf00dafa317427034665afa1d8d0665a0946aee56f4fb96c8b84b8c15419dfc30a5504dec07c768e4bd60e0cc63f080a1fc90786147651928bb063d82bcc3ad94f03cd479e17083b0620c3ae31aa33587aa20cfa113dbaa52dc58ec2399928ed410386830a0ec42b1c4ac5476e461068980c4597015162b1328912d7d09d1dc5c3e99f5a2c63d395899866dc6f680781eec07aaeb22f7d704a042725f0984572a4412f9c06760c1dc8819aa91870ebab81838d6215a0cc7895a4bc0c1cec3a3e203004574d2e8bdf272061d612200af4cd06c60e5
(pair 84 0x159d9ce 0x83e4542089e19a515b463d8914c34b8e53bd83c5862129715ca35e80c124d0482a2dd8a94e36d4b0a6d715c36ca6dd4aa7374aed78a5180c12b129ec695d09826d38613bde3e144b7484c34f9d1f071e6eb484c48d91651e30c52c4b4be9e49a2c662da2a589656ba038bae336c500f14da361b4bba5d74b20827d720c995e39a421db496d741629351f24518a395609b6472760f97592e5ea6941289b6f24172071c472dbcb4804a3a555cc3825154c2aebfb12a958c4cc53f18d9520b4c19d825bcb13ae56d7419a429fae6256fa45397b0c6f405b44c29c99880da5074423f4eeb5 0x1159a4f 0x75d2641a58237655c4c4394f2b5caba2ef62582bc9db2645de74b68ca5d47014968f171ee7b03b290e53498a67391ef703a3f3e391cf9a7097d456b71a12e4447e03b4a1f2c1907b625c5741b54a1c8525b28e40ff30588071741a39bb5dd2e44317bed097281e0c2263070ceb23c0cc29c91158e60c981c7236bc95e97d)))))
(br 124
(br 133
(rc 77 0x159d9cd 0x23b9a2123adf463f89a92c0a7648c20344128693da03a0f8425361300a0803c63455e07db46090ebc0fb68c1defaed2370c9aa0868d82ed157ed2181d1bac2cf3ec951c9b0aae061f4946130262584fb4f20813a68cc2270e2740d8412619343ed09d16d698c0c046d01edfcd49303849a8ac38d3ab9defa077ef0c91a68e4980cfad68d58fa1261518c345ae51ed1f64c995a03611f50c8213e17e7dd503a31369286412081d1c3e921c2361c977a2606ded5e91ea8e59b0ed40a9744b42aca44997e3461544b1ab6483b4b00fb68cec5
(lc 68 0x1115107 0x22c1d1579f088a9301e3155d71ba5f471d17688f5628ca9d78ec56903
(pair 69 0x1555948 0x358d326abc271bb46d6a1507c301507871dfc6d301b26eb4ee97d 0x1555dd1 0x2588b6379e520f01ea328e1c7bc873ef50bf62489228c60efa0294fab4d2f847fa79141e938f117cf290388bd40f4f01d84fb12c661b49e7f5c98d38c0a9651e96baa298baf3f5f29f239c8eb8dd235a89cd1fdf3ac07f696825dad24e16e9bd84e699d647d3e346b2a80fd71b2455f18a52da745285a25f579da677027c6a369b4945dad25a69b4f5e34baf6d16e18c7668199a9d0d1218caaab6de369b4be825a709500e79e4cbd2b870db7b1475c98e7ccea7a31b6f7b4ab3e887156b55d3853aa77df67691d4b4e8a4b52ae072355724ce8562891da3b846b1b6ae9d06bec5c2b151568f00f1c03c3a992806ed09d17afbd49c783a12e1aab8914c570c03e5df634eb3ae8c0309bd133b)))
(pair 131 0x11599cc 0x3292dc6d724d2e53d545443958764d5706652a9551fcef9a74e444988938ab47baf7544931baeb22eba53b5ac08d147ddaeb7b6a3d9acc3510993054480eac76cd8abaeab49d39e708b3e01b8b19ad587a30abebdd75d4f3ae089d9564fc689d1dd5eea50d603ea727a2f494612c227a2eae1c4c39c5788ebe213ba1d6dba40c71969a5c7746d254ebae06076b5d7c2267d1e73ed382b98d8e5a0c777e318fb403a3872b0831b5631968c78474ed0af4676f5ced632a4465559a5daba7d12b1d163b43f9e9c45b896949f70e5611e6373c31edf1125d1d97768e8e2c23aeb986e25a38c0c5ad2fa568c5 0x15a1e0f 0x87d77d371a619acf6fb51c3856f9c0bb6ee89c1d613e9ac6b1ac4f0fcc32b9b08b74170187921ee1e8da8c319787e24595c1338b0e8968a286fa459f7545143099c68e1fcf4e02d51571dd61335389f7cf848d5151bcf11be7a8c27afe4981f28c274f8e056b0fd451977aaeb030ebcd92437d619581346ad3e8131653bafec3e84c598e0753fdd5f05ab00dce28ca38b05aaebcb8065a28a184cad09b5c23a4394633bce28e1f5fc517dcd14fd505c7c7c41e25390d04cdebc0cc7c158f84fbf71f4dd4143120188f75dd3aea384a2fad4ac509315923edd4f7912ad1f5b500361aa939a910c2132706eb9ba3692c24bb260eaac14ecca56450c031958f551d1238aaf88ee81d65eead5d612fb261580c2a2586ae4a553))
(br 126
(pair 111 0x111558b 0x1366d86226487baaa4d5727aeec713194b5c63ed0e3bb26c230d2e61e69698c91db4413ba76b1a311c719eea3fb6322e7d51b59d675a8dc6ed63292b2314122d24fb53aa33115c6bbb476b1a38a3081cfad62ab18ebf09f546d7148f9 0x1599a0f 0x2b3ee0a2b133742609aa929584f15988ebcee38ddeb8cfb6ddac462e36191a33b556ebd1bb72391f6745651e192cc7619061c9d4b396d8cf83bf1e484cfb4b6d9cbdd88ba638db8f8abc92b98f8ef22c40a130b5248a0be95712522884e3a58134fb62b562b4ae02a78c27dfb15c9438da0a4bedd3e43171158980c71d85bbc7aead9b8a049adc6ed1536e41134e4be8c303beb8f5813a6e34630df5da821b5f58626699ae8c875a18899ad4675827dba6e37a34d8b0c31ed2adae8606f488f360782bb1eb9225b4ce4d644092602d37134c97268f933)
(rc 116 0x155560c 0xab4a26374c7bb4aeb86975c0cac14319f715a5bb26c9ddac68c1ee96ec168b91dadb4903f443b96fec3bc0f9d89d415224fde10e4a39dfb1ce578e9b1c828ac7646a84a3aad10e8c15e3b0a6ea93aab8ec0c49c3c748fb0303e1f6cfc7bfef6ddde21fa8ddf8e5b1f6a34646ded3b11f643f471f0d5f9
(pair 131 0x1599a8c 0x158d749aacca5d499689b844b82b035d9f4887d7155c743b5a2c69b007a66d7118c3591033698d58c76322b1cacdac34998862d741e25a1958e76c505ba2efcfc40d1818e94981871c4b41d91d884e875df1034669917b4f8832fdb0f26ca068f9 0x15999cf 0x9b65e29314119238b19ac14eb37154c0774f1a6969a4a18ab8e3b13756eb2aca69b3bbbc3bea6d8ee9db58876177ab2d575f118488a36222862e8b4a35ea6d258b681925c44956d338d19462293560f909cd613b50fa7bbb186fa02d64a8c6b155f5464c5196eccd02b98dc4b40d8663461758cebb34bad675be98b0c8c5532a82191ab438b74d361175f24a32768af4922e811691c317ae7aaf8a38e87cb8a2da825a21dd68f022acea0a888f0324bd34819b625110eeb55470b69d892677881b6357ba6ebab0564a6f48d371cd4d888d35a6222832546abef92b))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g5 : ClosedState 218 (0x2005080000000000000000000000000,0x2000000000000000000000085c02202dc0000000000000000000000) :=
(br 87
(br 141
(lc 144 0x155d9cb 0x11477db661c190600e6e328323d79467582c895c313dd8706d26b8564b34adf03026e85b45fcec422315be0620eee937d920cfac2a20dad3b295b49b62efef690b057c7069623eeb08f7595878a73705b4c5e2017f7a6e0e7ba28577112c8828db068575f593418a64e844b69b8e017679d839215bce03c33d
(lc 149 0x15599cc 0xb844dc8ab5d78440f1883e305c330b8c0586b7caac7baf00e29d42be85771a0cea66ab78d972208f1b2eea5be18c9a0fce049b88a0f7788160203289ef6e80417f7e4cf40b0102b8c39e0be34d45d080bea7a5102c8837c7089a313d12c17083da702b7cdd19b0b28a69315e0f71d1e1493712b05f9c6eb0a3c2b11f0b9705bec9
(pair 124 0x11999cd 0x49ad0115c220b495194e5d61a7f971ae45a9f4d159540ea72bc6156139f8ee161eedf50929b5ae7c5dca3853b26c33d0a0394415c7b8e2a0f14668095f6c02cd00910b04b09573d9215835be00e9b8c9115e293763c5701d4ec7fde160aff7aaed9863d838d02ae3cad160a5ac20b8a1ea9c8aaa83ea0e494694524ac7bb61074f03f8c573764957d 0x155da0d 0x1848b4863377dbac2db60ae0da405e6ab48856db03c61b7f781c2d0f4555a302c5de185771ab709109badf0b1869343cafb602e4f4816e83c308569b4ff2e0d80fc8fd265f6c17c630e905dd8078b158b677c2b63ed82fce01e2c664b134c4ad6f84254cd831447a2403c69fc298971315b08faafb19fbef482df7977db4bc318b19803c47a625603e118855be2eea976326256315b0eedd0afbd412d6ff101ef9e4c9785c582b15b70f11ebbd2258c7b1e2e4c336575f11842db605b2ebbf38dfde569164bcb98f454791f5dd507c9)))
(br 148
(lc 57 0x15595cd 0x5b16dee7bc1c56278141bfa66867cc24f5465d63acb466a38a4403c51585aed5ed52a8aa17c39efd619fb131ee1304c568bfb0149d8fab061dc61959fa16a83be27d7b7a6158137104f2ee61c2715c26ea51fe857c42cd302db7c60ca6195d8d30e49b493b9056ba0d71db027614e1fd85f7a0c3be55f3c5d6bc04c2a3bbf9718628268d17ba04d27d601f8a8d2717ad9
(pair 78 0x1555a0c 0x1ab4cabb634cac6432aa9361d98a721d41c07bd5dd562c832b30ecf580bc1c1a19c35b3f4629b90f554dc1e6b24bd61986228b7baee8a169270a0eae9851ca1cea539ee8be7af5c42c552b05833b 0x155de11 0x4e6186839c1c1588567a75e0df198e19239d8e03e26a30b51781f03f18cdc387a61c8ac5d61454985f8e6130b9c320d96b3462e77b812bac217838e329b52b74f0c1915810c8ad879a113742c06b43788ad4962c3015881de4e16c741e19e8738cf12c3068ca6ff0d2be27614fa90e27750780f758b6983bdb62bc45dc55a807b57de96daa845f6707f28180b0151819570cf4ac0f41d84d387151305f585a14f8b4d74552bc05cec91a79771e6e105de2277a75550173b247567c5b466bcf40b38d263fc592d5695e15e8c8c5146ba15977885e96bafe208e9aef1b0d6c619162bc4aa065661d90cb778ec4c17d7063f557124180dd30ae027786933d15ad47b87be93bbf4fb37a9868bb8c5ba784280630fcf84d37eae9fa7b452f))
(rc 78 0x1555a91 0x1c2f258b68bf7c5b13cdb4b7b987f402d06965b620595b0c72719c6394ea6ed3d7d9f0e46c674f36cae168315e20e42c0f76258af6d860476812982ff4ec1538c0ec38b8a38aed6cc3db452b088481a26151db6f0dce99940731c0e5a61e105c518714ad9
(lc 162 0x11955cc 0xfa631923d8b108ab0854b40791e17648b31ca755a62a96b534cead327dd84f3ae3ed813f6a2785b6cecac7169ac958a9658676e4920f6af38f4dc5971d86706532b34dc8e3c78b5b
(pair 169 0x159d98d 0x99ad54982cdb03ed26a6d8d72e18956dc1d53b0c3a6923d8b03516078c6498ed5a656158f716e38cd51e32a49c20bb23ab4c03ee3c656c8ccee28a3c61c662fdaa54ac13e16879a6591ec9e5c59e3833b7236ec8cc2a3307c38f1a498952ce18a6d8edee66872d7a491abd61c656d32d75076435426fa7c6e5d70636c0fa693975b 0x119de0e 0x698ea0f546183c1ad3498a0a80bea6e95abe34c1d16192af78a7364663ad54d5a7143175c97e9504fea6b765661b2edd0bd1339aaebfa75937aa55ea5694f89e33ab6ab5922b4a985863d56d5d30728a5b55d41669beeead4ad15a8b96d52b642805b2162b1c40d240a278ac2c93972a493dc14567306760acc648267ae23378c5d8365c4d2ba625f06b0d0e7665ca693d56c2113e2c761a78c8bdd2a0bb22cc5aab4c312ad40b04cd41683bbdd865d0755a82cecac831570d976eb503baa269305fe8113dea9510f55ae986991419682ec850c7668515aa2a8515b2058d30f64f2ecf9976bcec0f64c1f4510f97aad5c814491eb8d5452b09316f705bc693574c09924aea9ee8a763dfaadfdf)))))
(br 93
(lc 142 0x119a190 0x35d08b4478876c4222dc3186a4482583c77c4f2c7076a6c72b9228af674124d42a5a638b1cec3b8170c213b89522744788138763a71a8e551b667e746d95e47d500de8cfaae5c1f0a6cf977abd4176a833aa0fba9cb7789c5ba75115d12498ec33dbe52d3c3a70acba14a14ea4c4ef18d1c4ada64e056778ed3455ea456776f8e2a5a6039707cd31dc97d40441a76aba6e18b43a6b84853880f751e08fbc1983ea80e2aab271e9b80712f89dba80e035215c77d311f8c7f26395f9e4812c36985468a4f2ea575d828e1240f47dd51e2a52c9c526ba3af22290ad92e8901ee82a06520384a4e2e3894b4f6fe183e253938950ec5b2b75c383b22fba9b17b
(br 137
(lc 75 0x1195547 0x62220901eeb0b15b21ec2488b74cc33cf15dec0361b6a9
(lc 131 0x1119147 0x7b054b7afb3e07647d39eca9c5ba12035257
(lc 155 0x111598e 0x14caeee335381c7702ca6142b1df894f257dbc8ee23e45f5fc46222cb684c78a9f50cc140a62a67605d322c761f78b5b2b0bbe7368e33a59cba6d42978f7c6d428ff530c287701f0397f9178eef7ded48aabba915577520eea94e6f93ce23b494a755dc03ed75dcac5214760fc7
(pair 163 0x11559cc 0x144c4229316f5e24b4db6c32a0b29033e2520f69968abdcf05cebd8ec79249223c42e7432f3bc4171695d6fa529c12921ce07f3a33e24980c93738ce549d211993ab7c368b0b16f5f040b8ae0187f94f3acae2605b5c38e5c5a5267c3f1289283262d0b8678b216cb8cfa7412ba3e12c905c35c5bc677af6d 0x19999cf 0x1efb0ed2f08a0d3c34c8b75b5069c3ee2f69a4c5bd7bd83b8591e7dc763bf5813d780f24f5f8fc118f710b29975165927a53af25e34faf25f2469f131e9784f22fe25d79ebcaef6096192f3ef91e3b09d37d57eb1c6c34689ccf25f4eda1f7c4271f25f04eb2d9d6978763a93fafaf7b67e745927b4c0b7896c07045245446d01a4c7a121ae53c413133aad0272eea47af19f6d9c565a7051f027acf134ca40cd3b7f4bc523b8a5286d220613d7964a61252a22d0574ec704fa913147fafd3c278ee13a1fa7197298b52f0f4e38f84f5f0403498f41e99f6fe05b86e244063debdec29b22914e9f5dfaa5921f773c07e97c12755a2cf14980c249265ca9c54c5b8fc111f1139e1748ab5272e97af07d5))))
(br 147
(lc 82 0x115958b 0x12cef04d1f32dc8761de0725c96da982b7947ce41109a3e23e8e72a76d469c5252951b51aa2699187
(pair 102 0x115a189 0x440e81c908edb63c1e496d80f8f39cb2d1fb57871076ce40ef238603099203633030df5e90b6fe95 0x11599d1 0xadf396e49484c258982b3d22ccf8f3f5e872bcbdb048d8566d1dd9771ad8b68b71a1f0b424a652cf8b65226052739c7e08a5970b59729091484b2f37c53572781367ce3593bc1e3ac592d64e4ef4e04f55cad4892ebcac54141e2965c1413243d53ed84faa3856f20a14ca4e7a741eea16ac94ca4cd39e9dcbf1f2475f0524e7e3bfdc67b694b23d853c9ec6c04f5e87eab2539cf0ad9f03829a3bee564b05eab24f0560a5347098660a2a2df4e84a0cdf80b04f6e78f7af07c5e2e84814058bd4f8f81df702ada91f761e3cc7c151c4f0e0cfc96c14a9c45d469b4f466032dd3104f67e8166e8ea636a3549d7cd7bf46bd97bd87ab9040abb029ec6f1e413da9c9c0a04f58283efba39dc2a710196b929eb21983c92175d79583d1d291))
(pair 102 0x11999cf 0x251598f1b3acf7ceb2713eb423a50dbae2c759295ceb7be02e558f2731e2a4f036da06f1e944a7ba3e3df5fe41e1b74f087e3c0e452a9c2c12c1694f624bb9730dfa06c84772bb1cf939f5693c627712a09c8560a8e0ee834f0ac7706a383e089252c66c425669c4a82a71986c1c2c1b03ea706c47e7efb81036061397c70ac4be4a739ebf41981a2e19f239179209387393ee79f1e818703606623c8561ff675de49e407f4a9d865e49cd3887a776d28db8789c3b1553b9839629f6c8e05590eedd2ed676d3ec2b4783242c096c89310b19c38442499c0cd70348b6a340366bf60810f60931473ae1f243133feb2caf5 0x19599ce 0x1160a2a53920171f3a9b9112c25f2fc415f32597e7390678a64ef13be48a614facdc557a450e34ef4492b3a2672da0339b9de450e05c4ce634bb08fe5f7045dd382975eb45ad92c15a68f1a054e9666e2e80fc3753a9dbed1d2895a62cf592b4c0ae31ff03d2f096c8ccea4a3677965e5c6c35134c1f19c3bd9e40b6dcdc33c8b3be747df2416173cbacb63b0b7c6ea94174ef8b2dbdf9c71a581f438cc0ba64592b4fac6b107))))
(br 89
(lc 125 0x1599dcf 0x28664b06c76bb910704428c4ac79769dbea086c0b88a75b64c6d0441c28ac3625e7d41176db2b045cf08a2cae151e4c7b11f4f5bf822ab8366d427beb3704ff533ea753c8f01c1e01e14967714ddc22768f154c7db0e2c5dfde1da3910bb9cf228e63d579c7ef3cf3a170a72ba748b881e8c69c1ff798ec3478b03260c5bad78a40fe30f459979edd78844f1685ccbe7416a69093b97a3d69d54e2a507b6d3eb0e2c73c29c4e245a39c5efce0e8cca5863b7d2ee1ed3b4ff9c3b7d220e0ef4f93af393a4fa513aa791c9f3ddb4ed05df64c71b21b0db4f1ef0d8ce1e5714f93d77591d8cd1cb38b2bba3d6cec5eb
(br 78
(lc 83 0x11555c7 0x250b84db58435ecb4583895d619c5e8baac428d52b19b88dacbbaacc5e9
(lc 144 0x15595ca 0x2bfe905473149bac1352f76c99775de901ca98e5c620d6b4b622561a99f3a4cb32de71c564c080b86753d82b0dc58a9
(lc 140 0x155960c 0x2bd30c94d4405cade7ef8db57cf76a19134d54da6525d86b8f150a65b694ca6aa11b43d9915d4c75474a61f5833860a2b83855a609c285a2a56d6a9101733caded19777996ebbb954f712c50aa42947e4586587978f113dc0954aa7b91e8bed2ac479e4a28b34b597aa56f20f33755cacc4b4312536a9cac0b2f9632c56048a57ae9
(pair 136 0x15999cc 0x24d142e21eeb93452ba6e03b08a833dde8a18bde0e1efe719c44a968f781c4f639154b09381ed3e0f02653514bd8f6aea77aa618cd268a24e894d2f14e6e3094d1fbac22a22bc4bc57b2fad75968ad11516a75e0f30f53b89eaa38a4773a9ac986b5a7de87aaf6b0b126eebc07a5e45ec8a7b80e93fbcc319a2a4c118a75934bd1cb2499083d96116a752b54445a9deaa5 0x1999e0e 0x3a9b44a2a07220a676e195d442a53320e3680f8454a755881532cb55fc81e0c72a67ab2e974869838c6ee66d3f8610b136f530da42d69c38f144984bc8c5a52a8054444a88f76b0f514557e8e69ed6d12fe5fc987ac077cfda22fa3e4bc6d6ea176855ed3691fa72d52114987b23ecbd2f76d6897a575e5c38d3a2f9f1a61ad3f7c316c8aa4792f924faccc22f77a44bd564cc4518a355179dec6d1b5ba94aa36a56ec50776f1c6d34a2dd8cbd236d5ebc0275af387e7ed2a5a4531c06d54294aac7b6c1115eee938b9aa66d887eebcaf23a5196546a474a30c9b4fddb6e4c094ead0182ed20342f0440d34abd5725f5db6a5e368dabb22d3d792663db972b))))
(br 71
(lc 142 0x155964f 0x88840d91dbe3c83d54aa22942e1964425310e694a74aa45470abdedf056f79707c93dd75e212c364a1352c3644854cf39354814a893ce0a19d9631fd095828132cc7b2c9ffd7f6be15f9ca2252b42a47b929f7294223c8a94ac154cf38a50914cc71cb5b052ac40b8148834f22706def8819b1e20cf9220708c32d82a100b183
(pair 137 0x119998b 0x95cf4ddaf93715e97baf04f69c4c462711ee3d1cb83d4bdda31d312f12f73e9d75f8f86488ae0f2d044292c12f6de21263d48b92f61825f723a53dc1ea6298099382e112bcc8624d0d83d4d0e1 0x15599ce 0x8bca64a2bc2bdaf569455bc62575fc479dd7968942706535b1e44dfb2c74b85483bca786b25279c22453097c8962c967786405b6532ef75cbed0662c258b25f101c21daa45ab60ac22d9c72c4c12d4f68963369b2cef116670f911db6458cc96779f7852d5128cb5b258b38a2c835b4b19852bbfa24dc0f914c2bdd8894a605703e40131f2644f94c51618c8ed1d28384a61b09c7af2bd4c472dbee0569fc8ec362598ad9de710965ca52fa2273c9ec4e05795df15e4a8f5b5489960213857a39ecab961443f2cad1eea7546c458cc36cb2ab2658ef23e0e32f3219ebc8fc8f9df0545b4411752b0553388881474a052594c1df548e3ef548fd7d290f0681db93))
(br 64
(lc 137 0x15999ce 0x24c445682e9d1de8e18ebe759c23d7f13103bd156c9811adaa0e86d26940c24e8d51ed2f10ebc8a778b8c06572e26a9c1d0748818352344196a3aed622596d0a92b58612b1e5675e33c6c0c7a1592c7d81e56324b03618f64c3d51089a89bd64c2d92faf129423d9440a8b99f0fcad15d9747ddac54c29ccbac74f3d109a3d0c99e0f8a6e23da72229cc9f7a3a45953f0286d9f09f9c79b38e8eab2a53508f253250a8b63843d61110365714c4b32d4eb15f67895487cc9ec94aa9baef2e6194acced12d
(lc 102 0x1199e0f 0x2211cad960636c8f4473d775a7a2512ed8313ba59ec360ad4112b37496cbd2895867eb11e85087f7ad1d4c42621ec153fcc7cecbc0331658445791766eef11e55466063a6701fb1e6df3be554a25226d9ee22cb8b034f6144236a61448874cd0d8cc0f1ebbcb9511687ca61702e08ab4af23eed65f48a7a25312e9474ee3c76b5198774729857bb4e3e72b6708e97a2e3b42e9d23e1dd8bb4af2640844e26be2284351579c2e9da2033fce03b3b34174ef10688812d
(pair 147 0x11959cd 0x253f54c01950cf094ef863d0cf15313565860d535a1ea74191e8769cf7c5b0f88e8fc5b7ba2006c30b87a1d6161c1bf68856b465c88971165f0f1d213be7a215e5a097cf4427061689d4c0d84f086b460c83112de30884474a229befad176134bc1f9ca22279e0cb78873eca9c4d8b52843cea4540be19d29937277ce5c53fd056f24a1702896a4a7442582f9c2842a3b5de0ed1f2b0530bd8e917cfd63cef11e75a3e3bd48779a92d4eb4110d54ccf47c752a77897878b1 0x1159e4d 0x12c1cfa20b8525f914c02f9dcecb29d11ce22043d8a9de07888ec58948f7594f96b628cdc970e792f442e39f3bc48b0d9a80471db8b07bc6c322dec6e882a3b76f90c5ce00f945e3d6cc83a2d612b4f44dd6688ef895a3ddd7cb120c2d8aeb285fa62570f2c2583b4e65bdf1cdb03d4f35c7865dae3ce2ea6acbc7b7f03613f1e84215b1116e185a0622c76331902618c96f14bccbc715b0d9686bd16e25b8e6696ccb85c060c7161a108969e516a7b12a7780361b88e2365b8f00caf5e188f4678362c960b852e9)))
(br 141
(lc 43 0x1595d8e 0xe2d2710aa0c0af1e2bdd9681ce84814472d15ae2cdcb8b71ca30622c08bb458281334b71e53932b53aa314f400ecea204a306120095e0151e30ac2ad20f69955448359d474e5dd8a6698f62d5a170c33c240aea579cfcd29067bce2b9687a04cd0115d4ca53508e311d766730d4b2e65d762a52325b5a0849bc6bb65ca94d103d4d65e881225101334e20748579a48e320489c669bb2d28888a3c425c654a4a622eecd7dc61fe053afe347e25a2e0d0e1
(pair 36 0x15995ce 0x32ecd18a6a9334eb47c4d3bc8bf5e543212194d530ae03389deebcb408b371e1166b1d64ef75e5a01b880601d1713bc13d7959d1c74423c487aed9732fc60602a94e8568b2a53623a19e0af1e06ab862235a39e0be6a99e8d4649d0778ace833c79a9907620f56fe01e399e3166b1c9a77bafd20451e238f8969c615ecb94f8873b2f3b441b712581223ec1c15898e02f3a2b875573891d970316510ba7084eb0d10e80e983 0x159998f 0x22e7a1115d170eb4f128b88126275fc6b43a440af23c4c77459dd61a74629a84a8627a1d0053be1d6b8874890f053115c449a0acb66457dd42a671926533d08f101c14071d9532d4f1de2ab65362044d10a880b1520299a4567c301297187465c88d3674203c5ba6e86595a5c4440b12d22863f15574d8684058aca05c322351ec0f35a7f61e938b1085a59bc415e575165c896e11c49d05eaa130b0dc748574e80b183))
(pair 148 0x1999dcc 0x53c70b74c255c3a3cd3bef0d11444b0f2ce845e10db8812758645e1a3a429d9056114ccb8c8af9a5175a2804af8788a651bb2885c30ef00e1e32245d571da5b86e22c813d930cd17a4d160cfac5bf22b3bc3d22e7dfe40f69e47907058b19e130a0c54a795880361321e70f9e8856030aedfca0f587ce1222b2e1326156b8d53083f487a3b44c5787a66b49d02532d037c424715555dd79581a89c68b9ec982beb40519c20429ad0c99b87ce93034e73da2452f 0x159ddcf 0x790753a738c38aa408839ac55db2e10b6eabb2b38b8cc537f204c914590565a7cee3b7de1dc9dfbee24e8e993288f0a050474c77cbe44ea98a0fa20670f8f7e2008b74fc3e441c522900ce8028f716222572964429d52cbc5eb029a8a7fac14d40fca00f59a987148916ca3b0048ab516158a983a23e74c3268a7c64a94c88f43553635a45e0ee47adfcd62b6c479593ac78c557a74cf987c9d0ee5f449d83aa5132e26a11e8748a2beea9844dd6a3b2a36cade4712b7967c0c99c4b3a0d4444a33b861132e32530cf5f1c2158b6a414290a0f02b56271932d))))))
(br 88
(lc 142 0x155d9ce 0x229c476362a33698e236d37b0ab4d1c15f3a2f451986da74e1de20dca2d9198d7e98e3e70d8cda71a13bad146638936880e9a39c5a6337bdbe3d88ea476cb148ef658ec72aa0153e5ad90e328a66012941e9c1013094705fac0204a919a7cb29c8ebb9da87e02bbadf152b145480a0f4c83338d1c46641d32211659ab48a62d14ac423c72db457bd120c640833a6524452130568a44f78d471963b83033e256eb2296ec291db4e88042283d3067692203642202771a5dcc7078ee21153df64552203a6553b823cd1348d4458d5d9d9dc5a45285
(lc 137 0x1159a10 0x7630d91d9917784a449be8da84c8a452d7816d316b094f58ebe82cf9045a573223f86682d78c4ae9634c243d2894c7af9a652590f764a7dfc4fc766431e294ae2abe91c944a11c4a0cdfa3e3ad2aef0bb41e3e91c53be9ec8e649b8cfe8e47d2b5ad064ed846d02bea93af61e2a644b2d3186cb4cae216a5202a90588e530d7df61e0651b376bc0f712cf269ddb40785ebc355312f09db48e8d528f9138c320799c4699ec9642d8439e6d6bccd2262a7b6f42080d3ada5ac22530d6a740794e08545361078a6c22d6a3b23c5a6769a6031f4a8ac8807ed620db65e731a700cacb54d1
(lc 102 0x155560c 0x1891176c73d954a82c895904250b1283911b08eeb11dd7540299c8a538cdaf7a688b6d00b2294e6ee560451d2d3d901a3d928d911ec776d9282d90ac0ad2b2fa1b176561b08856dfd6a368088da73ea0f68062c829684e90069685cfa02dbda1280ed965cc1a3962543cdaa7009777ec12aa9fb4871770d1dfc5fa20d38340912b08b9f804ac8d045b5d7fe950a14ff59600c1aa76d08bf634b39360811b3b
(lc 107 0x119e5cf 0x7132117ed52ae40b4cb685dfb387da76d32117eaf61cab6c53dfa739515a44b586af901e43877aa132ad1470b64a72ec8f4b9f409eabb69f56c1436f7017830cf2d29c54076d8a8df1614a41a3423ca96e089944bd0f75b1586e9db404ff4b585f4392d6119e09b707da052f426ad339fa7e9afa25ac236a092c1e6e590615e3688e6496b40d8936865770dbd2241847c2e5a79c83056db216fe8e42d5b1986f8d102bcb416fa0a1697b060b6d25cd6a111648de9c566887d71fd1f5c4884e65bdc6a0be3be691a46f407538279663f1739501b8776b36f4942c5b512cf1833b
(rc 147 0x1559a0f 0x76bdaeecb8b1987775854ed1629dfae44b07966ab604e757a4596f1f17a73e44e5b45bd8768e41a50a593d8cc69a3916f7d63db4c6c532eebd29be9d6a71b2d80991df7ac36d7e1e0ec9453e97aec8d4e23b0b75b4c6cb7c609a350407acb4d1c3d2969bd84fcb20796a50a34d0fc58ecb65169929a85bb1d64a3e88f3da5d3129b60fe5c58cc35bbcf6eb12841809f507b467dde43e9fa7cb3b49467c5ad84743aeecf929e73df83c36c0a0e2c4fa62f5f495ab2c2b107
(lc 82 0x155d5cc 0xf0aa4e483a6438151ce4ec220ce0bf78aae4283131055a11bd527e8896996db2183ed015a9228ecb3c92e22e47bedd10cc5b03e20cec16b5f5b2b056d14444b4a6fad425f6cd43547c779141a5
(pair 72 0x15999cc 0x98a3fa5a5109c194c6141e99e5b7641515b5f0a96db72c41e98f709bce5e3f04530b53bc4833d7e9c47ab2bb20db7a71a13b4ca7e544135a2fd2d0acb64bf2cb2f8d3b060d96d4db69c1ec108d928b508bf54cd3c2fa5969849a9670811f2e34efd2dd109a38658b60a0e898f0cc0e32d48a5 0x1599a4f 0x668b1c93f6bcf20f1f5a8824ec781e6a04fac36d7e1e758c96c720319be8b26aa75a0fa5516b3d3fc199edde1aa99ce9a770642a338bdcf0df15e7d31f1980f8acaf9f88a6eb468d4af16ce4d6880f357d2d6d0547716b685e99caa0f4cd303c39a79a94df472eb351de0796f115aa67596cb4f78c6991da8a45a13d90789a8d0b5eff416bd88f7a168cdf4f452b6141981e578fb83d1d0600d1ccfea2028aeb66e32836a942714b4d9f14827c545af09f8edc7f40fbb)))))))
(lc 116 0x80 0x0
(pair 101 0x1159a4f 0x34ce39634fecae32e58628f71af6ac18e331aa15cc911f77bba69035c4443baa8c917cfa783b8c4ee29a6f35415b2f3941e45112b83dd2d6f49d0b6a44565ea2b66f403c674d6ee8d4578316c768aca41b75af108aec72a911cc1d3c758576ea74462d9054898a750716ca376f42b3f1a8e5ea0c1e82dee92b471bd56e9221d94b134864192beb42ee98ee47fbd22834bc19ad418726463d7ba698c9a464af7b1af6106b7c60a55be7de88908522e17d 0x1559a0c 0x12a59f441d15e852d897cb643e8320c2d2cc7059a4c60c29d9baa202cf64c8bc772ef1dd29112c45c72583e2c29c1f0445e0f1ddec6aad46a51b06bba83d206915be27949b6c0b8a02e282e3e1141dd785e0a9d8442fdf1af8f93aa206fa32f26d245dd14c01be93e29c38a78f2aee201d159f6bc8a578d228e0a9d51727ba83155cf46806038ef11455ae7956341a7a452d91575519d220e8b7528c2835145e97dcb))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g6 : ClosedState 218 (0x5080010000000000000000000000,0x2000000000000000000000087c02202dc0000000000000000000000) :=
(br 116
(lc 131 0x1199dce 0x55ca0b8e7b8161c4a05878a05275d703466575cebc39d7022545c345067e86709c61c04692b4dd947ee5f344d2caeb9280841d2eb9680c3d1b58a676c38c35a3221ebb4ccbc62804140aa6768f62b7923c880c3d186287958ee7b2a85299acaaf20a7b87a2d4169b
(lc 125 0x1159a0c 0x35431abd8d82a86cbbacd844287bf27563bef361af92a0ac425eaeb26cea950e147512f12b951c66e0a029eb52341e93f6cdf5cf2268d8f24e873c8292c90783b9e9281487bd928db51764b163dbc928d82f5220e104ae4423a1e57a32ec5619f2b85597e768c1eeb08e9da33ec6da78130457472192a122f2ec54f6649432ed3bd695a7db6fa2e570bb8795c64883304fb2bbb4eb19ad6202bcd188f5b3a0f92024845b167b32ebcdc5
(br 123
(lc 145 0x155558c 0xce574f481e6a13c51a5ec94226a63e536118a057a9114eaa6c23162c075514e2ad8c2229402c31a8aebcb2434dd5c4d4ae91ab4e545a6c26d085c462a1821319271655523e5a47b616994c23c62d1
(pair 142 0x195968d 0xd320a9c2449c3a45a3374d37970a9a62a8ea7dbe0f812864a79cb61304434956e932e4a445547259d3cf4fd4d335208889a4b11a96de45392f5220a92aefd68853f5534dd69da032ea8a490e79752a474c5beabcea6377151aa5e31401845774dd42a5eb8e138a896f9c2efd795614d925fb44fdbd10e440a6b580263246b12bc9896ca91eb 0x15599d0 0x11826daafb01d2f501c59e48938f32e47485743e33c5d310d04fbe4947c7b9ff5087cf78f7b9e0fb1cc69c628ed4a9d4eb37c49bbe2499f9507dd748a73dca827b1f33fac56b1d6c46b1c61c57ae9127ac55b05b2535f2eb07057c895aeabae3890ddaa229c9ea2a3ddd5ae2cdc039258f92522e0497bf2ec507f4dd4f7f08088a265ad63ada9acf26beab6698d4935abd22e2d6b2f7af4bae759d7b9f95c6a2b984fa2723a6613e94e4c524b12af619795c828628eb10d087a2bf6f5cbbc1131d4ea3d8b158a12d6b894c058c99b))
(pair 126 0x155e1cc 0xeb518426326a81eec6b4da50842ecad0c9098a0c4864aee2bf7abac7d311d7aa418a26439b5304892c7daccbbf412a37eb8bb7a839109bea245651af4ae156129ce8b4a301fd31a60f82f16b9e2995c536176ce9a77a4629247bd315049fa4f8074faa6d8f9 0x155da4f 0x51a8a5063f2f25a610c94109cda55ef9759e5a40784a84220f53920b524aa1dac4708fd5760f75822a28492d66e6b1ac37e78b4c29ddcc7879b8a491569925d79b13683928aa3eb1ac54e22afda29b4390f461ae5c6793370178a4a4525e2fd177462192fd078a7a13ae2736a61ae8c6b92299af1f1a485a7271e6990ed62a4408af545f71daf9aa188ce07aaf11c5a4d695266e10c38b42d0de90129f9177dd59787125a9ae6e13787922ee8d4443241ea6d3169cd326facbb2db1cf39a62d4dc68050e4b058f9087c141904064bf41e3f4e3258cda9e5))))
(br 123
(lc 135 0x15999cb 0x334949ccd251265c20078bb2cb9a33548a89334d40fc314229f5da5536fbc23ca291294d9268bdb16160f56cad529b059f7b342407b101f0591a6b0583c98a577162cdbe6bed25945aee28272e19200c6a2cb7c2d03b0e9185ee280603941396c37e1c35ef6ca2b8fb9b14615d0130868fa62025a175af8f7f39ec689b6b15b29e73ea35efb7ae1581f072f7da8d7b8eb6415ed01f71877b071c40f0187ca184f6c96cb39629113
(br 142
(lc 145 0x15195c8 0xbb80e384a474d2b4459ca9e41eab8871708d2726b44a6562488a351c53435b
(pair 140 0x115d58b 0x4353e59ac2984cac278c3584da853f21ddc1a56a7cb17739e7ee3161e63fb1c12fbea723a99964d35dddf62395ea3d80192cb83cfc133922a6cbbe5c1e24123bec57ab1 0x15999d0 0x1aa6e5169d36450e61fb0d3f9c2529e5a1d15369a2f6280fc475f14cb4a47ea01f21e58e4452d52a45109a4ea948e9a54215e88e9aebfca6ce22293149200e2914afbc26138934a8938f35cb01a4d2be688011583444582d245ce9827e9924174d1686ba6a775023edc7a605e0b8b5361c1dfe73ef4d02645d7f0ff229c929a93c6b561e29ea9572c279eda90f5dd4f141f09a17c63cf793c8fd7a4fa950ab4e6dac6b2afe70e52b2e0884170d6af3f3afe27132e09c7ce5bb7ca272794728b5e3106890e9b3513658a672a3c611ce4ebc9ab7eee792b4ff2e34d28268e3db51e72116f12ac4ac1af5393a95cb309c8ac54d89))
(br 126
(pair 137 0x1555d8b 0x23d7a53148d7d4a8f78cd1243d41cc7c8e078c7f571c929c70a64bae4317703c3fbdf2eec229faa529da669a3c87bde0e0b44d6bd9f10cae925734bb81c435392954364eb8842bc1091304b8c879316c3bd3c6d7d22f311ed3a19222f8215cb7d707a250a1cd8860889ccbc4e0f92d310e6d084349c25324d1c7bb 0x155da0d 0x1ad370e264a1edad767690c6b15139b250131336bb253962f701e6b01ebb4d8584abb4d85a1821bbcd857c8569bbb2d8b6592da12c894b264c0894adc902a6bcd79e449284477b1c945851f1fc8296be890d36751dc54d67b2dc94a3a81f8ebb8d6eaf63175c92545d1eb5cd89d509f33448f789e75b23ea92a1dbd5efaa04a89129bb0542d552673fe5ac3891ea3114aecc48e982166c9139482fa894a255b07)
(lc 140 0x11599ce 0x1ae5c9c90f47d1edde286be4f2431489a422e321a4b4d51ce521f74a1a74d28a47c855e534203240153a1c4ed7d79b1d74901b38edeb88b4868d2fa6255ec4cd29332d4df610d51c72fa44cd23ae9211dfe492434394b59a5e537cb4a4db8da44a535dc7b2b0eed8b04268ac5248562e3bec32cd71e25492ba46221e58a5d74a268c4ab5aa5631057ab8e2f90ab8f95f451aece158a5fb4e1a14e62d5d62bc957b1db96f2071290ea8a5c4a61ac9712b16ee88d487220ac9933f7489369f23149cd84eb483aac935bbcb3c84dddd3e09d48f5ee9c6593aeecb8bb92cb5312643266ca27d5e88a9ea007e3e3b9253d4693592f6562891e4798aaaa6884cf2522ef0e26d61a68d3e5b9
(br 134
(pair 131 0x1191549 0x38b08992d14983d8ac9ea7551351eb8166df878a3da7691c4c94930b6d234711355348cfc680f9872ad1cb91 0x159da0d 0x1a4eb0e44d21669cb1ee3dc3887db14436900aee43e969914a414e90ced1e80b7d434e8e38f87792f38b9f954395e0e9349c7547175871529b2751d61c167a79cabd80602e243cf46abb37d70dae746bc8ac19f8d87d229168b2d7ae29ad32e6d03da444c43496583ce6781fa82bcdf32f1aebab4f748ebe4ebcda68988a03a4decf38453427bd83fb7c930f7e7481307faf673482e10c441f5dfa6038b5372e02c8fc9f52a22a4c49d903b5127d6ee9a11d3694b8471f9d9a3cf14d4c22af62bd214b69e71347d8af7ccf187ce349dfaed39a4d435e9bbca6edf0cf71cb839100853771a958a01294bd70d4f725d2cb14f64f7144d07c66b4bae549b671eda5373cf053afd6d09b15d7cb96d1)
(lc 130 0x1599dcc 0x1a9c92aec5d9ed3679c44ac9125652e3d4e05b917763c13c94708954a73064c4a6acb0449cd596fd0b1259695765a2490dd7134109c9689962b44fc8444e94e71e57489282944af344d22669896884dc8bbc76ea75bb8998e3b5de8b5027965966a9f16a6ca2723175c4fefbe86935478af927535a29424a579a269134734a4c44a2850cad5
(pair 124 0x1599a0f 0x3c984c7609f3de6bd407cd5d72e01d5a26121a899d886cb84342031302d67dfb0ecb822132f77f095d20ae988fca65d6a2095d2038ee6a1113e49c7849daa292d4aa1aa3a81f2292470daf6d64fc8eba4d2811d293f2f629aa9db2c0861c8f9658a723c38cdcb25a355d72ae4ed14e07c7ca72103ddceb9c9c4174a49908d6a90f93eef972ee27250f5e77b2d870daf6129108be5feef448d0df13eaa41e9971eb4dee9c13908994e9323c86ee01f2e9229a297ae13af089684b44d3257a4304f2fe61225ece8b75ffce3ea7465e5ca41f045b46d7d59e9c7ba1f5380fa3cf783996e25b9a5394e479efd253f5c71f25ad42265cc7bcd3f4300fd4f74a13f81f59e9d082443f394e84d41e562829b084951de494f26eb84c2175cac59b 0x11599c9 0x3aa0e92aa22f4bbd1522359729f2ea56287df2a202fb729b)))))))
(br 125
(br 137
(lc 145 0x11559c9 0xd384719095da44c79cfa262ea1bb41e092495bf7cad75c8f83c4e8c29715681f4645aee3b03e4a6e9d53
(lc 76 0x11995cc 0x7149b1c1149715933cebc147743e7ea0a4d6162c77491e564ae522ca193d4335acae2192f7a6805d2ebeb9da835a7a2b5d708e6a2dad6423d7917c48d925475d4b8a49c66e29f91b
(lc 72 0x119598c 0x2b20ace0f28c95d6530d997b1f2b06e6e2b494298f4e9583e48944329857825601e2c7d25138b6b42e58fa3de2565fa894a898e23ed6e580fd8f4b04ea7bcad12f9de4a8572e26c9d4cd3b7ee8251bae5701eab9f44c5809d1baf16779b
(pair 65 0x1159949 0x24ef5d71114724da33bee0cf8f867fb85821aef444fa75c87a6ef5d79a2f47a67831603c9b93615167755c220749be89 0x159d611 0x3ce7195df4d35a137c40d8af89895d7429e57d24d4d8574b8ce7a15dc73bd708ba795c177fbe979168994c26b4036265333d3c1286e9e26538d02d339a6369ef21215d4eb57475c94a635a2c14a629b895d961a2e893d9d0f42b8f6dfcab807b9d579becb46a3e55f2981ecb87821ec4a0ded1875c998d682bc39f44d8971931e74d71b18212f43d375a2d3d08b3d7112f0151f07c1a3335f732e2406635b3b240db8c56a3974da9da3759466700a57a326b8c354ca371853e311d0fa347c299240fa34728dc6f61e090e4bd374e8978ef5a0ebeb71c28946d488b65cbaa4767a08d27ea2be7b224759b6f524eb75d0f5e95f3488fa5d2f48fab5c60883463edee92f51a07787bd09b9dd2d689719138c06d1ba575c6ad130bba5c79bd743))))
(lc 157 0x19d9dcf 0x3b4721cdcf636b2490aa645805c46cd608e6b3d3b89c2de93a3f526354fa39ac0afb7beb0562c762cee39b1b11ce4e3fbc28e4f6010a09b9e47c729b99e1c5d1108fe883133f48f1826c6cf40f5c684da98b2e936265e84d3714a6e2c1b79c55c86f6871b584f3716531d91a098edac7684c1f7b218d86b9d41a6c3d2239270b77d70cb63e47535dfabce03937d4c703958b3c88e26c9f75c6aefd428cb029245b6807e5af47775c338124a2c169f8e33741917374f4300a4b9f21a38d84d75911d645c802e4024d8bcd023da0302eb71c22cc3b2e0b5c985921e109b340d026721bfa3dedeb83399743873c88f6de8bb97a413014914d045a272229b89e417a8eb8997b066c15a784e5c5b1
(br 152
(lc 134 0x199a1cd 0x6e8f1e437693611767934af8f95ae2a44c2a1b357582603fb843a8293cdbef34a307ab3dd4bb8d89827465709e13c9af2549b03fd407aee4a378f9db8f35d2752f5071606f1f38f9c1b3aa695e081545f680c0e1933adfa13b8f53ef3d951ec6c2ec4f3ba4fef8d2e75ddc47dfdfa7cf5d4e2bba4ca9e454946f090e8b2521c2e6851baa51da68cd2d2689547e72a4dc6e091
(pair 126 0x11555c9 0x22d78ce7138c3f154989be5cc4013d0a464836bb1e9d63d920dbac9c4a3179a37e9244fd7c7a833c97a538a09d5c50e4f2c03c5afb1dc292aec21dda0f3efa85eba9 0x1199a0d 0x34f5a6ccb4313777a51ed364a0948f77f5a6d369f2349a2988e9be5ef3ac7594c26767b25273488d49c3d6f3c7a93621fc89116d92bae540221efb6aa42592edb20ac3bac353d21f03d8549f62b64b51f046084c29d7f1d77d43e63f7149a48f646a07a4d66b4ef4f87db202549c4721f8ac381e3ef83c8e77f23db2c69cb1af49c94a11facf6499f7abe19d1acb97f4a4fd428535a146d48e7a234b447275244472188b4897ee93ea0412d0a8f917114c17acdc27e3ae13c7c7df969297a863d291c083bd2b1f7ee911a26471d71b87ae4f3609c482a0b0fe3415474dda609362b4883c07cee298143f205152afa41315eb94c2a13c5f251ae909fae8f7b1b))
(br 107
(pair 138 0x155998b 0xd60371a31773ae76f66b223d89f9d7e47165f9c4da5fb93821e3c4ff7bf1791ab390d0f5131364383c774728d7a3bbd92bf413d1e5893f4fd3693b2cbd13b2fb73409e590ecb4d9da4307d18d789ba3271ad9b96edad028adec1 0x1599dd0 0x3d757b3a9dc3b83fd61c4ee7b36413ad9613ea3de26d5fd97179e9d9963e95fd09e4b43bb2c1f2a3ae76a328d962b51a7d5dc1a7a944cbd18f4a2b9704acbd28e6c933b865a542a35ebdf335844351b09b59a8365fa447e89b0876eb7b08a50ed969b835a35ebb22f3b20bb546ebb2fdf20968c73d73d65827d0fd7fd2ae25ebe128e080f8f5d755d977a1a14a321e11a5ae27a4d15872217546fd2d418ebe5f591586d3d2b8cef3935177be32c3bb93d07c4c3ad3e357665a1ff53a831750c24eefae08ff795787eb8ea5779e95d71a4479bd0990ccbfd1ef6e10f48b81f1f4ac8b90ce4f5af996054ae6d22e3260adeb2e2e21dc4eecbcb7ce36c1c10134dd3e35dacbcd6b)
(pair 167 0x115da12 0x45362153f3dfc49b274b77752b36c962c35bbc659addec49222561393757fa85104cbf8895f7e4ddcf7895b78e1c95a6dd4ef1b0043899f8c889b254c39e335cd31c928de30146cf7d1c1047eb6403e48d893b03644719172392f53597e69d53a0dddc0502ade302d1c10572385ac6b356d853e1dc9df68768b0dba8432492053a8d531da0302e384059226ec0a4d9374717824c588a3928562f38ea3b0a2ebacd98426ec6fee0a72404286ccd76a8dac31750a1b4d9859ad75ae277 0x155e212 0x18e363b04ec965a56d82294ece608766a7135bb868e734ac271dd9a20c9c5b960ecef24283b9ef4d21e923b6d95875a9f105106949c77eb64eb8573922c4eb226366c594dbea8c8d114371f2029100c0bf5695ac829172bd21e2b4880b945e683e81ed0445763f9dd362d4dc20a3872acb1354694ac75e35dd46148d9b82d638910d48b924a989b92241102e386ec0d8aa9a2c9b11b37164dd92c916b2171f82794d9371663f9e54c79b3a9f79ca848d813889d8d9e58f950a864d8ebeb646d354d8ed642a3984c24ff2d2ce2d2cef2ea57c6c7195f3802cd052265c10140bad978535ac1f)))))
(br 126
(lc 131 0x195560c 0x3b5fa46a392d1977d30cf89e9c972c3ef6394eee349b07b1b644c6b594a295dac85ad61ecf7b22626f46969fae518f7e428decac9b65363ec9eb397262ed9f468cbc6d9299a6521694feb2e8c0aa9fc8a528572ecd109d506d41a39b1165856415111bbe9822a73e93706ee1f4eb83ea70884cb73429f2e0fb2f4256cc5
(lc 133 0x155da11 0x36e484c15614dc90983d0705db12053db1c2debc31cf60b1ba6ebc25ec38a3b2d65309884d334fae3952a884eddbfd4f3c475ea166e5c7bc5728e757aaa14435bfb099787531ac6bc2ed9baec1c882b886276c05b2007aa9ecb8838a89a51619bb5913b47e95d561d364da8c0c9930273a7be21c5bc612a336fcee6807c3b2e15cb536c2846d3e94a6d4c3df30e6ce8aa07e5d3663fc2874e29da876580e0f11e6c22750701e9b8adb5321cf76da2e9b1
(pair 129 0x119560d 0x12506131a706c3f73accb956d892d8fb8ae1513976114457cb8170e9831f36a3e6e4af5454c51530532e369f548870d99d0a4c25792a2494ea8a9a8cb629c4a22721c194483068276d0d4f3685bfd16e1e13054c3ef4f25ea7515c51150d0641b3f43dd6a707b32601c4c09c53dc0e45d34de9e451563aee070daf751add384183a2e984d2b1 0x1599e4c 0x319249926da43db02afbfbcd3a244249b758d754ea6b079283bb0c71acaa39134cd704e30969c1a8c09931175d0d29d675e6c7b81c438552b222f89c12c5ee3ee84eb95ab36261558a4fac0f2924a8c2410c4e9fae025080c99312726acddd98e0a0efbea9ea7aa0aef7a8c25d68e2ef1c0fc45d829049f045f6ee13241e02aed1cbb0975be8bba3056d521f6ee3dc48fa8241e309135e883178eeebd1cdc553)))
(br 124
(br 129
(pair 62 0x155598a 0x49b4b28f5c5e7a7cbbc135135bb958f38acd7285107f148f4983d381a5686a0f32a5a354d20706f920a0c827d9263e6a21654b4407895 0x199ddd1 0x2639a220c4c548a722b4e0ada30d17d0ab0871a3669f72f178874d899f636080e55ca0f782a60212c976a0ecf24bada44bb666c5115f7d0c95aa6f52885741a9958a6454a734f26414901012c3b7542a2b69e5083572ec3148320f2925060e131270c52aa0c26d7efa18e29be518bc1eabb4c05e4aa8a456bee336c261509c5cba18aa8bd407fcbf8ef2ada00c1396921bed3cbb8a9cfe3f0a9de0ac54d83d3924930615c99c936479a9c8d48f718ad972b949209e5c75fc4bb862a5425230c51504ce402724ee279d274e536d1db45f48a02717935a6f345474f228ad39e5f608712e83f8363db632e47b8f2b94500f5571b2f9438d3ea74314aa59d)
(lc 137 0x15999cd 0x35a27113899244227970d68968aa2426e3362f4fb0e3b0ec430edb7d81fd46699c249c826a922f5abef44824226a9524a8813b39448227d4930fe2515d56e10a8ad2a24f39542e13ae48672b4492642adc2860ad4812ffe52c2252be70884a1a337005fa8514fa610f57da9df4ad524888071512550b463eead1028ac7d2b7b0e155b7a67d2a9b3bf207bc6346a2b884672a523dcdd1954aabbf85460296a080a7b2d01f5c83470e55568d467a375ca9113733ed784f55796a1aa57914f9776d52a5dd54562aa68b9
(pair 133 0x1959a0f 0x1d7c675e5cad0a0092c3887a2eb73d1c75f511dd7973aca61674759aa99ac040256f469a6ca7a9c2bd9703f3677a302f58057dc69103ded13108919f53d37068cf38299712c37b0fa433e54d602b5b4cd324f9d9a571e250a92e9bad1c79ed367c151df1d3c8776feb91454d462b546d6fd7215bd6a28dc81dcad3c4dd18734f7e91878210e93972a9b1259c170e90d6ef3908924e44a0769918265ce7a212b1f81c8a995086472a142a3d4d86bcab3e15531212acecbf51d53a0e170a1aa368da766b14cf66b2b0454d25da2ab569870045765db7c888767e1ea137e772c27ea9d3c990e75a3a7427de7bacd6aa9 0x15999cc 0xa7cdf6cd609eb1ad040253e9212729da49e539f6cf908a7f6ab9053d529e4e6d4c07a9bd5223dbcf26a7d64d8acd63d829afac9303f769267586a8b59d77b7346d475f8887470851f2827bac395a20d5a4f1a8e1e8add5ef4f59a5d7348a7b1e07d4fa49f0e5391f29e87221e9969c578bddc89813a8d26a951d709f190fca428e41b8d3a51e51088c9f5892132615c1b6af92136a12866caa476d87a0d5688c93ac3851ac24daeb887070a09c8b6c9b4389a32a884a98f883e35191296b2a906db070b466e290913a1c29fa369f944c2b01698cbd52a09d4f270e5345ca5)))
(rc 129 0x1599a4a 0xaa41a1a5491cf91d644862a98156b716994a538bf4928776d5f234c8b49a603169afdfce2d3a79da87799316890e5255a780845a5550c2a4ad32f74f904a55ac7ad34d8a7262c1
(pair 114 0x15999cc 0x39f38e524522a83a279cbb85ac5571834a1caec11db442414a306e895014fb470c53b59a125e9dabd738d6092b97821543b0c9419d49b93b89c46d4eaec185ddac97282e1a3a4273515906839461ed32ec306290425c4054353c3a0cd2db32f1c3242a5d7117729e708edf393482ed8b97a241a08142159e416480265ea60914ac16884b1 0x1599dce 0x1229b0a18946b2509a31c7f54605c846d9d44d67182060ca31fbda837bb507a0309a341029464a1ae4b9ca897258321cd61777bb1eb60b761b5464ab654b5868e907dd23ebb4a425cd10173ebdc6d4af23de48947bb90304a2532b15a942b1002bf4b406dae34748b60a6b0961923094a19e6486d2a2dd306a8e3049705afa27949e76b0db8bdce22d38ca94b0a507be3efa13d571589f0dd38f735716b9206f0985094a1c5)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g7 : ClosedState 218 (0x4005080100000000000000000000000,0x2000000000000000000000000002202000000000000000000000000) :=
(lc 95 0x1559dcb 0x8b049365366112b0a57437b0c25edc9b70ecc9fa1243f4d93b6e8eec01e6486a5460b3cbc9c4a2c6e9093a188b9c530c430768cad6621ca10c1aad66108bb772bbafa30555766417de5dd1218683fb4661875040b907581dbbed778717964587312721bc8b5d90ebb73fb46568a55b05fa2965c650865162302863ec6516cd00bb48d49cc8f9
(lc 90 0x11d9a0b 0x1cfb2f0698eaba91c83441bf7cd570864e25ccbdaa761d7b5f1c737994c0cebc53798181621b993c36cccb05bc80346833cc17203316490c2185a8c8b249c9243ab5aa66dc074ef2b996c5203f3e6c455dde29bcbcca82ac755c9218e954e61b10d6d576601686a614c2dc8bdf25bf37b6d
(br 133
(pair 85 0x11551ca 0xea8475c345a33118bae5235941df9402d4caf48ca33aaed27facb1236d9639f215ddbfa8ef558fd099b497b318b 0x1599a0f 0x1fa520cab43645defe83394fef9f68d48bab1b419273bc279f7a95126246ae61c79b2e038755b9875c69d6ed1d2345bcd4855f5e02fac6b199a0d420e4a99c8d0b29adfd22311885a6c822262e516312a751ccdb2eab7322cabf9a91cc1a45e68ea56ebd5761c1fda310f86327ea8c873e89edbc34223a1b4e6454705c81d66ae936538651b18b08d4ba0a6bb48c5b756549844063643a919a82da63fbe60419ca7d0aa3bddec4bbc565d844067d73c9c03dbeb055343a310e91074640f284fc2205a918fdea3eacf860ea8d8c593a2aff7ea9d607ce49249da324a092675fa49aa189b40854ed41024f7be60060f50dc589b49d1aac4e580b0111a2ce6195de8b524597b7)
(lc 85 0x115a1ce 0xa0faaaa11b656b3a30aeee14a0cfb45aff3dc2e02c3ca30c0ab45df2cfda3ea22160ee282cc84dc95dd585d317b1ec6dd42cbbdb8cadbb5058ab27a6d74c3316dd661870f5e85c07293997a9365db1f0d943beab796a62cc6d2b321560324c94b6c36db9ceec21f1d9532aaebc523157f6b3035b655d7833772efec4ee61db0c2cf2c2eb527fa246df362913e29964527b68eaba36ad8b64fc3310fd6d0da0be7f0e6c0bea737b8b
(br 89
(pair 126 0x1155588 0x1d50f90827f555ca5f475bceae1d623cdfac4eb0588a8407cd77d4f37b6d 0x15599ce 0x31dce8f0da8bd6ccaa3adcb0c6279136c31c3c53ef2fa85883147b0d62b5f54eb03a63cab31eccaac505913acb3322afe5f26f372ccbbb4a376bd904b7d9ab3d9863239628361632c4f3647d0f191fb4756eeb43f467af619d7b0d35096659a1eeb2a5bebbbe9fa0222dab6a6337b577653747b2264635ddcc019f7ad144bb74fa26b29108813273bb0837baa88f595a1d11075f62966650e86dcbc9a8f0880dd9bbda5603aad47955de2822cffaccb5230761b194563a6d81eb230235375e29d72b1f6bbb7f05edd009199b3bd644e620cec1d5df2e583e8bf8ba9c03a37dbae21148cf46563a8bf0891ff7d61495ba9cf2ea8eb9d8abd1baf14014262317dcb3ae22231db2c426d6df5eb5bf3)
(br 129
(pair 69 0x151960d 0x26cd7b2f50da624eb6ad0ec6db5fd482b6237a9861a058aea7f5dbd56906820bfd53106a32f5067eaeed54657f6c51af5ccbdedcbc53ffa399af6db10ba170ec1a5c13868c31de536fa89d74caea3b5ddcc0c0db7a4e1a6186d95cc7d315b83e636f2aacebad1863623f2938ca57aedcdc83eadbee07c37861b707f6c49b687d2e82f87b7cdf58b 0x159da4f 0x2b02e3a0fbedd1b06733be6a22dd5af0683e14b9a093de84e41bdcd7f42a8b228ec3b4589ea208495b322d07762b334278752e0af29bea3497fd0ef8976a4583e1498a5c539a4f7be7da150399b2baef0c9b155de50ab1f13d98902c672cfcc2705a0b945fe9956619a5d8b6673e3bcae4bd59904e4af9818274af86653b124ef982b738eb1a328c1dca0ed579795a7d49fe906412a35fb2b89051d994e52db9bb46dd0f33f7ad42eaae8bd2e1cfbd4696f360fcc048346df775a6d76bb8ad9956b315621740c7ed188327a3e09574d9493e5721893627a2b6f58bdd)
(br 121
(pair 79 0x1161a0f 0x35aa63aa854bb03465df5cecdb11f52ea75d7a75c29dd14fbfaec9d74a32223b6cfb2bd4ec7531a335aa568b1b7771f72acadb278545dca459de7db351777520c48e195444ac625341e511c4f7ddb7d4efac013b759cd16b60178fbdb1d26bb6524f74028b73351b 0x1159dcf 0x3ad1c470da08598eeb5d817e7b9027754729858baeb88dcbadbfc23056eb39222ebeb749c3af917be06974ed224e2fe2e21ed5b613a1e1139c062bf770ac74c32982c37acc3657dc6eaef5c625da373cf8a372ea11db64eea574e25dd61b415b1746a22ef735ba1197516060d46010bdab809d95a2c1d25cbb8351611a686b90e5ebc3a4e0beb03b1783b578a445d3744474117511959c91702c8ba977ac0b10c5677add30d55c83b0b2cef507d6faa4228a598e40ca4ab81e4472528bdda3374dd5b1d847a2d554ace28b339e8dab9460f1bbd0b3872cc1e365b0a3c34eadc5801a39d8c31b5d80e1dc8173)
(pair 93 0x159da0e 0x7e9367b8b22d66311dbd8909d1b7b7513b660b5df5862ea447522a4115d31297b5dace288bdb76a08035d31298b36a659b74b3122eb740c2b1ad6b75882b59b0faea49b598adba6eb530d662ac12b1049e6e1c530ed861b77fa1dbaf0d57657c22b7d9a821d32acc9d61bd86938c566ca4f0cbf0e6ca62c0b90bd2759c50c37b59c3873c0c03dd112cd8ecac34dc18ae48a7b8b73 0x1999e11 0x27397d8c487ea177b5edf609eea7643954cca2b2a15d58534d45908a78fc1b7ed26b9e67cca2c238d7a3cabbdf2a993a90b31213efbb1f216572bba2e082aeb53485c81b98adb31590604a0ded4c82e5751622faebd315214d177a22d8e0db413d57a9c773b5598636b37511665d70d8e50f0dd6dd8153b758ca09386477c5cd8277257fa450d8376615452b3a8ec1db9ed7b4588af60e90c5a91a9d73b558ba36390dd980df5c4dd99a57fa441246cdba81aeb09413b10e4e27a2d48eb723afac5b6ee93659f513c870e986b36dc9e2ea09360aff4ec3d8d9773b7be1a2eeee6a3aeb277229e4f1b4c49db72ee3b1dceb8db6f76eaa630d2649989df360cfebdc5810b))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g8 : ClosedState 218 (0x5080200000000000000000000000,0x2000000000000000000000087c02202dd0000000000000000000000) :=
(br 124
(br 84
(pair 67 0x155998c 0x22724e32939ceebca9849418a22eba6e9424b4a3f41cb348776983eebe4a94f2e0471c8410f56ea51212c3c8792c3f11790a5ebe0c511f19e2229f5c1c821d8a8eee74858cacd1d2e81 0x159e20f 0x1d629fd90f444b152b31c0e9b438824b89f03e2f24a55336f2f543193c15dba9be0f21dd60b4ae718c410795048aa5082c6942de517978a34c04b395c35d7845e070b65ece068f62f0421dc83db3cd8d39b7dc5a72cea239ce79ebaf7b8d03a0e4b05ed622a6f168602e09a6478861c21ea1216f3e28064b3d017d5974ba8ae8d7210571f2582c03f2bdd60b8a011d6260f3bb3807cf174031719e0142970ad16dd2137a24b9474997397582e2b69041bba05a89455aa602caf7404abfa3a22ee882564bc5e34ee9376d9bfd79e78908be70b299e911162bae8a6861245218268b4dc1e88eeb98d7b1aedd0922e87ace7a22f51676b958967aba94e31e806bad7d7)
(lc 80 0x195ddcf 0x4d3ca99971ca6d10575596078e8cbc5e244deaa9ccb92fb60b04c54332d14a639268ae1a22a6b8eb413548ae135603e608261cf724375a6e4eea0164ec6731556f23cd1493a926eeab2b7d82aafeea7316aa50aa9ba52a91781d17abda5e177b50fae1ebb4098bd74a2f2866690c0af17d3c3dc7d34a23d5d82067d3c351ef9752ed39ec4c31fe44d44a917aacf25d55a73ad5556f6e5b7486353090c66d5309eb1a883a49c36c3d5721a47556369ac4d04ac1adef909aa69d79563adb57157f653551af7347c89a55b28a6f2728354ac55b9a202d8f632adc807bb9af373b0aef20b4dfed28633db74495782318ae71ae956dadd721cbeca304d69a099cb684e72bbe6291
(rc 86 0x15959cf 0x1aec69345d720a1893549314bfc436d2490cda3690e6f886822b84d86d3839b6ac6b88a49b528e9049d29d4c6d739bb97a205917da8287e700d8a86ebf5e22e9c823a39d308729aafc9a6e537225594e74ab32fda868807456b089ae95a7d75d3f451530876bfd25aa0244112185c53d0cb398755d17e89ba51dc1d4192eb86b43251760bae72163cb2d370a8b1da151725d739022eaabca2c0b92eb9c814e507f66c2ec5f44f4827226d29050c7345ce1e88bf567391fb96d2730409045735c472e864c14de50c453b549d118a12a6d4d162ac6b9eba9
(lc 148 0x11595cb 0xf23d7bda632e3a1be0e0bcba3c9e8aa98b8531d85f570a854b38af9cc70f3495a87d11a7af82f2397219568b0f7487a1322433ef29f691555b4fcecd8ddd0bab38a83f50d
(pair 71 0x1599d8d 0x63e3b4e855d4cbf2e1442fcb94c586729ad2ada5772ca62cecb828a676acdb1382b978a842199c9dcbe918f79eae4247c8529a5d72269a431d5ce90fc95652ba3cf572122164d995573a9302ca61ee690d08cbd5c848a5 0x1599e0d 0x7d84fda7579c3a8455c92ade62d13c911f7bee4c934ed101bd4542be722e3914d2ac55a965d0af734cbace6d82c0b8bd5740b117ba3d2f5da05acf3d087e4e46f55585ee86c98147acb91774ba1af3b0f4178abc7d342b5c2b84dc5ddb3cdd2282c3aac2d970dd224c744b951e88bf2e17829c5fd43aba850c2a18c160ec9a126e44aaf29bd10464c227777f2e55452926f443d424eb2e8d22140a8589c8996888b651d698ab18ca42771095f3c3c930a61a53d709c1646d5c88559a520173be70bc09c5eba87a85355a4c4434a42a3dfaa126e344985a2a1eea5)))))
(br 125
(lc 129 0x19999cf 0x14aef3a49ec9b482abb27c2ba4877839ca295a9d4503c3f631b5da862ecf43d6ec91171c15a5ae9588d729497eb8b49c869160ec5615ceb12b40c43c5976ba26c54ac0dc5b749ac494adb24a77ec621537141581d589801b8d265649853f4862198c5e0198a527ad11780915a40e958bf62c1171d2c76c42503f1c4f2be23f41a260576294d2e40c4331ed5d1d1a7a8925bf8e4b1daad8829da5ece89d2742e56a58b62455d6303b534f64c28ab0509f8b2bb143126924da493eaba3490819480387a6f895845e2c4bf4a42c1
(lc 107 0x199a210 0xb3a1891ed885158130eb680a44961356b1027fa7ebbd67bdeea36824dbd64c43759ec26c482560251cf614566d018d92cf4ec209163a867a1772727c94109e9b62c7b36f579131b47588ad41273c9e456b4ec821379754b0135d269e80693b9156d1b0304521638e26852ec58ba36266c219c85116b0862c124700d290c9b8236099ae82d60ea7b3716bb3aa6c6f1c0301e2cd6f60f71c072190f525b10974e8ef1c8a8b09855adec1b15274048a962fab6f1
(br 152
(pair 148 0xd15988 0x1d615dd2189037c4fb889ef18454a36454ebedad16ba1d4cc876a1412a3df763758b11797d5b1 0x1599a4f 0xae33cd50dd73ae43527a3deeb1524c56ce22a4d8ccb87bc36c643f208a758c9c1e1e576c645d76a9b1264dd72ae0d05e47aa6891374b150501517638b04a473d0a0493a2eec89364da38eb55a98a83b80f2df533d0a1df16c60573d63067779da6d0fc916458aa6f1c77c408d5d1a130a04c9dba5325f580312133c92b8999d87a2542fd718beac4790d9e8e23b1de444f0293a501589babb1158fc81836ab3589d6b55fd9d4d61421ced158fc9118cd7daa64d8c52f388f5acfbc8b371a261ea6dc43df3078c1d8198cd6e25282ea0efab1cc7e2ab291d4c64e4a9b8d8912a086cd62663976a4d636fef3180b89713ad8a4fc81a939bf58b5d)
(br 137
(lc 139 0x119560b 0x13fd5f7015bb410bbae4fe38842e8f5071cf7c849fbb91e188995a14ec097c76210b10b1677
(lc 75 0x1151586 0x790a158f64e0982c64584886154806525d6b
(lc 163 0x155958c 0x75eed07504e22604f8a4ecfc71485577e2278b8ebeb51659eab45a1c6b22570d69677ec358e9c62c6226ba03cc627eec630c64f29078a5f7d4d6141b09fb50f8241548bad6312ef57b
(pair 67 0x1115d4b 0x239278c1e8aace4d0a3d949d4f67aba24fb09e63908e9ae179771714c56ea7b22cd7f7c601a44d78bc2b1d16b681bf4b39c3d8967c75d4c949e0df5aef11f6eb25ea75c6d07f104c45c404b3e960a7a764585613f9056bb17e1f9d697b1b1 0x11599cf 0x1ec661888ab7c98e2abbbda980f758981495b6d390c3baad776b1776b638cdefec55d3cc4621401f698b885a635b7615752ee2b4f0503bc15305f231219dae262a60482f693dd83c2ef690ced094ae82567ba7887e76c19d3fad8c6ee38dd47c0994f1c67d4d6954f117e24598ca5776cfb889564a57fb08a2d4f83bad45e3924d7f614ea7520853bbefc81e9ac293d8deb8c5c6b413baa646b740f845bb4e4e4936ab46b36ee89dd86e819686d65c0d172e8482910536b5d21b77ae7102b1b17b47))))
(lc 132 0x15599ce 0x71a4dd714d04531b47504ac1d417b22298a4da333196a4fc9da009d8e8db4ddb436e485d8e2c1d06716778a6c600ff3b1d76a6218878e0a66133b00bb690ccca6636be588f26b24c63f486dbc6718194a11761df9630ecd4b388b821dc8a6916c58c41f21b52141d0d835aba77ca2d8bd890035db754ce4bb18b9fd3b091c6bb11f25f1a4e8afb54c0adee1f1df163513cf69372c632f89f4e1163c0d488be36b5d
(rc 102 0x1199a4d 0x108871705ea63309f1018661d4d52a6c726a7642561ab6cad3697c4390ef4a8475019b4b8b6212cb4c4429d3113188d6fbce9366bfb15c5f183d09cd83962e2761c8aee276fd4d89958564b0f66e2c8b711e848240c6c1df19761339036b5d
(lc 70 0x1159948 0xac0d04638340d6b875066e2c082440dd73b2b0db9
(pair 162 0x115a20b 0x1ec7f24a7600f1ddf607cefca58f2c610dde6e2c369ae2d078c1d9b406423a825631069083b3d31334122c4f5 0x159d64e 0x11c286c25f90248dd91656758ee6a114389c1e158c8b7d8662b3ac0f09a45a8563410fb8b1dc97e4561dc33beda85479249791381b0212abbac778d75e6c030da22c47a141a03dd71b259d815c6036b0ac5d9102a6cd71610d8cd69b1593cdc04850d0566e2e2e209595a8b0a45dd9160ac589359bc7012727605871f7853bb19ac6a9b6d81e87e4062178515b1a6c1b3b35cdc253d02aeccc45a498d886c4a0e38c60ec77db03d36866bf3d49f05daef3716962ef333b1dc1da59ac360d8edca0f1916fb45de4250d19f5ca7de5050c4d22d670ee9b45a6d3e2b534fb86aae36242ae246645e41ecdc5b101b121d6a1f6962e6d0850631210e3f0e20913b8509a49211eb699848d9acdb318c76375e6c6d6b8beb8f))))))))
(br 116
(lc 131 0x1559a0b 0x108575d9453134f6c631e9891588743f26531cfaa8d969b7dfabb34eeace690b62b6958ab568231a1ca6569a0614c0475dbb0e9db384a44699694e280b695f10e28e4a7b531949cedf23b6b5c4447b76117187022584b6b897cb4051cc70155867018f51db48732d58063bd56570570302974c7902ab15c5a1255559c51db4438764f79cda05ec15aad4fe398f9402f695ab1
(pair 130 0x15599cf 0x75a6e1555b2f9109fa29ddb69ecd2bba507855845579a5f6aa9a038eda2792fce98118aa61b72e03e537007ce9bf7a9d69b937453d7eb4c2ac7adb8e424bf2d413eac547a155b64f58c5f735c15cd78b5a007d34dac7141b62b18db552bf48a9876d58708b4a59b843b58fbed7db629f62b9ae3acaf2455a9d247ada55a1b5d22545176fd6d2195c65d36b80f0f5b486d589fa92846b1681d25d36249154aa1df6d69a35926aa0fe91f20604e8e9d124d68f94c61b5acc4820f75aa9425a78cd03259b5acc4334ae0fcfb225bea313a9881f7daedb41f146a007a993914adb9b98eb385347b105adacd5db2e4311a2195e1d1c1b9d8a3104c9d82d705629134c0f6b57cf1 0x1159e4c 0x5594e4890575348f402ebf882b6804ebe2797594c34ea8efc88b9dcde9e3408fa7e6aca6865529eac47ba9d85316aaea8ee6e29dd477e5a62badb438a745701caa631da6779941e693bf2eb4ac414fce00f9d0a4cf6da0da97c8a6f631c6db6bdf9d31288f145349698d36d21cb84abbc713c96072103e7ab18b))
(br 126
(lc 111 0x119598c 0x5d8b44862390c17ae154adf68b36156c66ba245ebaef182a9ec86570e15ddf5c9d3a9dcdd35f5e281f8855cd853a2f9d214dc575fa9ed74484bc798b0fc8f9b625e47ce42f36c2bdd98e0b15b61f1c8aedb3bd8c55aa98cacf711cc676a4b6c50c6f736aa98e0b14f66c12ed21c4218ff9cf5b62c91e5ee11f1e2939e746bef31ed8e7235083f521b1
(pair 115 0x159da11 0x110d26d97170a037aae84a5a34a19ccdb69967ecda10aba3da51221f7251a8e5555b692a1e31ce4b719b673e4b92da0e77b81e4b1b49da8665b4c7a1af9687d2db4a1b6481434c6722ad4d47f9e4cb4af7c72d0476322ed2ee4d5892d3a6cb75870369cf8e458dfa0b5ce3bfb4b6c92b4415e4bb4473973e2ed8c9487a66dc71cecba11d62144c703ed775deee403b8e074ac4f63131daedba427404b4843ac5a402da2b9238c31a38e5a4e8ac091e23192a1c7a31cdb2c55b19a50d341ea2e6bb18c6cb431a6e718dae39bb4ac41b7b18c219bea4dbdae89 0x1199a50 0x21cdb15585159c6d21e93a3dd28bc403f3a3d1ec9deaba24026563a120bd471c4e89a8b682944c798f573a9b1ea59d628abf7edb1f275cbb9b4e7e311a6beba2b4f114bc8905b8e27873968e72747136bbd2c7baaf1d8c0ae6f1d282615b5c15e396d7433ca25a6365e472bc791585d47b5b58b902a74245d0515e92f47abb0ad77da2a95bcbaaec4d4475554513a7874bb4d937974a03a1b1cb))
(pair 115 0x1559a50 0x177052d0976203aba226d8c4977720d7da51329acb6eb076c66b072722a69234d884856939f234cdac47122089b48f25dac5d7531d6c5d705776b15365c49cb50c63d1508a98c66d1d62334d793b74fb9a6632273440c0dad7a9ea6a24e26f2b96df1348891c4e00dc76d4c13bd91dc82a6b1394ce48b6c73da9347c8dd03710506e93a5c7126acd80636bcb12a3ad4051d299d70e2c484b7b7441648a618d1bb747b4019365d1d5193730e5609169884a3a0164cab2e24ae005c53a1536b14a3a006a735b6955dc0369b88f52d1288c7ce27485403b17b12abb87dc5ec448247a62158c69a2d7240eb10f49303716b08545c728931d818f5c78c2789dc42a12b6c52b9cb 0x11959cd 0xc44d561562d5d030ada4bbc4ea241ea90a1472f8e638a38f77d58085ebb5b4944c7b899b63e407d76f22af1690974a2bae0656290a02e383a055608e4b1a24c617605ba94c63b36c5c815a50adb40c06c4d44ac925ed12541ca0b14455d25e1295947ab69e457045d123c92ae8a3d5b789af483de312a08dba4522b8bc40a267431d6d56265551bbc5596c4e9e0a6d9c8052f02955a41c4913514bcfb9cb6dd8b67ddb66b8e450728a5e516dcba5627684a88252b8ec543cb)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g9 : ClosedState 218 (0x5080140000000000000000000000,0x2000000000000000000000004002202000000000000000000000000) :=
(lc 127 0x155da0c 0xa605cfacbbd75cbd116f54bae1ae6a9bbd2f5485f6926059d20acc625ea0b985cb1ccebfb996eb9d0cb2ecd02e76f5d7f3021c966262e82cd1044ae7ad907c44ae7e61056fccb32dba856b980f501c07c72a50258e4e8ea0b9b355a01dbc2e5ee8d6533684b8865b9bae15664b14825376b49943
(br 121
(lc 138 0x155960d 0xe77a59e3bfd6e8418eaae766ef1ca063e7516cf41c7c34c7c0cfd121cc2d5ecc353959818d7ee809d672dd2af663ad5c5a17f534710683b7ff678768a2a734fc19f8fd9806cbde775e4dea05c73e40bb98e7061eeaa933b4ede856d
(pair 140 0x155da0f 0x72a4d26bf4a7d398b3269b5e70d02eb8b3b694863244d8265e9106ceb30bff7c7275cb758d6a938c4b47265baece83bb5700b2c62cbe5d66455eb790db7b9d74f18af7cb6f5639d894e672321f44b5759c29884bd4c5b72c7e94e48d73a86e555ebfb946eb8c8eccd51876f755eb79fb20882c482fb25d714a8ce77a1cd291765321df5eec5 0x11999cc 0xeb1e69c720b251af9bbccbea76755dd8fd8e2768c77f6c6e98f106b536d24dbe3d620a380fbab5f394dbc9d19c709fd68a1cc9ec77204b2f1551ac5397bb302b96871b424eff48afa0eff5961d94a2adface19a77a5268adb7a6da2b2c8a6a472ee4eddca7ea08fa9a1eec7feb686f5148d5461d88fed3536e6fe99635928d32f3546d781c9de69afe8cd353b2965de86d50f717acfc8f020f17b168c11ef73b1a7ef766eb5cb1f46503060a50577cbf745dd4a2f68eab98c404a3925511db79ed54cb3983f3a1686b9a536d01932a91a24e43df35a9dfe86bfa731a9ae06f7c85))
(rc 136 0x159da10 0x4dd281b0b530b7467d41a49ba15cb74715f734992ac07638d891b43e99ed4100d6b3286a3531771b3587b8daac08e64eace32d6f59db405bbc482536de23596daab86fe8ab561b3581d18770b7366136f377a0977bca8d0fb91461d21f9530a7c5d4eaab36576f31c1672059c92c1ab1cbcadb100835fb7f1dd2683accbef89e536eb3bdbd3762190b7994d10c7334bca4edec403b1e5735df74509e0763a4b74cd9a582374b6f2e6322ae8dfa65ee88665374d18f96abb3122cd57cb3ade76f04b06499530c5cd6605296080dcc63c4b7ba04f1de06738271ecc82fd04bf407ba62e746f2e7285325925598a185309323684e066b374c405fad5cd98a6197214bcbaa9929c8d8e5e6acc47276b889b30b7b
(lc 120 0x111958a 0x87fa92a6034ebcb4627d6be59061b35c2c4e9affde1de386fcc11e7f4cbbd6e9fa9a557d37405aeb3e69ba3c8159ef506004cf3df9db11d
(pair 119 0x11955cc 0x7f42cef50c094fa4f96e788f85ee894911addfb35f0b60c016eb68ca86bd6ba5cdd9d02c12d397573753a05a0d2426ae370436de84882c6484a4e22d59ae6d0c3cf8bf24d7a0cb7863977a4da1811ac6b47c0d9d9ee8a29ab0a41e6be59accf1ac6b07fca36b9dd1d 0x15999cf 0x55da40f27c4ea6a53e97a7d0d16f1f648d52687e44a07a8d24fa04d6eef50940f433ed50fa13961ac43311b6084e593d6847b6af424c48754fd315bb31064808d2d4939bfa7e98f45525e9f53b9a0dc117ada3a10fed1eee43909a051fa6e76fbcdfd0056fc66c3bb5b46db3de97a4335e08693802bd35cfb9a82268fbfd3ee6a09399a099323c0929fd924fb9b140d9293b741daf24ccd1dbf5f78f26e36e6c53ec1eb7a97a5241105a4ed0c9d3969edfd26f243e9892ebd3b1ccea4c0f90b)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g10 : ClosedState 218 (0x80005080100000000000000000000000,0x2000000000000000000000004002202040000000000000000000000) :=
(br 85
(lc 129 0x15d59ce 0xdb4b85985d361af24e8a196de6209af7a0ade931945ca2b1d2acbdb32ccc89148c76f15c58b6b302e654c5ea90af832f408c482cbc0a6f6f2985
(pair 137 0xd9954c 0x3699acc3626ccc1602ca61c36b30785c230905c366277bd117c4713345b5992cc0ae3b99f50da2f894f5c2b966d4165982da41e3505a939a5 0x15599d3 0x1a5cca52f84d06b994ca6ee6b8175c9b2936a4ceb959cc6d3994c23c4cdaf1064e073aed41388dab687dc4fa4cc7383ba445ab6c4127335a88cdfe261a987116b7a0c1ded5b4a419875af104e461d01b5a2bccc9773dd0ee6d2f5cd56e2369764ceb809ac04dea9873afdb8614c38cd560baad75c9e6c0685f8a52b0b348667b62369495853ea7bc57f13db7949ceee190ca9b6f6ad2120ad1c42f78b7b1f6de0705b88b7b994ddda4322d9ad4da84d3eba14f88ab6aed02eb9b7926363355ae8b6338be3846045af079994ca4198155730cdaf28da520222c099c35c59484f6e1dd9a405de94c94a4ce03cd4079ab5e522683aeb94fbc05818223d2d70e08c840aa8c94eec29810594f6f9))
(br 77
(lc 133 0x15999cf 0x14cc99a7709c1eaa075ae1ce20306e3a2aca6c65d948a62d68230686c2baac76ecd665c6b830e0537286411928ca3a67330e3a839addf58668a0ce9f5d956663fc058cc9c1b14a5f63c6628a6ed1e298c866ed28c60dce3170bf3af3f7b0e24269754d970f7f56d03b0e1906f0c15ef650215c1908c9c1d15cf3582d48720556ad1870e53b797aeb0b1bf68bb31bcfd4ad6506b35348b22d696c6c294d66815b4ba3a841b9089a6b05b5028347bcc4772977d6d7
(pair 137 0x155a191 0x29f067d64b4f750333bde92859660b11ef4b3430e06d4d9a0a174dad7b34b3ad2be31118379a311d64be6b3ea1b2be0e0649c5703f7a194219ad4b84e938f6a64a362b12850b521994a2c6d45cba7b1762c36a62e94c36ab71d170a2b0b63166e4520b63085e7d4c4231bbd731d79f4d7b3c3745916da6233e29eb019595a9d06eb30d3681a9dcd411be2199cc0d8389c6549160da971531ed5718cac142c741d06c661b8ac537d328ac742b0d94d1637fac31f5e7d0c6a673c5e08e1cac8b1b06ecd0ceba3bda2ccdaa629854d6b09516656f 0x1599a0e 0x6435ecc0787eb966cba0ef4052b6181c4a356181f2829985b65321b254b8b64b0408f6bb008efe502b024e552582b616ef57601e04952ed47d29f12ec5d49cca0fb741d4841fdf4a6181dca72670e2d8360fdeb98ca8b7596ccba8c4cc362101949f43e81820194a0c759a57c405ed12a9398e43bd5b6f07473d34e61b8533358f631dd9babb3b9d63df6a3c4a1deadb78f3c79cf0a673a0485f9cd5a5e8675325523633025ad2752731dc285dc6dcb5e181b20dd7bb87251280fb19ad3418c6d7643e2e1c86b379f0cece1fb420a50dd98a6b50958596f))
(br 73
(pair 129 0x11999cf 0x17a5bd3a3a82e62e828ae2d6617b570ac0b1fd9e27d3be63cd1e22c76ecb7a50696a73ca1b7593ab7e613bcc5d0dc1c0ee58297895641a509dabcc2de36abb316cc8917aabb88cacfe61208b710baf52e024f914af22ce8e8e6e2ad82c475f98489b21e1f35c5c6b1ae2e2bcd0a3989cb38a095bc9b2cc1dd60a57d1cc7dc6ccac72bf303 0x155a210 0x1e76d598487401815eb983aa47162ea25758ce450354baecda4adb78e6159ccced316056649516a48a6d2095f139ad9265b16c6e731b5d01c8a87256ded4fbc49b8a502bd7308a6475570b6f7bd15725d3b0672054c5cb32906e529739847efbc2e32eba510e2d59990c8062bd270f7aebb505256622e88ca417710bf0fd2663df7391b0bb0625f88e81ca1cf2e7d15e3ea0c33a5021a82c3debaeebcd3aebd71753984863c44ea5730330b84f119f49b9d9f8e1d68ffa84b81759a0c0bae0ed6a52b1ceadb79e6823daeee4246cd6ba1ac36b313694af8856258aa4932cccc41a555a1cac082b0dd9856338306c0db73412b93595a5d31526d2736f438da8a934ae612a752636626386d772be3170b)
(rc 69 0x155960d 0x129ae560cd74d71d0cdf41d7161a9986690aea69d32cf70593e3eef3f50e93c2e79cda01f1386a75cc12c3535716cea7322d3e97c2bbbbede833117d99a95faf5ccd25c6aa64eb0cc32b9899adb7a3e80a5b6aa6412312ecd2aec30564eb7060503a0da85703cd62dea975c12ea70635fae15a109715e4613d6ef46e22e1a1c9984ae8c3210d521b82466530ac1d1b9b5760d046d0dc2b368b3d49b7a86ab4091b8cfcde8596fed
(pair 129 0x1559dcd 0x30e2c15cc29b56919f43c3eb52d86f2ff990a3cc335e15c588b21cff530edd8a630fcd743ef9ad82b5d61c5f6916f3eb32aac567d41208545ade10fdae51cdb636eb1a9ee30eef9a820d5b0366b2763c32c36aa636d37d45716310685bd 0x1559a0f 0x740b269d15872ba75b681988536959b53b4d4841b21e2e4936bc18eb27768d5d6ed33335e41a3569730b7a29b8b345ef686f5c19a1ca79464562386609ca90c7a3d76948b877327fdb672399d68edb4b9a5049c5b15b5e212a2dcdf4a7f6923beec332829986a468b4111cce358b9588f0559a2cb61b5326fcdb0b02fdcc17769416cf727520b0664e0b1bf5c1994b6717682b50b3ddad4161c61e3e7b8d82b19c1867298236f6a525727e97c0dc28fb94a3ce795b6711b3a8ad6eee3888dabee355b759922ecb9b5af7a1c95c3388dc41a4237ebf996f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g11 : ClosedState 218 (0x100005280000000000000000000000000,0x2000000000000000000000000002002000000000000000000000000) :=
(lc 126 0x1199208 0x39d365dd85bf916e31f965dde179844f3eb9964de9bf577a88af369a8f5c497e85b4c885
(lc 85 0x11d51c8 0x1ae0192dbbae22175088bae0611974f2a214f2b717484cc6dd36bbf089b33ca644869c52de35561ef5c646f
(lc 83 0x159918b 0x2c81e23559419acd56563187aecb65923dc048c65c9274a2332d2303001e1fd9c3a94eb11f2addd7b23af3a146f156bb79e13cf2844289
(lc 80 0x15555cd 0x1644b70f5144e8b74c33364611f55d1a69b230b73f48ddbae9b921c8cf4c5bc9375fa1e5ce991a4ce889b734e6de7d7c71749b798c7b7eb976337991eb8479f32a8ec3b6ebae378db46e52422bcc57bccebae37a6c3235398a5a46037a8d25d73b80e910dfb759cd41d1e36e27e7b9ad381cd714227696c8469208ce424cd96dbd5866dbc25d79b3cc6f14e1de2ab0ed168d743191808e4949d87e411d1bc239bb22c91baf18d9602fd06f2de4ce8c644637ea4f5f0e5
(lc 90 0x155da12 0x516dec91436f15bc05929c9e96fdd5587a8a11d91270e55bc683b62d9698b25782334252bd9b047695c7a020e4bd95bc25b2595baac2df659797748ad32dc664e10bbb9b2f22c8da4fe15ecd8be09ac594a0fb701b05272f103947f35fe457c1125ee3949f2cdeda214fe33c1f3107cd6eabfd028976ef35585ce8418acbc46dd95e6370d46baa4a3ac7c76edcb7bbd90dbf6b2877557365e61688cbe6bbaaff4b4dd3ccf4d7374a27aebd57047baa2d7b26986e76eea484bf534d34d8161e95f6e921ab905a4a387a920b79a5c3d7
(lc 86 0x1599a0f 0x1b075c728f4f325318dc3d1996e9a34f6d04334a12e9edd7425e2bcbcc645b9b6cbf329f0649e9f76f3d4db352ae07dddde2281d8de6db853cbcc646deec96ef32de6eb79ea09e7bc518d24cde616ef9a65bc64f25b8c68445d7ea0cf6cd496ef1e4cc3303992df2e3c6df4c1bf99083d82dbadf1f087390e9bf4470d9476ef2323734c5bf916f778432e9ccb6f96ac72c26e97a465eb76376e45758ec7bd716f0e628dcbac2841b25318e7ae56ba8f50998dbc68c684ccd88bd72f48a476ef24da092c93ae22a9e1b3b80e3ba5db81b253d1df9bc8dc4d06e363ee33074515763dbf50a06f6e82f3228367a946ef5de6ab79a35d0b
(pair 84 0x159da12 0x59f9f36f77877aee19633c919581b8adaf865162e35f1cc5c664728e41172c6668af23b236e561181d2376370cd15b76d0acdbc1698f5740ea88f456234a36e6b778b6436f4a35cd30d8ad95b705c8a78bd678afcd6f8baeb998b25da70dc86ee36d2e6a49ca5dc646715b71dcbe38f30ee1b7236c77738f1a6b2e56f07bce9662eb79178247b7043cfeb7946332de445be6dc74678e9394086479d6f1698d247232f32354b24e8cc10648b188c2575d9195bf6e19a4f5c326319bae116dd6f16f0cf9e08366dcf37bc32f36dc1e3b8f9411baf9c319b648e80e8292eb9e8595d911bbae9977393263bcb299c5c203ddbebf9b6e31d4fb210fbbc52b0ee2c87456458f6e942cdbc6425eeeb7a4884cc6dfae943d610b78f74d676e75e28072b99b 0x159960e 0x6da632194555c68b7bb50674325a05192280b414736853ee4e96f329b628ea5c2058c36629ec900d2226c35b7a11eb90580b256dcdb869e8efcc0b35d253a36ee4164ab314450b3936c97ccf70f5caa5bd945636f415522374f7afe6abfd2cb2b4c823523e641114e993c9e76f1040f7ef699a47ccca6419633776f08bcaf874f4b684db8e5a007bb6d90aebc9b6f38f59db80d21c7e5022e89567b2ca5972214ef93b43de87e5a79db70723e632a1f8e8f4ce100fb745790e474cd5d1)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g12 : ClosedState 218 (0x5080900000000000000000000000,0x2000000000000000000000084002202040000000000000000000000) :=
(lc 137 0x11559cd 0x1cf978ca646e2b873458520d98adf45589c4b89967232da60f1b3a322c640f290ca2ead660ce3b34360349a1254460b668b8208e346d11d686473b2ee68b1ddd388ca2c1b42d5a6c4ee652850c4a295599459d4d6cc2345b993702b98549a7d4112b28e9945b591
(lc 129 0x1999a0f 0xa2cdb7feb0dc4b5a4c39be7142017f5cc178b1cd16135f4370a6d1d32929c81bf51f473fa176f09b1a717bd9c10026bc9db636f2d2e814362c8bcf29a06976ce0fe8748b0e86d01a4e5a0db9b383c473136cc4d19865d05c2ceb57475f865d42fd1203e0ae23684ff573875059b0253b79949424c80d369ae13a6849505b38239977946d5da2cac36a141010a3a861582ae5ad2071f2344d0284fae43e85657e9460deb6cc0d8e73bc7b837955797bde196b4fb668727732ccbd21ca6448010adbcd45d42e676ace2b8b01bd590615cd16246bcda19028613428adf4740505e73890750c7b8a52bec1dd
(pair 133 0x1561dcf 0xf01e669b867ac33fa1915296bc9c014d02fe90c386601c67b79ae9b8dc03fa11b354803c08ccdf1ddafb429398eb88e4233933034461d3204730aaac343b5b763f62c241555fe8c72be2013b331fac35e849af270e4884b2e2bb35c405fa117eb5f0ee613a04a48833c3feb8edf46458471ca42b2a1a49f55f46411b4144604ce4e6de6bc2345937b7b4810db049446661c5208f6f0255ad15b044667b4a308e2da402e60af1398099bb43 0x1599dd1 0x2a936e24dbf6accbda4acc8a45724f8a2c1215abbbb560ba3a4d1349f9436d6e61ef4da0b4958871cf77282a76c32b6b329426ceb77fb16e20d68622e294e21d19c39591655d530c144d84eea1c46ac22e2d6943f6af5ea6f75ab9827ac8b13736f4dc2f4e29e2f15ab8d3dc036cf67542cc9e550b8effa0ba5b660789570c241b36f3b1d7c12ea2c3ad6447eb0c33227eb0c9b87489384b5eed0884b4eeb50db1a36acf0e398094eea5011876b1d99826fe888684d9ddb9a3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g13 : ClosedState 218 (0x5080410000000000000000000000,0x2000000000000000000000001002202940000000000000000000000) :=
(br 127
(pair 81 0x1595a0f 0xcbb4e49d03c65db84a611057cf9c69da87325fb523eef9ef0e3dcc253089cc22368ffcf855e0f4cdb33f833cadb4bcda5607044ef3981e11071ba714c227206b41b29994561b830c8ee4d0d815bf3106578d65b16e2bdc0d2984b51065a329d03962cb6cd60c3206b90b40f3a0074e749d4693f0665a0ccb8182138f0221b97089ccaf1cddc3a50e60395a62ca989104c8d3c7a1f099d5e91165a602148701331061dcf6f9 0x115d98e 0x8dbd0e77aebe3fb3c0db996dd72bc1a274039091a250428cfcde85866e282768687a710b5760c46aedef982ef9c1e5bc81057815e82bc0af6ef81e2cf16bce14378423d6a9fcc28448e384ad2d12ea419a34ae15e5d3204340a4af4b5a19558d5e8362bd7a06083d750a35dd87205d71b1ef410cc1e10a085199aef5d73b8129d06b485358cfac8d05741f990534090673d7214a165ea355a76949c8a7ae75b4de673c43409de68f7aad1234c37fae050d8ca105a7a251badc2308b4c90f7b062832bd39020b328048429c8d30ddd8ca352e1128c8c22de20b0ca7409988702e434ad05864330bbd122f4678729eaa692f5ef3de1e34bd8b07c91)
(lc 134 0x1559a0e 0xe7461959f2234b4a45346940092e10168e085814a34ae60e02bd1b0ecb821cd0e5a0b3366cf4837b469219a3441f386f886605c1bd2083b99b3504a8670d691d21cd910ee454cc06c8e10bd0a44bb9a1639192c91a3d70e6cb2c32cb5570df3bf84a469fce08c3f4d731252b2c0f893e720a6f53394293a8f57fc6f82a33f39d71cccd77ed6902a0fdcd97474e0968b0b98d85e85ed75a8c71a3823ca6b4993bc5
(br 137
(lc 139 0xd5158a 0x10b9092c82dc47a058ee845b04a74621109eb0c9
(lc 129 0x111558b 0x4b0c929c15b424d6909eb8b08cba6e9d2da294028ad672e6945d3a162da346854a615e7219159d0ca9a10e5283395da57a8cb6889ba9b09867451b0f9cb64c1
(pair 125 0x155598d 0x57690d14c267484f5c44e9e5e6363b46a3e0ce8dd287c3c113be6f68c79432407917c38ec05473b84be0f19bd78f647873bdebae19f58c897c2ba6f1a3294883b9983baaf7a3accfaef65ec1ed 0x1159dce 0x1b28846f61c290cf1db59453169286af78ec43a68e14532534d1fafcc0eecfeeb2575c8825732d1529a32988505d7157827b1ed952b9877698299d17209d53169eaf68c72eb2229bae4a73442555db422bd5209ec76d14c3c152d138507895d76be60a9491492994f76908ad19b8874cac5103f6765c4ea1c5b44f321e8c6a399a24a8e5eef854e61ef629e1c768bc39cb97b874c51c38eeae65c5a0f823af4e46a8a482da2934fd47972749df385a2ac3061e0a96c86dbd07b25ca335ece2ea949a54cc6bc0f271b51a5a109afe1056f72e2d8244332146825ca59e4d2a6603c9c888d225a29a1c841cb5e1ee9f732232d3e972e2cb9652d8344092916911e94cc234f093557299d412748db25b44137eaa6b6b286499)))
(lc 142 0x155d9ce 0xd856cb0accddba833d5e628c072d272e36dc9e729cb65c195903fd0b4e5c3de469e5f5a7820a30910ace5e4168efe6768bae5e9cde7460147722d3e679320085b31a02b496c57e60a993cc1b730be60a39a43b89c8bae51610a84eebd309e5647ce05d3bda6665632cb8d348c8cc65d1055cbac8f9c72d271554932cb830f0226437e47dcd74f2fa80d9113d54d3abbcfe67535cb28aed7728a0d46438f29730a942528c32972f0f797b
(lc 147 0x1595a8f 0x659cc64492d3c8ac8b4f982d2b399e7499906e4a602891e69bc939ad9e6d339b91171690f685b47a405234b4a7cc8b81c6673e48854360aff365d6ce46d65c886df332de68f4d3e08cb8aad86c56f27241b3447f1ed1e91c8ec36f2440cfccac59d2eadb5df933525472e34b38a82be432e4364431f1f5de2be63339d2db4e16d6456eb01e0ae2f2d34c4f6bf9dc2910f76d85758561bbb065b5ac900f3ded31d85087cdd6560ef1df98cdcd19042b0d82a771ed922054951e9f28e3aee432737651a6e320cacb90391f2f6048e62d39a3047a29964561794584af921543fa087b25874a0c510b507e656b2292d8a990c81d64662be4a2275df5db9225908a0e882b052283f3eba5
(pair 152 0x155998b 0x41f582a5f3066bae216610739b3d7ed680b65d600fd8fa6b3072e8c820a0546c0d0b068c2c439079705d72092e6a491fcf4823a0bce1482f392f9f307b79469579928d8528d39a39ec942858944a144be6c91 0x1559a0f 0x8d0b1da1632a2f6f32c8c9b7e6940cd65cd18c85673e74e0aaca1611583415de8cc101477bd1975c0a5b03504ac652f98ea0bccbac6132eb420941bd30d6f915a7a222748d4e8daf42d96b224bd159984dd9199c8e2164e670153616338d1672e2d1c8aa9e63d285e5c1a31851a6d4259190f5fa660a917e8f7ceb648737b250e6f615e952fc4125f349dbe16a4a0c252a83f305d9c5ed18882f2e32ead22a30737991519505dea0db7346dbcf98cbf3391cd3b68b3460ade746d1f93085bd80a4272160770cf8fc5ef487ce0f6e9))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g14 : ClosedState 218 (0x200005080100000000000000000000000,0x2000000000000000000000084002202840000000000000000000000) :=
(br 85
(pair 136 0x1959dd2 0x15a936d1da122bd6c101305fb5a836b8740709e6d550685ba2090bb42d25660d6de04d9a4a0db7d50da5be6bc1a16dbfa80e8b162cdb4bd621d87e1710f4d10e18fb24eebf66e4587af6af8557a933122cc4da3b06048344317c5b3328fd9327cf22f6b42d678f22deea64f0a795263ed87945757c932cd1e7317b87b7f1e04f36bd0b59c518fe1652b341bdc6b9ccbd529bacea83c13cc315a689a59f5f46930260c760863462285acc0b9ba6eb43bba0d8ac2bc7f0aecc9b530571a1d36c1a14a058b3298a8349aaf21f7ebfcfc03c53af9dfdf0cf127ef9775ceac1d299166d9300b82534dc35981aea8b599581 0x15599ce 0xa44f55863976f36d14aa62576616cf357d571e2dc53201558c85859a5c0b5559958e786a4c7956a38a5700a8c849ad726ea3795b36f1ab10aeab31fba354587aef2936834dde5540b32563a94ea6b5580ec3dd5ad860ae1b28940feab7370cb256cd6642a11b26b4ba8266cd4c3edcc55b79475c37dc15e97418a6db98e662656cab2ec2c6c2bb6c426403e514951486c9e2d989147f68a090d8541f73f862987781d57ec2bc9827038915f0cfb499377927b6813f66d62218bd435ca5770b452b8b)
(lc 80 0x1599d8f 0xb3eaaa59a6e2cfaaabce3e4ddb7fdcce28f7404ae0d925060394a3491e57724c8db372b0162bbef461f79b99c57dd82943118968d61c5d61c19865728d2832b8aaeb8f8f09fee24f1797dd0f8cd15f1efbe38ef6c3b2af3ce907cc7ca793ce3aef8f1cf55a958c4c72b039546a2bf10d49e070d2b6630da7f577150af768aaecbb96f87455b667e3c1d093e38fdb30d660e2a5701d062bf70745ee3e653b4987e06befb283c834ad46fcc791b084db6662c3921afaaacc4ad2ed9f68ba326b0c4a9ac376620fab0cc42c0a9836dbcc43746efd93f89468376d52a1de37661d7d9e47f8aa86da7ab1664e731bc72cc15b33179d183a62044d1746f772b9
(br 73
(lc 132 0x15155cc 0xdc47e50111557c2cdc39a72698a0d98542c0b03a0d4909ca9418bf729aa3e63b2cddc83dec7fb82da8fba3e0b06d3b8ff6071067bc74c4ec2b9873cab3638fa65311d02d6625284d0ee518d982c1b06ff4fa29628f8ca6a8fa6ee6e5744a73194cb95b
(lc 138 0x11955cd 0x77d4ea8b7e95839090dfd2541a2c92fdea144a2a8b05bb20c0429cbe8faf425128bbb02d218300fea5c05c185bfb5704af6742b98542b15d3a39fd02392d026edda16c9ce7ae0c2d3ce5de255c8d02cd8309bdf3056710df30ace55745cd09b3a13e9d03c5120a78a5ce33aabc1b3
(lc 131 0x155d5cc 0x54156b27c27398a7f6a4f85c05c946e05b4856531d97cf3b0a804956d667eb5827b1d06ccb794c8b64d0760c0afa2ce143ac6ae4dcfa1b8c8d4e6142d651f42d9c52b41de20ab8d996c48e7065996c5b0afb3a8b
(lc 126 0x115598a 0x3be6d14074562176cf26fce09f79d3b064f6dea2504fa1292a22a1bb9a4d3e6528ab656229583dff6bbbb81c7479ece20fcedbd40761fb3c758389ebbe5e0f70bd5cd7eac4038e834692b49e69d7f4085
(lc 71 0x1155a0d 0x1ae16a302c2f15fc4e2522bd688a9b95b28fa83b318edfd46525cca8d6cca3366e329b5b1d890d233c5460739e50e6f7195bf3137319669bc5f47c2ef8f2b3bc35cdde6730a58d9e509ce62bc17b7a5034836de0e8b54795cc8d55cdbd2514e6fab659d26abd685
(pair 86 0x111560a 0xeea3ea0cc78bf898f5a1535f84e71214bd3e50970baf4377e83702cfad7f52cca452175a22bdeea27549d5667dd499e8fb2b98534a4ce2279f4962894fbe665253205735b 0x159598d 0x6526c2a9b18974d60f2ede31e8bc4ba719b924c9585e85805574dfa92649dbd6d5a73fd0f3f573832f5d433db7d68a5b7ad84555def4d75737d07ddbc624fad10f53e6945f10e56dff7017673de77060581d7ac419c04cf6defae63a141386a0c9d41b4f1349d60d660e38929581db780e2bc1d9238ede070dca138656715e22b3b6a038c7ee2698ceb982dfd3e906b38fa49021bd414cdd7a5da3e3bf8772fdc525daf60cedcc289aea248109a9776ddcaf88bd88ac293a3b329975950948f13c52653bc42a83bdb382b0df881590e90225d465bfa1a5ebee2b3a8acef342a169486957cd7d5bf3))))))
(br 69
(lc 75 0x11599cd 0xc3dbd663238edf1aa091755daf0e883690bae9cd88e76620ad8a966c30d0eb6f98b66a329b20ecc16a6368620fe18da69f261bef37d4db150595c590f29883b7da53a0f4d815969f7f47d15e18685
(lc 132 0x15559c8 0x7e850dc9e2b0a6c431f2b9fd3218e503692da6215cc7d2e89d7235038573b3
(pair 79 0x11959ce 0x2c07b6c65e4af3c96fb473418c781fa5b60b8cc12741be90cb4a10d05617aaeb3cdf31679a7159995ce09665993594b31b8781b07d086b906d5b83351a990559557726b660b5326da46239478c7ef3a933aab4b6566de0b12f5ab312ee6f2578abcd726e69a4561a1c86bc836e706ae2ae8d7205acd4c15e535b7983da146d55cbb18cd9363982c37774fbce193649b0c6d30e4c0b9dc7937f7339afd415eed339ae5b0a790aaec42d70b2b8b 0x1999e0c 0x20bc9e77356966a60b70da5e62c414594c3ac405bad27e715eda9de215eed1043a533222c2e1d2b621598615679a2d9ac16b302d6663ccb486ab40b8cb4b9a6be80eaece816f3652b125e7bb1750f15e2c5d1d6283460ed5be6bd6fc731d05eec61ad8ac15f862b8b1b7aea2c748b39c129b114c8bf161b7c129bcfa8949d07a6e2daf30c82c5cc2847dd85dc7bb49d43ce4d7ddbafcc0a469afa42b35aee9c2c0b02f76e6da4155c235f7cdcbc8674f32bb383)))
(lc 93 0x15d9e0e 0x619e5748a9361f68a4b375e53e70ece8b3a90fb855273f989d0a1626a76ce082b9d075b42b2cc0b95ce857b6c10576712bad2e03b97d2e2b8234b6f0b8dbecc5a9675778825e43a02f16b30eae8dbe6d666ded491240aca9680e0a171617090242c5a3b3ac4b326d679a16a6c73660b827db0c342e96904e7976cc9bcd856161c95e069cf2d274ba73c57660ae2c2b82170fc2e1a85dc4e798eca0a7313ae798926bbe65a20a77ee392efdd987625d87178593c820b195663662e406dcd9f9d5c0b1536fcc1ffa3f41f074c49c5a097e8312726f3625052f83c5d017d4156759891e6da6bc242a5762399a82ff42e7d8c5fa145573948c4360b67e757bd0b363ae8b347dda0b4d121cd041614b316b6c1605c173fa76a740573058eb1ab
(pair 89 0x15d9e0d 0xf322f8e88bece25e459cd17d9c3ada9d2cc0e95ce91645bccad66dbc50894b39d05e15cb62df9b698679e68f3478af4a0b8302dc41961ace9b5a0c8ea355a578a4f35bdac609da9b14db45a45bc9ce34530a74fff705716571e7cca6d4cd3983506498c9f7198bc9b8ca6a9aad6d08c782d4cf20b8badfd0dbc1fdbe22cadd8672cf8b02d4fa9e6752a3ad5d162c61c145adaad883a2afd1da79f9caacfc32b41ef521a16f99b8930df33aacf734d074e6751d94d6b10a0509609938858f385c5887dc4b4cd83f32b3cdd5c4e273323999a8b98b8a9a0c5b37d 0x15599cf 0xeece9d15a08176b8d7468e8a65d15aaefa084adb79c55721eb6705653498af7d39e29a155c28aa578e4fb57b30179264f8bce28d0baaedbfa0b4a9862bb492fe70e9063ddcc834bc83698d0b816d67b9e6bdb60db7ca436c1835fa0facc2ec1b4bf42f571042857865d75276cdf6f44585598bab34e8adf4d24eb4ae9866331159b62e0c4db6cd703b49513c048541c32ccc66dea1a3129d68fa0d8af0cc62ef41ca0aec6a2cea2b26d5c2a2b2981599c34a7d43b15ae85716fa55c299386a2ef41545ee49a120553adfd0a71a1894fc8b4729bb48af29e6be87dcd04f55c752f06034f20ed40d4594de76c03cf20ed505a7afc53104d5af39fb7c0d03cea6253ab8ca5c5206d5cfb9a4e18a5c9d25f9a170fbe4e78b3a5d9a7d0d2dbdf3ed))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g15 : ClosedState 218 (0x5080008000000000000000000000,0x2000000000000000000000087c02202fd0000000000000000000000) :=
(br 125
(br 89
(lc 63 0x1159e8c 0x98b2acab8b359fa27c6752af16e39b0fa84a471b8a3898428efb4d99959fa6aed1568b13c601e2d56c5ec258ee45dadd1ce8bb116862242618bde931dfdb1dfa7a19a1aaba69899b177d00f4da53185afa842871a7b344c468525558a84d7d46f5807fa8afd894dd9
(lc 77 0x15555d0 0x32ee31d8a635fd9ba96c83645cd1286dfa1e9da98ccac29a3bac8f984ce036eaf3d5c6785267d128571743cf846894731b09e91a2d0b4ae03e07cdfec287d4d71885c6244a6b33f8e302fb3896c6e1bb2c80de159cd1e8904b747bfa610900cb78dec4993dd517334a6759e7a4d1cce8b8bf04b8d669c32dd213ac0a4f4596fd95
(pair 84 0x119e1cc 0x22a2fbed760490c587a96451bc722c0de16ea2fcd864053a8bb76ef8c9b10c5845f084c671a96c4dd15dc65219a59a90a4c19e2bddcdd4b218a5608449f7a9ba35ce9e8ac38cd4b4251f2b6459c226f37747a1e84df68b06d160df19d6c98a3e7db9ef73acd61e98c583d126ae31b073084d1645f183d1b1d89a77b 0x11599ce 0x3d3e8fa3d2bfc5e1ac378459127a0f9f663253ea112c3be4207850d6363b13198a791c6f824a67d3d1df47c474dd84171984ca6e7bdc8d12c5466649b4a09299f4ec0a131b071ac84664b158362b35f1acd386ed97189019baa633933f4a61b1f6ee268f6ef1293a3d73d17f1c0daeec7c279d0f19562381e638a4ac42a6b13bc6373718e43c60f6ee1b03d8d4b0f6ee1b8442c73f4278cbb9086d170c5f9b2281326eb29936531a1ebea389d45c24eb13e8f58c1ec986d28fa9371b5851d4284d0d7d1e84d06aeefa4a5284acebc097e94c37841dc63edee0dbec1c28363afc224567d0d7b8b)))
(br 101
(lc 63 0x155994b 0x1c516117c4374e07ea31df65d07cdfbb14f23f8579705ebe5d90c1e19c972195e282c89cbb8c32fbce51fe9e1769e432bc68726bbbed
(pair 70 0x1159a0c 0x14eb22b0ed64e715b9e218f63bb22b9bf0e06cecea3d6b159a51604ace2de20943fb49e93cd8961e8971d98d0d6190b58a9e6c9b2be222f15d9d3602fe2e3212b857d7d9177cc5ce468680cf6287d06c34ae13ffa31caefd73cfd711c4ce9bee795e15d0c6b1e8fba2f8c869c4bc1c0dd8279b0f5edfab22c81a19f41da771f396bed 0x1199dce 0x15d6fa129e9f456a462e3013b748a69c3d8b3638df5ac1ac8764e32b0e72d73c2cbededadb61b15cdf8718819f2e86d702b3d218b82bb388717fb2cee3b2570f3bde1211f6cf8ce27bd194de6c51d6c5c661317b2cee338e29587a022d04e6b8ecc689716f90cf479dfa9715e5a7e8adae71897e77e81bbe2136f53a4de682b07d677187d21bce3327f0ebb05615b9f0e38e9e4e8f7f4e7ddc597a3acf4d72b8973a53c4fe694e73e1c7dfde9b6939f77d4ce008b709f6b29a431c53784844be1c528727cd9be1f7492dc61571b1ed48e3f3b593ac87afb53d67ae10a709ae7d7101cd04b644b8e763403169ae427d04d9ed0d))
(lc 100 0x1599e90 0x469f7a95a7d2cb492f1a66a74cd05e360f884b8935ff4615684a6974612ec6e680d5d005f775b26abe106c2b8d43e6d9e610921d76e7cf185a98cf39f4f395d690815c3a3517348d45cb96f1035570a8a68d2b2d072e7f8d6ed5d77f40290e6834ac767d8ba241b767ea2e22faba4d763475acfd86b53594731c52b9102be16694c880acd29c5ab41ad74304244d71af9b16023bd8199c9d062df0b7d74862186819af76228d53054c6ec0dc9bce2ec164d3488fba59ac15af840802fd1aeca98018db1ac890c6026b0a5db6d2c862c2e90cfab7c637ee685d637e89220276a55d27769b6359135a59e1b2cf8d3f48836275dc2689c45ad4ce40dba3cea66ec589a1b72ba1cb1a10ded
(pair 99 0x1999a10 0x1644b198331bc204cdc0f47f0af6ff5177d1c3d66bdc75e13341c75c987af78d27117cd334d7338a426361c23890ae103e2851f5c44d721570ae8d3d4d210a46ae89116ea64121ac1635ee35839e8ab39ad01c360d054d9300f53f93c5c3762c9ac964315762b62a4c3d49bce4428d7212a43886295a6bc69985da5e3a9e309f48d69740c63708cd2c46e14d6bc586746e6a18f60a6224c8a2f668e584a5261a13893c23322678724c33bf5c8054583a9eee7dc0f8d8d793c3763f49784ba631a0445c6626ace1381d5aab1362ff44991b57454d2283124255c8a1afa14014373466fa8b1e99a84ac057d018b3d5bd44d669113647d49b34ab15a29f526668b0176689d069b1b2ad16cbe381cc5e763d1b55bdac895ded 0x19a220e 0x45da14738cc4eddf52e8d4ac5363c4469d629176812f78258d21ee81f2ef515f5e0dd8a24a7d457c6c9365904cdd38254f04cda507607d891617ce0370ab5165dcd42b5802a686b88919be8b2594a1babb0ba5af08d62eff78ec57374fad4284bccf39c1b65345da5695d2202e7d0d136171d5ba170d65e45a6ae8eb15648d21f8a14ae8622d0cfa6b14ecf69e8c40ab2670d6b20e76f9e85c2cdd2050359b1a35da45a2c9e86b3775769645834c415c355a469135f0a68d68b06f681))))
(br 141
(lc 124 0x1159dcc 0x11618f08492e4c0c7269b844998c1c06266e499852e31bde7181b9084345226eb4a8f44855670f4577708dd322b8439ac3c4654d159267d0bd41e90a687b86aa9c904909c412b7e1e71e31efb2909c41d4e1ebdfa8540ea755a1d24e304f52ec6a98e329daf1c56fe3d2d8ab7c2ef1c6b9131ce8d1871e4cb3c563d8314aaab44d71b34848c538cea751bf7729f1a3aa1ee39354c8dd7190f71915693c938b054c7c755cd103a83a6c9e151718e3ebc7a14f97c715ea5d1301d7eee14d9323376d85d71912348e9b135343
(pair 123 0x119598e 0xd609ad7fa81a7bdd631ec71cda58c4ccd62b0ac1166a4d94ad342b4daa92d8a98690d2b04f198c59d62a4da59c4eb9b6b1a5c6f69b09776cdab178649c485d6014b0a80dac26819883bc715d21a9496a1cbb93d3862ead78a69f54ac35ea7ad94b2bace40115296bc43f1d3caceb16f655e3d29ecbe3c35f5784f8f0213f03baa9d16579b13188f4a4bb9232aee48a4e32ed2f30e566c957f8d3185dc935e3d294bc3d0cc564b6339f8ac6b669392d2f3a94adfa712cd67702b22c615a2c91be290ad772636ee2911c2bbb92e3ab446307b27a48a932b8d61bb94f6bbc2c644568e3a7c68d72187308a9ee2f122c569b213d1343 0x15595cb 0x2b458e2c41425b19223d637492dd21b1ca0a652acdba862cd4324ad4c0adbac745c998931c6122b22c6319c9e94d1127168737))
(br 137
(lc 124 0x159de0f 0xd31f64853d4d67be470a48b34875688addd374ab2224aa87a3f62a8ed0fd4d334dd6a8ec8850061f6d7c921c38efaab4c26122431cfa354a8423d6e890d79a7bc58dd65f370977c87ea1755abde2d61e8f3f8b370c68982bd4d609618d375c6fb443ef84f5c6031c5ae4d1e9744d0f48124dcba1ee314f844d25a9ea7530e699a442efa1f972218f4fcba1e4f11ba47b1eec7befa19af2e53d44c7193c4bfa96163f50a5853b247b568ddc66a48244c87e29bbd10704734119346ac5945163090d9c66be98f764916269ac25673df5132a640184b0b181a037d126fa08d3c8b7bb1d1309c72e0a2ef189b9
(lc 126 0x155d5cc 0x21e31eedd0c642a7c72e910ce31d1433224bdc526b13533347bb4e398b8cc712d8b3435a582f638fa85744c2e8982bb149b8f4a1cd826c97d148a671b4c6a3835fa797435f44c532922432b1c67571c6925c6fa617184cd71eb5a985
(pair 123 0x1199a4e 0x15add12c21dbe73ea3ced6aa67192f4dd8e5d9df27329a5bae384bbf1e6984ba05d5b2bb34af334ba0dbd7d14f13b1fe36b0b6c7169ea74d334e778c1eb587b5a1ef1c226d8eb613b5aebd8333934d26351c9b717b2ee5dc57880daf28982aea6bc2151e956246bd318d26baf67135c84c631ae8c69a18fa8874c2add6bc3948844cd11c70458dee117b9d1ac614b4b5aaf09a6756a7bb13098da7c6f61dac692d49730a491bb11a0cdef776319a546b09dde4e5a23198425ddf66c9998c4cfc6b53eee0bb9acbc39a785ed561774cb3d17f88d63b3d9b130c4b6c618e53d899543 0x19159cd 0x7685f25f42aefa6ea3cca464a990c03293104ded43116318c9d13918c5d3a82e155e900a13844b88d163184b53a18e1a708857d11ae16319a3be3d227b985ab5c902a8a1cdd2c05431ad4e269218e7aab0de12e98cddd602b591d4c4b2aaac7a6bd208e5d5631d21af754e48ba9d08f104575f58cac6318c8b933)))
(lc 145 0x11995ce 0x2909deeab5513498437753c93c77ec9389089ec707afa2b35e994b975c59f64bdfa08ffbc852e16eada889564bca24239ec09aa98e35525b2ad8a68d552b14d56ae89d6d2d36522d56af08156a9bab514594d0cc83ecb70910113a240403458c226a0ad611557113a9624aba253321afce55c41ce90f19342103f9cd6318d4b88585f72bdee7111ac5c62f810278c2116beeabf18678e1231737
(rc 101 0x155960c 0xf54f548e7bb2f387aaa03f238abea91d8d2c10d5332b9bcd8063ed913652c6b218b89995cdfac01d6d67ad94623d95ab14a58c4cc3e8fbfb642aedf757d654d31532add63af52d6298d64b7593cebea0acd9ec9c66b59f6a869d626fe739ed7c7088471b592cb629e515aaa382b03fa7b37b6899
(lc 131 0x195598c 0x7b556994eab14e4f38d8f171b6400cd754accd53decc852ebe38d8f86b1ca41636c8546bca7d055aca5ecc93696f71c5ac7198d52b0d64f7b148a7afd925b5
(pair 123 0x15999cf 0x75552b1480b5956acad2acabf3bd802ab859ad63361e61ea62fb243dad90c3db2b5aacb6a62dddc292bab44330535d03296b05b2bcd2ebe89b39cd62ba63d06bea07650fb4ca9b329f53661712eb5d3c03c5a1843e6fb5510139f57c559574fd0c0195a3956aa7d25f9569ba7b6f8335b157de695686f61787d3df597a47aad5875556a269103296b7bc7daef1251f28a959c6635632f11ddacee1c719d9f4879ef8531707dada4ea35013b1aadd38aaa74581d6c07c8707156b7b1acf6359ec7b67d8f0712c1d9178f8dbd18876bbdb4f364e00cbae23d38956b01ce31754f1dc562dd7b403b3f0e259ad8f2afeb29e6bed279b156864775822aa06c235e2d7941d48b3f0e52019f4a80fcd7ad56f6f7 0x11559cc 0xac2ef6bf49791fd0e2921109492c9e9d561392e239988e7af78b03d8727e8bb20ac2b338b258d6ed46d9eb)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g16 : ClosedState 218 (0x5080000000000000000000000000,0x2000000000000000000000087c02202fd8000000000000000000000) :=
(br 89
(br 124
(lc 125 0x15599ce 0x1590a35f53a55c8448c63b04bae77c876fb02876a6d49d109676d99b17e1f8951f056861d4c299ef1dcf44f101d7d1e85f2128ce7a36834ebe219cc79eed5f73d3ac950a98671f4af0455dc4e207c34f5ba824227ac983d931ba95d6849332dd64a843414e4f3efd84f9f4ae585dc9e267d7df588d8212cae5a09421095c0690f53095133a97885537e404a1e9d75fb4de58eae30f04bab8a3a5094270f3ed1faeb6282a5609611f4246afb4d7be31f9ab806746308e3bf59c47a873b53074847da6f5274f428eb637d92f077a1d0dba8e019d4b2675538c69bfdc7553a3a6ff60ee4a8f261ec9497a3a6e7a0ab1bec04fb4b3a319d48f92f43a3a6e760e028ab193a5dd84550ec656a3bec27e3528a79edd47a942ba77efae291
(lc 104 0x155da0d 0xa929778b43c25ea1a45835f70662de6745b14454d16e509425216d05aa53e42eb8a3a26f5721e64ab8cd565454d22510f28b84eb8bfa827b390c45c245eef9ca8750832a294a2756e998a33597218d028ef922288eaf6662885d66df65c7557c8a242c6ddcb9d12154bfd3414eb53484054455456d1d220659675f2c624cb09a6ce857d6726b0874b40c6d1d5e4ca694e116553509d71b560975828eb3294eb552ab5f24426911d70833169a842176d396c57d
(br 133
(lc 77 0x119558c 0x28aac8b1368968088409fb25ab086abac94b48b25cfb630ac775a66d12a758f40f1956c2430653b84e321a2543eeae97eb8e2c10b1d1d578c96944b35eb6d2888bcaa0e672a10b1a89b7089324fefd1dd607a87716808064c022d719e84383e3bd5890d52f7588eaa35eb877d0847b1b8428054695773e892ab51c3588fda8152e8824e79c69fda636a91bd797
(lc 149 0x1155989 0x309b47d03718655b14cb613e87de12bf11367afd3ed680e9004ad0155be85710993086ab451300caba2c2542425e8bac042a1
(pair 167 0x11595ce 0x1087479d0c11b4ae00c1f759d00fdf486219f4ab6c47c4ed9e2d61ed38915850a4d0cc89dab1f64d285c1e89613f45716725f844a1026c5d31b4245ac2cbe9ab884f5f43d32e2414427d4b2679cfbf79dc68e09b0a18972fc63471d5a6c5a26c1f2c2a01c0777f8bd20a41052ce9d2a7dc5d3aa11ead2d683d32fb2fc5c7160a21c7b161e9f42c98fa936101d581 0x155d9ce 0x8eeb03836c6a3beb8c36beb8c2181898472afbc20ba4259ebf4d2fb2601349e8018b09e9e25584317a5f4388166bb48d19759ec59f40a3d71908ec9871c3bae4d3649f134be81ae3871ff386de9be80cc2029b5f63403436fe109b5f47de2130189deb8417480afa0ea1933080c1931bef3f8a570fab3da4866c473193482ede32dfd0eed0b564988a2b0e3bd5aed7d08f0e9b32d0fa4f4068251018078e2b3b9710b2e10fe9bad15a50f5234630a837ec638a8442fa17089)))
(lc 137 0x1559a0e 0x51f4c9963e80eae900e2a093ee98b0191644031f5260320dbfa5e047350447b69545c3d504435172ae32f11a2dafa2503b3eac6aa2221151932892f414d9e86bfe71e856ee9ecd8d7caf127409a1b4b515c45440dce07b5a711ec58e28bc74b269b871f3f5b2cc765bac13873d1b4860610cebcd8b7dd226e4b84da71ca3dacb3a2397117b884a7a0300ce226653733f1e368fbc55add0195c668f3be80e8d508734daa3c5a995d632c12b68a2cc912d02a34f515f3a112a2097dc543efa61a82fbef8f81cad5d50cf57d0b504072b8073dd3eb3b2f3e18fed77151447413157d95c75fd8ab6e9fb87a0bc4be5e778832d3fb885a78f1560e83fddf4d29d00ee2150df3a11316236abac21a0ee9b49b80e88e224da032a648e1
(lc 149 0x1159e0f 0x56834da1903aae300bb3405f4861965bafa86984faa35400a191ccb2d367df5f10e226128e3ee582bac13375ba471815c697a526e6df25a6cc8ad0c13cd8a8ac174826ac757182a19b475a9a0d8415f455d4c530961513296aa10494d4412a2537685c0945f57a8b48fa324fad0ec36a98cb6f9ddf71f4247a0d0e841a55307aa665af0d7ab50c8f77e9f159974f5426bf466d5ddaa2da4353028a6a29508cb01fad4d06fa13d41e909d50c42daa613c64c56d565c571b59402a2561fa7fe4dc9cf6caa6a20e8f7c70b59f62a21ea67fe7bab32054994f35d526e7b83bdf4d7553fc4702d56919ab34c3f591
(pair 141 0x1199e0f 0x18f7dee9d44d92c578baa1055d5af98f15dd23944279d0f458880e2d427d1d1f49675071178f43a3c122c4c988e2381f1c4b03cd96736e11a612441284ad5013e779e33437a86d7d04aae1d3daa0cf8f8aec784f19324c7a6e93821c5f758c793877d61074faab81a69561ea58a89223ac9aaaac0ef9c6d6e913a95cac652b53bafd98eaaca643de9b53aaf75d422ea141c3d1578e8341fb8b080c7145e440657094b0264d57b62a95aacaa1530867547a109c83c64d568b10c4e1907f5465698915d2c753cf550aaca800e5d77f77caaea8726abdbcb 0x1559a4d 0x45d85c456d3e7145bde22f43d58da40ae23b69559d431ba83fbbf55f404f75c799ca45aa81536ab8f1969f75279355a19a516aba703a0349d54f4093de326499c69fc570942d2967dcfb98d4e0cb1cee5235167dd200fd8fbbf9a7b90eaca82baa06aaa2e4d56090850d3b26150afe4f8864fe395560a6867d93087c72aacbfd8f6c716b1ec6b023dc389fad960844c5d58535693803d275a1ea65a6c8eeb10fd64b6da6d97a78e513))))))
(br 125
(br 77
(lc 137 0x119998f 0x128a8978751a0ceb51b170190f576212d5cbb3df1c201eeb843b5dbcb1024f4c42862a7f4aeabb2b4b0f2bbc7625df5061e7e090c7a1dd2b19263d24eeea612b1896a75a14ab9777d14c0c7a569a10f04820a7b4ac7c643e055d83ca41f5c61576c20f294d1e576dae337454772585ea00ffb53568a6632abb11b0425ec68d47ecd14c5d295a13ec24fbe3eb
(pair 152 0x1959a0c 0x71988bbc1f07bc497d43341237ed8b8fc9e42584c6a515624d7c6257d84ac617ccfe3efcaacd71b86ec637906c7d8b790793759f0f8794b1dc7d1de1f6311c6316f20f3d0753aa43d1524d777d6b0d757016e92f50a1ebede7310a68e19b1c5c520a86f8aaf841d37497d6b1123156fe9f703efbe37b 0x1159a0f 0xc64e9e58c293a63eb31e12d89b5c6438e0ef0e4aad0853457530558c97af3415d0e4bc1f3dd3bf60183a1d86d4c152cfa25e334355719a1793efa9a0771df603f8ae682587e6bec299a3684ac0e327bac1f3dcac58328d19d8998094d212aec41f63c1d0217c884626612f18f2c64a14480b8e194efd8331be476ee4c12b8c0cad8443e8d4d79c25c642c21453f571915bd814245604a1c1e3bd8866021dc2092943160ab8961bbe33f526e338d7684ac610bc242ba6fba15cb428368e819f425ec9e11c0f631a807fa313d89323ed9a5718993358facc2198c9859f99c4b8207c84b093cfe78e98c0eb1668f6ebc4d69d6310533f3392819dab))
(br 137
(lc 63 0x15559ce 0x7d2942eb0b4577dc3d4b1b4063d4d0aef394967169347df38ae530fc03d1d0f47d0904a7da5610f294d5dc8ba1797d13a9a8b8924c24f42824fa2b36bd856bb7d8471239e0a5e05b3c0a2a337d8f6a6cf853777584adf1cefb10ba9f7cf4da97887c2eeb0976d9f168b887cf6177584b8ba1e23de4b18e0befcb1
(pair 133 0x1515987 0x212b8bb8be32938c667571c58a8900c9d5df01e14872a170282bcfcae4e8a88f4381e144c163 0x1599a4e 0xa1b123686fef2675f3a3ed9a630f54c28c7cae29fdcaca482325375a58336d718da10cc064a8206f082b523d01a68178d0853668ad77ba31cdc98689bc2430b4c5f5261775309f5719c6639b0f4fa563eb8d362bb3e9e19f3183c8e3ee858f292b191baa667c11f0a97dccdd885262a63374422625f04ccde384b3aeb1905b8445e4faae46bee5cde6865bac7675760966212575375a39f7cfb37f71606f08ea7ba5b171824a63343fd8c74b35821c38e03c678e2c1512db5c6849bb1eb3615458c84df6210953bb0da96458cd080d0b4aee3bb8bba98bbe581e950e3c29a122cebd2cefdc45a14ea92b3adc61b1589454d62b9d38d8bdf1))
(br 102
(pair 133 0x115da0a 0x2ac36258244b02c4f39890cc7128403b13d8b06a5496ab2ac873bbbc07e38d7ab13318c03d8d0c6db19d51d88db6311a24d51ce36b3d21c5a33668488fd6fe7bf5be85 0x11599cf 0x2ef763b532b1c78ecd7d8512d7706d3379eecf715d3ce35df1c75b8d77fbb1ff665e718e70b04ebd5bba24621204a5f75e75e0b84a5e6dc7065e821d6307f763c27ed9a84126d2ee070db778e3ee96bb82fdb13d8b0cc5df1e2c2ee82138f17c63ce0d11b3a278eec27b1c8b8a79a2529a2f9f95c4a8b7197763a1c79a95f11d6dd070aefbb9f8f7dd8b11df66a27cdd07ad06814066d0d7bafa68d485b7340ef5de2c179f06617838efec11ac647ad0a368d81257c2b777de2f1e6c167a9a0e3becabc8793e9dcd2b99a1f435c5b6a66d9b7c62f1e6a5671853c78ee7184d9f4f04fa6d8f6581e2c378e01e2d77350919fdddf5)
(pair 132 0x1559dce 0x2b0ac0c7185428d01d2b3d8184ce9faeb0509718d6331df847ebe949681d438abf6b093fb7c3319c79ee1ecc8ad8c77b10abac15ebd0e7eedf27c32252bc79ee150949f3de567794a11ac631dec4a41d106358ca44cec586d019582b8c3263c202bfd093205eb7d1d67784e18d041ed611d30a2c2f99064c7d698f023a8d3311a572388d1d32630156d5d891ac791e155d8e8da0a6623c62e3058d0dd5c0d813195a1065dafd067e715ca7ad88428214ed62c2246d31b081cef9 0x11595cc 0x14c67d12c3ea575bf42d688d1288fe6dd7f712b54b3df1012e362eeae27615ca998fb09f5a1c2f90252cf665855ed29377d85077bdf580ea68a92c4847f51dfd7e44d1d447cbcae87f62c26fd52cf62a196633d55c6673e6c7573c7ef3e077beb18c2c580f13b1a03d60563f2f7))))
(br 123
(lc 104 0x159d9ce 0x26f553dd9d5af08bbc793dc5c9a25775b15620132b5b08f450435ed7591c4c25e872a2b5dff7e588624f1b4fb6279c4f97bab3c813251e50d15b2989a965dbce10d5d6b6614b6dea1504c9588136edd6eef3862c634dd76978e04eac12b6c70b6fa6b01b68538be17b8a109adf41121037e959565b1da872b7965c102ab663e96da158da71f78f8757796da6fa1586a57caed1c23aed2f0ad77a9eea8fa5621a6a77da6f1dd52c29e292ddbcc5e10f3d58acb6c415e3b6b0bdd5
(lc 111 0x159ddce 0x1360a95c3b15582dcdc9aac717531e8d5ba7e6b18d3e5cb0ad36aac558cd8c412930cff5acbd8405888a1e50ed6d93610386d3df23565b7b6a21468a7f4b15621b51a96ab2de38c285262d137369f51e3be56b5633608b8b52a8895a2356c585ec21dd049ad344746885c444cd889a0d38845c4ccd70fd77c396280af8ec52cd675213100662963125a68aa0d473aad84faa9543265611e4308717dde2ea2589611055a1d16f108644eca7f563946a5b02e56f6948b1ad5b299445c98b756cb6ff1a55928ac4325473527c2ac1cb79fe27007dc4accb56864a8f54369f51eca75715596dac5bb
(lc 129 0x159de0f 0x5615bce39e469e38e042171375ef312b69954d87a558b5a6c5d401718f4c401952dd216df48663565610f18ac63d6df6e2f2c66c423ca521b10c50cd607944c871e61ddb561bab64b73f50b736ab25e310803438ab9c2b568618955dd8c972891a462126b73950ad942b1969cfac4a9acf3f75676b28bb4a7d623ebc835c509773a0403748b7563556a74d606e25636ab5c5896d11c44b26564da6efd1cf5421cda6fc4257d95d68b7e588dd0869d87b762fc49a0031789bee9df7cc671752a15ef3a56210b9c96ab139608073295ab359a4842b56e78d29d6b32aaa594e2aab561a1566d952c0741c9795af8e1
(lc 130 0x1559a0d 0x4e06dd2abe8f326633659dc61eb8e7576dd097a6c4b435837c896444379f8813f4aaab0d3ed8e02874a00b6909564a09fe494086a3879e84dafa7e874858b8958b0da03188945445b5fc77d2d1280d1563f9e1d6a0748c44681e394ed1a91b576d6e8766d6218f9274c6a81d5898abaa2a18e5558989b3591cb43e96827c7a34440c9821e36ef11e4440b1ca9609a5c44e81e521c626b01f68117d3bddabbd201e52d0475d8aaefe266ddf28101f05afa77e22c8bce0ed0f8ef2a0f8b474211dbec6d5d1
(br 142
(pair 81 0x111998a 0xabcd7e8135b19867e49611cf756ad885b1119ef3b9c5a1518eac4896ab3581a6825b1225518b8c6bab8f1891f219aee2a69b5bc92f8e1 0x15d99d2 0x1db74963aa7ab4d8a890dd0981168e8b60979076395e25dc820334c0556853a2624e080cc74212978cdd018740e89a096c21410ea5cd8ab9c5df54b6e7c775612c3a00f53f53f925ab50cf2f617077e5d4449694cc09e5476abf304e2260479c4c4b825ac4023ee084c258233c274fde7044cc46aafcc1098116b105488f3362aab820d6ad0e45ba826721dfaddb3c486208a6dcf5a428619b18c64fe08954daac5a136b034d0878d54243112e33184ac5c63a3190b5f0978c2437c896074f3faf6303011ab4c024beac4888aeb27877e39d64d9de457598d4f1deafe7581d7bf36eac79d4a83863e745c733057ce26c130bc75d41dac2d0e8c515d66d2f8e1)
(lc 139 0x159da0f 0x45917847ef19e41aab84c25b56116ab1229d552d16978c33458a8f54ee33ac2fcfbd5b64c931e8084d0ec592f189625c50741d8b06d5e14239c26823d8d7c998fbf153827aa580636a5e870562d043a4b738668b79032604c7a12b68b3680cad25eed4b1084c56898209a5897bcc5b9c25ef3167bc212f798b2d8a3510898cc63a1c778a45fbc588ba7ebbc4ba0a4f1d6eacc2c792f1f5847d2ded03a862d12cb6264af304332ecd4bb92cd47fd2f76d68bb0bbed07f6ab1
(lc 148 0x19599cd 0x3a8d6b715380199a2e4ce72a7139c061ac94cd17260446a4df4ebc77f101968064980c08065bc64529d8e6d5b1e5a60f162a69aedc618e8707d371a522c05d3a67a48b07f21503f5811168bac5b0b78e7583e998e2cb588d3e4d38a057482413f5d26909620fe415d275074b1600fc40713fc82d3689e07e2d749a47d0d01f888c56bc2550182517c6088e801912786d6be4ae11270e796345017512889befcb51db1ab
(pair 145 0x1199a0f 0x22c4549f17395010b716eb288bbf58b5de54794eadfc3b63a7454cc442a4b1d3c92e883812aa2caa8b1d092b5165b21fbb61f55a3563ce1d8b0f20f69adbce6b44b588fd0ec59260424555b1d81dd70e511dc0e9148e84241f1757c60d74f918ed4c721918a097b1fa99863a377154471d2bad2c75c3e31d77efd23d44b54f22a115153c13c4f9ea79e301f8f162c312a1440e1f1991e03dde3b97795f21b5d7c68c4561f0a83e2c3bead5e1 0x15dda0f 0x3ea4c2149f1739524c08b63b2080c8b36a1ab22dfa5a03c63694506afa2cbbcec6a75a2faaef2a4e87757c4ea0c3e6d1da5e018d5b4770eedab1c567330e8661d9334c0395eb9d1d47666063accd1756043b8a96c87c063575b6d596b12ce00df60fb1d89140fd431eabedd627a3a2914ee18f27aaf51a71f8e545dec76212a38c7952512effe973e0495ebea0f1614e2d06e3e75718389fa445ac22d4f8e5381b683aa7e32ef25f3adb58d5e10b6c41db171d59a6559af8ea9a62d71854739de384109625467d628336116c50c4ad56b37))))))))
(br 126
(lc 111 0x1559dcb 0x21fd028eb270678e094bc0bfebdd88c6ae6c93188912fa783362ab16e4f1c238ab104c9fe80356e2123dc14075dc0b19b8ab027b84faeecbb050abdceb368834353a17112dfaeb62638993cb2092e133dc712b4d8567b8562697d3c1b69f052211c2bdfec22290a5095a6896da368426fe1d131126deec409624b94f23a111c38e3e828fa9305aac22938a582d7d46a4c77bbcde6c5
(lc 115 0x159960d 0x3bf1718d3e73de22fa18844577d8deb2340eab16713f4691f3a11093d15b16331e1271b4c39f971512c439de7627d00fe3c781d624226ac3d86c1e38def11d2ea91a2258ee222a150f61f484dc2a21d235f43b9a71788b1ab18f620e0463fece2561578dd5b4560f7a3c47ad61500adbe84e91f79b2198c433ef54c6b66389e54432d8283b1cb066a2fa16f1cdac6470d7843cd3bae3455dc61f8570905c77c2c6c41c1d468c4cc028f033632247fd86391c9fb09841f0fa1c3de9a3e8d58242dbe84a13c9f713a3c4b23bdd88abb7f75e04909974d7ebae9e31f445faef848d5bb
(pair 116 0x1dd99cf 0xc455b6989584c312b618a10be8ab49b688709d4544ed325b14a0fa3d71d24b6d0daea7bd2abc221699b496c44b21185089188ac12feff08af4f88d2da21c262fb542a1b5de3118bea4defae340af8854f6fada69909569632e9bd2d32125a50853657ad8d698556bb1174c4399de7c7c62251c221263b0a5d5a20ebd38527c4f62b1b7d97c26d7d1363ce8e9b4ba40f26c952c2bd6c40f9 0x1599a52 0xafb098c59a2b8a36c5694623d091f7c62b1e84956c50914cbce9051e31f0b8cefc46d958a6ae3d7d2af92f15da47a5dce8ea8e525669315563cdb13f694ab3169155a51d08967be2238f455f7ae341ee115b8cc27dab2745a7d0e93a247b1425d58558d3ea3e3b1631edb64b21c62c614e1159d8a1858e349d1daba2158450afa9a21e30b514427392d16ad8d68776d92cea2b7586b3d87d2150e985f4a45da3b6d8d581f201fec7afb852b6561e8ac1748c2610396d0d514ceb48fb2d292b8a79229e517efa184256075da2d384bf2830171ff603d55f715bef1d2b1cb)))
(br 116
(pair 130 0x155da0e 0x2ce4d00419f5475b48631e2bf975a5d200aadb4dd318a68ad2dbd79771d6da4331d5b2e1ae2a9a6912ce0099eab6d318c62a01eda63ab4d1ece8a7b2f593626c440f0ed54a3a95c2bbad948c5531acdc69b2f4275b688294d38d5100e85ee7d58f482abcdd699c828d096db448baaf5b971363a8d1768f1e915681f2c44a0c5569a4da14b54eb7680f114db350c505b29a1311acd48c59b831ea89f56cbc515644ab13c1a03abd7a4f3c3a26dd68e2b1a0ab8f5b5978d197475d8a8ea5d28a151b72e9babe5f475e5ceb3ad88944acd36e3c44b6854c3cfba858e12d4d069db382bfa992d0b1ca25129b44e875da12b4dac4226b374e99a66e5d37e6af1 0x1955e0e 0x2ab1eb0abf711fab12aaacc4263744b8815eafe28d20d5116294711223172914227a26d2b10aa618f1759853a622418f56505535583baefd71c88012384da08b6b118cd66de203784889bb1954d8e0205219b508eadac5acdcab4d845366165127565e31aeb176f7a9c3b62319b05189c708c72a9f1d28a7aaa535698426ac4075612b115795fea9135c3442b9d6d41383dd6440f9)
(br 115
(lc 130 0x115a1d0 0x71ab9a0780d134b59a40d03292894d89508977cd0372cc66252019ba8f1f46de23a96df4a50a37345dccf2d86c54216d26f5eca5dcebc0dc594c4aecb915311b9a55c8886c418ddd1eb38f78c113462034b8ead31df5b14f89480f3447d971491e97b291a314623e98c5696a09b4202a477e53e9143bcd7968f9
(pair 129 0x1999a4e 0x65718904ef71f73688a63d0858934fa25c6097038f58884dbc6f7049f7347d1e81a2091e9f5cf5b11ecad265559ac42ab73cc5a4280631a3c247600ece422d071b5f7bb3ec7d5810e55b3ec5ec465c7d5a257c80afa5b1e71e525b38c7d5b8a5a1f4b6bbd10509d222aa84ace140a34ca7ed46abce1185d47ac7c6842b944d31392e03878c8aa4ab12833a1a20d38c58cd620ceb48900ed9ced8857908b6296cd6a634d453b944b34d4729c65a9d8a06d46d395e4694d0d2d8fdf1 0x159da0e 0x14224db4c23f631bb890c2c72243aa613b85630a5d7efac478ab95d0488c731d9414ae824474ea3d0ae6d622de23118434441f32c5e854c18f530e388f954ccd2ad54a644f7fb1d58ec6ee0351e6390916685a27586503a3cee2922b185a5346abac2f912e2af1a443d35908ebf20234c435763017591c2141ea7488c428aac777a2288afe4427df8ae2bf0aac889bb0287de1056336a1015eaf845ac61c5b62a98140913c8abb4c758497916531de5c41cabea8a53653014302845c54db58b5))
(rc 129 0x115d60e 0x2351401d62c71409907ec958b8d5522381748243a189e90851f63a57571c4a09a70c7f7a9d8f77d580a1d714a01f0afb02bee29f756c603e23a09ac2b89c7ec66beeaaad8cabeb31c146213f69634044a03e298f57470f9
(pair 71 0x1595a0a 0x156521a622110d8d6956830862621a5aa5630fde1eb6c566babe41b68a2bb3a1514ef128928978946b58e5 0x15d9a0e 0x1144dd20938e9459d0ac835207056218e833d132107ba462e33a83a23ca10132f1c297985a43d099d107c6795de10f534c213ba87ce4e935b647c83fb17684fb45c22eeaf269ee61f7f3dab1a15a2baac52d32b8d84cbc47b3ad2d61f63d0f4f702aad862c3c2e83096ca0a2941d9fec7a8a2baa840742e8d130ad1597ec1d0961a7e0a7d9567b9862956578782b1ee3eaa0d2b1431e6ac1546d5855bce10141e3e0141a54214035171325d22edba9416ac2d28e5e29595ae25b0562fa312af18bbeacd6ea55f18b6254ed5b1f21694b49a43487a0c7d01e934c5a25655bc809888a945227fdf108b853a848a0101a5dfa5a00c6b1130a7098508cba7789680cc68e5a7))))))))
(br 86
(br 101
(lc 125 0x1559a0f 0x368f1a0a6595a0b8ef7a4a3286050286d1ca67ddd1654996b27a0ca959dd9d14f8ade97b5a2b57bd6f29b8d03445e4f1de3497bd90d964d89b5d7b8b041d94df5c6bf4f67ea192b2c29677eb2c1de332d34cb2ae3d3dcd9fa871e92feaba37a49b7e85d7952fd4b1177a4a1588a5642155ccdebef4a53a69fdf28bab
(pair 123 0x15599cd 0x1494e2cc45585c661ab34b8c69d15eb15b348a8a6ac3b0a8ed159f2ade69f1a0afe596695592d967621116f7d5887084597bc887af15cac5430d7a8a58421a1112b152d92ac2973cbac4fa07589f461d31ea14308bbd0eb13eaaf766cad12910ea850f2c0ea51a48a18869d25cb2b853152da3f1ca0a297a354b14d917651d7ba69f543c1c69e11501e905315969e078af3b6469a9c54a60f1628b16908b4b8cbd624eb60740608aa8eaf58a9ab7b 0x199d5ce 0x1f4863ef91fac66cf62f62bc91e1ef4a34a2db3945f2c48a72294d9efcae8c74da5046a5eaa8a18c584152f94b34887d577914367dd8f5784a226de4a3578e32e8547aa1886bd2afcc6b100e33517613ec54251628620c6346af4a172f4c53156a7953a222acddeb79bd3aeb54537a49b0f5e7c394f43b1cab63eea8c5115d6877bdc8a30fe43922ab538d00ed3f4be5811e8befcc6d588b490e2101c862f9561af25d51d217536872e2a19446ee5d86283aeea1ea7f6a28a84f28bab0a6e780c23a9839f7dbb568a4529ba1d6caab790d01dea89d6f35ba43774f5945f63bf28a6901b92214c95cb4bc9a5e62cebdd9))
(br 100
(rc 125 0x1599e0d 0x43bb0829320aae358e8b88554b06b183bc48f90e64d172c7ec98058222c6e241714b45ba197ab88f4884522e155b18c6e3048bb7ca590601be87a7d31d1cb9b8d345561ae1d934eb1863dfbb66b26867545893cb96722d8eae88cbaae4c55de856ae9432cf2372e55b2eeb9b918a49aac392aab32e0c35e0d57260aaadcc6d1106832686651555807142aab0aaae2cdc8631ab54c8a50fb2b8fbdb2603b561e9270f97bdd20e54cdb76e5e4e8944bd7e8558c4b267515aaa6d231e068e8eef7897512b5655d8f2b5cf18ed7c6e5c8f9b21c9aa516d56fa3ca982754fe766c6b1d5d118f5dcc4bb95da9268b258a1efab7eb08f74a199
(pair 65 0x11599cf 0xc21dbd82b1b2d646145cfac60a3d7959418faaddd2b60c988641fd1eb132c1a3e9fbd7c597674b2fd0f4390bdf5562ac28ecf3e2d5c728b1ac615c13853d89627bb2c9edcb1d691 0x1599a4f 0x11766974d23a69252cced69a4b27153191d56c132c6433a4e20a3af4b3622a5b326ab174cb4dbf4347469324a3093d17575b1a4982a2d56fa1eb7504318f407e475a445b1b124c9355868c6fd8b1fa3d1d35fcc68cb32b392e5932dbaabf8f1f6364c6135d8d8d6a187de0f393b1e859f647a4e03a2a5a521cd7a75760d8384a67618bc5564e89d0bc2a2d56fa61392ad661eae25a2c936ea29170e1eb91d22df46bc8b8745aba983b63591e82b1792f12c8f22fc13853d637ed5c071daad160afbd606cab7b5d87ae2ab87c4582a2f278870a8babf56300fb186dc4963192853b29f1af15df455d5676c655a98a8e50696cc68c24bd8dfa097ce7a219cd97eee83d3b1c9568ec67592d98d0e62c36ab039a52ddd691))
(lc 81 0x1555e4d 0x32e6e275571466f2d3274462c2216d17154aaccae914294ba5957a629820f9c7536bb4d578b07b8d65d6c65ad84629eea4548d0e72e5d59962174ab429341db13926e4cd39223932aaaaf6f2c1ef972a797688a93c88d58ed42b3d0c0cf55245e5d76285d8a728283498ba0a44412a22ab9d4b64329b988961d4e72c533228ebe576c62c9379b2a65946aec330a658cb132f1bab07be49332f4176ce905576314d4931e98b9cb80d791146d92cc588b6594c954d
(rc 77 0x199da4f 0xab86a2d067408b938689b5a8bbd2b51704295a8283b3265d108562d4e4690bceba1bab2f50602d9b16f22c85d6e1135a634f0dd89ad30ad71f633bb5d0bbc5ea68d88b1e85d3e140e85b241e58b914cd76c5967056ac65cf5b8413e2d778cda7c46a3f90f4fb370a75076f44d05fc3643475e0dad03933b596320b06bc8768596e2aad7425cdc6622cdd5aea3dc974555f90b0a498c8f39713f8f39705a7cc227f35fea5d8b644b559968b64ea66455def2473395080355a2e282d95e2825eb62a5a2e6e5303beb5a1d91a7b9dfc95a234efe52cba1751527e6ac0ec992f85deb141de34f62c2c4a02e4b152e02e5b69c532c740b7dc695ccb143
(lc 133 0x159da4d 0x2b6594c2b29d1c998a12765a64e8705994c8bbf7d8cc5dbe1353a32fd46d93d86416ba8ffd48a55e9839ab87629e78d3239ca48a3f51a764e96721653e4afd2744ed7869e3b9c971a237ab1e2c5b10a81f07725a7dfa13e4a67073dd943d55d1fe01f93a7dfa7515b2d3870ab1cd48449d905ddfc512c189ef5926e42c0690a5cab9355ecc68509c03d3291956da66479c36e78558e0f1603d1a0af46a399cabfbc8d27390bbb
(pair 137 0x1599a0e 0x756df01dc769873aaf0ffaa5b1036ab6df310b117623316d56ba65ec329d1ca685455c105a6fb7e1e23548c721533730934c2dfe25435685f5b226f84c40b67f0a917ccfe8d0b277d95645b4f0b9bb06bd2f9ee8fd7659610ef0e8e04ebb92faa1fc721c56cc3c33e473b92852774b05557d7bb42b86ccdc198d33307c57098b90a04699a6f531533943948abac154a736419867861ce454ce5 0x115de4c 0x339a85327438caed2887bad9311284a36bab206e1f563ace62d8bd8f77dec787277039ec551cc221b5e2cb98d08e8d47c8d25c20e1d9cbadee4e19a7bd6721d8a81c9fb41eaae2b84434d0cd26dbe238d8a83aac7ed5d043ac61c295731c9b8d9c83d0785c229e4bc20a0e5d308525bf8d39c36bb56499163a49876ae558c98fdcc6b1bb0b))))))
(br 85
(br 100
(br 125
(lc 148 0x1155549 0x268b250df10c828a916e2940e914c457dc1d56c63181eb488c60515811eb1
(pair 77 0x1159e0a 0x55e103d09f47d12e4bd9a9474ab158284e126d7f9f0eed6341a99843a3c8ad8f6302a3a9803aac9ff9e0e94daf4b1a03bab4776986ed8c6315a5ad 0x1999a11 0x338c10154c3a6df55e197bc1419078ff9c5dbde07ba99bc45303fc8abe67031e79fc0f00fad790bda2af99e0e3c1f70a09563c82793d0a5706c964a2b14c35f9a1d0a05c27a3caca98ad01c79ee17b506d4638d89496ea75e1d8b9b5907a41270d18e2d5a17ee30a2c28eff7182c243c583cbb3204c9b0dea234066e2c028d22fee3b7daef8a5d271410ebcb484c298750789275af296214176b488265c596637bc5825e8bc77df512604c75a0aed2768bf215880393468d7160ca9828a764d28dfd31f9ab1964a6404e6fce45916c4ae3265b4ac8ca50b81d76e1458d71eb12163108ae1910864c61af38f18fee192b9e8326342d7064c736c7f6c6c5))
(pair 123 0x15599cd 0x3aad6d8855c13caac1d6d081eb293565ae1c3596c4d17e401e1d9456d63cc3b1ced295777a455530cb8181f28db56262ed4d77259306be5d7a2b898cbb6faa8994fb588871e52fe3be16b558ac4c6b4ba5a80cf560c58ab388772fa4439590ec3e556c461f2ab42261ab1691a61c4fb760a518557a6ed1c3591b9787615582372f0eabd3642daac96c4866c2af4b5b4cb655b17b164e2e787613aaa9ac9b5b13bb98eab20d92d826ed3583a620bf066c714bddc590e8263806c283c729ed2c5 0x15dd9ce 0x26837d07a26831176566e5c0373b0c54200eb626614184d442b51a7256a10cdaad443ac3158811ab55470a88efb2782c5359144bb1cb093221324f6fc88363f2796a716d202e0d718b1a8a9f557446bb88f4fb7a04df18283931a957ab58c36bec1827937d8aea9126d56152b04f748309c6a14aa615c5305707a285253d0fb0e35c1506ae934d580c36ab7ce1d15a3a063cf498e97a63537d14cf488a6ed410982bda1345027da67e3c8a2b2abb54c31c57399a8253cb910ade775e18e28af2e53016b856750d31ca82b543e42292e6a8315cf64c067684d06456da0c1eed81d078ff39b62522f2f1506d72f506d50e5d9))
(lc 123 0x119da4c 0x610971f2628b11752662067975e7a30865330bb2f93031ecc4f4af144b31211164b9322d89e84ac485ae1600f56b26b452a2ac17768a661560f760b4566c58f23ae218eeb8b34672a159ed761623a1c75ad0ae7bdd19e2aef0a5220882c16d964cfa49b3f0ba8c5332880bd688e12a458bed
(lc 129 0x11559cc 0x4b93db06b26e1930c79b5b7c4fa9837864fb4738063d24c87b68802efa268685ed7118935da57c3166e558a20ac285271424def25b6984a693ebb764c201bb4428b418f7ce018db0dc3fb497f71b70f15252595c2b1866e0d26e7a830ad64c01a9b08bb3ee6a4f535dab0ac54141ea5934d78b55b10b
(pair 125 0x1599a10 0xfb89f4f40a4b0d998ec8b02b4af2d7a341d15dd8738343a844a5d92f19cef85340ea14b221b53597aee4b0014d6a67870c214bb7725c68f3e5c44026d113383ba5aee231b767a14cad840c8b2e98fa7822ea1d86c9c28ada82c83c88515c3856c2c71871d2f0ae2e5dbbed9311646914d0ac2ef6c9822f25685f4a4530acd4972619a103ab184ba4b09a5dbb8da967a1164fa342e63c9fb64c55e4e3383a3361bb8e266030eb0aad2c07887878ee0793f69116415287d2b053312faac599329edc286297726956096676d5680d1683931e52c3deec29e906ab2b53116f2f7134864c4d558952c862e103b22830a8b009152a58eb1 0x15dda4b 0xa22bed88b1529273522089994843da63442af6d10ae42ed148510b6e1b230e98cc02e159708cceeab4b8a164c60c02a5998c29643648a5355314c310a2ae28615314292e9a58570a496d3272226d56c62c5835e2a1498c28eaa8a66b0f508497267d0a46cf9))))
(lc 73 0x115da4c 0xe5269b87b84bc70e19cb04324233726110884cdc6018cd2d16a615054969504c3976f8529509938c85c918a1774f26627d096288a959b066e3910e2ac3953714c906136976b927062855cd9cb
(pair 81 0x1199a0d 0x10ed93718b8cee0bc58c42b94c84bb96da4ce32591b2196082f653707b9ae572672c6612f1cf7c7712cd62b790eec213cac8cdce408a99a95a2c7b8bb76e4cc8b08bccdc0ae12ee3bab8eecf61871dc8c6ee2b94c803cb9e4461c078c807c1cb950b70d98a31eec14a1652b4588cdc2ecc488389718b911f9ec8e51971123e53dc532106478c83614b0ae5184880d066b88331d9b97e37286ca5 0x1555a4f 0x11a0561cd51b9a560ecacd7640de1bb0ebc1b9a56b284b28d5da5bae4c1ad2f18eaa7a515b2620aa2facd5c61b257b1aeec1c25a7403c2c55eebce4ce4e87531c6e5179a13d670c98b3164a38ecb935aa03ac43ef093e194a6727032b384aa2e34e3591931870fd8b25bef0dd838258761324bcbe4b287e0ccac6567288b5303a531ea2e2f85f1856330750e2999c67b7d1a03ae6ca6e0be32c9373945a99d42d2c8bc339be1d46a16d1ca1d94b7c728712f2c10e52c4b8b1d62592cedf0df22f8c3342214be3ad93da50ce8d259d496334264253932b3970c5)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g17 : ClosedState 218 (0x400005280000000000000000000000000,0x2000000000000000000000100002002000000000000000000000000) :=
(lc 83 0x15999ce 0xb32cb196f1a6c42a6f1c4964a6f828b1958acb88c70ab8f779f5a8baca77c415c55285bd5e9701cb9bc511988e9c0ba888f29b608eef1da6f6b570fcc07a66f31d22233508d6e7dbf446631366737d5871313379a123555d72a9188e1e5eb1366bbbbcc1df9a2c79d5e27acf5e9c4de1b1c639df9887e1d9ca26fa79a66b6308937b5f308ca223c3b3549bcb7937b1ac8f41d6da0beaddc817798f36d209d9364a866f137c179adc79cd648cb879acdf56c30b
(lc 85 0x1555a0c 0xcb908a36dab03607a1da86b36866f3306bc5354364212afb5b9246ba0c56518d8aacb74df962cc1a3b209f48d172401236a6435d37c526f820523b7
(lc 81 0x15959ce 0x5a73c3808686305739b74e88868e8228a1a456ddce7a197986be6453ada11796555a2865b6b3632280b68f36529b6a7cabca015ddba1095facadbf9844c8026b805b7b48c4bbb4d7eb9f62a10d53369a2c2d555dccc96218dc88517c3a1196f72f2f35b84612b9119ad6fdb83abbb1c922dedbddc6d0563f9e1d2d3c9559c51b719b9118336a31cb4cc90d5ca2887cb6eb7d57d1678e35d24ec6a442dc1368e58c7232b7a4a11e6440279c39644f2a84f33b2496f0c6237396e3e53c8a99a69f9b2b38a169e6da113196f421979e3edf8865b2cbc389ab25a3936e6bca043de5452a550ca5b54cc90844479d30df1f2e1fb54e732f30dccb64b4396dedc0954ca8a336b3d95edc3
(lc 122 0x11555cb 0xeb8c692444dfe6eba48726d6332c08236af80e5eea864c11ec4b8f29b058cd71d6277db6c9236208feb33143240d7690cde068f42137504ed8e6f2dee4209d81f31774d35de60d1abcdd6da79892d72e66813b237d
(lc 132 0x15999cc 0x3ae16d30e851180ea16e8630b0af3fabd2511c13ae493513b0f6ddcfdba165bc648cde31946d321922532e025399e489d05e4cde6622a5cf28a196bda79252340c9231a6b336e178534c15ce0dd25084399e488b68e81d85b6e14b305a51da16339bc8a463c99b2c058b83a872f9e44216233b260b1
(lc 142 0x155598e 0xfd5d24808a8f322dd3cfaf0fc4798cc5722fd047cd7708b8b919811a97a87998c5d74debd2387008db96f4de477afd9b10f5d8cde64446bd312b864de4d1c93c6df370c4dfe633027996466c6c3196f3824a4f2a699b66be67161998b6e7063821991e2620de6f61e5c4dfe6db818706ef14961cde67368432cb698f3256b0e9b3b0e263775572cb3c8f7b1fb91c57b86466461edc61cde82460778a6f26f423b07fcc9bde62de33d24c6cbdd797789ce29c8d0fc333c7
(lc 127 0x1599e4f 0x389198cb7d9811cde9bcd668f4b861ddd571d15b631d9baef34a11a28eb69919cbcf8819e6c5bf2fa633869bf345daef96c8d161c4c74e1cb67b720bd8b39029c9df715bcc623d379ed82362037a647c60810d6c79ec08d3726b8759872b31b9acb78d7c474c33cf8a6fcd34c69d3cc463172e8dcfa79cdf048879fdf6c41ea7b187c4c7774a75c3a6213c146e055dd8e433786b0dc3870b
(lc 147 0x1561dd0 0x20e3a6cc70a13e518c587da66a8e08c58644c31182b9c3591cbc3823fafb3ea79c58c6b88b5c734cd39d249a823c76d17b9716e1b1249adc66f21f275d243be493ded028d65a19d9b9722358fac6546af337d6660dcfacd189988c16f0a3a7ea8cb7c1cbb312e38d1950a3254228dae4bd0f37c110f6ed8cb8312da73ebcfd367d4f7269854ec0f0a799f5b03c6f8f3cf29faefd3dc9101bcde421ef5c47dafd0aa6f0a86e9bc343a45af998ec30da237d61968068dcbbc4fac3369ce9b00d83c58797420fad71eb979a4f5c21e9ecd41cb87d2be60b5cf591b208fb4e524f2494b8f3bd496b378755bcb704e5084bf9acc3a1adfa54e60b34899
(lc 137 0x19995cf 0x3a86f379378c76bf5c9be74492df3a0599bd716cd79d3339421771c65d37937b9f1c2d4dedb4616e98e596d30b2c6165972950c1e275c4a05a6ccc2df0ec74db9c3274490b822179759988364c6e789e83ab318c571987406667a19b1d6853795f364830ccd65c82c34739bd73ade5664626a6f11b8c17d0cc46496989beb99924d71d11d683ef24742d66d39d1b53793692661d11f6833bced3633911c1620526f35c664de638b137b5ecd0dd47042c3ee1ccc54d38bf37a1514696c8b3777135c4fd5f618f2f83c14e6387d321da998a854dbe6d2d20e5ecb907b728bb23d99986425487d9f591
(pair 162 0x1199dcd 0xd424b562dd45876e7b47284044d59f1a91f1c70edb66db1d2e796dc1022f76ce4bd6a5be617772a310ff8aaf19ae40f03e67638b6877e6519abcd2e39364a842cc708b19ac71db0d858e2bda321f225f33301afa3d310858fb61b331d84a31f3bfb0b768163ef4a5ad410b52d5981b8573dfbd37af42c0beddbf33cc16278b2235d9885ae21bcbc3a6f0c0daee37437b49bfcc2bd1859d895b628eee5a59d17cf3f1cba10661701633dd36f2e3ed91ae4fcd02b85ed723c773d7 0x1159e4c 0x5dcc66b793a81d19e389b3331c76c6029b7726c73773dfda1104436ebd6beccda86625bb84d4b8e842c0b21c0f7da6c3b31b2d370f4d26ce4a7c38170f0aa2defed1e40f65954da138a49bbdad4c9d482324a84f26aeb8e094af79421b6190e1b5b30eee3ec6c971c6ecbf3))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g18 : ClosedState 218 (0x1005080400000000000000000000000,0x2000000000000000000000000002202100000000000000000000000) :=
(br 82
(lc 147 0x1559e0e 0x1cb1e0eee5b6f73ae837eb531e73e4f239e13687b1a89cf757b92cf7eb99e996149dff229659cd2c11cbf46be59673eda21efcb2c1eff367c94ca4e0efcb2c1c194ef91dbad1ceb79db5202f99965395d7e7096eb47996737b9964b4ab632eef75653c867d4c2f3e56be65a6ca6eb79fbdac912c8e1ddc8e5a8ea35f6a640f1d4c8e7ecefe625829cde63cfcbac1474522dad9225b2807a5f9493efcd291
(lc 142 0x11959ce 0xb60a6a9b39a8db71f607f615223c66338f04181c78d61ccced19ab845b683476e2487707573a9a88e1210a4394c7653d7e60cf04dbed0d46b5721ed41a20cc16ae434655cb6610e9381947e27c7f9819e2f0e81046a21d035731e2b9ae1330ecc7b1c1eeb4385920ae66320ae665a5216f1076463251f37380b45e63319c247c8ea3ba39060e4b01992828e7307e5728853d363b07f325078f005ba76a2a4f20a4e8c94f27df78f419454866a2fb1987226dc0e529b0f3c7b1c889dc52daa503ac239d192308579f683b060653b8417ce4ea8a902adc1cb
(lc 152 0x11d99cd 0x3ed8edba520c16759112e3c65bee1fb5bbc75dd9973603dd66127edf501777acce3963b5249304fb2963c8c5fc80fb8f53b3984bb718e952c5311e95363b28d3e08d1e6d94e8e3f93b8179094b883ba088c97cb2ccba70de75c9477a7d67175b02cbbcfb14c9ffd117298b4ce8c03d3666fb6be40eb0a1f199f6d5ef75eb7b
(pair 157 0x11959cf 0x7bc23fcf5196f79fa7311bcddebb866c7d37d42846e208b1e163c91716a493895f4bbbcf34e0a5efb1ff3d4ece2731af96dc19f6a2709facefd72470bf0a7f79cceff908fe417f614a3499b3b8f38236e7765d10a72d49a249236d9e6cb828f147779d7e6cb3b0f3d62f5399811ee5d69ff778f33b86fa7fed6c0291398580122ed73466d8663b82d18c729d3b575876a499e3a14ccf0a337bfcbd82d8eee4e67a09bf28ba3b6d1e36fc8967759aef3b398b6672416ca52c86483df345f6dd821936e324e754728a8dc9cc8a5 0x15995cb 0x3b4b60468fed7da0fcc16e432eaeb66d99f193b816cb3a8f422730b65d3e978ed53ef64b04735bbca7e9d6c77f365c5c09bda4bbd0b12c43041dcf6f796c966bdb441d1296d2c5b75eb03a56e1334e9868f691f3b7))))
(br 72
(pair 142 0x155960a 0x2dfa083e4a75c53fd0a2dddce241dbbc9e54e9ceb3ec6195fccaf9f65bd44f38bc345bcf22273e7c7ec5f5afb0a3611148b4a63cc094c2febae0b46bf2e02447bd0405975bca745340cf9916e984a7fa0b51fca6a7569766129858d14e0c936ef23dd652d11d 0x119da0f 0x3ad1d7be62896f474a1c96f22798f382470dba167720be459f996f3cc14d14c0dcb595d8b616808529f93d0e9e5641d0d9121d670419f27a968edc41fd0727a3f596f782edf306c3d26d5c64520ac277f21356f2cb2ce7046bcb21a29733d4b443b8773d028e86c3d66a2f511938b0d2f98bb53807852581d671e872d0746708fba2a7c9114c94f785b02ade05ab968154cf4fb9ef095ef0aa71d31d84f335f2529b299cc5305eb1b935476f98a639f3a708a4892d7b8d9c14ed08851e6fb07c14362f3b52411f349a257c6c39f30592416171c8ada355d970111f30d157f32c80b2e9689e84b82cf4a2cd22512891294bcc69bd7)
(br 77
(lc 152 0x155d58c 0x12a8dac4b5965dbbac0795407aab51b0d71cbb11e3d28770f56c0d15e365de43d179e4b94e5db83a49336106cb67bd6b3e6288cc094805f63a0ee10968896c2468e91edc73944f5c4a43d3ec05940f25f3e1ea1991cc661fb29d84ed65538e91ddf90927a3b1b790f6bbc77d63baecccd6375e7d6bb35fd9f6eb26a74b266f5976060c79fda3a50b
(pair 142 0x11995ce 0x23a5558741b586c25c932db81aeb53975862d0340de200bae0f41c2a7f3917baf36ea7f0d3401e4ad54f3df8e5de3c87eb30834294f2af51c7edc741da58df99b709f7601e327b1d0de101e47191e6648ea3abc570d846f327c08ead44e0ebaa5e386619e103b848c5b0a3519edc5b23ddc394f9 0x1155dce 0x6616a3490c81ebdf30944e473cc4e5b0d3d16d341dc8e4e5b1b720d83b2d86fcc1eb89d8798693dd86c2dcd385a2ef7dd294e2ef51176bca4f56c5b253b94586360d85f359095e6721b051d0727b0d053d0299f5dc49d06f0a0e1858028bdec0f057502cee16c9c66e22d05b0fac059dd2c19a2e2d7cedc06d34b427c1eadac99184cc59b093f13e4e1de6ab25bd714fad9d4298fc6cee0cdaa511d8e19c79483fcc5d92c4b288512eef1e3df0e5a06fccf33de4fe0f5dfcf792cb4238be100f235685b454f91d7e42947e2775f99ce4d5))
(lc 87 0x159d5d0 0x2582e4d2d72352509d0d2ed6cf5da3887ae24f774ee68c2da9e8c5b6a01077a7abcb6aae4dd0d7752b6f984d7975bb9a036ba8bdc4b4660515f12baccc1fdb7c0c180694c0fdb0edd6e408af00a0d7a2c8de02531af2d55c1a750daef5f3281a9672750be76a1697557cdedf31ba027a1b7c9aab81167fdee9e93bb46dde6721a3361067bb060694c0d7233ed5d0660ea7e216374c8d495640b9641d4e25abe626d7754c897859e89414cacfaef0c938f7f570c9
(pair 127 0x119d98f 0x1cd877a754ec1837b0c7a6da0cd4177be6711d64be2ed2ec198c82418bb88da4119837b5e199194f19b2aef5d718b9c40bae96c1846c37138ae81465475302fac66345b7be602de87a65051d12c183cb02259c6745a71b25d0abc1f516977cc30e5593096a760dc72f74730de39af49721c656f2af6b53b4a68394960e52e2be9e1760c5ded6be6792e9e5956f1ce096661b29749f5df069436c4ffcd77ca0f5a96c2e58cb7b8c792e08531df292fb7c8e643ade551982167293e3cc963aeb77c1a58d001a7a5a500eca9496f30439b2fcf6ced1 0x155960d 0xd7458e39a4997594d4694ed08c3798f290df7631fcf851d617f6482711baaee4a0837ad94d1f20c8535719fba2003def2405478f41b5bee5b0a2de831bab7e38a2836b7dc83614dfbb20c970fc7a5cb)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g19 : ClosedState 218 (0x80005080400000000000000000000000,0x2000000000000000000000001002202950000000000000000000000) :=
(lc 129 0x119958e 0x94b8afbd08415cc97064c6bd8af230f92eb99e8578cf85bb7c4bfcd76d45b2ac5a62d5ee0d5cd64294fcf681d36a50b2d45b7b9283829b4b43dd6414e74a6d9d830b657954b6f716556834bd952887551915e5a53f30688074a26849062da5d1e558e68a09f3a6a5074c30641f1510c896b94a212512bc42e22daac4a5cab097141a55d0bd8ad26aa2832701f8d9dd14dba8bdc43ced8f3ed8785c653b44ca698da53e6ba36f11494f2eb682adc181
(br 133
(pair 81 0x11599ce 0x13a946d211b1904694643659050dc3e048d0caa8ee4795e358ca384bd335954cc66ef086576bd2ec8ebd0df17e1b5ac0e35e5e99cb44d3699f3e69b8c0e434f0e259291a14d33997aaad4ceac0a199ca98babd3988d5891a8d51b561ad5e730e2588df3db66b8419d4eda5a0d81d3073d5e0b9182486f53a61558bd333987f381b1dd0eab232ad35b5cc9d29f1129e77ce0929c6d9ed033f3e5523c0f4f0e0af6bd4c3321c294eac47768446779d5715e29f6b91903040a126129d5250670ec2e6085c84c39297aa76441bd5d993d 0x1595a0f 0x759343aeae8fd3a6dfde332cc51245ee20402ed00f3daefac3bc0f413dc39d687bd55333184e5db5320c8ce1ca62815d0874330eab630f42b9919c686632c787bdae30cd594d6833564203956e7210bbd1213bb47a21f0570bdda3a8d021d52cdb775a21d560e01438b416db7a661399016771943c56225391b4418d45c21cdd814382ccf891)
(br 125
(pair 77 0x15999ce 0x1d7e675a2999f71dd56b320c7a366e9587703cea5393cc5de770cead6646a0dd72b4a0ee245714258d2f71e366b0f63a1edb4cce5d7274d78301d3a1ddd701c774a96b3134fa5e75ce679b880783a5391d03676a74ee96b31212bcf88e257239cf5c34e3042b0941c774b12824e46c56f66b47e0d48ff70cd779dd2cd65d86cfba5ab03b8126a5fd2aac45f327528d9ac1e9f1703d3ba2f5843b51dcf42815c87b8a96c8f35d9ac740daad1ac655de89128f3254b13cf47256159ed5667d75d 0x1199d8b 0xa7c3cc48ccab05637ae60d75c1d13a2b423deba0ae904391985cbb694e8eae87a42ea135da7a835deb98853158cc29fdce6760c9d19def102398966b835a427893a42734189453a7e2ebd90ab4b8f466240d057b9e2599c9fc7b06f9d1bd75ddd)
(br 121
(lc 70 0x11559cb 0x28838d44ae2bbe3ccca652511e8eb9554c8831d14475ef1ea54b0a6872794853eb8447b44eb92c1fdc45cca4f0d0b52ca286ee09e534e29427175d4e434fea562908907d755ea857a88a4884722d204c8e38f20d494d294f84e07ebd6b62d944a602c216ad9841a53423aad835b71f1b61ee3c0967b8e0c4ba88f70a58754bfdcea5b56d129f30f53d45071b
(lc 142 0x11995cd 0x55224b81708e14188f1a93c226b84c85dec446454469323355d470a0d2882834789f28b886c1e6923d0641d14a352399038f20c76c53aa5c058341028f253a81c3b81e33e4f7dc2b55306bf71a928079188fea041d5e913308ffcfd10a39f53d1191593c6a20d4f352347833b4ee9c40977715e91330226a8ffcfd10787208d6f50625c97742b5e90910ac0a9
(pair 52 0x115998c 0x30949975e2807e3ca5280955e7a4d29a7c255de8f9cbaf4eb6290cbaecfbad57958b33ac8ff0c520cacbd03dd73d1b085d77718f4a527220d2d3d2cabbae83711b0774b03908657a8fceb9d741a53ae65d74f0354ad810a588a49a1175cf69f14a9e0694d3f4e109cd6c228a53d1e09e9ef7071b16dd72b01e3ae0f1b14d54bed 0x15dde0f 0x14e1a52290224f0d29cb958cb986b52bb46463d0694e5b6052c16a5a9c75d85c634c25a7dc8838d82575f5129ead84abbc563c8741bae7a36598844f8741bae566d9cbac216d158334abd5dc669ce33d5b36ce46c09850682229ca08d873668363d6c8d100b48884448537581832298f428da3da6934c1af5d776a8864579d647d2a0d0e520c8a6d4e5d6b64a391b0246997a1a2049141f6b5e3af1275c350422ada275c088b47b72e0682f291d7510bd2c0f9d722d11b4da7d2f)))
(pair 81 0x159a1ce 0xa62f52fb359698b65973412bc195d01e653b9a6365d81e670897acd98cbe5136c8c673478339407f5d11ccfc0f91f91fb22096a3daf0c764e61586d76efc3910a6c6d333e5dc1e190db1eb331f6794e9e19298967aa70d96d747b195984fc14e61ecbdc225b1585b53698e6ccbb9c94e9e97984a6875d0294c0a6bdbb0f94058759d96a31e87226da74e556087366ab31e8d2211b989746c187346b1e44199ceae0e5f47905944eb9b8a28cd90240d4bc07b36625fab4b897021551f0851fbbb92345b0659ce8d4c91cb9664b2cc2379ecba75ef2d0961cb6a769f4bcbaca6663c7363c8d1aaa9d071652c14a796ce66a0f061af017235f14394523ecb9c12bc0706c34722dc19cd742589f8f55a0c272dda5 0x1195a0d 0x46b1af482051d62108ea0f104bcaa79dcad46a50cc464212646986cd74f0c8ccd6ba0392d9bbe29e3af5c3aba967b590587f0824eb333902b4be9f1d72339a794e43652d9807eb650c86c485d96c8cc9ceee3ae4632941549958442e3647a32b32cc14944a0a460e16597aee384314a0a3a02f187bdc764cf1589a648cb413cac0d5df28c6bd118533023f5e3447bd2ee0a323a46e2d60af3219dec187)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g20 : ClosedState 218 (0x5080400000000000000000000000,0x2000000000000000000000081002202950000000000000000000000) :=
(br 125
(br 84
(lc 152 0x15595cb 0x3cf4889e6538be9c8279e922bac8d75a5223a16876cb09d2eb8eb8ee2912a044c42fe7c5386f98c8953303be119b12c86fc4bf71d11d9663ea9620f987b8a3b2a3acea2a51b0a3821d75b49294e28ec3ad291fb6b
(pair 137 0x1195dcd 0x32e2574840ad4dae21133a4e909a4cbf17d1f012845b37c2b3cd578dc5fd78d7f79b38ce1e0d18f30ae959b1a34a399a668752c69acdad7309e62ba4c60ee82af31b13c0ce2febcee872742b3303b07cdf1dcab1863123379f5c13763334b3d9ac8454c9464b7987bd4e764b1f60f2b3593cc71d9eec863757983c633dc3c64aa53cd64b3157b166b24f25fdf58468cf5ef3893afe6758499de91 0x15559cc 0x499c9bf983359c1a562be70d8669b0ec6e340d1db5866bb1db181b7225a539f25897baf312cd64a97fb1ac9664fb358da6b32e095097f77d8d7aec8a0c052836b26b733a45cc411157dc68d7822443f1de0803046c82d6e479875ebafe675bcc9659b5a53bd235de7358666b810d664763322f33ccd7090cc12743b79259904f591066093ae5e607489b2a3b7986aeb3b331b704f3474b62f7))
(br 77
(lc 131 0x11599ca 0x1ac3cc27ce633b21270c48424c825068c0689fcfd703a0a82c46bfd03a4eb1ac4e1beb80a3ac5ee768ca8dba0db4632f38e94626ec1d03b4f43d3bdfab
(lc 134 0x11555c8 0x7a7bc3a117ef93c1b070c81bfabd8254690df5c048a79e7446fd8ae0c74030528cd7ebaea3d28a438385
(lc 141 0x11d9e0f 0x74c5d72b0c7cd7696751d8adf6cd0ba4ebd1a45c64331a3a055915424688d192ba74741af8d471943246392ce60507814ec7588b384ea653731f5e2804e60eee763d068c848f0ba243d2e867e731f5c18cae259a828435ea7a2bcde741a31d60a4e8ac63ae787dd9471996457ac418af652c1dd0765d42c68d31a6305bb07066199593d4f8a817ee25df7199768b9505ff7c21c282211d2d08feba8cda8241c6ee9f697564975d3a20812df2b0a80e4ff712fa352463ebc51b
(lc 71 0x119958b 0x19864563b8da468654724250d5950cb4ac86623e71f92b5605ea36906bccacec31998d2a3039dd56970af9d0a258871d21a30321792e2ec21942242a19368e8db7ac62818e354fa381e09d1ff52e0575e639d1b
(pair 148 0x115598c 0x2877330c9146448ac2b790a1d714f70399819c2332d6e95bbe6718c1beb80e0d121dbd78af22b332f5d70b9a190c6c2254666b219f90d20f11fae3b891b159d78d3da1acd11c0ff2149cdd16bf4ab8d19114cc8d53e268c2ad66e7137a559d68a662a75a2e10abce2b0bd7fb 0x19d9a0e 0xae054788f022e89a2bf5d3aebc4b39ef4480a2a2beb869463212cc892f60c74011d75679c085191d09f518bbd70dd4b95ab3aebd45c0bd1742772ac9664480a4ee870a7a7dc5eb9f6021d4555f5966670819fb3ed1fbb590ec665638cec28cceac5777e4ed79a8cf3bd19a27126628eba1ce7e639951ba78d3c8c7ddc5595996636453ef13ddacdd6662acceb32ae9cab192ad662e1228accca8478d01f760778b8435c970e85e453bddf3390ebb55bcb9ffbcfd3121d8ef2b20e21d1d8f43e29383d4e83aac6bc3ce79a158cc2155399b340ed18cc52f404034ec219e0ccec560a4eab07667aad2c7588abbd01157d6631d836d)))))
(lc 70 0x199960c 0x2d215319885c895f70851abba36ed3976f236242b4ec18e4f30e68dba362402ed83d2097d4f3cb8a621edbba3668430eeddd8a096f7aacd69a45e7a359ed574e06908834be6332b0cc5669f3229db3aab8cf18f39cf69a376dd85629c69af751f29c199586e340d15f6b09ad6798df18299db58a70d457995824c6c237764e349095bac29d4d85e71a6304a51b3ec66c2966bebd7
(lc 133 0x15995cc 0x1ae821c64fb5e0429c6a0f68075d4ec0bee1c674822fa486097679d768dd2418b3b460a70509465ea8deca371c1abed12091920825bacf78d1d21fd0e31d3386ac0649a4c641ab3f62f008c6020e128ad202ed27a210e9ec4de84e6936dda34095313c59da3156a62af1781056199cb6d38564be1df9d1a19b6bdd1833610ae9db46d31fe7028972a4d1304199d866da759ee39f842743a2b6857bbded0d486ac9d1ec1de68b4636bce7b3dc0fd655de6064b1
(pair 119 0x155960c 0xbd6e83418d06f7b546dd421e6c2679644a33044a1275e72d920160d1a7406e8c65971a83ba0d46ef4960c799ac16f467f7486482bd07774150ba40b3a15374750890d217ee9d198b2cdbd25dd498328c0aa3198205195e83b4605dd8d35fed58bd8a06d1d8b8e20c542071281ccca8f68263658dd4d694a142a4a2531850e705dd76bdd5b1 0x159e210 0x18f8d79e7b0e7908a3218ddd66e91202bceab9e9083daba2f349d7d3635c1ffedfacd8d00eb3fed9be7dd0f5e705e0446b7448b487b4159df9f5c6efd9e69633109899a7589931435c7a12fd31bd1e6da6b9059bfa6204bda3d223504c68451b74f466bec1fc242798966b07c22ffd07b1bd6870a4b35bdf217b8632582891fac22484318d9ac14f55fc6b25bbc1c199095a6c0f54de71a63251b35d3f5c1eb768ccd1e88fc243d73b4c207f7486f5)))))
(br 129
(lc 134 0x115560e 0x20c9f94c05469204fd0fc78ad11efbae625990e77a5d2594cc655e6e5999137aaad39c920f104b51c1034e65deda24dc6526e67d156a8f1e5326762883029201f450a4ae64b124a9c99d27d82785e07cba4dcbada2ee12cce64b8d248db04aab339f6ced116d25661b65fcb6e7067dacc764bfdab
(br 141
(lc 73 0x155998a 0x391384198f1e1436e61931a120a48c6846d12e07411232e4b36c1e26136a0c99d8a20c9e5b3ef0bf13b051f73ab2cc4e07106b5c4720547dd47bddb99a6197dd76e767e38835a4179f1114f78651fcb85faedcf29c45d8555b9fdb1
(lc 69 0x155d548 0x27456623d1e4a61394eb58b0c917419c79c5eec4193de0a10367689c566712daccd2d795e31798e3074cdcf3bb83
(pair 89 0x119560e 0x41611042586aa6d088317b169074315182845f95e25e6943f2baf1379a4e056774d653633e4fb817ce057de3225cc62d2694e893281d8ea7fee6bd45141a5e20a1ebd6d1e28ad8ebcadf7aa66bcdcc4e8f4ac29f5be2b77d37f707e2d86946fdfef03dcebff2e4ea1e1eecd43e7466298f7de15753287e518acb4cc7997d99a3316aa3e11f3d6518f3dc2e3990aaead11447be70e7472f0c9cc961ee98d9d1cd66ea5b83bb 0x155998b 0x1153a847da1698216856853a0b51f056848b3ad39783c479b5c7a099d63460cc505c9b89e32e612e7bdeee455234cfdb1cf319949db6e62b4ba9772240a05610d01af23971c54ba10b3729739b13d0b3ab1429424513b14bc16e38a94aaf2827b327486c85a6395cc112c4fd0f592ef3096d06342d25ced5c1d1)))
(lc 99 0x11595cd 0x3885a65ce62dca84736229ac9cc5b14827b964b30ff285c0a05b179350e512e39a6e7a2d62299ee4b9ac5ab9946b14c879429d0b92cb339f686a5b0616deef306acab65c09ab65d08145af69ca14ed531b34dcabaacaba2e2208f51689683a2d35d8b9d193a831c8ce8307a8214b6e6c4057328998a20dccb65dabdd
(rc 71 0x1559a0e 0x8355d231697ea0fb4ed065ee47a5c55a3cabf2e65592f06167bf4bb7abb4b8cfa3cd3f3b744f21923cf769847e692ef27bfd85d9df7932d316dc7565688875b16dccabb32af4c48f75392144a77a9738aae0c79aadeee64d8129b47a5d9ba7743f507a5b7e641a4a98136ce4275cf6d5853429d14cf4fb152d8a14dafc412e7a1cfcf6d11da4bd1a36225c66f9e9312ac2bd2060cd30574585c42a15d10eb0b1aa0b79a4b80c198b89cb0e907a0ad9ba8afb688a6c3262859d84732b47b4d71375b599ce0c399529b0c9aba76d
(pair 162 0x15dd9ce 0x148a994a7146d6255c6d16911f4dee84de9bcd6ce603a9ff515744d37deb25319dd4ba3c2b50c96ee680795751c4ad90d892e756799cc32d19ba6eac0f5b7b8a4ea8415398a39d5d9857a62ad0b4d900faa73e7461ca1eebb7d972cc191ae84a4768fca2dbdd883254fd73a46535ead69854cadd5811540fa4ab696d1e7a557a82ac7fc7e3495798ecdab66b81d8f9 0x1559dce 0x329fba420d2e2bef5fbda14e28e2e459f52dc57b86d62329cd50a8e6cd57148f2ace25b8afd13bdd0a5c14d893f9a20a94e2964e6f766b482be75a52fba4e88bd0b4cd39dbb99755b4ce655d9893abcb4c69f1b221b32a057b757ce8c20e34a23394e2f7620c92e2b55d6cd3034aca9ce90aab47bb9ab02145c9ae14561965d6c769af15e05ba0edca74a34eb74af1029089389cde638ad8183d21dbedba08fb9a3697680fea0c05732d9c8839d39b68b62db943440cb9951cde41c965b93561cd3a434622fb2b31c89c568d375ef10b67325d1e65d66422da31c80fe2595d2dbde8984c20af7356a112a7f01448b5ba193d5b93171f)))))
(br 133
(br 89
(lc 134 0x199554a 0x6537a251c21e733053d118648d398c808ee1d212db40b95fa3d194c896955437867439d1195680877a350473b68b232a5cf10efb19d2a3f38e8e78b4f402398c8e86f091
(lc 139 0x115598a 0x38cc8eb15181d8d18c1fd09748662d7dc53d08d23b233398638e52670866320e8c88e1d9bb11e812c984e6543225acc11239ac92d2a1
(lc 124 0x11555ca 0x42d2456922fdfa39a7b4510544c6a39562d01822385aabaa32978c2ae8b4808878b911d1a74469f387bcf7e0e294b92e347709185aab2a8ee7bd2b49a63b9d6f794404aa385
(pair 130 0x11555cd 0x10675a55d1012215538050e528a4e719698e02ca9609d9a4b2266969a64b9da241fd1d06ada368eccf565522f5a79937ab3ce28ea932bceed075e776a3d57719691755cc78ce90951ee3ab02c4320e808a594060f99e61a9cf473254290ef2a5b3214d56901f34a84ed12813d 0x15999ce 0x14faa8eec462c25ad200f9c2381d22efd3e7de3c89f685288f11c460f0a39433a7d1d28a586ac10a845a56c47348ed28534808b46db4276ac41ab61337dc68ab9d277ec17420cd14a882668b567e8f44514b68c5b110d807cec516c24444aa3638a81d2305e1fce8394739088c1dd1dda14db57444e913ecce05e0b9168c0bd1ab0884482c7ce5b5ae6188d69f1c2a2d04e95b0223d7380e9553b0abccb631309982dc6b2f6217e3894b68477940e7c71d9a5b69ccc471dc47a7fb29c8e36bd95ab320919a6e11957094b9ee3028e293f3b8efccab330cde68eda0afe6d311984cc9b8a45277eae3e26f56296155d547820f71c5511e3bab73f4c03e131f299a54b))))
(br 81
(lc 72 0x15959cc 0x34c64978a1eb98cf956bda79cc887312611691a70c92c32e729804a67a21c07a9caecc2bb0a458c193b82e4b044e58f852d2c865c80f31ada99daaa1df2ab29bf917e3b101cf31586eab2f5522986c0c10292c642a2d8e4b637e661052d94b98d33ba588254cc50457a1585d07cc66a882222a410ae641324bab6d0f46d89398aaa404f52e5d825a38389d2f226532888af55d49c408b25a0b92eae0a5
(lc 67 0x1559a0c 0x1c8c9cc45abc0d2955b9891565a1acae6e072a929ac4a3b721680aacaccc6bc04751db9c1b94c9e7069340696e984b99a60a33648825a8de76d2d034daa61374b398cb6d58fd9b81e47f39aca9820a95666561cf9e826b4b156a78d36a08da820f7359ed
(pair 77 0x11599d1 0x23428efcc64472546a5876c20cf392d296132029ac67085a6b521cc6589ad4e54ee0332d295b35b991ca7b25e91ccc3c508fc2e31ac2984249bd4333acdce252e6713337c870ec46662839d88296934ef943b98b2a1c2b25994664b620cb68348cf3590a5a190cb5f26ff7e119f4511d166e6a32b2a6a894b620968ee1427f91947f7dc42d91c38d6e2777306b5d3cf09187a7bc87558d0b6463551dc4ac79ac08b28e3ba6eab852c1c31b9f846b9d1b29685a7725b9c3331e29cac505e353bb99374b196d34d65c669a58ce1ab06d7563eefc69b291ba80e1634d6e60b62f698092a0f98d95612a2b929e6bea998c6769a6cfe46ad730777df57994239525f7fad320101ee737bb 0x155a5ce 0x157cf6d8db23057312c49570e9760851bf475cc0a6dc6897259b7dcdb7b4525d1cc6496db045d26ed617ae78f2dc683de9c6ae7bd6d0a37b6386cf38d1d2ea93181445ee79757aab8cc69b44bb19e8438caefadb1e190cc97efee5b439b6858314b4f3a34da015ceae319cc94738d1d122f7cc560ca5c55d374b80bddc9cc532f5b42596d5465cf35e5a36af55716b0d6c53d1347a1696de7e2521af0139f99564d3dc052db6097af3c29014b4bc6d1552fe3f043985e8219857e6736da71770e2b017ce8255b6b9bdf6b1)))
(rc 77 0x1159a0e 0xe6460a02835cc0505f06ce92094ca6742ac2b9ac94d0805e66b208e67096471b67829d2ee90e636999694d3a16a74a6bb1459eca1e23a909cf2882e6a7a1d7757fa2502a98877b23928114c256bbb4ab348677680b5ced1ec6e3b6999586b84bb74cab3accb568e55a5334b0ce34896bd14ab00b94e5ae3d330ed6bf419db567915a47af7dae6c40db068f88ed5533453a91c1507f44a244108ccc8f872519e3a4824736883d41483c57b4602538d2cbd4478583fa842d3adae234ce1d820ce8be0fe81599e0bef1ede8948a54a602fd092f404f68c3b2117a0f0ac66a7f872996779c25de94e2e438f984869e08298b5cf46deb6f6b1f3
(lc 134 0x11555c9 0x318e6338d1cc675a19812a9910f1402664381c878b64648c594a1b192c8c810c8cd64a964cacd33871763aea1b228cf9f0f1
(lc 124 0x195998c 0x5672168ea091476d782b2dcd7e8544869d30ec3b0da7034a457cad740714a3f558031ac786b5556662e4698f344b4df9d1d22a74049d0cc51dc20ec77aad24576d5b5c8c2541c798c3d8d0c6bdcd3b6748c9d1efe85
(lc 104 0x1155948 0xee45e02da15c10ed2f9946ad7311cd514f720d599
(pair 130 0x119558c 0x1c60c8ceec152171aecb6a8bb2d158bc446b9e3d1ec329bb914fc7781e669b8ca50573b25f98e8aaabfd691dbcc02d2f36d25c16211abd3281a700f016d06bd9982d15a35e80f98f32d139923 0x1199a50 0x4a5aad129ee02e98702392ec15da3b2ae2e98eb35bbcf7807a8eb1446d503cc2ab8b4f82134ab620b95299a58bb8d08d41a3ab1969d8f8e716bd8db7b0e18f121e8c4dce6eeb5299825046608cbb727755bed8c034cf2d4129d04ce8c31d5b083c39046635eb3e0733cb411bac69c9eccc235ec1878a04b198f319af7b3a169eb984be78b62b83bc7f15c0f01e3bc7e090e0d2ac69b69cea121500a3608aec52998332d157198457afd9540dd18660b54b469c6e18a3681e8bc9433027be6255d83a0d23310a9fa2a04ec2305e32813b0ec0246fd1d58a53d953318f9462ca23034862968c4639446056c198844dd825841de50982c419b57591d599)))))))
(br 137
(br 81
(lc 134 0x115598c 0x3eeaecc08b1aa956c266bba58bbd50e20e5dd3594894a5b204676a9295cdc1ef19d52c1ebdceb66b29a111d92f2991da13c79f35942e3cb44b3a71611741a6d4d32ea7d181576ca438dac24f55ddf51f69173
(lc 124 0x15dda10 0x1d7aa36c8c2aa7aa9473e940f29093cfa5c28e329116c11667dfcdd7aaab438a7aa87fb04885c67a598a7dd7e9e63072cd0f27221afb365d955687829453a90db4aab9771e39d75587bb88dab25108452939d75399fedb414b54a9e709125ce0d21229b370b4aa4bdd77b07a972b4b3229d2127046a7e124485ef4a268b4cb890469e7bf6b195625ce84bcba108475c4b60b929f1cd394e5431a0a34a8d4569eac6508fcc9a5a6130ddcab1a44cb8e60a1085cb0b2cea50157bf38e44694c65a046734fa5f22f25bb91095af13735bb1b0ee63521cec2d53bd83aa7ab32f715df29a64d0904b89d89d1d61522955a110a4a0b88b71ca99
(lc 128 0x11559cd 0x308ad56329947766e3968970aaccca44d2eb888e85d70db4f25238734f23e3cb43bbee24c5e3ba38452a915446951a2ea3e1f309731a0a3c3ee4a39d476c62ada6da69e1a7e14b0d5309dc76ab278d32d0cead348b3447417bcdc4952eb87b859a1175d845aba31c8b3441ebef79b844f71f7469b51d76ec2d0911c9505271f299
(lc 130 0x155d60d 0x208a7d1aee33f6b29254f03ecca41b5ef6a10e46d54f337209bf4f279a9da0f0b4c6aeebd5208d87db9e11f2297847af548e490b4891a569f99a652c7653cd772df698428769aef24c7d429f9b4c869e4f3aeed5589d4aab4243aae1f0950f52b37
(pair 132 0x155958b 0x2ec6d41552d95466094a53129dcdc6d2aa108b573665239f2d1dc22cd07c4a1263e1f8e36a1e08a13368cd427eecc3192fdb34280a2a30d5eadb3fdfc26eda07d39d26e519681f1de4bdb98432504a733012c54ef62eddb92eca99 0x1559dd1 0x151291d2f045cc5b2b4b7f76da3e56681ae31c6124e4de4937825d8c7cc7be629a66d33b0938e7bbaa526f04f618f4e2d41f32699b4ca808e3ec72ef5793422f7fab4e2f1745d369134e769c6d38d994b10f6c7299b974e26dcd2d0522b3759f50ae3aed0ad84a7b49738126b0e76104349e3bd31770d0a8b4a6856f2990c87a0d4e8b4cc53c39c754520a771d835b319b1114bdec421da1c87d326e473b8f664890e26e5ccbb132e0a845a7a0eeaed321f139769cabbdf6b682db3cba63e532b1cf73d99187ae652d33631948cf72744297120d4a9eecd9476d31389ab33dccc88764d3dcf528b365ca6da26e5dcb9114d673a068539bb68296835f4f4bce66516fef94e6e860b9)))))
(br 77
(lc 134 0x119918a 0x3b44b59c3d74112d66c3c49d4dc632ec7407bd2338c824b47c5ccad1d8eb999c7084e36b9e4630868ec4613c9dbfd612e54b32a08c646eba699
(br 123
(lc 74 0xd55989 0x96664225599cb0a5c25b9c4b45c8448a434b387ae616221610755be716c9
(lc 159 0x15594c6 0x1e6bba38bb8748c4ec62594e47caab0a89ecc1
(pair 75 0x1151189 0xd78da5739824e6422ba09b69c593dcd7cd1c52c705d3b124e91b9dc4d36d7b 0x155da10 0xf30925c5a926bc572386b9d84605f87b50ecb6cbd5299a34ccd745af6652089156ba25dae2deb865093d91a0999845a4e1b535a61256358c06c69d4c4ca558c46e68498e75b34dc2d31ce6f71575e53318c3b05f25e36089d28cac74b8dae7984e4b4599a617c978d828e69b1f0696def883cfef0fd4f6609e354b4c20d985b658e7ba52ed8c9262134e54b21dacf5877a6f60b434e71de53eeca43e35ca5a529653bee2695ab1d1b46dc26159a089cca8e7b3186d291d416206b08976bf5c25eda651d9237c2718cda3a8215c0ea53185e3de5f8edf0e7713b0692c0d20e12bc0dcb89025298c62cabb04ba91cc6e706e5f1298e7536b4651229fcd24274b1a33467c96d30848358c6305f05ecb817e48543a260a1)))
(lc 131 0x1159d8b 0x74ad4b94f2729e0a1682b98ac2a4baac5591b896d91c41a5aab12d94ca141b84cd8c39d195a69aacd78eb110ea3d33188ecd3bf16d28dd656b698c1d998760ac6b3eb811d1b98ecee1ee97ab7b137c26b4975184b1df59888db46143846e25b658c1d9b4744b6112633ad6659bdf881a3beb9998f14fc7c2b33ae1c9d2823ccdcc570cd8c4dcccb3614bd6c1
(pair 119 0x11555cb 0xcd08d280f3ec561c157bcdd0711ecb9184847252d92b5d790bec4deb45923a7d2f86d33c78719196a48072326f24cf4128d37699981d4162234bc68c6a31668dda46d7ab 0x1199e0e 0x5533ceb75ccc1294333b124eeab350c6974912169d7c2ab334b155a6ab123af54a8bb8930a778a5b218dd6caab18fb4ccab598aa4c12b1a75425ead90b5d6b36119f2a8aefbed3a302d5317b4fae351c5199ead1e9d71ae67bcf1e9692e08e9e473ae578d04b3585d7119541d614711adf28c3be79251aee9b89b9cfcff2371f54cc4b1568c23ebab5cf2ef8a82ddc28cb5845566e7f9c4dc8fbef55d62323966ebb4caf1a0e9452aa63948ef462b699847bd24cf198f7ac1dd85a60b5463e8d7a0f0b64e2d35d87ad1cd3a73acc44675989984bd6a8e4a56d18eb3154ad3097ef4cb9559b0a5c2d6108dea07a569958299c1f3))))
(pair 89 0x1599a4f 0x1923e472b4970295d3a35ea703b660aea963451a3bae51ceee93a06ecc32a686089368ad4ba8c59994a12c4824a71a39b6a16e8258fe2d2d9ee05e4b36874852c162024578d41d31c6d6d36512a5bcd67ae559acb26b4a410e997314c324b1a6d23c279857460ca7597d23a1973e4dad28cc5d714de671a8de61a518cb999f8f00d56bde4364b23ad2b34ecc9852c4828e7475d473dda85d756d995b971372b195314ce63337f70b4963cca632cdadea66b2eeb85a9badaad412bafe69b9591a215359e2d324b5b3d 0x19d5e10 0xf4cc1ab22307a5d212b530f485c94e2d88d4c0a5242e62521412099895cdc83d4208ced3a4206bde920997dd694c6e6c86696242e9a6c92c48cbd91982d6b73158b633530e6944277698664b38f4cb5cc10561ad4da497ba6675c6bd36442e6d7e22adc85476b6a9bac96029ececaad5c9984625118463d532b37536e6ccc7e59a6c9f7188fbb5cb9b1108f4468a94dae3d36b112f5c6d1cbec2a368445f9729898236de8c395c4bd15fa45a4aeb85709751b3e519295d1da4e629094767be52e9938d939d3c69b416989929a8e0ee904944a0d420260a1e26902b874a5ebe68da08ca784536305d7edf3)))
(br 121
(lc 64 0x1159a0f 0xb69639128979f4bdbe1ccb777f4f0b697373afec1439539cfb41af7297a6f042da98521725f458648e7886a331483c83d311cc9454642519683a33e294ac03c772d8ee9e15a380f239aa54b128973428cda2ad6998f91cee0b48fcbb45c4cb920cd37207e67d248fd64472159cb3fbac112a1d199852dd7370746631f22ed7229eb25c5d8d505a2ad68088c8af418e8e5d0294bdab061aec7cdd1762561c71c0bc1b0d5008d8214bf1cbacd3ef4f3083c76952c32dd26ec42d8123720156a4a0c15e97342e9
(br 141
(lc 138 0x1595588 0x6d91e10b9bafdcc73ae2311aa00c911a0f4b2958d5842b3483d4fc736c5700e469e23cb7da883541f8f4b
(lc 135 0xd15209 0xf38146b1199091c2a0760a45ef19a4a3e51d7830edf6332229c907
(pair 136 0x11555cc 0x84d79595a3503ccdd5f707226d856d5d477d72ec0fc1d927dc76ea07480eab6428a97300c1a4946080287330ccec2d068ad490127f0d1222b50e44628303a443b175eb81bf45f713fa1ca751590682ebe934a0a3508aa8f91cd 0x159da0f 0x4785a33e2d473d0693b604ff7f4191210664526ec16834a36b91230ec844f639414d1826a1ec975c926582836229fa781efb8927bc1e8e639094b523540b45488694e2a7608e46925a0105dd749831ee3811e306f5d1a826287488e065f7c75478e4115e3c8c832946ee8fb83c3303c8ff8f248cdad501e55c73ecaa66553dc7839060ad95a857b78e03cd4570ae0f1fd714b6d060051cb6ab067dedc691711d065153960b117461220f5740e3c38c3f4bf8e9347b8e0238f6d8119cb91f4f18e458447b89748e041e3bd20aea7ed397375b6d31a238cbe396988dbaacaa4cad205860a14b)))
(pair 71 0x1959a4d 0x14c946947b49724b094f351e149ae5635ca52c5131f53fe9dc2dabb9a30b5841de88cb929c6cc7c2bdc3947a8c96390dd384ba3cb897d4fb8249fc2e50c957b4720456d5cdd2656925c0415e25eaa3db628d5197b80a59da16def4423f881721ca39472856211c62b655e22eb7f32d33b652b0ad44772f5471f0a288b5871f538dd51d56cd2ca561bfb03bd9b2d1833870202fcafa732a39906477aa020501cb45c91 0x119960f 0x83a7e934dda1cc73300b4aa92ea3db2b0ac873b0ed2dd60eaf428fbe992c645e8bf538f42dadb228c9d240a5b8f84e77aa75838153b13ea87baaa9720709e19a4bdc0fd61549c0edb3b90717a5824d13be3d768bc2b101d6a057a5eb74052caa05b5a03257a64af48960a08cb4ae053b819bbe560a02e98cd9029dea815f6009ebefac1c0a0649c0fd60a770285a0725f295c0504622f7eb2581830f702a3b67362158ae02e98970025776eb6e8296e53ec1c8822d3aabbb9a104f195ea1c880e98d47)))
(br 89
(lc 149 0x15959ca 0x1d7511814ccada611cf7e7b251097aeeb21b2a6110cc252ceb2b9b9a456a3c8f5422d269113d0f6470b59542323cacaa9630d58adec75cf5ad2f149847aa635bad562373827d23a511ac88567b57ce289122e7591232d8e709c7748a45a9b08cdeab699
(pair 141 0x155d9cf 0x74f7c2b53e5bab3dc7df1dc9644652b272d99b4c55a375b286123198256eaeccaaad0ad0887af654c2b35848541dd9bdf0f5d7616b2584b2257a46b096c4638f2323b484262d7b744bbb22eb94638a9d7534d8554958cc65c2595275e6d2c11512bc63dcf47cbbe8ed754c8538148a0d874b29981d695191fb374da820474b8c1cfb599af668536c69bb46274884776b41b7dcf6b30911f2d1057ee18bdc9b571bae7ce89a2b450d5994c8518e84d588f11d57ec6488c224450d973 0x11559cd 0xfb8d3dd59ac29959566b73db1654c166c2995acf58562980446acc8ab32f67326eeb14cacad11aa8434eb6112988cadd6643330985564404cb6d3696738d08e64e616d56ac1dead84ab334b39cdc12e6e1e9933398654e2eda023226653eb0eb9151844cd2ca7371455a44f7736bbb))
(rc 93 0x1559dcf 0x23138f6c5eeaaab358359155ab6b66ca11b288fab7129f31caead92ac699141cbe046ecc5072aac081366d332b4cd7767b7b95655d98445a639534cc2aa384efb6db5d90ab041513d55591422d88e98228e35e4e6394ac42067775bef398bdc221b2dd582ad7976072b99b84218b9c3a7a29151297086ee317b89646bde3975353331e2ad7946b397bf9ad522077854a5cb5f541572153ab180a3e5826442d33106a638e6d292caed0b90535d5063c883b5948286f28524d2d1b488f601c6c2e98666b41ca2939db6242372e442432d523e360a1ab73
(lc 145 0x155958d 0x9489abada4522acabe7db4866e69095ee4e33f571cabfd2acc64731e9fec0a1aecce25ba4531688e5bc7ca2891f230c4ecdab7560ab1de458c227b63ecfe3844c7ec2215f6bfdaa66e42ef55cb48aa27f59c99b4cac31b49555694c7350108cc75666e45dc8bb4c755999549b631273374b
(pair 153 0x155998d 0xfb252214886ae3304bb466c436d9917e84b6612a1ca257ba2e7567ea08d631ed719e8460d3b506ad5c11aa35d5d10c463570cbcb445ee8d58a4f755cccd7db1c1a2d8ee6e1175cc4282d9ef5d042bca7d4fda454453eda0ac5eccdc81dab2131f13e9c42eb907f6ae3aee4ec09731cc14e50894d4e48d12a89ce609d212b9227b641efb94dcdb73e390948ed41113af65a633729b4dea93711caab2b 0x15e15cf 0xac2b259cee9968855b319b92ab2b99da0cecdc8c42eaae424f91e8b9d5b19da9b139ca8876eb0e5ceafce1cead8dec13b939a8816b94dc88ed51724b4dd8d5189c9cf48664b84bf6b12ce19b9d1ab6d0661e8aec92fae2adc9105599eef5a6fa5ac4b04cdc11ab35b994c392259845a4ac97d70f4e60219849162008cee40cf2e3a9cb3159b910389b9592f49cdaf270d256b337104488c4564d6e612f4b1e18d59adcca74f09b9b95846c92c9e341984556ebd908a0e5f0a867567b88f5b911df732aacd666e7ba097b295aac8994230911a5a4506ac65c8e447ad6e631dc66d2596673420efc763544b109529ca084b4964442738356e68a5)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g21 : ClosedState 218 (0x80005080040000000000000000000000,0x2000000000000000000000001002202900000000000000000000000) :=
(lc 94 0x11599cd 0xbbc1a08ef5576130dee579d74185a2bef5a87314d87e6f5d70b0340a0b42a3c64718375c1aadc31d75b06ab4f7cde4e2821d5eb0e5810d30a3253ca45419ad91cc53b2ea162505a8214a6ae33e7ba1cc5659966595ef70121f91e4563ce4072e2cb92bd280ba65b29804e6e7c82d6a0279805ae596482029dab976da468ea5830af36c0986ebb50e65780957b5cb177395973069ee75dac50156ce40a077bcd4736d92cd4e74c9d46d929f9ed12f1284b4bb7c06cbc9ed1
(br 125
(lc 132 0xd11186 0x1773a93052f4a427e421a573
(pair 133 0x115558b 0xb21b3553057039ddb66b0eee61eb50a1aed78340de81426530d80eb534810a538743 0x159ddce 0x13bda8dbd126bbdb4c567d3c8235f369eaae099d6dbed019d0d54c264ec865e073d3ef578d20d7b3a35c07279a252082e860d6438d3d14a6c0f5c07a3aeb6a146b4dbdde85e84ecfa790ceb814d7279a498a526147589b5e1f50d1caf566c375c0d88e141c1b7b520d9d712726e90d2cd9d603dd786536b2286bd672531ca2a5dd22a180a77bdb21c82eeb0d7a1dd4f61b59487beb3ef4a09c292987d677b24f3aebd1360fa4d17bae04cd94d3f9a18774eb89b5d3c0703e93062a49c774d8501c15af0c0935039efac078a7de534b67ad685913bda8f0a6b3b5e6078ddea1c1d22a19268bba95cc4ee684aeb86b31d70ca5ecc3071b14fdecc3eab36b14f7b9b4c52c07351ba434a134b0261d43b0eeaf7ac03acc07ba26cf1))
(br 121
(lc 135 0x115954a 0xcd258a00d4baecb1305275cb30f2f2716adb4c1864f9780da669f102dd4783
(lc 66 0x1555589 0xf1d7f3e63f139f5be5197894a5837529440e3b98017371c7cb3d8d84e91aab35488be34b5029555cc2ae16816a7baab9e585
(lc 84 0x11555cb 0x18e0125c7e35397b041c7a7c262208241e6b850653952c66b69970cd23d0987ac383b3c3684dae4ec1c5f2cc48268a727341dd5b0b6dd4a23c4e046d96c0e591a935996cd2dbd44b30b7427141e3635c4a6181f63b0bdf8283d3
(pair 129 0x115998a 0xbbd661239e100ca5458777094fbb6c0b989c4a11e619eb9ba81bb8d8dd4aaa10657cc49d265ee92ae7d299962f0696b50a22ec4318302f817e0f4fdf34996af804c3abf06bd157c3317b96853831900de938e601258341dd5b 0x1559dce 0xc753e1497d466a0d44292d52ab34040ac32d098042629c193b6d6c396107e32f565e01b0db47a9430d2aaad82b2b5082f3db688c20a775543de83b96d16f5ee0b7978f689262d0b4afbd6bda2d8c7bd43b51d597927d7e50f5978b62e9774652d8512d4147853b8bbc3a880f43ddf1077687478d867354a05cc63a1d77ca654198a5823d1bb7c578ab93e7d5689d501107759a9420d5c8dd5561c29860c45ad7b431dd1341320af6a7dc4ea9ba956d4822f68040deda7e2e1040a8a1fbb8ef8661804f42da38e01f8bd1716e6853aaa906bd510a2468f5eeeb51aa8a504ef3d1e4a23d3a4b1a3223de811176bced55e821a01a0d6e6e5d3))))
(br 73
(pair 129 0x15155cc 0x8682ed351772984e506528241cd6c8478140a8f430ca752c535adea0d68ddc49c180f9d4a251a81e9f28a7729444b3b8e15cc4139da6538e07018d59441065284c547bac1ec9ac09731be2086a6120e52626d1348394da8b855b 0x119960d 0x165ee119cc14e27372d447bafe68236a3516ccee475f15e463382406e53ae600ecc01a4cafb306032d7c5393995e71cbc14a412f4488345d7bb81d236996ce6146239a0c2309cbc27070a60f17c7358737de4639ddca683cb76498c87a8a33978e62c9ec1938731195d060e1949c14a86129e8e42bf5c52b688eb35e2804e73d8b8b411a55594c4a8b5b3a3db2846d635eaccab61afc44b295b55b108cb401cf715955764cad73a64095dc21a52322a2e098dadb2753680e6c9d46aeed766759949e292300f36b6b700cb729711b13)
(lc 85 0x161de11 0x263d07157f284c1691c44c952ce21d75c3d8b9d741532291b585be2cb1ac6b65c6baf9a0083b1f2d994896ed3b50786a21f72c96288712c565c14181448051399ed51a8a32f6adbcbed9312632e25709bb50625769978771205c57edf2e27b1715a5776f5ec8968a5514cd227136d019b2aa2d902755774511a93cb6c039402b796b708cb20d7e3146be5a223bb944316a83e5a4caf215d57a0d6c50a4190696696a0a40ec39567a995678c54ba6229a6883c7dec3410aa3960462bc0a8f8b7a795dd13b9459586bbaa2cf1aad2c96409e8ca5bd222d5e47458695cc36a965996e271a23db304604bb3b9a4a3952b98d96620b9a5099d709d91b64c2ad11ae58999ab
(rc 81 0x15961cc 0xd2d32bd7669a09a6e65b03dd30dbd0a128f64ed799b1439e6c0335d480f68320402a56e01b313a026b8dbdb841d76896740ec8c312d8a91acf4043d01c06d7661ea280435c8d8a93082739c33d6ab730c6be130bb4048ced6111b5a7bd6cf5ccb05c253a019e89d3d11b883d8d65e1d9186b61681eaade0c25eebc9c2df11e8576b8a2daacabcb9635b2bee4b0f56fb4ca652db5994ed9d31cbb322a0c7aed30ca68355c7b1a0188ca6f33b641e93a28961b6552b2195364e5b0755cb5bc113
(pair 141 0x11999ce 0x733889db25b27821eb889c3f20c98c87a30e0d913a67aa97772e6411cfef9579cfef03f4d1f97c04dafb2269b44dcbdcceba62cf4b2f2cce6a7e500f4e9663cb20fd3e201ea7b2f89146bed9cd906bd91ce5e2f3a603d8f53c5b93276293a6bb09b41a82c3fbb98bf0d5cc232dbc96fe72c2e757c41ce84d041e5939d575d1e5780f22e59a813b672933513bc55b16c8e2b3d9789a248a1e99eee6bb7cc265f949a6a5780b98f24bf2c46b9ddc4535b201e5e3a635e65b8898cb960304ce5c0d81c6933ce4256dcc55e93eee7a63213bb 0x15999cf 0xb7d3592cb90529805c359078b329f12d95ef70c8f5da12ceee4b2870a6183d87b3776a15ecb9af34c6749a63dedcd029a567b282d6d016532d6352d92f88d4056a0ec5ad7155d913116cb4c22a3d969b5cc27a1af2b4cd33d097319fc171ab910ee47397e98350a53cd5ce98f78a7b96d8bf1a8d6e69ec863bdf778b2770db91a85736d0143a1b2311e359ee1c36e464085324c2b6b09ef68d63d2dc5316a746557644c532cb4e9e5935b2b4daf0da3d0a0c51e7743b9731c4c5c8183e466bcce93461b29c4d762b6ab1b47b662d8f4dab71e41d5671cb644c655b1c41eca9b4c730b788f46b5d96e63f2e99066993674086bf6cd65b96df6ee6545e3507451a8f4bdf27902e63dcd22d6af217be7b57963f2e985cb)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g22 : ClosedState 218 (0x5080040000000000000000000000,0x2000000000000000000000081002202900000000000000000000000) :=
(br 128
(lc 122 0x11599cc 0x4d8539baa1144e6de64611fec53d9e7703f91364e25ecbef323790a48c43aa5b1964e7be55d52dcd869a8fda9e47c273e71d8967799b435f387a9f8538ef04db678bc6a5311d1482470480e9e77e6467d9a8d447a7853a7b93ed7755cb3b75a6eb411eefa9ece4ff28887f647e49b6d88cabe5d60f640ed9c0991e5b7987ec5844565fd9e5964e8655c3a7ee1157ceca3e5
(br 121
(lc 141 0x15959cd 0x13fd4e11e880f28419243ccb56886417dd12e82476436bc9e85930f7d4f64144905d9930238b6596029396742de58ecfb96e483b0247a4309a9ddf7a7c1429712d6901a481452d7814b60e5621856fc91180f1de905f5c0f46e0ba5d732b183
(pair 155 0x11599cd 0x7a1b98a5cd463e41eb2ce8d70ddc58a4f75463efa40b2659653b19026ea49463ca0e88ce59d09732ad06ef3d106e8392c44d3179d8f261ee90ecc783d463206090f851f527a7168b60c88f3de9fa82d10ec0e91e41f75229d6a856259124ee164db40f52ef317966ae3105a0d1851b5e28ea93e2f1894c52a3ab5767cd279efbc7683ab883620593693bfe882bbd1818d 0x155d60e 0x117887d7bd5841f01f592d3a9ef076aa1db6d54cfeafb83e2dd21d96c7775625993177e2725b06deb178b58453510ee4782f26d938a4e1cb3a1c62f1bb09fa1b81bc6e1cba423167cb664c03328e81b9afd40fddc130149c2c4058bc0d81e37592d08c756d3aabfc5e0f46e5ba526557e9d40ffdb1c7e08abc99e741ce93a1799645d3841c4b4d787ec394c3d58995e475eac52893ad3fa4579b236f4aae5e11843ff96522907c026bca5fbd58c68499dd9693101676a1fb3f1a43f612cf693876c52de3e32c0f7d8cd9e1f954670e92358f56da7))
(lc 125 0x115d9cd 0xf962d69498d7d73ae370499bfe680ff6699b9a7f428fb03ce8264ec8071dc575cb293690a4fad14fa51252848b436a984c9d9e2590dc14bb596b02765372982b68ebd266e1351acc130808bbc20ad64353813b22189b8b1b86b7ae26d5b843708e0e1748fb25e269b94cad0ac7a862b346499d58a984984370516b48bd0b26309869c8fd41589dc0947eb55f9
(lc 123 0x119da0e 0x1ee76072729d29c8b4250992cb93026d51449aa9456b5c7a87d7075f1cf78aa6fb9b804e9e6b83148e13585ac86d46a47fbc6a1889e5fd802a72de584dc83a31531843749c3dba0eb0b1e21aa4c3cc6a8c3c4820437234b941209b211ab7086e1186a132516cc9861934e0f74bd944d16087ba3f1aa9927ed0c1270fdf1c0eb0f111e54ac43296e4a988ce223068996cd8722323b68eb9974d11886ecb25283dd263a543bb
(pair 124 0x11599cd 0x9a21fbbb9653cf690446f22641018af249bb2f7423ca6929429c1f040403f17daaa5cb4dc53aaa502b68a35608a28f3de6e23083bbc42666a8c14130901eed6955d646e439aa393bf316748328968f475f67e26e935ae41809259683fa3d6ed5ca71db1c14493ae1fd9c15fc9c853bb6c982643126a94634867314f70084c23534bd7 0x155e290 0x144464a04d46c4377231d290c4afdd2ab35e5946188344c0d55e109cb07b8e1373360dd36218ee4a07cd759d45a2dbae91552b1cb11dc8506e3ec4cfd5e8dc07c287aab927ef0e91a7ec07c28ab471bc50dfc6b9448b051c942814eb2ae3cd72ab5ea1af5050e7ed471cef858f914c79938423de50745461a689cd19ee02bad13de2bc94e351c1ae93442976bb8dc4929e53285c2d624d1b2d1492bd6ee13c9450637720eeeac45aa6093558a3856d1c9ee0df285315fee13246955d301bd6aeab01cb0cb3a0e82b2d8aae88245793e60802d58ba4a28a1a6d7298b5af2c40d1ef5d0e6e93)))))
(br 122
(lc 140 0x155d60b 0x708655cd733cec8aeb739d64579b9879dec5c09e7fa1b660aacd573b1cd44f635e0b9d888632cb462bbf32988798e58ee0fe8ab88cc60945f486e61944c8df3cb08c06cb72f55e0f975810263df9d9c20cd89977f9c3c3daeff3bb3dc30d327130651fed8f9968a8795104caae1a93fc90fccbe7d8fdd997e77782a2614f2d16ec13d4fbccae38022332f306be604572dd777e1956358aeb01a7639c5f3b301a4db4caaeff2357998fbce9c57b6d
(br 133
(lc 82 0x155598f 0x1aea4c33bcab083e01f09cfccb2b95c715602542ad10993d5628e9bf71c6109c683e7702781c1f2ab2f1cabeb280fc1632b4c4de796d276b4d6c1a78e4eb693bc36eef279dc43efb279501f1563d58531a51f9c13c70747195480ca261a494c69f7c11979180ca292b7db6ef0a4db779faca643b5ef79a936d53cdf70e3a1a991de35874d950ef69e17b0aa6bdaea42af6dde13156d1ec5de7b156dc7039928cd3278a0ef239dcc2f6d265b5fb43
(lc 142 0x1119e0b 0xe521af03f0404035711c2b07f57a69948190f0cc703859fcc2786073bc15c1a03d3230f7a2a1dde1
(lc 76 0x1555e0b 0x36d776735c772749d0d7b13af6b20659c8237f15bbc0ae7723b201834cb8f6ef8572334eedef0c1dc09b5fbbd4f88f450ce949fbfb694f83e2191c9fe3dbce2a7be1ba7c2b9a7448777918d7cab3d87b8d275240dafdde7bf31fd3f778e08dceab82456ce2ef43f678eb133d0d07
(pair 88 0x159d5cf 0x3ebb117d15e8f43d8d08e090d6fdde10cd337fbbc53c8f1a93b2593573e11dde4fb39041a41f3aef167b426836728cd45977ffd2d145676d16819177d2a013334e39f699de77b384ef6d10584c7a058aed37a28e1fd9ac76932e239d82515187791e09fdd50ef5df65c9b07d770f1a43bbc9323ca714d3f06b17b68b6ef872af60466a5367157b638d9973ee890544867d5d898fa132307 0x11dde0e 0xd20988cc91e35a23dc8f2884ecf0d5a74f9e826a3670d1a8e9bf8d323c35fbc6e88a5a5a649fe991fad5a6530e5400a4fcc67f476f9b4cd52744d308dade8d5a423ea80f9c907a931a9343bbcbbc47fb53853b68476dbbe28a090d6f80c248eef00d042612a71489e231bf84a3d9cee075480c8abbe93cb8d5a659c0611fe61349ddfbbc6a7bd0e3ada1b6f436f6d13e8480c8decfb5129d2ff54770db44aaa39d45d48efed319be6117b69f69f88f4e740ca80f62fcd3f41fb38572e018fa7775906a9183d9))))
(lc 56 0x1559dd0 0x8d1ccb2943048b4a7f4d365079aec9ce67a41abd9c9d468f3034721e559e7629977d5119cccb0990f2817760e07a09cd93858bb65c46cf94e2313c1388c1fcf7e3e762ef2711809f5a8bb11d184e6dc9a679936d3c7cf44715ef0c5ed18ca89e67d51a88111a0dd3e979172a1807c4341271ec728f75d53d15c09a89388c0e68f305c102f48013babbaf1ec688d7bb3c2ae8c860b8256e90775702e0bb635af8062ffa75a284f960123a0b9ced98b3ab1502d544645d37b1db05440c3d69aa88f0c65bac9c8f9cc5dd9f0f83655cb759e83e1013e6f80826d27311cdaeece761144cd344ec13abb32a99736b3c234e2852159b0b067b5e6a2e4d38a4e7990cf33913aa10de6a4d336d3237b6d
(br 147
(pair 85 0x1251589 0x1a99ab0d8b2b3738a6104b0a8945b6c8626d3b03d98ad135deec61e98ce5cb 0x1599a0f 0xf73519654363bd10b506fdcdf32ef53e1dd576648b33b151dc4c335455ae7cd5622f7b887e1ace8f2c41a896717ab4ca572c362618e38a7f8ebbd959c506c2361e3aef1caaca323e2d91874661139bc7e0846aba6d849b1673b8b6566590d38a9b65d926eccec2eff359b96da29dc36da12eeb85436f7669674613720ed77b2b353f1413cb8da72ac3608dee18a9133f44746e45ebaed366a3ccd5929a206dadf3478efc93cda61226299cd1c57b1eecb1ac5758d7ab734bb3dcb36a63becf75de58d57730d678e7b5dbee2d11843d6db2187362aadee48547a151d8c35a23bb34c2447378e14c2629cbd8db6626fa353cd77098a1ccd51595d7867eb11ad9d18e5d63afcd76caa4eb1945d31347)
(rc 63 0x159de4f 0x43055a848d5d7722775898619b4a409a9dc4775cca7ba33b008d730cb416818d00b6a380426c37deb0df98cae46475c65c86dd6a451b97590c674c51b92990c666eeca375d44019f4efcc1d2ce1d4730c53631a4352799e6f614426bd3bf3b29b21b6c50e4478d957963297022f9cea3cd68945bb965794439f36595e197772dee59bf4d3874614547e6e4727621df67db9f31b4d8599d8ad92ca6f0df7171f823f4ec03d5c3b6bc68e52427451dc3bc6fcdb428cefccd453df69da251dec5b219607cc452a1ba245047d9cec37e69b83874e6ea88f320dee512ef4ea7b5b36195e55966e53605f4ca00e1c761f761fdf7df4797cd768e144272e58321d8951cbbb2c98aed944dd1b2c9ccac3777dc54373
(lc 119 0x11559ca 0x28ca765c68657239616e8df98c54716085591f452e5123b5047f9d391c0b68a22bda93605f41b5aeeda269bf5db848b8943
(pair 168 0x15555ca 0x1642c59c3a12f628c1767b21b7cca86af795c80bd573b295995762592c8efe6d36d18fd9d9459d4b28b4ae1c53cc46bae26b35190f049dd7715f34702577b304d97deb 0x15d560f 0x11d8676529b0b590cfd1a88cb902f17ac32bf8f98662548b8e986629b69698c3b39e9ae8fe7057ecc4b359eb0ede6a2cb726183bdd76858f63b9869fa9f32ecf36280ee2f662584a736fa1ebf5ba14f5a497b37cb253179dc529b49eb8b31330f35f4cb66a484c9ba3d38d017d966854abd9c22a6cf6cf0fc30f5a60384520292c60966b2d32cbee2984d0546cece5982e03c0fa6cc8e8a6b38748a640f7b3acc78a773cd76eb21eeb8a540b29ed492046db434c6bbb40f843a53099bcb431d66186da5d626d47253194ddd86981353b9d7519d8fa1376f586fcc519f5d7510ed51c3cf677e7641d30cc6342bb690d4c523)))))))
(br 125
(lc 132 0x15955cb 0x3f53a8d617b1275705e6b8ed33f08e42651c6b6d904ffe81a4eb6c9590a0928c27ecc203a745a5451eea5b23f57a8e189d9142f6ea19674555c43d276ce891f643cb239db7a4e80a4a5c261290b434fb7ea289f4b8f76e8b6ae05e760857300c0fcd7090d526da3dac8181f087bcec07079a9462f7ef41028e46af5f40780f8a4b9264d0c285a5ece9d6a4643b4e9d66648986d312342af67deb105151e8e48eb07c14c61c23d1ddfdf9
(lc 87 0x115560f 0x7b3ac1f3ac95779b137799ec1f1282717e6c6ced3ed27251428f626fb7fa8264b767e9f4fbaef3de2a694ff8b877c7bc0f23dec1f4988fd63b50d9af349c391a8a94283d610ddec0ddec4da75ef6f83e0979825efa8077b250f50c28860376364e2ee763cd8412d7c9be6c5b26e84dac6235c984f9283853cd864a6113051b1a89a0983a97ea4c0419e03fd01b30078426d604ca5ec6e9ef9c09e16b1364bcf4ddfd8d218d93814071660e942183e5983c5fbb80ad643932ecf67ea4853740f897ef1af9b65671a4fad
(br 137
(lc 138 0x115558b 0x3cd8607615dfa83d76d180f00cef7a238ee07c1d2518a66d415982e0f30c12c2ed7b3c839dc1351b76ae3da59d28c3730c4a377b2d
(lc 118 0x155998c 0x4835e6197312bcf899a03ad921ef12f3037e20961adebdd027742679f6de8ad713d5ed189d01a0d1b35da750dc0af37371bd26ecd43d206e3b733db8b1
(pair 124 0x1555a0d 0x983cada31c7efc24bdf66f13985d460bbbdf8789b0eb529c412c3c9d1a9bd6e592403123752f100624f79ad86b7ac05bb8da6b43def0862465f9f850426f048624ebde4ae6be6f517abbf9bb69e4c75b2e48edaddd1c61dd6f3bd2d 0x1159e0e 0x13673bd6594c3b9a7ee942543b2f4894a7cc3bbbf853e65e90f4a693ac22f675269a24c232eb4e7ba7d32ccb9d16a4ef7cf2ff10c4dfdf3b9d476a621bae58d3d5970e21fba431cca596ead7d2ebf984a369fb3491fc8dc0721af43d930949ca61a5ef924eb7346df5de12ed36fb1b803fb6f4865ed188669c2a33ce1bc17317b47e4c79490f32f5ffcf79c4ad39b5a14ed7589beeaf54d0443d772bbacd7cd137bd5180726f8ff9c0a8bd9a1b95cd783a4d25df6bacf3473bd413fd3f3ac6e388eba799f1f3ad0e57d23b426a61529f58a6eba39d7b6b)))
(lc 82 0x159d5cb 0x1fba4fd073f413ecb5309839a5e72083d69efd43b805dacb51e910c8ef77310d263dc07eb24e1d1c52d27503c1defc81d798a3d27b857371b3
(lc 102 0x1999a0d 0x4f9527a9936f38414cef1f00d7703bce11b0566cf730dd9767bddc43e6c1c0e77b4ff32983e28d2f51cb5e1aef0f27712f5c312a9c25c2c33b8495379b56d92f56d0490d8f877b38bbfe567106f475b4c7906ce05e2577ea75e273b4ef89e87dd3b1370f253c894eea7b384ae629bac17d6ee8eb35a98762412e2734bd41ec83d76a0a18876176b699a06f4618099e55f1f0f41cc2bd0d77a824e1bd4b25eb59da8639471a8fbe3ca327cecc7c8e239af1e07cee4f10c6ad6472ee35edc79ba468d82f7583f5ad1a5477ac3612f5851c9235f28db584f50fc85
(pair 138 0x11999cd 0x4b0e74f4137a32d1ad7fc32ae3bf9820953a833d0aefbc1c332d344c6589e6bf4734183df986ecb47ce829c54e07018e6e26b06133b1cb34373d2b5d7ee04396b2f55a3963fcbabd9e62a015ea0c6e19f674fda1c5d41e8d234f5870e1ea0d183d7dc2812543 0x155da50 0x9eda5d838bb5dff215136f383f63e260fe19dacd01711b9b7d762ee1fc86127fa7e1bf17b0671f2517686edc20cf8f89a01f0f6f80f9769ba76d2b89f504e3354f45e1f92f13c6aedd7a5758434a51b91361a265ebf6b5ac72519add64dbac37a89d41a321f12f5fb5af766f30943de87cec9f0d3dc1ee76866b7310cd7e42f5fa76c30d28de6cb730037a77e435e59470eeb1e61f1e65a1de5d6f78bd5fc3b2387bc1e617e818b946cb731d64fe417332c9eb40ee7a83463d9fad61fc83e0368c02cdfd0a8f5f77a832d01f151967a87eb5f6410e905852b990eebf23ee76cde1befa8385))))))
(br 118
(lc 82 0x1559a0e 0xed24736d53e1f74a7794371b507f445c9a7b22e57d37c7d958415c136d1252a19d9ec74c8fb8a51a747dcef2a50a34a8ae651d59b84cfb33560d77bda5a8e6829443b9995af987b03a309b911428863902fdca2501d8477e510c922ba086e834a146b82a09e6431e7779af4a3a76e60ec743bcbca31b936c20ada51fed51ce22c9107cdae77c72c11b2813b46ee20e94cf3e2ab2dc93cce473db46cbeb
(lc 87 0x1599d8c 0x2b9e825e60679d5c22990d614067d7226010dd2bcc8c3d0f52bf473e635d0c436113aa11732f31f4d704de75733cec1379850f39d219eb9d6c1c8981266490d2833248613bb0f44afb05921eac9c8990e28141bc539f3ad
(rc 67 0x19599d2 0x5151945244a51f626294737098d6a33b5fb45c84a720a0d61ca7dfe8141a2463e501defab96eb15726efb65a2944afb036968dd865a29295f714a307686619221b09b436e3f3f05e8a5146870fbb0b6b98d76ba2952577370993624fdf0dca243490df1cf69436e1410dd7a146b26db43749fb8b5620c039529548b951c2366957f5efcc6139c3b24ed3b41ea3c3ae35b247da26583e611e490c43a294336b5db25449c24adaa89d58bd75553dd150e2630877ef90c3d03d504fca92a3c52b5991a84c61e27d7e87a3edb44dae88066b0dc513d016b46e4335afd9952aac14bd0900dcd1f5e9
(pair 132 0x151554b 0x72099cdd924378a51125ee0396349644d1177f4b7417099295cc759cd2918d6593686e942606af425fb475404d056fb6849457afd0d5b 0x15599cd 0x58f967228f2c270455758c9cf98e44d1c03c26099c991ef5701cb007cb398ee8ddb58eb391df9bd892e3e632799248327cb0db9833f2d65c8a28313c2819a7fc79db584927419cf2c64c2836b072485fa0c799ef8adf197c4578263d77e2309b581a5073ca9443ee6231383c32d14ad625321ed2f58bb6b73a4514a1b551cd9a25923d8da761d83fafccdd32d14dc20e50748fc74b2403c7724d62608d2926087a4982765135daf34c82456994a0a252acdd9a32a53dccd1025344d476436e3e0365050968b9b91da0e5100f74a265e48070bc07ba2436d14d38b74da550be7527a34a5e87607ca66aa94fb42bd1badac234ec4a8c53eda7cb1ad64098f45712ed75e5bec5))))
(br 123
(lc 132 0x1559990 0x3f609cb772cf2bb0da5dce98f9c206994062445cc7c995cf095923efc8f2fb5de0f8fbf25a77e656934b2ce99589057616d97279fbcb135cfc928a0f84b746b8a4d707dbac5a4f3988041b04b47408e55f65a9df2d208d3b65e4f6d316f689d7451f44eb69f46f8073598e4f3df870dbdadd157db5106c989ec562de8d6826d1d23658f64ea8b69a608cb072c454ed91b53aa7e5def932ad86ac4633649ca312934b6bdd5130dad2b2eb89964f61adec9e1ef0b2869e564ecb20e5482653de91ab2b175ccbbbfb43
(lc 140 0x15dd9cf 0x13a9cd37b093bb9af25a539a69314d67220c51e67b0267e9fae96d02509ced110ff57a7914f97e707487b69131adcf5c3de904d45a877e7170cc3639ec49d39d3cfae1fa07cd2748dc2754df613070cb12098bb1c1c4f1af81c35347b1b876ced17eaf4872742a9aabf511c1c3ca31d961f8139b5d9ef1f0a4234b8ee2e5109e1b29514873e3948a7c76503c5fcff0529a6debf63cf2a9f149bfd9c09e9187c72a4eef34b29ae3489a0a8886a237f9fefb2be44900eaa9456ec86f2cb4469f2f365133284a5567cff32d5e29dd839634d966503e61df45792abc9ed2d132b4899142682cbbae588098c4db25ee2b28cad2256eb11307eb
(lc 134 0x159d9cd 0xdc28aaf6ea686e56c8f38380e94a794596186f5a3d7b1baaaeb24a649f26e904e58617f2c2b945c898d3651b7b6885729057b29649944e2ce8ddcb0b27b6d26a9a0c90dd65a9c932bf609d4a7da872601c1f00fa1e186e129ae6a4f03f504df68a06e25c3278e4ec1315070ed86d7e1e229c61e35131543cb8d7eb949282a21c61c55758733e3e1961f8ab5e4ae3ac3817804dbc70b513390ab0f13793cb6fdbde90656bfdaa6dd3ae1196a88cb2bdea26ea9548e1cbd5139ccb55ee3d93898f6b243f5304d3a7b94c1351cbb744d76b74861b91953749e283d0f54d260386f511ab49209964c3d535a9872b4d54bd7
(pair 124 0x19d558e 0x59cc7dbb04a7df49436bde5be1d53ace53957b0f7e3e2a0e30fce61c1ca1bbe6137209a0e5812934405f749344a2270f58648eda20ef66ebc87ac324c213451fce0aec7a9c3a762cf4e5401fd4f9d8ef6da3984c0bc93c8474af2e68947b447043df759a35ecba2fb1674eb6191ce4bbc25ef538e6359b759d6e4ee1968b070f281af992c52293db4edc30238b8f84a278b871fa8ddcb0262a1871dd4b241e4c437584a267221c5230c3150cfb5a309da92fa438a5176b9abd7 0x15559cc 0x24e903883676269f3dd71a7c9a4c476a0f98c44c241f3cc25ee2de826121504e931f231fcdcd52f54431fbeec537c71d83ef3b974446dd074a3495238c7ca2bd9968a2f44d174bae86397dcd70572c7b158a73a4472891fb91edc629572e7427834b60e5))))
(br 124
(lc 87 0x115560a 0x6e88737049af989401c2267d2988aa78d3e92f990c8c23054dcd794c6ba0d9a29df447dbe61ea743d4ec5f245343aa10d2e08d4f014a177c16288e344dc83b46fa4c53b4e6abe8132d8df3ad
(br 132
(pair 67 0x111598a 0x3939d102f2412ed698a2e72446a38a451152918992547961477a263df043a5136c8e8a262395cb87bc0e734a30bf6486ba3ec345d68e140e6f72b4f0d7a2eb47056369c1f3b5467d3b688091f9 0x119e20e 0x2a8c46dd6584c19e923a0bcfa418e7ba6e82f4bb5c6b9ba67826fd3e85f57157c79c83a5720c976bb69d95712eb3984573935eae179846b6b8d76ed5ccf248e70651b5db7ec55d33dd46a735bacdd1cd2596f3857af7c5229066ecb35e3919429b5ba94097be2b98dd73391cb4d378acbad1548ea57a148566b0946dad7f21cbcd1917b50647440a19e3a0bc1201eef1dc2d5c768505e8384145cde534179db5c229de5ecb1e6882c91b777946e7b418eb7d35e7a2dd28e16bb6c9846b939b4d1e35931ef29c6d7bdca6ed38a39ab648a35a83131968e5803922319643c5bd55c4c0e8a82b535e8f92d)
(br 102
(pair 137 0x15999ce 0xda369e996fbead08faf7463ef643145aeabac2e4f8d7ce605bd10df7c23db66fd18f611b584f4e02aef04236b8bea8e69208e8f9eaa1ab368cdf872784d3ab6b5c516be10cbb68e78688ae433d1448623a7e79a8fec12f32bc39a2a3119d91c73930409878fb15dd73723f1235cc47ba94015b40f24f446c335d840ac3bb5704a08956789f11f3ba2057df906bb6a09d8aa2323d111f752f9bacc7e9b13f960f 0x1599a51 0x25ccaae46d9db0c32f6e18f6a76d035db5c68bf49e539dc871e813b721cb1f31f82928e17cc862b545c88ce64382f986dfd2ab8cda8bce4b50dd1346833344d82dd79855fbb366d79b9c931f35c6582839b9a954461424233686d7301c7e53cf6e2a73de1dcd138906a8d46d6b08c2a9a1a5145cca32b815977215ce6a22436f98d614f3669a848da14f54423f982819239946e42436b0e9e0a6b0294f3bdff33c3b0e4d6ef0ebd9ac87978e611bac9ca6358507ed0db7aa309d4a6a3b35b9846e41d8774eda6beda2d7f22a9d828041204a1d3c3b4bd4c3976c03d4e0286551d9978a56a1060f01431b60f01826dbcb8aaa507cb)
(pair 67 0x15d9a0f 0x4139848c315e21bb91cd1a4863d2a38928fd629239ccdd0048dba976dc692f3af9cdfb05cf98f372261068de251d553c10f7557235ec790693c41d2e58935a6527812caed17f575e8ddabd18f339b684ea3041e38c107347ca8cecad6bf817c83f4c5ea0f685395eaba3cf3f344f3569cde648141ef5e93e6734754091e873820316eeb37cc0973651871d9bc435dcd05b437a22b44955cc5792134a00fe99044d104eeaf412d18bea8a3d504094ad38d36f11464e699252c68264ba8d249adb5b96148f3dada6be8816f99c9a79694f7dd7d04b9efbbe646b2e48d639dd5ed1f5c5 0x1159e0e 0x66d3f3ef6de8f379bd1af044cf33529d2b2cd33984c9a6584ce68f99e0d7a72a0ae435ce4d5294b2f284f32ce7888c4a6ae669937cc3827ea86b4e6b73568abb4da94f9ed0d7e182ae6ed6d3b535f68841aa0bd1768d4f443d556bb5f479522b819ce482627846a5f3230e4d446f34abd4973dd))))
(br 119
(br 132
(pair 76 0x1159a0a 0x3e9c9282be4144a063593712f96d3c816bd120a8bb403a47945d245ed098d4311de423856504f92a1376507f2de7ec6d0074848fba2f3f9d0a621893f21e54b248a651af85cb197a6498280f284a5dd 0x1559e0e 0x8672a4dd091ab9119d94692f2793dcd51c2acb6b2350ccb53ca4a2461d9490c07ba953469a8c065107fec725128e9a545c716c6991877cf036d12bfad3fbc135b447fba22979efbc2ad48c1f0b6da0311fecd34b8fe4a3410860376d1919ccd8fb4e85be21956bd15229eef1ae3a7603cac40b48ef483fa419214a6e088f7408cb7cb28caa6ae51904bbca58ec51a9df2db446e2ad5cd7694e98f1436c508fef8bd8af3a4db03bef9ba12a3963ef5fc938e6ed3f7df8b1a8611e4ba3fc13240ffca386b891488d0589048693060b4d2133a168135ccf14834d7cb4441848e82e2320d5c6ada45ed7dd4a10e28922545072c2881e350c46d147f20eeef7dd2be85)
(lc 134 0x199da4d 0x61815875dc97293c0e06ef3e3c5728b5c287ee516996c7838502bc4157b460168e2a1c128cfa024679edb24fdbf405068af9d0ff9479cb7b7cfded419fa5b8622aecb7d41e99eed0adb444a1f7557b1a07a180804bb27f047e71280e3c1cf7c8d63f2d1c3a4f2cb08ca20386076d7a2fd1e68dea69baa3872986ca4d30c2539e542a77b6d1134da463cd1c3d64c750561d29306f94f396ce4fd9345f230a0e5a8865a28bf8f1474b2f9cb696487d9c875ef96a2054984da3952ee80f72c2e90e5e741a501ce72f2819d
(lc 131 0x1555a0b 0x251b698c38394143dc072c3efa7447695e49b92b2977e4654a4bee88e2ce93612ddf2986b7266113cfbe391a8225553eddec7cec52c328b684bd11186d4bb5d9f04a7d8aab44b4ad197ca1f44949302dd82b6553c80be8a3551c2b1
(pair 133 0x1159a0f 0x1a48621f9aebbd49ad112cea28a31413a4a2825107f24a0d9d89d9868aca253b6cec429f62ca0430c0b15ed18456bbb58b2a191852c34ee503ba3d0e55f71435d8b0e4e883df3bc3721f2bec0ed3620ec098746fb21e93ee2c114a2e256c2f6287b93e76411a811df48cb7b9462befdf07bb1693ba39861d89fe073dd230f496c520e3ee4a8c8286f762942854abd3811aae4fd1a480805284efb004764a38465ec6a1e9034542407c3261952c904813059794945b93a208d2819d1b 0x15599d1 0xc44b9eea38a07707aae911a82763b8f7519ad5628e10607486ba4d120c094483ba839dca6923c1ad1cb14b4c23516a0a0e6e3eff7d46ab940386c528ebf542ff6bf857b58afa1066180cd79da263e14a5198662034e18fdcd7294b04514a8629e00f9e9456d14757328182430ca6ee39841e6e8393328fbfef89faaef49a42557037d32407ab7747df2819d4a3601f769da0fa46184b0986c347481232aafa7fd7d77328b6efe883bd204ad46a0a2eece94679c19375dee82ba2e529a1483813be22ed703d3e19f9d995a5470fd87eec5285a6a288120a562fa004ee08741381e6e92aa834a86143ee934955dc61c15509d41a294eafa03a7cc246e838b51a8b807094ba45134c14ac42802a433fa4e8c79e1d382c121e55bcb))))
(br 121
(lc 138 0x15999cc 0x15736d262d79690265eb8f272040f3abc9cc98b673143baae639688b8e729235eb274f6d03d8b857114e7b86c2034fd8b85015ae18e70a5e03dc372771a1a9cc995721c8f0207e96d7b01e03ce48ae39674659ecb5940685adaca040fa7d200aaf965511b94593821c6886e0dfae9650a35446d42927ca2a5
(lc 140 0x1199a0f 0xc3106a4f3244b8176e351c29237b1454f65a6b0e08a5c4dd5e97a6d11d3d2e1b74e083df3a09d415b648cf81594caf7a632d5df74f0eecaf2d4b628376518fc43b7dc6eca041bb0cea87c14a7d013cbc33f46ee4f614fb7964a0187f23d92b2ccbd42e93f43b814f70ee4739632d4f53f177eb0fac72db2ef35659ef0c72eb478ebbbc54efc854e5d7f643928764153f87960dc1bc13db932ccb7b85d2029dcc3873db2c4ea910ecb5386750b1a397943815879707281bb6a09f456a90de9f1454b0f29ec3e92b569850cfe1bee3b69e58134724bd846fbd754056ba4917015951ce4ee8f1d8921b85aa4a099465a3ec9eb8ac42d63e14fc5cc74cd5ec3bbaa51f4f61bb918a9e1574c298b0dec8a834bd7d7
(rc 136 0x1555a0c 0xfb9a86bddeeb23946e6a8a70ddcf5c62eb8c5e43707c62f2f71403076d141a91ae76c38d11ecb394186f0588cb723967cabb6453ae351c2a7dca7adec8a9452cd79cc2d715547d7dfae4c718f1b4e4b970674aa7bebe5
(pair 141 0x155d9cc 0x4924e9ca03b05a409e6488fd55a41ec4638ee4c9869ea27f45ba19fcf7d648f79958705a48bc907c50eb85def7dc7de4c98a3e5374141a4b10d76994bde5bb6cb0d317a8d25a83010b7748c05a7ac325079a496d83d9375c3fda50746ab5 0x1559a4e 0x19f921304f4d52b46245ffb55c926d3188dc4dfce1326285a11b11a85bd7aa19a9bbce98f4b50629d4c42d30c904c4e7b8935ad58d51a65a824dcadab262e3efa0a71fbabef6700a49dc02fd8d28cab4608cf9a60f28ab648793bb283c7bd95a96c51446e9235c5b1a119cbcc1007f917e03d24d6b6286a76eb797b8f3a0c6b8dc5f90447e4d6d56211aee752ae77540dcdad61ca2020fd20680bc8fd82923d3b107f4f327a83d24b6a3f6b268e1a68a0991dafaa7534fde24c539cd35ad1d7d353e478f8e472dbaa751dd77558aa430f6fae6d1b5778ae903e1cf2ac9eb87607e98b86a8a6739292d0d7b))))
(rc 114 0x119560b 0xcae40f126e4d528871453f23efa4d44ad317a80457ca46a0780a0ca362867d1a60caad4522684a18ead7eec54a143be5161928328b758608d739418abfacb064c720abd02927d408f23b0b24079299788d73efa1f0fc0ff5a3a4ca69ab9f43e86b8c95e9d7748715ac692a4a0902b2a8c37d20171f21a29528fee4d539ab
(pair 62 0x15999cc 0x139d4551252760a696709fcda22e6a0bf4d34535acf22d80f81a0ebba6c57d1ef654a1472275ba8a968815a407058a9d8237007cbc42507b395a825bbb82b1 0x1599a4e 0xfbf206ff7015944d27eea8b6ca03996aff7196080612bda31f64c50d64a14f43d5e873941517c1c30b607c82354bd729372eff6929ac28c3e2252df5bba3a4c330a530a18ad794d28a2b5e091441ad797d0d555af24aa89eb5e5285128288a2672c356ac36aaff7052f62807f0a1ae15b4a6885345674582b6c445aa0535f9029acf3c053755831c8275635d66906b284189c68fdabd1d51f494d6cabb5b1a56cd7e42ffdf1944c1346650532b5f91152bec17a85e10615944d84a735f901d4fd41f12b0a098645d17e56b0abcaed6f891595c46582bb095bdd9d))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g23 : ClosedState 218 (0x5280002000000000000000000000,0x2000000000000000000000500002002000000000000000000000000) :=
(lc 87 0x1195607 0x3426b8d759c54de256987a9be2c1425dbcb7db2b8c2ab8b0cdd335e198c291
(lc 127 0x1599a0f 0x1accbc480e89773596c4294f43d1bccb37863e6b0c587dcd30d695a84484336033780f0c2ed5e5dc465dc15ef16eb327cbc4386fd3598398eb311a5cc32d91a9b611844b4d8e2c9b0de87e22eaf87234b731c37718d29e93687610e6d30a4a123788dae6111b0c0c8b0926dccb70df37c50cbb9e46b2a899b57b19d7d378253790e1deb985de8d9aac12e3d989018248c65fef37b0d2e0906f22d6eb38a4de03c32ee1bc5b893d2bed91464875580cdea266bc8c688c8de3d82049296cd67a320034a572c8cd6e18a719bc0900f8b9787066b5c70e191
(lc 133 0x15599ce 0x9496d80d12497d1746d22becce063d0132efb5789718e28ca0edbcdb26356e2eccb6f2dc411d6180575345bd18bd6de2ea6a8ccc15965bb5099bcdbc3d5b88d26e5698131acb8e86619816d00c3a8dad927119a48062ab724a6da6a38b8a006b765e981d996df25c5a6cbcb0588637399b97137b9d9736f2dcc7b6c297066c5378ab330c89235147732cd8da0ab3575a36e6b9dfa04bce6d0685d9afdc20c99a2c140c911729ef71015cec2241346719be0a1
(lc 129 0x1dda20f 0x2b7710de0dbecf272b11ba666f156653eac80d6f243d411bd8679cb701aacca7bd7700b56220d8b18e7069ae8237b0cae134c36490ec31aa9d93adc8556313f64a8cad987ded5b6cfe16e6b25b61730cabeeec3b456196c6a2704ec4ed16cc8b917fbc439a8224d9dddf6641bcb3610de64277d86f3b0ae32bd4de638ab7ca246e8de2c957ee971e8abb3558a598f58c06d54dd18b324270d08ab6de87e54db0e6f125147b665b69915663adbc22c94be126f82c528098343cc6e61f7a5c9f5bfeda6d662c7da28de7d8aa9b92638a7d1e743d84064a0f0d088237af406fb3fd8ee0d860230c0edf379368b36f1cea9a6fbedbecff61aec682bd69ace297a82dbced885
(pair 123 0x15d9a0f 0x6323769b8b650d41ef94cd167b9bc37b983351f57c9f085ce15db7c771e3f7ec1de4f9f7d1eee34fd1511d5921eee6fd32ace4acc12ec1505e3303311d212edd790826358c3dc99bc8d584222c616f4fb288c38d9e688f08ca25c60c938cde51c326f0c645869bc4924247a731766f116a00e49c4bb378c6e24728b6ab1d736cc31f500f8e54266619ec7b3b0a8866c122331e5f283dcb843270adc63b131d87761896fcf8926343d5c72ad9444766ee3ab0f0aac4907c77c7134866c420bd98b1864b8ac8df141a8a86f7b01ddd331a91e59bc18794cd169a61fe916b 0x19999cd 0x3798546eefb28c3798d94a831b14dea34a039862149c314282b81c880e41c9625b82da1839beec61908481d4212f79bc61c3311745da3219be2cdc58c31ecda2c61635e8c3cbacd86ac508b426a61a6c5221aa8eaadec871632a8315a570c618511414966e8c36f1de3c44cc1437e59bdac0c42909995537146db1412dcec48243a45425b8184425333342bb37afc77db120ed47282545ec0d8cd303a668441214b9430cd998c631e3e289044cc76610ec5039243c1225e138ec4a3097b0cc3b0ed8a5ca55114479aa5e9a6dc713437f626e681d6b942cde651da2a887641598aa21482a2121ae3a620d2aa2c1510a03a0e1fb0768b1a62546fab)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g24 : ClosedState 218 (0x5080102000000000000000000000,0x2000000000000000000000284002202840000000000000000000000) :=
(lc 130 0x15999d0 0x35926cc6a6528c218b3bc3bdadb482a405e0aa88f14a925502eab75e1c52962cdc4df509a43d703445f70e4e01eba4d037c61c5df8a5127aa6e286d210df9cf3c97ed3aaccc224945ca376b4b6f9cfd7126d46ed7e9e702dac308d51af6ae9d4ae8e292dac62c7eaf4071f0852a2d48897a02d78222cef35a48335d458131c8fd1a331145a2873d2e3f88e858aba33f4abe05460f00f55d1849c7a381e061ce269659b08b5a521c878b150ef438a50fd452c52cdc3f4d73394c100c38fdbd06741abe040316a30785f900313fc7f17969550430fe463d4ed277b29e4bfe5b874b0436b9f1dec3922dcdc580159a55dc901d79db7f1eaa2325a9199
(br 133
(lc 120 0x11959ce 0x640484cc0cdcfaa52b4048d341955bb0d5af8a3218bcd6ce32a99da4c35019b5e99f50441e825246ba14faf3a8a68b5d8dae86402a676c14dc30e676526aa306676359201528bed62298ca4631bd020e988585
(pair 126 0x11959ce 0xf393c02840e5224ca4bd8a4f04daec9d14f7d9f8f8a99b69a41d34bb7cf8f904ae2275022f7b3d56da36aedd43575ec7e908ba75ffa1251f6d9fd46d212a3d857ea37860e9ac0b299b7a851d7484b1 0x15dde0d 0x9b65dc4cba129174bb4d26ca508338d5d89ad0cc3353e349b1993937168c9b0162a36aef46b4901e495d9d92814f60949f1e6a778e3a90b2a59b249afab3317b57c57c3020cfef0cc08046c239abeca7efd585224ee2acec276d9dc35e4e35c6dea98f6f7f5d97bd4337dd58ea66531b24dac45bd0a0f20848cc470253388c31bfd03a15aef61c2c0e98e5e539de00d7788a65d8117bf7faf9fbc5367663ce2876a9b26ceca97614c469a2b94fd692ef5d657b18e097b3b36b1ab14c2529a6e5c2a39a69186d2af6c36b32a9c696a36cd8eca994258ad99))
(lc 123 0x1599e0c 0xa631c748d34ad6394278da46f63f4054caa2246d60ece6f60abdacdac331530cf71736160c4a9ce2c075b6516c4635fd2a98897bf4cd162392359babbb0d6461875b25c42119eef847a5e13e2bf2c1731ac6b8ff47c92e23db691998d63b7119c44b3189acdaf6039ba0393948c1d93cc7aa654d8ed6e0849530e2e28a77308c3a19f1195c6cc16e6653d96cee28f716137171d1536f1d89f0f1ae22116a4626a9ecc19a6e1b5a5
(rc 125 0x19d99ce 0xee5337dacd2866aa59c5028ccad2b4ce6d06029babb2b9990786052b98359aa54d998d60a929bc51f7ba2b7ec666904484cc2f0ce6cfb174ce9f1a18e5194cd0c93ec47c77814d794ccca5680a8c9f493bdd4a0775e99d98a34af6025ef4d1b5363a28d2f62162b9d5876cde6c19f5618a318d9fed8614a3097b109f6330ef9b41b9986d63490cdf19ba5097db3f4c64825ad9b29017eb9dd827c21ea1b5266d5b9c58b
(lc 137 0x119594a 0x26c05730ee6c1ddcca40a77f7e8c0527c0543dcdc4b3055346eb83c45f122d4a4c3924f6034775a0bbaf372cdf69ba38ebccecba341775f4a5
(lc 118 0x11551c7 0x24cd4d3f4da7b8e6fd075d1b1890e7bb685
(pair 148 0x15d958a 0x6b00cbaf3848d82487368535a2d9f0fd039eeba3618fa7d671d09310a6609426ae9c3ceda17a98f075460f1fa7bae9982848d9560ac4ec358d6acf78e924871ab6d5a6e9c1dc2aad895635c395fb 0x1555a0f 0x3ed27d5861cd2436ccdcf1d8d588b9361b588b079f63b19a50ed0127ccd042433079f6934ac75d0d68beaf38668b251b22c24ae184a7129fbdbc8b33633626ccdfa24d37160ed77333549b48d9ac3b55e3ae8754a66fb55b10668b9b067530ec34fd12366bc3bb2f4e6fd18f3b6b608fdad2208a97e894d04bce1cdfbd6ce013edefc83d7a6a108855a4abfb044a833e1bed264991eb17f5e63b34022254bd693dfaf9c2239fe6e0ba98170121d099a6b68c79efd4ab3dd8ffb6b84ae61d8128c232405348b29f19b9d9c87117a473a38b85347c63c9d27af43cdcd39ada3a292494e6e2f72f02e8d9275024ddb4cc2f72f36b99494d27ed885)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g25 : ClosedState 218 (0x5080100000000000000000000000,0x2000000000000000000000284002202842000000000000000000000) :=
(br 126
(br 82
(lc 154 0x15555cf 0xb5df3ec30fb99df7e6d20beb3ac31fe819edebd07f6b4bac242cc32984d1cd8f3a1fd067b957070b0d2dbfbe614690b0ba04fb15438af8f98c37d85c2467469492e21df7b92446538ef80ff6a60169519983f80a2b83f3cd478fcbc22f351a6c4f901ce70169b298503e739daeb298a83f9c2e9b54fcf0d25df3f8fb699c5
(pair 139 0x15555ca 0x7ec901f0e94e8c3312f417ec922d1bbf8f6697ec914e8f9f1f6772d97707f6f2f55a027e9b45beb92398054c268f0c9b92b4a289798604c35ea355aebed0b1ee29a2f9e3982db7f7d185 0x15999d0 0x36f02a0fe41f066a7c544f65e2df3eda077b10e4bcf959a407c56162d92a2aeeeb223d84be7b7a2ee8ed1eeebcbf9f1de1b7aca7c40acc94e6e0161c7795e039929fdbc8e879f32ed77eb33a9cb6d20411bb3ac2de5a6b402e162be6d296483c0b01fca6e793c9caefb784f156d07c058cb68fb797383bd89217169d68bcf959ba05a2f3e7eb691413a285a5edbe1f0ac66182c944af70ef450014aa3c7ddeb7e622f984dd87dc3f9a8c3ed0fe6a36d29c1d8694a3ab397b1ed77bee7d946d297b6f2aa5f87c7dcfb457de9f47d0fcbb43f28d2f87f2f02c8a9791afd3cf0ed1a3e5e88d061fb68573))
(br 154
(lc 64 0x119960e 0xc7855ccf8f2f59795ecf35c1cd1be60086a0b2f462a98ccfda44ed4d80bf9813ca9fec5e1498f888d95f0d38f8abcce4195cab8efc8f3ef60ac67cfe6b816f336cdb4dbdc9f106f74bcf9de520d7cfa5f65e65f5727d9e3f416c31ac8bd8cc7ea0f9f13cc3cbcd7b3c22a62f5d31f210d9a5f7c277df0a331de798330cf1efb7dff483bd3384675aec95ee5dbcdf78f14c67148f3f678fbe3b93cc30a1dc17f5063f4ce24c2d148a66441991089cf0db3f9f088aa18bfaf019e3e1702df74521f33e7f889bb897bf7e61eed20fcd70b8318ce61df7d8517be606d1bb79f2123e7
(pair 130 0x11955c9 0x21117ddc0b45550afa93108164ece02dece2fd422579b1ea5743f71efa5d3da6e33c3 0x159ddcf 0x125fa7ebced749876ee858a635a298f748bf7c8a93c7c11090b7df070d033c7bee6728de65735f6f01a7d2ae57fcf9ba08cef03fdecd0bc0d6bea43348858c7cd79b3f536db3ef97980bfe9f6cfdbc45734279a6c55a311fb1098c467d8a0876f4391aba98bc31e1612ff633dbca30143c41a059e76f2756719bec358cdbd8fe9b45730dd7683c520e754f9c7dd4e79e97db2fdbc7118fcbcce2205e242d060e1cfcefd3f62f4236ba24bf4a5f56707345a3148cce64506ba0166be24bee677baafdef3faf65efa24fe8fbdb57b3c02e65fafad0575342fa9312508368ca302d49cc43fa444a41858fafdf2062f00abba8fec67ebc7351823572be2453ab4087ba345735d1bc3))
(lc 136 0x155d5cc 0xb79c18a3fb89d557335bd8e663bbc5c836d02d0f887c2d06c66b0cd276e9112c1a90f20fa9f9d176fb2279c1fddb5ef1d1f73cf0f82d4a6e11c968cbbbb42e6c73e87695dcf61601293df983cac2d10656911d02ca673292d8b84253d78a4f3a7c485207fd212dc33ce224730c564efb9ef6d1b
(pair 130 0x15995cd 0x7a6d247e9fa22c616f34987c9b4502cdb0cc1f24e4010b637b3cd156cd28af3fb88e2a7e83c6e82c88170605bcfeb1805aefecde3eda2d9ba02d063ada418b6ce014116db5671fa936dc7c1f24147772dd9c5b5de23ee2a7796db40768e6e328af20be7c5d43e1cfeb6e3f3684f30d8fbf3077df7e654360bc782d08b69fabd5d0b157deac71007f57a5a08d5e23b1e0577cd6d48fa6d16cedbb9680b519272e23bbcd8bd16f9a9c3 0x159da4d 0x7345e058d8e626cd7f78cc7407198d8689556e2bd0e625d26fbf13753a2324223341c5e4e8e6457a39bcf98ef3f4e498c8162283631e726b390797c91463a03e4c63193cfee79259377fc7ca83a0771eaa2d03f3a3f42ccc4b2624d741fc6db44dbd9b4a4358cdf428fb66cd65a19b689b87c5dbea93595f1b436d9e6c2d3e8faa53657c1f1f4a3792505cd85a7d29f08333e3c9e07b3dadeca8b603c5db3d9794ddc2ef37d79b4ebcbbae8bb5d0bed60f9fa9314c17361b50f813cc241e4ae62bf9fa5a795d6b7b1bc3))))
(br 120
(br 133
(lc 68 0x1195989 0xd0ea691710a623c728ece2ef08e39d8eb1017f507693a311ca65c75d3a8ed7ea6ace0a6441677d5ac4ecc7aafd85
(lc 65 0x1599d8f 0x6536055a75aec6700a48e802ab8b43b26b49346c4f33ce48a35d0b43ac4081908041cd680a758974329d33a986b0d697939c8123005fa52ba42211b82868a417c370c9ac3729271d66911eeea53038c54f957af980d09a9fed604a48a4be829e3c28146e2d84e2d1bf98ae29915182d8b8a7cce034da8d881bd
(lc 93 0x151958d 0x7114c44874d81a6976b3ba833a9a0910ceb3b35040f0c1b0ed86f37d9c8a7774e43857417eb0c066391531c4b6fb7df3a47f3eaba2b405343de9a1b422d1070c8853280276333380b399db3b1019dccd64e6198c399bccc32ec1bd
(pair 89 0x195554b 0x6e14a3f07635889c31528721eefeb0fb860821d03b7dfb95899814b11bfd64294526186eea0ca905b103e65698f0b1683a427d03b95e6c4085 0x1d599d0 0x2ce350a1cf0b15d06f45d91aa6310db931e17f429febaef472313eaaec38208e67350b15c2db10ec1bd104b6c4827217f7cc089a527e9ccd7860663761f98772983af33ad34094e5230e7ccfd6a13b8f59176189c733507d8ef785303fe74e14ff4ee5deb6074083af3f104e6aa6038ce1cec9d2ea9cac414c9b95d61091e9f6bc9c14a3fa17ec6861a988f1f0d6a623bbc19d4f9484ce1c1b8a45246ba3f4ed8f9f50bbe63982f35b8c38a671f37584d8286372e7502cee0e40fef9875c69ac0938ea3b63350dcd635baff61c280395faeb0861ce4a434618ee6205d64600e529758a508edd91))))
(lc 93 0x119d98c 0x187e619dd8a4d79b1956694660cd282d4dacd25d8c445ee08b107530e24e19f9d16dd51e49d76f28471991186633b25ee3a8ba4527282e9df2d9dbab107f3eb0f3d39d855e72689b5706dd735ced985567076a776f3c30c7dd9d8cde65b62e47375498042279adab7f4e69a06c79fec5fd78f3ea9a843cfaa2ffa3a9cff48bbb48a6b5cdd2b4b654731b2d2cf088160357269dba8439d91755316fcd885
(pair 121 0x115d9cf 0x73e3ac3032c7c1c1777b9f6214cec0f0646e4d7bca41d8f7a94710fd4a1c1db6c7280e21fa9ca87d6c553b03d86b33af713edf75394a876930edbfc1c67557ebf2d9b9f11e09dd7a3f2847e5075b02c8e0c7cf75f522bbf43723f7d7ac1b8cd863ab0cced2a759ae96600f224edb7df28bac7cdb2cc376ff0debd6365394f4f177aab153a9188625d618139e31fcfd714d5a73b0c8cfb6d4b0c32026a52b353ec4a8c3076ae37351b723ae4d316191ba813e5e7c881d21f0eb16e919d79155075862ab384622c36562765b0342995d548b57592106223af7966363525c76c5d46e14cecd48bcc7a4d343b624415c35b1888eaaebfbe24facd777afe85 0x1955dd0 0x16629ca3ee903ad25b117eb9dd8ca9b32d5ac1533186ebbdf48ca04f77ea98224e05c44859af708f941c3291950048fa814749d198758e9137956665282ac576b33f4f730f4856bd606c9c1a0d988a83393e6a19cd5ee930c40f038fea660cd7a92371cd88e81b43c95f62a27c7ce4a4d78255c6b7dce827d3aee2a1a129909777ee0d994c1b9d47715390d9987715359d7418da4837daa60c7734e2ac463b5211b8edd9d7319a431a686e1bd44a3dc9d763f71ef3c96eb99fa3983e920cca77605c85fb249361f6e3eb4877eb3566c309ce7f615a05364cbb8b3ebc04374221d348745cd755d8fe8a6cd0ef6e3c8850b)))
(br 123
(br 73
(pair 121 0x15599cc 0xd69c11a9daa50e2d477e3e5002a4521b89bc9e2d71e31da8454d3b2ad8050e35522a7659a4844f747eb31c8f3dc027ba9006efb29d82b13e9cf7151988e7613f2b5721d8d463bda90decc31d9f4b88928ed75dec3708dd7c729f2b51dadc5 0x1559e50 0x41c7b326e5d3886e2453daf61980659aeb901ba3d6c8eec2db2e238738d98d657281589d348809cc076affb0abd8fb3fec2b94ac43d5ed6ed75b51a83a7d231402ab3481cbb4dd5b287627b5b515ad442462998cab3230453b2fbed94ad15d665598c7b38a0ddacccca8a42759945a8e10e3b2952b09a44566d0ddac745dd953417829648422488b517534871e565393627a2950378a9b3b0c6eeaccce2539d81b957e7a71538aee3df713b2b0d044d633717b1f5c4ac75c8fd7b73e9b037a7311aa6cad985d7b39d58912aeed235a6eab15c3bb42535f4f0eff5cc10b)
(lc 65 0x155de0d 0x15f230184e6653007d4dafe8e78ad48caa603e1a1d3291b59945b52b32cc7b650e94a98eb98da91b5c513626d8bd9171cec0edd9e43bc76279cba0d54fcb17bab02ae70dac7b15188a9987bd48a8941b30a4875ddec01223a0ba0b92b0b15a5bf20b06b679ce67ff20b8b36a3121f393a0999150e553f4b66d55ab1fb66cad6d416a646a0a2a74f2550a6b333d2ef2d40c8e4855d631725b08807d72b10a086316f40545fde88c539b3188895a91c9d70aacece561ee057aa414b175b1d6c5677fa0fab6236a0056eeceb87d5bc788c2302d4ac47f58a4e70344607cc9f3
(br 69
(pair 121 0x15995cd 0x468f65f1e65cc4474e49693b0a88f2822d48ed2942cc0c883b32ad9113c1873f425c8a4d3b2dd8f64a045ce3ad46a3b2a0dccbe3a1c53b52a3503a489ceccc13918c4af18de905a72eb7e40d05cd233e21a4ef5b3514f8f942311352a3713a7bfea902ff2b19d3b29db910f945b07eb 0x1999e0f 0x67d6fd5e846118ac11888ccc23f2a690bf43311f5c38ca7381cab0d333ac2ba68e9953acb91dd9a4189daaccc3a53258d26c563343c7b0a99894adb4332af06cc2cff4869c62b307696bc330ac2b07db43b15b11ec6683671a4e2ee56158ad9aacab599e4a8452c11c92977352b1d1d6f6670e10d3856cd5638fe9fa4244ccab75d4c2b558edd8588f88f252bca7feb0e6e33a1e72b4bc8dd8ca6ba730d170dce2da5455e5e3cfd6ab0bb11ce8d368af79c85573e97705d8a699847626d08eec6ad60b530c406a7f29b007e4a803f394626505d367d4d36d58fae2036b045c5b46d4da9c8cac742690858af32d5e0c9)
(lc 89 0x15dddce 0xc3599889a7e99c8893fd71316d00c226349a6bce633a13656ccc3ca8422a5059666246b405a4ff5c5b42cd6cc3cb14bb4505834db56854c136af556a4af2eb08d634d220cff259a5113881ce918a6a77dceb26d88067d117b2a03e5326c0dc4c728da057ca9a9d3d913e8450e3329b1ab00fb8e53d89bca067d6b0165da6816da061382c8976fa29621135845a91958e8b33d8a6b3ca448a9b1ad4c7d9ec8950b0334262237bc2b97c816310c5af53ca78ac2fbba68b3a1d665685e42213c458e54b0435653dd98ec229d415b075d71058fe27142a442ebb8d989d1df4b88277a5352d2b1483a42546a2da90a9aa9cb65b37fc8f201bae433a0e9f484579b5d7226503fe95ebf3
(pair 121 0x15559cb 0x564ecb96e1c82270e71d75cccb655661381de5d6084f69739e078b6663dd7e270d4b62a4eebbd035095a906d412a37310d4ad990482daca9d3103ad93a3146aafc10e95f1189d76653fd 0x1599dce 0xe6178c7886afd339c4d6a663c56a49c520556d56241be575918532b9355714daf1cc2d897e9dbae3589fa332aca6334211f5b68131a6b71cbc385597292daac87558921c53b52aab330c67d0e892ad95d66a9a4776758d654764a3d8ac6615c3c4d75b6826cc075390b5e3adfa1366216d8d2714fdb4c40f83bd5bd82ae5d7663d9fb0442e23a570e351daacbb957fa4266139568474b315077fbf564a26ec2c2ac308d57621d1ec1b84e82f6b61cbdd582aa5c6cc071de5121ecc3bb652a0dc63353e91b10a557372eb28ef586a37076372d94aaf1c07c332988ce5af90f78a9996eec52eb873aac3d775b66438076b2ab329e54d06e5d06e1a1cd345608750c5)))))
(br 121
(br 133
(lc 138 0x1555a0f 0x53234a645467321c5a05d186e518154c5bfa935703b22fd7265c334123e0b22037eb9a8c2d88c39ade8d58f5324f58112fa7445bd759180b4befdfbd54c73d87b2305078b80e0da177a538a5193946aa53c7817fa1d804a646bbe08b986f7a0581ff403e3dfbc62e0dce6a3491be2fca7dda53490daeb8f848178fa329f32eed05e3dfa069c87fb07811a748a8dcda405c788f3880f2e064a5
(pair 140 0x11159ce 0x1571b6834e0702a67d2ae3903464101c888d24d20476da5d262f94e77c3f75e4646ce814a1491e0765ea2bd629753af683be9c3bc02d4ae19d4ecca7201c79598f69fb87 0x15999ce 0x18eab98e2d4aeb088c40622043718f187234720403bde3128eefd38e2237bd42c0fb1a9af7977b2b4bed88024fd61cec75810092a49de08a543f5037017e913b2ab52a1d7fa55c474a7d231a92438a6ae290ef474a14a1ece2235c740b43c107d185a43b358e2bfae27ebede854779d4a5ec01f8753b965016d77ea741e76d211fdb31cc7a9d94ef474a0ee1f877ac09594c14e34531d65782f0674d5bfcd7d21fd0c37d7ea98fd3b0eff539c6914905407fe99c3999e348475fd21398bf0ebdb7af3f4639a4a8cedfd1d6467547396ff08c57124edf4ed39fe8e63b6ff8b8eb1a6ba9f3ebf79f690236e35a4d706a4e2d15f2a79eea6ac7f42a11c2c0769024e2d1b8ea16cbb9de85))
(lc 131 0x1559dce 0x3e91e21766645cca42a0b02e3702d9aa7ac0dc3aa837c42b2e8e2a7110bfd3b0b6aab3fd03509666b9c41a84bb9a2ccaf8cc3b0d859106dd6439ef88cb62a77ba37eb94e18fe9683327caafbab8dd27c0361d5cb46c1b8716c145b2b7582ae4f95a2f13d4e13e57f6aa902c2a75c4f0be2733f58609ab89ea4ee8c2d806710b0d11958a8cc2275f5d32aae0333053ceb746118ef0165df47939d94e47b50165b27a3398d9765b1506cdb695b15a79c44e17ee7c45cac360f9c7496cec05867c447919efe90acf62b4ed45de7eb8e3cac3eade18ed4853e1ada4cc71b1db9c38a4ab8aacc2ec3f75ea72f581
(br 136
(lc 68 0x1599dcd 0x458eca1d8ddebc5074ac1196dd487e8fab8a66a7629c5ca3708ceb0ec2d0494bd55dcf0769f226dc19f548ea634669349d947148f4aaae61da9f14d467d6214754eca822a3aa5636cbdab8ae1c11cbd61db4d5ebfa0b6eb85f87e0494d462dfd292ab9c5e2939babe87d73111dcd
(lc 93 0x119958c 0x7eb23c2b8715727ea84ae7c2a77c8a3be8f89c88116d21316ffaa2291c4e4445f8f55483cc30e88e9bb10454fc13690874c6a82daa36e60e8489a1229158a85577fa77c65622be7c89b60b45730494d53b195890baf369babd3f5b487656267228426dc72994a56da1cef8248f4515adf5
(lc 72 0x1199989 0x22097dc57111b84ab60d009116d7a59d500911b8230e2af2a2baa55111bfd6a1df6914d6c4a01d22245c716f28dc49a9b48442b5b020bfdea0743eee86646344d36b0c0a55e8838d5ed573
(pair 69 0x115d9ce 0xbddbfa827ebe86d619d94de9d64a257d6e825d8baf94978dc0381fd615c392a904b1abbb0e2e29c708f47ca7619cbbe3cf70f75df6fd9bae41b75d7d2d48cca32b5e670959adba7a84aa47643cea8e670a477177e88b86e3b979f01d96cc88bb8446c1e0ee2e927d6902c9df3977578301c17910cf65dd4ae675a1f250570e5dca695a8c763db7a8ebfeec3735b 0x19995cf 0xdb575316fe99a3b649bbfa1185fac116ea926e7511aae71a5503d0445d4c330c8a0d48eb9a0bfd537d0fa0f78373dd66863cfa6219a289dd1169738d4a0dccd53d63e82e2d15722a437531d2cc2ddd4e8883b19b28b7746e157efb745a370442ca6760773755ed056b623bad47d1ba24442ca7d7f7ae139aba84eaad79d56c8aaa232d8dc01e533b558a3e9541ed416a43696d55af0ac369b8eca5d4573686823d664f3ed573cd0620f521bbae3ef350786eeb93911b415feba9b434ed2314ad8161b73ddbd))))
(lc 135 0x1599a4e 0x20c1600b881d558dde31017b21f2994f6c3119862353c6e3d83c76547111a35764f04f1b946a6a807aaa2b119b152424e6c555e9efdea752af6018e2125402c548119531520f08a4febfae5b30f6669d9d41f2a1529149de538acccd531419d5c173afbf4228393d70edf6a9582b3b3283c0b0dcce0548846282dcf15c2b0606ebb653d8acec05a1c1f653d83e2e491e79165158dc6f8bf31f0decca32cdd4371fa76eb063a83c92718fd994c378bf636291d827bbd26a802a43761e53282a04faa4071b85543f062b779db11fbb636e6ea65214acdd7276dfdc8f07df3dd7c37712726eb3aef2628e7d7705d4bafca7dcdbe20f70fc1ee83f5114f7c0fd5867b1b5b
(rc 130 0x1559a0c 0xeb3ad21121ed3665418dea7448f644eca6453dc0e5dc8b8f81e1e10f8a0e3b1b97ad241b4dd873879077639e907f0c04cea4c765eb4e1b9839c5b349f13748f86e277e8bd9d61b98ed771cbb34e3ca639c3c9d0ec8fe201da40cbb75e8702e6695994fe1d769d2707bd8c786ff780f0f1b5bfc41af4f73311b7a4b144a53f25c5fb3b66107178dc0dd578a931dae833c7c76c76da7001b9ae93437a7c7610f33e3e12c7e3bf74f51b
(lc 144 0x115598d 0x87638c7d1d370b12becab6c7d02c47ae36faf25fa11cce09c362e041f035ff7ae02162a2546bae11f1f35c37a86b8e465bd208aedce350442c0b356da907de879c8f6681e21dfdd4a7d9296db606cf6db0b2af01831aebbd77c76bd701efb07567473f76c5dae98add1d399a220a9f48bb634d2692adb08b8a4bf5af5ceb81f475400f3f8712e3949778ef94b1dae5
(lc 153 0x115558d 0x11d7a226ef5cdb26e93e7c5bc7ea2116c5bfbe7caa5bc7011813bc36dd2b8c7edf00faeab0635c8eaa45a816821d76a574102a318f6d7e989107f1067f72d9da82220b016dbabc079f422aa389fc72eeaa5eaab6aef0c6e15047038f655b551a9d76cb6caab8e150ebda9
(pair 138 0x1595d8b 0x3a41a1077c3d568c43d71d434461a83c9488105dcd118c35d21bb837ae6d9062294db078130d678d4041657de8dc1d3ecf6ba0bbd40fbb80f1de3b8fc4db7daa8c7db07955b66de3f5017d75534aadeb5fd 0x15999d1 0x473df074fa619a445a94e7781230ef36a8d6cc72efa4bbc553f51ec1981eca3bcd57402dae6a07ddc6bbce55f42d738c7a8d1a548d024691b6e3834ca931740a10673bc1533acdec166d40fc7e3c3f651d4ce43dd7eeee07c4c33a96ca827d271d948c45fc4b68d0e9776d8d51c0fa720d04c749a72811b80447918d56cf608adf0e9de1124ad9ee29c422e2051b8f1ec77e55275dd4a375cebb520fac904431f0f8adbea4975dae38d40f88b6c30ae3e08fae47129f7d3d949f03f1c6e32a532bb41e1aa55b31f3b475ed4d5))))))))
(br 125
(lc 107 0x155d9ce 0x3bc7e891c49c4f73d70abb386d262438d9d2627af0e03766243a0d7f675f3434ba3736f585d2ac15af75e35eebeb51a49ee891ba24c6d664e0ec575e24d7824e9c9ac1744c54ed998f130ce2620add5e8e80a726735e0b6d19260ebae947310ab7aefd4118bc8e851af2ebc8abee87606f259f13e90ffa1a38d1c138b741475c812b47eb343a670771e6b8505676ad790acc36b4daeb9ed
(br 86
(lc 73 0x11959cb 0x738e6ed363ee293a729536eb0c78a7bd9e758ddfa56cc0e913ab34347bcf727488fbd5495a4b8cc7b9dfe91546bd73498507484ba18bd82a915be7a357bfa3d82b9d597abb3f4cc1b9cce3179d0372eff7ae2ebf41e76931b
(pair 65 0x1595dcd 0x599679a09d27b3d5a44d74159a6856f51b1eead742286dafea1da748433eb93755dea34b3eb223a8d5b614377be4538dae8dc3129f1dc8bc83759cc49aabf50a0531ab1d7ce94ceb7af20dd089a7bc11b52045e4a98875c698c9f43f53aaecc4ad3b8c61f1e7975a1c1c2815d7663c9740a2a17fef8ef56568b38bd861a19b0c3b61a94d3aead5d1bfd 0x1559a0f 0x13b88e77b0baa756f52ae03c7775c946e65d75ec6d370c4ef56393982f094f749f5eeb9af0e5d6c663c6e531a4e1358615f79e3729ebc8f99bd78a20c5c63cf82bf61d1b83aa5fb0e148a45eb21c28669d1afab928d9d4c66a56cc0e74d0e86e5d21332b6ae1dc27079d49b18ba93eb8149330c6ce71e0755a5bb01609ae35d56b362315680af31566bb22833a210ec6d7420e1905346c9d0e84683a6c15e8555a91af63c33c38178a2ad743a4462318a426bd1a235a12fb18361d21ef7aad2797baf82e60373b663b19f1a3))
(br 131
(lc 73 0x15559cd 0x12d3c3707b1da5279b037d7073e561beb9389f0ffa1464f17176b4a3068c5faa355d7428cec9c4fad3381129ad4f0ce1c35c39121c6b3ef929d867cfd18fbabc4455ecf86607aed4a784a5736bbbb938761da0d4f4a8f8d64fa71d627ae8eb8dcebfd235611efbcd7ae067663663d6f7
(pair 77 0x159ddcd 0x711b8372cf6d630377ed386cec35f911b5a870a1afca1e7b831998d988abd8d51a0c79f6d35e1c299d4c166d4f7abd8c4b1a10c68c67947f6d3cb3050ec36c659a1e95d64e15887c9fb5702763ed0a86ffaf70f9a31957134c7d71d766bb0acec2f83e1b94e2ac969f66b5856abb186e178569d8373ddec6c7e9d92a9e01932b3f41bb33d9d7211bd3938371590f10d0098d4631fe88463276bc02a321066c653fd8d02b63bb86e61fe805c4c68da30669363430f04bb310060d021b83e639ed760a0549b187b6d3189e0ad6758dc9c9d63c84f775f11d 0x11619cf 0x4691bd701aabaccbb1bfa315ddd6eb82eb8bd8d934c453758cc36877b97619a998d0f4eabfd339662acd6a61dbb2cdfa427ba4f8c190679fd823f5b7c61819bf7600d3a4eb17ed3aadaf189081bfb1a7138f91861bfa2eb1eeb8bae2eb98810086617974b37d8ae9ff49c27067fbe634ce156d7fe8babb46d69fa0741b4fc675cf24cbae21674eddfe2c38d1751b0f068c1af937ae5381fd04debfe98c0cc32cd35f414ff69cfd1efaf8f0a8754e4fad1a8662b7b1ec766b4f0ed77bb06676877582b6d276cc6c9ca7c93a727ae89d530db57805894d1f9ed))
(lc 66 0x15d99cf 0x2acae8c848956d729ca78a87d3631eeb3ac8c51464e8a0bd3a6ded563ad5644eb55b52a007474f907679746c4d2b54e0642ab0d71e1caccc0dd15d6762486ef606eba1716d59148aba711bb5844271120d75ec6d4c0a33b75938b58925f7c9466a28c5fbeeac36e606e4e532237488eb29a6be892eb526d635a14922ec9c15ba441ae1e2e81eec9c149b9cc0aa77455e028a57c40d8adb4228fc0c0a7102aaf1e6709c93bae2443df9db8b5d8d18139ceaf63f7524234608c953fec31e4e2346119235b1e23bb5ad401bba5d0b94e31e3d1f00c049cac8311148ad73c8a6ace141d8ef04e763bc678f452b08856377083ab7b0535f598e4903727225606e2722150a5
(lc 71 0x15599ce 0xdd7ea8c5319ae8ba49a2fa310f92a36ea6bb6b4fd49115f68e9ba3f22e861c9bb80a69bbfa2e81b2be25154d3bc92978abf20b0e55c4d5ec549f5f4603c05365d56936fdf3db8f861c3bec9c0df5ad28fc836877d838e75618b1af5ee0763bf50a618da9986bba8c852a903649b5b1887d5a154c042b1986c31c6ab51fc73b5e05ebc0bc0ddc052351fc04066d4d712742af17b69362a4faf1d7a539bed768c5d056555719b198631f943a982b55c66c68d03fa2cd8636ab0a86c1b89dc52958945639d9ba8db5a4903dfa73fb0a848884359570ab36310a9a6926052b024eb8af5fb4602ea34a0bbad7
(br 111
(pair 138 0x1559e0c 0x36911b7c87b2730dfbe47eaede535772ef140fd4ce3dbc9e4bb8f98f177abcfe85d35ffaedbd0f3b6a74bd5d7b221e7221bbd828233a0286fdb7be46f8f2831b48975ec162e2fc04fe3ebb9aaef504ff50dfc851f9c376d2eebaf74e044851d3abdc314f94fe2f75ebc2123e76d30ced3b577fa1534fd5eb0de75dad 0x15595cb 0x249e489a8c788c53f40171233a79dd77be4ec7de33f2222f4059be5246e067e588f7bcaee380d79e9c6a1b95167f22a22c5eeac135ac918f4dfd5e86abb43fea8ced03e439f634ea69880e6279352a1781dbde9a3b53a67622693c356326ffa53e4ee44015e9af11338ef916b47dbb447adc798f5dd47143f4ce45ee77ea14fb1140e14372a174fa930dc07fb8bc7d4989ecfea3ebae0a804eefa456b91089a9747e93db7a9f6374d6b)
(rc 116 0x15595d0 0x234a4177ebed69b4ad790695ab36a843ce2f7f49b8f55e4e921a25497318c3999ef7c8f3df5fb5a04bd0ce0b4db7a6317a6759be93908687dbdf3da2689a59f6be8f3a6e6375f6ab5fada36916ccbdfb42441b1b6f4eba6e3ede93889d6ebd69cf746bc43fe9080b7447cf2293bd6431ad7
(lc 149 0x155558e 0xdb877955959262b17ae26762f789577ea26f740d92b348b18dd1ba35e8bbf5bdc53e14fd491b07b31745d27c31815ea1e2266a6de64822c679a3bb21e38f5e6d7bbb8f09a62ea149287de487f5711b1d8380a4f2f7c9ceaeb4ab250ec9c2523eeb33c3b559de0a8ddd7afbabb1f7b8ba85d369bc9fb0274aab5d9582b755d8edb484e25a931b03b9bd18081d93bb68c1bc3def9a7
(pair 77 0x1159e0e 0x77375eb680ea7ce7d5c63db46dabf9d2618f27f3cee76debcfb25318370f0098eee9a318c70f03fb46318eaf18dcfeb3ad0f26ef24efbfd055d19daee710dd2cdc3afaffd1d7ceed237adfada10b3f90f275ddfa9a559d7668baeb1813f5ee20271a3b3de71fb5a029b3a2e82f8ec5d2771bd0d0fa5d423ad3763ed0c7d7fe875d9a2ec675e63ad4dcd 0x155d64f 0xfd1779d7e8fa8e061588e730ba8e0ffd1c5886fac0917269c7ac03fbba0b6f47581af409c4e62ddda305dea4df91d675f6f98d464ecd73f3fc75d755b57f6873c716d61d3e8d1898dc6ce2ad8baebd0bd1837d6cd3a8ea5ded2f68e9f18b8ddc3c24b7637ac1cc2f24970106a1186e663374078d183ff3843ee86325ba9b7719a793ae363b93816efe9f6bd0e725fae3ba35fc297be40d18c5faf221e2158fa9b5a1560da6d578fb9b8bcc90c6269d93857c5e4ce0610d194e6204a3f21d8af8843178acc4634dadabc7d3af0dff4847d4d0d33c2f61e8438f93b10b88daae8fcf8f)))))))))
(br 119
(lc 133 0x1159dce 0x2ed0e6b81d3ef338708cebe2ec0fdf1dd29560dc1668758c11a519c3a6e5061dec3998901d1b55a5391961d566655aec042a17e8048dcd9482d9b90436fd1dd1c029bbd33938442730d67822224412262e400b1bd7138c102fdece48998223a1112cd00b347b2266d7c38148dd5c670433e2198740a9a49ae910cdd49b89c2fe80266c634ab13855ef61d56661dc9b8222e4c7188ef5652162d18bb4398eef690230eaba3157a42ef1f95460f19a33e3c7df388c38133188c586fa0303133d2630222834618846078f410774d2394111b5596d0a5084fa04822242fdc728c3aca51b13ebf6ac2c9
(pair 134 0x1595a0b 0xacabba68047d6ea57e91403711343777694a678d2956c00d879443acf2dd90ecbc54d7e91921161b6c1b59b0d36e465757d8ec0d2675c30b39b9981608748a50c35999e21ef78bdddc7b8b0cae2f5cffdb0c948998442c5a3 0x1595e10 0x1da089134bd7ba121f86d14d40d955a82262db16cc6b94cc39e9b9ed37ba0e94fc1033ef86bcdf74886523597cdccf74da5d35c04331b69edb1d6294223f4cf6506c07220eb14a9bdd09a440ea5ec6285a3003b30dc146203188ea0b368c27e19bedf707e0ed88440d1f28b336e686eca8528b30dcccd27b7da50848858b24cbaa98cbb8f694c75a55318c75b0459a531818c419d980266c49c077e3e5035ecccca9b3d9dee89b9ee3efabd1c7bebf81f99826e57d776bf99d5e22060cb67579ef37276a23954abb1c6cb7661887607565b7ecdc15eaba702fcaf238d98bdc3859c11674e1be22ce0819ba63d551f8bf2bcc331598c42a3c3880c2ee7888fb0d1dc147e2d1b9))
(lc 118 0x11595d0 0x9ab0ab5aeb99a0b91b8944d75d5b5948549abb350364d6b1fa052d79c246cfd5dd34c5a9981dea5364a7e97444a425a8d8d6529a19b1ab8a6742a1b0b5c5494e3bcdc5155c93701244ccc47ba1fedcb181bab3626b5d58946b1fad6aa2b969084012de226cd6aaba4d032afeb9cd0aa4fa1f8092b4a2b982574610989f5280afb23eb21c6737410038a66251a9ae2a98148aa64ddef9108a36a6b622a991d5c9
(pair 116 0x1559e0d 0x1b7b056515663ad75c6e31e2157fad4272ac0b0e45acc30c6fd6a14fd0da440bdb88d8dac3a706d6eb18dad64425c47422aae208b8813b63460c5edc50e048729837fae2d65563a1da8fd01b7b2753b5a985db1a30d4f7531b176e394366b214a041b2edadc4378723e4ab3acebf68dc7d6b7121dc8012308736ab5252acab978a75808e6a0d5cbaae2cde48d62aaae48af1408b1b8a50c755c61e6e1544ee2e78721d95a40b9a3329fa43d671214a7e863a4bbaa15eb338eb257dcbd687dd236a129f23d370e34c6aefac2708d57f1e9d078110eaa07c0c01f138e81a090c92aff46a03c079df0e7ee3f1a3002d5b49bbaca30ed9e77887a9d6558e40f68dc4ad61521c54ef63f1008d6aff48f92b 0x111598b 0x714a389b69e1e8c4479e1088aafaf164924552dfeaf61c968c2e6852ab1cf9220452b18d6b3b690fc68c2324747e9c99629118de64c1))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g26 : ClosedState 218 (0x805080080000000000000000000000,0x2000000000000000000000081402202d40000000000000000000000) :=
(br 138
(lc 136 0x1155a09 0x11129a8dda3d251af4c6416e9e77a4a9ac394497712e569c3
(lc 154 0x11555cb 0x798eefb12e503819df7848a497a2292264ca301d239f19df784a406742536fcc33bb9300f858715a62c2eea393c32e80c49c3a1ebb91696b
(pair 142 0x115598f 0x6184b08c7bda09f799f88ea7874d9998c8201ef6635118c5fa9ef4528e31dd90c9c03c9a5f2292eb09f64a07563cbefb18fba4e8de452c301a9e8a579b9 0x15d9e4e 0x34cda29a5165ba2dd85ba2f03d5701a71377a794d818203d46d60f8f30efce94508b493a3a01e54d2665a0669450edc44824ab69078e5281ae83b7ce94996e4555ca48d182dd27e5160f1ca5a224947cddaa3933c9a74546b702027cc98f3f2b745bdc3010d4e9d15b928946b0736c980704fdf934d2d58bd47813563bc392c5c2f629fd28a031e7a515e4e49d1212c52ee9703ab75dcab7344a2f3419d035d01ea33d85b82be715b40304a2a3094b1649b48ba39e9abb1a5361fadf388bd16bafa7e454d6d412a13e48725738624d2801fa6f3a2b704c9f93901e0b92c512d5e1c7)))
(br 136
(pair 75 0x115558d 0x18d58ab2acbfd8c14fb14e83c07d1f563de07758bc7c62f66b8a228138145c7ca767698e2b14620eca7701db633efb03d461dd0e28f7daa357e48d1ee291c1dd16c41c3be5f3 0x159a1cf 0x65bb2187bf36aab194eeabf20e34d8b84f2ab35074a628cc418a242a02fa4411e46281247cce914bb0762a188f075a60ee5f203a2eee4b16308e9a2d3748a154dc1d22af048890f7da22c6bb48833f27913e3e13b19e66a8ed7634634c2f08aad8cca0403a2915235cc26eb099f1431c135d86ae31a0e744847bef8f2ae9dab0b4a7eae2be8ca0423478630c25a6490d4607717618151f983b1d0ed86054661a911efbc7f90778e8355d3a9251c5ab629416c52ece55669cbe03c7b3b3b487564a3b54ba83f9235561d87772ab631ae8610fefa8d8eab2ad24edf7454b944a35ab65693cc932a8c0ed2448b253d96fdb11e584562a0c0ee99351b56fa08ddcbb458b6934b29acfa766922a3c7dbba8d2e1d1)
(lc 134 0x1599a0d 0x3d803cbb649cd8e20f150071de51de8a8e4ccbbb430e1f8d1e900fe351876a3d21d8aa1f288e30e1c7632540f7d8391f23ed87a43e9aec3c63eb0f5931264355f199721d1d90a3278401f2506a307e20e557452674ab8748818032422725be4eb0f9e8e1e514693a5863200fc8f8f92a3939b4a3685ec3d1e187b2ac29b10cc3da6701e3e0b42d33d1f218c387da61074fb4d2d03c78037571a4e8c7691fb261cb45ae30c0746570ee618ce54fb15039eeac06f18bd45e549a1d0361968cbbb64d770ee12314330fb27247db29134fcd11c67bd96490cd222d7f34b5ffce6932c999a0e883c8a431c6d37d0183b83e122c602a5fe83cb262231e6192438d30d84c781f07474a5bb
(lc 131 0x19619cd 0x3745a3a7d03bcbda16ddb18243dfb576c66513e9634097d1b4744791d76c65da50b776dda1c0f92249acf9863b0dce5216fe7ee8900fbafb76ac5a1223c5ba3bb70c89cfa9c5bb28cb4e45fbab2275e7963253696818cbf078843a391a8f2273c3dfdff6b1a332a1c1da8d6e5b65f3146c564cafb5db18c6fb1e6a32b65b46a3bea30ee1decf37d8a3ec5faecd3a716c5b93870ccb635e4da6ca7608a75da6bb15932e10c69a067d3bf9165a8f6f346d3148c74d57952d1
(lc 139 0x19599cb 0x1778a6a3e82413571a0923629172eddb13209713e808ca5430cbe971f938c43ca76a6f82f14dd01bb320264ccd00e3e98b03a63f72344d5a59221c3bd32dfc92653c396e693543a4cee4b64105ba2fc1727c778b1611bba4abd0ed8f0449f68a369696e075604e7643ad96fe4ed0878f162c458b7d9a92d5b1a3
(br 132
(lc 142 0x159d5cb 0x5929134625427feda8a7f68a73b9ec07d1e89270e0199851f6a8819495f249834063b24ccc56488e6a3587490ef1e4482fd89d8364c47fb0eca7ee086b3460605c5a52c68a5
(pair 148 0x15955cc 0x36da4f791e071474da51c0787f21464f94529e1fec3af478cf9022cfc519870ca285b0e697d03406e3139a491459f8753fef41886a228a3cc669878a0911cb76346d4aa2c06be80c2413460446d838d7d29093ef0e988f1451efafba4ce31269a4f09528c1728c8605e4fdf12449f5877469e12d1d3ee0ec8d180624d58a5 0x15999cf 0xe69092a39c1df6a4b68494945a7e781d35f13f786d3b01999a61478f89e8d2dca8a32a776d144aa93cf7de6a760fb10490c8ac653f53e930ea317aa38a29c8c380349b18764fd803243b7dc6a5e3012b6c58469e136cdb2ddde1d81def6245c6ad721db69ccdc6318c90c69b187649145b87a31a6c5868fd80324368ec077be4d3b1a3149d14b8e14606fbe52ba23df4093b81ca3f66a8a3b5b887b5ffcf0ce687de3612357a2545a7c9282def7c92b51ba1a6bd1950fb05db40bd0d045a06250663507741712693cf34e6c50478d294fb57d34bb708ed9))
(br 137
(lc 104 0x15595ca 0xcaa70e819ba07d860e2d3b425bb3a3103d861a88bdbc990d58847bd90f0a8ceeb7274638a9eeea97cc21e1097561ddc582b8e093279f95b
(pair 62 0x159558d 0x5b079f4f303e9c62b2c679dea8c653dadcb632f917b4e5e99aeed4a77bfe6d10bbbd98fb49a4493ba648b65064c71c5b63f8d969e63b2b1f4e2dc66f67724867947d98ca8cb4e67e435a292718c6bbf691b203c5c381dcb607c78b7db28f3d3984224bcfa063a01a2e439e68f81f4e56ca5 0x15599ce 0x22d0f35166eec64f97716e7718d662c1e21f714999886e3773231f16514e88d9654a41515ea74d709dd794eb719818e35b9c62c497a196d28bd92e18ca6a65160eeb63b3dadd89166a3b96576f26ac6468131a4537c622344c8db8b0471e6adbb29411a231f31c4ce508d907e5c3b3ce38ccd44319e61f5eed65a309ce30f3275798d6cb283cce542a79cc56c3dccc9728922282d25465038ad392607ebd39c22e7f8f7dbd99f91443dd1e93748af5ce0942f22d397b21bb4e4a45a62e1c24d0e3b9ef29979844112a6479c87d43a21954b6428e3b0c0e957a01f1de71ce6d1db200e3322c61121b0e8ddc583d9de88fa11492182f01f5e3db6995be1))
(rc 133 0x11d9a0e 0x891e315bd10c4fa3149a770c09a6e331f63df74fef3232409628776519c5643a6189055678b4c21246352415e2c345c0f99874461910951a39324a8cc3f30fbe3b0e490eec7524bdf9a8e4c8731c46ecc31868f7ddedd7cc25fbbe8c1d8977a9f1b40fd403bac9827eea38e24df611a8f9d0bf1c36e4cd32bc1f946a28f21b69841def4a5
(lc 116 0x1559a4c 0x9334ca87b49e38069f2993481d2631c0ec4d3874e190191ba5260f6cd222dc7839514ef6694701804c5240723072c3994bb7b3369c7b1ec13f68ef47e380e35d174bf0f8bbc4d2fa04eaca7534bed8bdc384353b1dd58953b
(pair 140 0x1595d8c 0x53b4d281a49b3993cc5193714a0cdde5b8e495d9257777bcc35bbc62e33b81ed31987c01d4f8fa509588cac5c4afddf8e04618ed2877261dd6e0ce198d39263b1ddeeca547ba9c773488f1db1f324d4e31f86f704fc3ca54a363cbd7bfdc386a04a23ba740fca79bec62cb7783a9 0x15999cd 0x938e8700827ed46d18061f48c25d037197aa3c308387468d01d20b4bb1ac307452872710da9d8cb131ef325159dca3ef1ca3947d31ec7091aaf68877886d4f784dde51fb7b1e7c30e9f443c221a9da94e27892a15ca64bb0480cda51a8f9864330fd264efbc7177e141518da0739c6d07c6dc762540121bec47319ae34d1edb458836c6d1c2a352775b87da25192e3c7d8af1bb4a58634647d9b66b67f501c767bf38763eb0838ec98763b4061caba4cef47a461a791cf66a5151955bd9))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g27 : ClosedState 218 (0x805080000000000000000000000000,0x2000000000000000000000081402202dc0000000000000000000000) :=
(br 89
(br 139
(pair 141 0x15559ce 0x32c306957c629e4e0aab35e911e30c671c9c162a0e9568b0ed69e4168be277a10c37d30f0e934a8d88459e95784bb7dd2616951b106c14331619d5a1f3e3e329980a6605fedacc23d8b187167180c764c49819f6acc21d18f163b05d20ed19579588459ea2f313b9574e31ca65051b02c1a6199832070893dd1df3a1c781d53cc79355077c9aad183bccd53c7b8f9d5c78eda30e3a105d3163228ca3f3b13ed5fdc1dac916b27dc3820302ea3dd1f58517a41415a7ae761c587bc585622b70cc4141b31c2590b42210cd278f086c449b147c6d589 0x1159a4f 0x5dcc767e1ee1afce5bd3e4cc45e22eeab1da7add412dc9f2089d1f14e23118f9dda7a3dd170e1e2c216256a3806f6115ce4e8b30e4d5661aad0c1121ae285a315627c48faab25ecb827cd13e828f04fc105cef803cd0156556260d199aebdda21f9a8f3ec5baae1ebba1d6c55dd510477f35da1b6092e0cfa8ad2b0f0cf092dddf351e468075a6d06195592bd098c14323443e533150863461acb8d1e218dad13e44163d4f0c69e4e2cd6161df19c29d6d778b153f46733bbe468093dd99)
(br 83
(lc 140 0x155558b 0x28b28c7d0b498850a73ebdf2c7bd5f37d8c526c30b4dbc601f31cf55cb0fa84cb6214d6ab4a555ddfa0554297014a17f30fa3d6b331e7c304ba1c33e80b6d1bb
(lc 122 0x1550d0b 0x621b6d801c371b69f48776cb96b2ab
(pair 158 0x155998c 0x36e961b8cabe6499550dd8a769c33cd889462936ddda6f163bcb591c694e7917cd783818e3df7e5a5d230f2d77ca142ed290f0cdac224f0d862c14163631a1df67d854c42e58e3c210b171e5189f42a5ab 0x155a20d 0x4a498d837163b5912d58631b555d89577163b59037963ec5894074dd564283a1b69d5838a223c94c7c9e8785128de59a436054b16b24e0113f3dc0283f6e95e05514ee5c8695e63741d2bc05280781257b90eec3371aad64ab0a6949e5bcc7d4998dde3e6707d21957dcdc23d8cd614d3559854729561b358538c0b96ca5021e9c23bdac59f8e2eeca22503e602bcc8d79bdf2ce8d3ceec3fccf2cb4d96f307787e65aaf4c361ff9785da58b798172c054586f2c8b79b2c3ff2f273cd97859452610cf7426293c32a24e2c93651b24eacef07e09c4be615167988b4bfb59f72cd338dac152e92ed664c03b4bcd542b1109f487b8d8d5e3fe7)))
(br 142
(lc 132 0x11595cb 0xe38d3d93715db0d67b90ca8d67b89743fbcb0c6430301f018063b6266e30558c8662e30be41269fb8fbb4f1b74153331e4df7cb83f39f8b4141242c3c63ce4fc84f3cfc4227ff7c5ac4c235b9e39f3bba8e0c6c42f6ea1a5
(lc 153 0x115598d 0x2889ebfd8df6b74de28a31df3de09459aab81dade8cf761278cb1e5937238a75b6980c11f42c67b53c9e072a7531f4c769402cd0058b35ecfbcf69b862051fce09710ed88c70c681dc6875888c133f2112ee4b9731e5a08b19ef0d91e71478bf5c7a41d93c796c71a8a1e8e5551cb8cbd17ddd916b
(pair 160 0x1599a10 0xcd7786107999934a8844c84d018751761bb30f530c0ec4cd282384b70951a4cee0128939d8b730cc60848bbadd8c09315ba7144671e01d8fdd2e58c2643dddde6b714f771979adc538aee2ee9a0361890865be5897ce11b02528fbdf700b0e9554a210edd58b1e581b47076258fc85 0x1559a4d 0x61b75c60a621b08fb48af21a5cb04e0f7980630ccde6c52b8c2562c36586c29c68f909de64ea531dd8e33ded20571912addb586cfb318c4650cbbaef06f0d2e5977591a7cf818d64a4f2c9ac293a3387144ae225cb1291c6fce11168aede4b231328a5d98d12eec306fed646265170a51ec5165e10ef9d67cc8a6b01f06f0d1c296830c14325322ee074a0740fe7430c686b718c198286b796185444fe24ebcf878f0183375c32cb8c0c5147d378abb22d631e4f09ec67b90d4e239909e30e189e30e189e67c7b9f937c32634321221297c861b598f2d5429a6f23101969470fe95)))
(br 136
(lc 78 0x115958c 0x6339e2223a1e630771f0942e63fb8056c0105b19107062c687859966581ebbb4d8cdd4a3cf8f32c97eec708b62894c44bc88873433cea7bda684c7085af33dd9656a996aa0b72cc2cb168ef54622d0ef56eff1e76854c5a6abe85cf129a73705a94168e3dc96ac68c7f2c660bfdab
(pair 82 0x15995d0 0x79aa8082c86a3007aee6ef20741ccf25f0fd542a63f0bc3a65d503aaf09e51f0855547563ee2855e72d9cf117b81fc883142c0b1d9eeab778f9547922c1e343fce2a8edf6eb144e0e95125daa9100addbfb18a36dc581677691d8f2c6f718d844bd87cd59e6a355d54728d548d0eab72c337dde41d21e93eef732da469cb23c45ef8e04471dc7aea31c50b02e198482e97d598ef23ee8b8fc6631b4ebfc2f1e767f554685c0b3b98fd8fbc8ccf233c793e109799ef39af275551a44b4827df96a3dd4a25e225db4bc9a5e70f813ed76f30efe7080e7b98c2c5412093fff9c23d2bb7efab7b 0x1959a0f 0x1612e902334cf2d1158c222565810e838ebe34043b562dc20b5e67a196574c8aabd40ea0c54302cf7ce3185afbab8c282c7147a442d015b2ad84d2ab1503f74219792b1ab505ba1655dd7e138d8431a58b855f0b1a883e4459c2c69b192e14225e219561d203e111e7a61b438428a3f98c79656a8c3a642f386cd307fb9e096b7af8eedd615134c3a871e410e8979113ab7e84aba74870c6957f6ac484a1344097cf868b2ea3d245c0201ebeaa0f9102c942192e591d47080a1005dfb44855ba4f3c5c7914556c692acdf07aae2b53b1687e3d79c36944bc0912dc3))
(lc 132 0x115a1cd 0x1961b50f951d83ec44ba2f8cdd076e7018da3b07d881396a3e3fb08ac4cc51a5e3bca30ee3289072c8e0bc3f78e3cfa2821219f8ee77f78033b2d998245b331ef46a5c70f70cc2477bde54a3698b7ec1f0821dfb123af1d414bc60c7eef8dad307eef2a1b3ec66970f906d2dc0e8b8c514e93a65d34ec34b3d97274343a06422401a8c5c22a9eec78b166128b8d163192f1de42246dc25443455b8074ff6017411218c8a1e3309f5b44724e77752d90c61c315bfa5e02f1f0e25d781b9b90c470398d47c82f0a2c7dee312013ea8e13698801ff3f370bef369893c0370bea4cc41c63512cf316112065415d2069bbc624516d7198f12060098f8cd3d21384c7c556fe04b1c39a7858a57b
(lc 124 0x1999a0e 0x18e36b8f1e1229f8f3dba84c98612a4fbcd2665c85ba0e445b864f3a5e4dd1f2263ca2b70c91e6323e461c2afb798c6942c128bffcecd2a18f3b27ced13ea8db559d4b8e319f51aa2692a8b2587cb9173487d61e9fb88838c33e8af9c9a1d420fb46aadf08617b33c073d9175693b8f2a442ac218e8b0c3adcb629a4f616e0fb8da4a80ef8748254f14a99348ce65c4b1e1579913b3cc071d88ee242138f26941ef718bf08d3b4950ecc2e782fec2384c9a587f2556902c15618af3a40b9d10f87059e7483ff388b16d216b4e1c79164382fec718670de79afebf877cd2a71a8d2916b
(lc 122 0x15d560e 0x62fb872ef4431323e98744065acb950c9a7470c51462ac7aadb186ab6c6ce31e986c221e03874f04db7dcb0c37198e3f054e7b12f669c78f9708faa5ac317cc2ef44c98faa2a856887516da61017d21e587b10eac58d80b991da578ca768c5bb186f61b611edb63b80f659968fe75a7cc3db9c8a9dcbbcc3261cec113a33862151bcc6589b6899630cdafa430fb8603d30932a384a847b9ebb10cd30f6d312d26477739518da597d765a03a54ca8945ef0fdf9
(br 140
(pair 69 0x15599cc 0x3cd46edd597c371842cde3751b5f7498633790a3865aab8f4faf72669832bbf38d9f4a099a8967f306d4ffa1f1d8695377994537619a6f37ba4eee2c12ddacfe634a5a246c121e5b1 0x1199e0c 0x3ccd30f43d4179d7f85c79a52ee0f69f138f762c936912999a7cfc871d1c58828e3308b05cffbf2368dbbaed116c68dd81922d38655dba6d62f63ab2eec3133e71c9c5a2bd845a4a267e72f0e04f19ec5dec71df1f11a516093244938219751141e5dbaa519c74386410ed1651affd221fa28ed28efe687b111730cda7da7d24ea0b8e4cf310fa4f7f25de5a1ec4ce18e38c70c5190d8a4f2c21c8986fba4e39331f17ce5ca8338ee7ce7c55f415823d1e597e682878c19bb9048adb165dbcbed770abe9cb45f31268b77dc645bb8bc78bbd12ee9bc5c38a3963279931286df63354cb798fb4fe192314ae195a3d3ebf4254518fa777165da1f9745e4c311667bb5e41cda2be634fcbce0b12d)
(lc 138 0x1155a50 0x18e167a7988818871ac1fc8aad643bb34c072dfb00e875dfec1679aee65aefa51556ee9f2757600655974aa3d29ba2839fe6dacb82344948777165d8588e2569e903a2f9c714616020165e87c4f7624e1c1603e7ae190e2d126abe639f8b00d1d3c44999874d28a6b05910303d4ba5440783809da25a21326010bb83cb6882d2305ac2aeebc884c9c58042f0dec4a79bf7c8060712e180bb1a892e380369b192bdc500ec32221a11871495aeae1
(pair 134 0x15999cc 0x71aecbb7b1b586e322e2ed343a0f8748192af661b8c12877ec1d17c3a4e302f0e747b21f1f6f70fa41ff9ccb0f3e12a3bf23ef08cd29f64a335687546ecbb22f0dc65da2c3d337b931c7262d07a1dc205b8e4c25032d33e2e3cd269c37182d4a3b81d1709166e718c28715fbf243859c631d1c57b0d2f6660167f38d5a63fb0cc1dd294c36995ba68dd91 0x1559e11 0x1dc648861b100be1d264698166c39846546874998669876267c7877bef32f0e00b355ba5a6fd327d92cea6e47cbee1b4c42c3e807d5b4a319cbbc79dd74e3cf322043dabfc2f1e7c7806242ee3976243a28a36265cc448774e9f93b65863bb01c13a1c0a8cfbcfb637b94661e9d562039ce63f18158d717d0ef4392f623d6d0dac4cb96845d4541f0e938988c47ba436b161d18e76189931d508549e3ef8f1505bd863d1e0b7b750708f2608fe4df716b0f1b2eeb546121e30ab6bae9c7f318d8669bcec7c472122f30729df60709a25f6c61efd40e8f261eca38e5a3ef8e07c356ed28176189cc736d9fc2dfb13b18c246881953f1c0f86a9a58f3a8cbdb5071e89a46356b547e715378b))))))))))
(br 88
(lc 83 0x15599cd 0xba0857a1a166b8e584bb3447ccd6051a7b4441e1ac8d5c2ef44a933582b34657b96f04ab8b44bb7d3a0714ebd6d1ef056e25cbe621431120858112e020069eec15b42d4eb59a6820a86f2d64222772ce7ce658046cb56e014b49eabd56df3154f679d0596b26bcb971ed6554da3de5eef859a7d7735fdf13f534aab29c8cd1608f9c9d612ee96bbb13a2790acf9c5a152d1
(lc 134 0x1999a10 0x66c243d101db7d173f4fa8be3f94e4de545c28f135e7135fb7c9fd17c7fce1368d172b8252ed1c3adc1017467a2af967ebcf461501a275e51b3c0ca37e997610100edf00d5f47b64c0547b05dba41ee1d96084bf1e7a038b461cf95196781bce8202e5aec5b2ec159b8f4ba482ed2eb08078f8b44b445b0de8086d4d128d807848af27263ce5e706e0a52a0346744a250b03307b34e7cf680a0f7d80b8f2cb2ba954b44ca5525a30e71ee9038e69f99a3d6d650d254e60f18cbf7faf918526549516170e194a3650d07e47ccd9aa24145859943647ca712d3e66190525cd4599546eda25438c377a5455a323ebd330dae264ebee37b44e38b870ea9469f5e3d33bb6b5470c51c528660b0243817cba95168dd91
(lc 124 0x1199a10 0x444bcc64ea7994ff64f19f38e32215753372f45f4a322c8807994c91519510e437aad0b6182511493caabd7d34a2caa841e751e99a6a4176e929d09532860fa545a3bf304332a73e95a210958b6d06934ddff37bfb6b2eeaf621f85cfaa2025428c50c3a5161d4e44a990931216cb808a319d27eb1e44a9df91844156b2f14c90e048843e2bdaa8ec7b655255651e4c9f6295a2148569e092622f746e430c542d239458051f460b9b1b40b1cc3f138cda5a2ab891116b44472f3050d18ca1e9af8a850c8b0f71516146e2562f14f8c95f3d3fcb842a72a3b49b692603b2a4c12853bf7c9327eb4528169b0145eca10e2c584422111ef9be914450c3d47aa2ab2a8a14e80e22a8d3e5a45285
(lc 136 0x19999cf 0x76904890ced16111888be90c1e18a961168860fa20eded1643a327435a2fa4dd0f6143cb09ca33751a507606e085d18410ba3110b7cd285a4ac3443b13945852e5e926c43079a7461f508b72c94bd2521895969ba3d211076f7461e6f77aa307b2c958bdc18b4bd9f6f4411ee116e68ed622542d346168cd7d3cdefb584827d7344cb96c76a0e165f2da50c5da69ee79d850453444bd068fcca3517246a886414bc2ded610f7daa22dbeec215fb49b3d42292d8a26b088669a6f6886a33dd202af7e77acb1977a044be8c76d5459da83964b4588455dc586cd3ebeaa0f826a8d28089555f4f482a4b488383b79a2511475477e7043efe5a111430bbc111c7168f32262a52e5
(lc 125 0x155998a 0xed218bb32a343918a4507044eb2694f74d87d498b6ee3e92f9aee2c58ec8bd577eaee104ce0412834626e0dec9803ded9a4310d2892b40f55c434b074946cb17a9df2bb07946944a7babc51b
(lc 85 0x19599cc 0x6151a8c57932d168a15659914a0b0d691604fb170bd712a641992d198467def9d2450321b4c9984952945c5bd095db16b488a3765dbab8fc86597948b2edda666c0dddc76d18b02688e26482e397946583ee3e4a94620b5e966f2e11511e41e9ba2fb70904ed45adc0a1
(br 81
(lc 141 0x159560c 0x177c73a8d8ec55a7d678b3906da663c5f98cbc9848f92633e42d86d77a7ee469c124c4c5bd84413e7412094914cd8996270dbcf5ca0364bb2e5e90368b0be25c5aba697b2219b48a89ca449961b03bb
(pair 64 0x155958f 0x229f61263388c3f96d98e878af6ea27447118732d7a67c823e6f27b723b077e60b40dac52ab707d32f38a667694a09a42b8fe613b964796f90b5c8a79ee2f00f192dcf6569ccb7d8ab6799ecbb7d89c16e3f9e58442d9d31e471387bb3959326e03e762f9274cc21d8ff2fb07c7ef90b7e9d4f8aab8e7b72362ef2c154b56eb69305a038e7b1bf305bda22292df9c58b 0x11599ce 0x76888bd2a2733144989137523215cbfb4195ef179e47c8667132e434df6f32210f97e513e41222e51c21e3629015514d9c876287b9f31905acb4623d47a53b9639c239716946197bcbc4df2e871ed94af18a2d86cb38c957d3a2d99cbc312d19c5791ff40b815b84f88872c5d71c43a3a932cae532e2d05a32f79796719e317cc11487b5dadc665b7218f98030262d2ab779612619ea54f6b716e075b19f91e72e3ce5c5acb2a0df5565a932ef397c57d))
(pair 77 0x11999cc 0xfb540403f12ad6a52ecbd6d1b005a7e62ab1e97d2d19da19a0810474dcaf98f67b91efb87a3257232097d2f985765c0419ccef61cbd096697a36f182669297b05af32e1519de99c1243b966f6993cc19876dfd16e38a5392b4fae26733054a4c893cf86efc9c44a8436bb5e576fa32c1614257882b77911ee68c7220f3f324a2915d05842f0a94b09a6f6cbc47d1d7be86b0a096d6865d2f99836c1092ab75dc32c12a3db2999945dec5 0x19999d1 0x1da4dce4155b79657bc122ef494ad66916724ee58111e7b85792f96452943b2cb6457bc58cb43b9cfac3e4dbee31c7a6abc13e8e7296dcd07b04da7d0ed6df3262cfb7d57d1641cb629d037be60efcde44389c4bcef4f321c05d5701ed27b934e2c0f0e4f4197d2622467e6f7cef67994f936572a1eeed9b10f71add27e669c58b1ed264216843edf3dc1f0a9ee1ee35b85aab80a1f324c8427aae5b15c887908b56e1d86e4c717eba9534e9ca72e58a42dcbb8ce365ccbaaf211687fb9e1e81a11e1eaf16adc9b169c4cbd0fc3fcae90cab787008da1b3997fbe609c629f63d8b4ae908ba034990811179712716cba7d77829459c59d8f8733d27987b87338a933cda7962d8ec3602e4263db1526e42582ed4983df6bf42ec45ef9c58b6da3))))))))
(br 93
(lc 134 0x1559dcc 0x4d16bf4229366f190c4519b68bb95c60ae28c3b97b03dcd4145ee78e4cdd073e54d331d79cecbc532e73ba5d8205e2d1d18d64ba65c5adb44881831f641d944f2cb68ef4b8c8b1e76d1ebf6c9078c8f1
(lc 84 0x1159dcc 0x1ee1eba6d22c7bc625459645b45d3fc63dd16b2e35d28b8cda151e827c525cbd9aa2eb8c45cb80d92af00d74046c6795083be2de544070181dd9e0a8b6bd94403e1e55164384824acd827cd93c90e9bb397483d05bf6c87a821d7ef194476b2e3077645b0d8eed37b8ada44021d13cc7798e536f228b6ddeb63cbcd6ca82b4453f9059981f3b108ef2b5ca20701dec63bcd45ce42b6331d9e99705997a2235170bc748b1
(br 82
(lc 139 0x1595dcd 0xbdda2293eda43bd828936b814f52956c7c3dc5b4d7380b56af62d57262ad0cf7171cd32503054e628ab4318fa6f7e4ab4a0b3b115eeab39150a2415606f6fd4bced3b52e8a862ae17957d97431a6d1d
(lc 131 0x15559cb 0x35f1c25f1dce424dc1996fcf6b682ab70b56c23ef791e02270a6e8072fe5631b53718f2d1d8daf395f313bc9e6f2ab0e8e23a1c65e388bdc33f213c0473b2c3b39c07baa243562b95282701fa2e5f47c55f313bc8670e8e32f018cf560ce1c088b5a8d25f79c336d2ded7b
(lc 136 0x19999cf 0x28b19451c12a20222940e8f4d704874ae86220581d8c227dbdd1528c65befb114cc3aa3e5fa318c6166d3d129187f17c02a2222d07654118a16c60cd44eda6699a76fe247a86513482c3a447a05cb5b4cf0f4bd211142d164e24452f2ac470ec4a18aba2222b8d71117f89630333b020efce38f79a827ef5697281d33a881e99d47ca2aae3fda22858a854b7f8a9780fc122a4e43e2a3e459f7b4f9ed7b
(pair 148 0x115954d 0x36c39f1c3d6d086da07bbdc6962c019b4f3155b8073351095b658716cc6ca9405893b945e611f0e79e5ccc1677e48b07606243b36bb4268d581689ccdf70e2a0b129c656acf3155bc5 0x195ddce 0x74ddcb87bad81cb4dd03b48598eea548d6e997a30e962cbbd8e23d50dadb1dfd859c646bdc4691077c5beed709c74b560386ba5ab049568ad8ef2c07a076c5a074a0aa5cb01c2c6d258be603eea08b680c07ea94a2f300b2751431169c692aa74b8e10d2f11e5143ed43f5333b023e7d1090176d3300c846618f956d1dd107c11a22191ccc073191d2e3b8eaca7153682e151269d10ccfb3579d109bbc3cf2f0e1b484cc0817452bd5c6b608689579adfc82afb2579e58cc63a51dc3351d3056892a4c67d4f321cccefc83b1521a2019088e77f655006e7a9f2133109ce031212e227643452d5e5))))
(lc 79 0x11559cb 0x41cab25d023d02bc171b0402b9659682cf46d2110ef28e7b72bbc6117aaeba4dd95b8882a93cccb79b682dc454f982c79b2d08ecb749958243126ab6d3303
(br 80
(pair 139 0x1159149 0x6949827432af048526246bd2635edd42945a369286bd74db26416e9750b9 0x1599a4e 0xa508cd562d6914aacd307e9f0b7340e097988616e9e58ccea198b41ff2257205a0fa91dd593f879c5656585ae56e20a520b749ae6af8c3b81d4d636e852c7d974d00e6b760956865109115e68a18a45fe29cd539172e438232f55ba09ab375cbca54222bca18126bc57983a4512aea203e3bfdb19f69535ba46c91544058daad974a008daac255101391b1c96e1bababf26005cb1bcc71c53932a9eac55e51b4a841239631452f04fbe41dd4a441670bb2f458cab3d873771b4a5aba32eb3e294aac8bd78cbd15d0e859e3d3bf2720236799b2e03d4cbbd8d9c6150ebdd5c980cf2fe417d55631e66ab05bdace906c1cfb905998940f2a36151ef0df7356f6e32d6d)
(lc 100 0xd15106 0x759aed411ea1
(pair 86 0x1199dcf 0x1d78af0482290ef2edbe0fa1e863af21c7068e5567653ba1cee83d82056f47b151a8619eee92ae84d282441eaaf3dc21ee95d202d0ce70ae5d0d9c287a522f6ac7bf963126aba2943d1094d9c5217c10f3d0c5415102d67949ea1873c34a40d8d136d48b1d81f150c59daf04930ad5a2a5ddb26e88a88c7d0c758d6325097762e65eae761152152ad6e1163250d1283bdd7a1e19f573e384763e5c5de724af7d584e55e0cd9d94e5197c11cee80b65ef415d978bba3d0f634979170af5e2b8f60e9016bbb191da452bbc10f4826373aaf1a442a687a63956dd65ceda62e52374f7739971cf567615c2bee86967531a32fa4d2ab8591197632180ea905b1b2e0ea5b212acf15577ba15d 0x15595c8 0x1bb64222d3b62b69e4445aba2dc150c55f179d577d2845b6bd9683b929db8f971516a193)))))))
(rc 99 0x1559a0f 0xeeab8b74f1a2dd2704937dbd0fa1ec10af1b7a3e8cab42fb449a2ab52826c362cc83314ad11d071b56942c2769058ab0a037d029f48aa755858149c06972f741e88e3d6eb8a0c2d2896b48a01a0f9bd2209e354f1cec202d5b0e686be1278a2ecf2bbc3f61d62cd8b776b3166459c7a1555fd89e29a88b16646b5dbc8107841598b2bcf6669ae0d18908cfb7f34f5e35f0de8120380ed787ece2389f70a5ebd278d09c1afec66370a0eeea8019081f2fd832b75589459f62f628f506841dfde1d91e8a4ec42e58768a4b83a076a76ba0c7afae31a138c81d2011eb895a0304241f73b69856b80608240c7588e20bd14755a4425f1a036359646d9fec025b413d1062d64c8cbaab31465acff641328b950a543
(lc 84 0x119960e 0x1b71895ac6d1b4ce62184efc6631a3589f03b2ddf9067845b02e2d84d7c642092912f8ce131cb14457b5dac893b224c401fcd931421ed6c66d41b1e50949e41fcb841e6e5c3cf28dbb5920c3a2384f26a22fb6396888b61e3310c316c96c66850c8b32988c76f8073a1ad1644c50d28ca94d48632b0f1a1ca4848c530948378e5dcd6c21d128de5185172645b1bbcbdd
(rc 85 0x1199a0e 0x33aaf3a01edb01cec12cc980b9a053db360c7b590a86c2c1ab0c576e4296107cab3bfd9282685ab02a743605ab45e1331ce19ab26e8d1e70a57b8f0c123447324e8c8ca377607e48a1b0f715e78d76621081735c68bab1578267f46c5105375dc50dbc9885f07c7993050617b0533824b142f2c8955693c22555acaae45c2034d22d89dc2c8855ae828e70ef569a62442a53d76ba0a62d465cd0c7282b5cb0541bf9b6466a1115d0aaad261dc8a695705c933b873a6f5f11629455ce81dcb81942bd739af1a1cf5757116255836abca558ce153ec10a9a3359787290c42f56ba65c2b5652639748f8b67cd1
(lc 134 0x1115149 0x699bc60f3e2f5e33c27d0e8191
(pair 124 0x15555ca 0xdd215582cb7076818902f6e8e83a320ef9ef3e12265c67957d15b8654bc62e8914849f68825daa233850c52ac33145bf1945150f9 0x199da0e 0x3dd89568b2ad165b638e22988581797d4658904ff607cc3149b859066b833a7ea269d9c4d5a103325eae284b142c8803e18a6e95609c78b161380799c4e4b142c47c15e28f7082688cbc260c772d8850db8b55b109c2cb712b8cc41562640afb2518b4f0a8d59f627515bc57b19746996a7d58544ec71eadc75f19c9df714488a070a1b2dc7423589e8c801e77270a1b05783fee2e1027eacb7abcd3098d31d560931d5667c3f10e18b47c8b60a1973b852df95514554c70b04f17c8534c7a8331c8aaa144c5813456d888a330dc58c81695e433f646ec5dd28423756092f44ec22af6bd10eb108d124d0e89fa7f610778d0e58ab11a1d26b11489a2147b888ca518956240631328a57c8540641895be5))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g28 : ClosedState 218 (0x1005080800000000000000000000000,0x2000000000000000000000000002202500000000000000000000000) :=
(lc 128 0x15155cc 0x46edda437948f41562df7d577adc23c4378ed52755dfc76e492dda5b79bc2002463bc4b706f4d06de7659b70b707dbb96a44afb1bf0e5
(lc 118 0x15555c6 0x15c251321c91195aedc4c13bc5ce9a31f67b84f0827b7cb
(br 129
(lc 83 0x11555cb 0x6180a850cfb05ad4ea07eb274da876e5b845e5b4387944ce2132a9b428e8e62139a1b884f083d76e136e5bb6d1
(lc 136 0x15999cd 0x6aa2fd0d648d50c16b5a27a2ab515fdcfe8ba38449b4cdf09a2f0d41e97fd6ba96f495a4107a6ce64c6a5b51db812892649cb8528de753555dd665e5ecee530e9117a2f81dbe180dc23cd1cb802c2d5d72630dd6b63ad56bb77d
(pair 142 0x115da0f 0x378752c109f151052f71df2a0de942784618dba753e84fd9d1316e4e89957a22dcaa9d1351dbff60f926e24a10a770c3789a88d493875e84c94a3f67da4c1f13d7704b3a37a4c1c9d6be1ea20f120a19c41bc865201e3844c01c3476e22e379241283c6f2921b9837aaf4eb4d6e1dd 0x1559e0e 0xdb84cd25b9504207497d3cedbf1086fd3d3e9a7885e2c8b1d76ca34a0ed22a0dee60954638129cae9177c729154225dbd13889d936e2ddf46d6e956ef2eea7e1b78e9b254794da9710b5261bcfba9fe5c7bc37edceb45eed93c8cfe944a4f917a4d71c1c424e90a4f6c93eb22c264aebdb803d5930eb0722f6cd6aaf508273be48b1a69f6daef5e959bea6bc241610aaee6a8613117d43973ffa153dce68d866d6e0b7c66d8748b616fa89b08db554dbafa83d26ed96eef17b7c3)))
(lc 149 0x1559dcd 0x3c89929e4730b44f24aeb925918f4d84f8948c333ea0be7282cd1734692612f48e037b5fa243aa1402c3d172fbf32630ac9d4f6610ab3d7243773428b345bac3734643d20568a4d9348aa4dec930a0b5263ea4e2f2a051dbbcc30c7c9b0def15b230fc826e4e6153432eb2f4320e2efc233759973e85abe7a847e6475331382f9ca44223e94ee8c7aa590d112efac9d5ef8d11c8e5948eaa3347c8054f05df4384dbc437d130d64a7b453ba27b7
(pair 141 0x1599a0d 0xc3088f52746db829db81519cd0c0f703b7271976e7230cfbb719434f349cc468c39857db1a40994ea6665079b27db9b732871a0a76e86619f5064322130eb23e42703f07a6709889905d0e6f8d22346936dc29dba1c6c38e395462230d942518233a933aa1cbe4ca1ebc96d09969328230ef729e7bb35866c931169039924d3a30a751c6797cf5c90611bc7b2602c9a6ddc3993a302e9308287a7bcc74d1c95b284b21ae05246f297124da4e3b7c39688a321931ac360b949365327221a88a6ee0df94a285d7b7dd 0x1559dd0 0xde936d7b03b3d21930ae40ab22ce5326d9d6a463feb19b2511ed846549b765efb713144b416e10de517361a4adc36be954b7c3229d2c9570c98616186f27ece1cdf7452426da014ef5047870d7f086f06f7bead1930091fd164da393379f0a5133428df265b8b3b909e1b8d18a34ef50f437a1d46c326db9c5166b8f5863da938a4e13886447261c8f58862d84d570c14c36130ccc02164833059251a199ac232133ad46bdb3aefc3ed1b4c2b2d7cc24d1b3aed96ca30b45090edb83793bc5864621dfaa38421f38b4a256a39ad9faefe24908a4bb59faefc3330db8108a755aa2a5c7098e9bc30de4da48443a03c1d8fc49b16e199837985454899380093e3c3b35c3e18933adb8de172f9)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g29 : ClosedState 218 (0x1005080000000000000000000000000,0x2000000000000000000000000002202d00000000000000000000000) :=
(br 118
(lc 129 0x15921cc 0x64abcc51923bc41d031d413c94f72bc64a8c51e3c8bc076c0e37cee50554d76a6c1c03cee51bf6e190e52fba0b28a180a05540b39e237994252183938292b978c90e68d1b1
(lc 93 0x1159dcf 0x3d7222f70f443a51e87ae6087b4447a475a6d4de6b3c379788133ec1b257dc773d5911e3d9b7203565c9eff5e905db38d8ba433d153ccf74debb281882e2eb3880dce91bc3b0a845da47d63ecbaa77ed14d8449711b1b905b1
(lc 89 0x119998d 0x26de63f588474a0aa19fa8ed4ca6c23f35ea78079a95640a09e2e75cd4a53c8c9f03fd7a43afcca7c4440471716f35282f5b1d67482d9ec5c97b1d8bdc5b1282c447dd2d60e0b48587ccd69b061d294d5acc4c83223a4a65dc76d635e53194700f1df3206437f12901f50474781253dc1f3a310de77e614fe262524f053efb63b35ddf5e5
(pair 90 0x1115e0e 0x4dd6f3835e9e97775bcd463441130ca18bd32fb514db6814b632eb0866545ad360425430e7ccca968f100f6780f851722eda568348321c5f9a7a0cf983903c4335a17fba4396b590b67673e679bf554436bc43adbb1ae3b1e87ad286dd36e7345e69415cd7c2278063d7d9385f5cdb9c8ed139912acb91cedc4c32ad81fc4eb193b39f31d6e7fd44ee23aecedc6bf5c2e7402cec08b7cb605c1e2357105feb1 0x1559a0c 0x9af38211b7696f6e2db9059e87a26f51fa9a44614d2cf3dad0e6c8ec22d6ba060fdaa5b720b523b12977a40f8ed52fdaa2903c16f76b7d0c87ef1720a16a2c61ee2d9cb6f6e1b6c40827e032723d6a4327239a2193903c4f3390c9cbaeb20635be898a4dbeb05190e534fa03130cb4a1835e531e236e4506068a523))))
(br 99
(lc 129 0x19d9a0e 0xc62c36cc4a4f62c418baf2579324ca4c4f7080a1d51931db2784930320c063d51630fc2e00c55f2be1931066b8ea8b1278625544c845a09ca89ec9944e40c0a6d45c878ae5bb5cabd101b1a3189e4f2c4ebc2b3164983de0a8e5625402db4f42da2fb981755eb58859203384ae5194643df2b7608653784a85b7bb90e4b6f78b62dbf1
(pair 133 0x15da20e 0xdf21d1c19c644762034d11f6fe50a6c4fb46e14b0b6bb18e8ed762030a45384ba440796888b2982a89e80f0115a7bd5d3aa655e8839e4fc6aec8b3dd4c058729d13d289456e0a05d45eecad76207b620ea61375759d896e467d8b75253a2074665097b70b588ce19dcc2d0747aa4a629a14b84b62cb0689b736f6475bf4d54c259dc65c89607bae2d8937c97c7a3933843593e523c40300df6a4a6076c5167a3293050b18467280df625c163d0ae67d96edb851c6b6fb71649b2852b88b8514f2817f432534232a988d852c8a19978529b63b149a58c4049d19c3d626d8b08039db149e521d0ff5dde36cb74db1498c5668c1ed9f80e7b87d36c5c7ae2c32eda7a356510cd4b6f721d8edbaac42c9 0x115ddd2 0xc7acb739814310a23baded664cb77200e4ce27119f55d11a93d7c21e7931fa93d4f62ce588e4a76419f5ceb299cf1db8ebb916edb89384bbd7033acc273d751b6fc48b3aee5b71ee836dfad8bd81ee3bddfa0350d06927690db41deeeebbaf097775a8d88b3d4450c9850b3340a44c5c4db82a18dba1c39b74996e0cd26ba0bd7ed04981aeb898bdb282d187a331efacd60a0cdec1e98c9850b0f666a215ca664b50344b10b924c648e10d784c7881aad86d74960de381aa0c9f29f565ee266a3976e650da2cd60ae638f5cc4a60a333ae7653c4bc72ec98589b3308a582ce6650c4d82ddc0a0575b18b8ebbaf0896eb634f1cc364b19c70c8294f2c91440445c86651144f4287af6e5d7260765a3bb))
(br 93
(br 129
(lc 82 0x15595cb 0x1d4b7263df0df64981c5b03e3cf7bb790d7c796c28f395c2bc9392f4970072dc78ac9139c85fcc6505639690ced59cd7219500eb39ae658796b2e4327924d22193764365c7a941e82a1cb597abd1
(pair 142 0x11555ca 0x3ed4402a2436b9da2de093757274b72d2ee181bc564c26495955c9202262e8ae03074818ebe4a081be8a0e9e24ea6c130505b870463c4c030b70d27066f83c09cea6c08045a9b2951ab93a9b43d2a1 0x1959a0f 0x39053a8ec2a2781f4e070073d35c86c83785abd1f9b6f2fb39924925739c3d3601b92c9c90f390b5793e3cd7786b279a1e9b21ea1575288de10e1e9b3d26fa10a029e80c3d87c3d59018ad387344064115d0d2815765dcdbcce408160515e1e7243ce70c064fabe51072e7ab428979cb69e8e5574df02a54203abf1e4d81716e6e49a8bab2e4e6f716c03fac30d79cec34a5d21a33a0f54ec3711c4f44ced451643926076cc3459d7f12a289e97a82a23784aab86fa2253dc30a06b0c03cd045ca9ce18f78a4c2a07066c0ef0c2ed6f101898c30549f8e5a1be8dde9086a273260307a750bc586bff52b05e4430b67ad226a37786b7))
(lc 122 0x1559e11 0x2f5fa03ca22c2c1545d9c46e4b659cb3bab2e26230872f8bf209f1ed77d9710b1febe5d64685c5843bb734273cc3c1b3b908b830ea6239b01ee439b8b2d9e80d4c392ced5167a75c90b416d9cf7f44d44477675e5c30e716725142230a6445a1322dcc02e6c7b75f36731f29a2eecf70c0e78bf29bea797b5226c967b5311bc89b29398edf70dbdb9035d05ecd9cdce4dc5c9b07cf41dcb67a87dd4e78613a2cf62496fddf592c18e7a773dc59b66a4beb36a60ede409181ebf5edc91693e68b1
(br 82
(lc 131 0x1199a4a 0xb15f36398f760d723029981289ec994467a413ef27a6b98ef21b5ef87da3dd4c75da4083bc7056b80c8e6c21c0f9da6cb7e41de1d362a4af61e48ef60a66237bb987bb1c082cf23b05bde04fe3a1c16f64ba7096ba7ba98f73ef9da378e6550e1755c968b5
(pair 135 0x115958a 0x69116abb88385994a924d61c8b150f3241cf700e2a5707e6bf9d9c92db127a844ed366a0e1ae8edbcaa608e441d95a401d33621f4f123 0x1999a15 0x79b4f5177e911b9a53ec3d35e4c933ddcced2329cdc58abf5cf71272a509493b6a6491bfcc01fab1f6cbbcd85b4a583daec778f15cd42c5a05a98f7e6a28b0ce47276883b0246446dce863ded765b3331c37d1474dc927536012303b3d535ea6c3b238b90a2fb4f311b1f030c7079d8bd2515cce4e85c08e60883cef2e3d822f64bd422db3bf30d71bd0f44db01c369d96fb4d7732345a6e4c43999d4237308d2373139d9a9100266f34701f3a9b920102db981234e9993717daf70d73cd6f94e1f8c731e4817e94ccc733cc67243391e23518e44d6b43573433bcbe433110edd7ccea27c336d9d9d4776be409c2d250f17a475f36905a4e3539911cfb4354793e5ee19a8bf524a6353b127a8efcf285))
(lc 142 0x1155e0e 0x619864336051c4039311c8a56b0db9823e25deba1bcc30deea3b0a30f6ecf98131ae095c731ac0918e6037a2685a7ea69761c0cd729710baa251ed49c301a6e4cebd7a6b8d63bc308d058645e1b5de33a26f9f0a6660349f5290346619c5ef3f143e4e2ea0aa116b8a91484c4729230e1bb3b2426379c4bd1bc76e1808ccb2470e9bd22c9116822947bc0f10dea64976af526132494b89114a6d0f9eb
(lc 152 0x115958c 0x28edf2afba9b293d0d245340c4eb3487acf173de21bec8f33d002264a9b3d5113617074839d57dd1570b836ecf64c026911b27b03295d
(lc 87 0x1559a0e 0x5d899e88d745d0bb1195dc48908169b3d72ebc31642c665972062c9116bf44dc5c8b16f988b8b93764ba1a333d01c986b36533b49b3da5003c34bbb41501c36b29bb0ba2b76476e84e27baca7b5ab901565d6fb13490ab9f37b9e64d858778e2dbd9e60d93136a6390dbd818bb798a8533d01b4cd976d5c9af0c3961a4dade62a05cdd9a7
(pair 102 0x1959a0e 0x75bcc5e2ef0d59c545da1f868ab58de0cc059da1c3517e48b9b3d0f45597a10d637bcea7051c7d34880fa879db49a768bf300602d6519251fdbb06746a4c111cde18cbfabce5ebf6ae3cf05347535b6812b5d15bed71bc4d10c9a4921c5f6f9e6ab945348b8bee81a8b6d3d0b39dcf3d535e743649b04527ca6c17d45a2888969531fc5e86b689b4936dde6b2d1bcea4d426ea742c8681603e50dfaaba69e5f745c5c35e673956886110b169986f2b5459a678161e7a8df1bc1bef435b4f42833e2f79cf3d5c7e952d0e4572f16cb46f08bb2438b8862d4d86f6d3d1a888378f5c86672cdeb06f28bcfcbaf0c0dec3d1378602f160d6e81706dd9ed386a030167a03e7e7bfe4b6eb0d78b11cdf55d 0x1559a4c 0x2ba68f48d4a2a35898580b2239c17640b169e95b36e4ab82d365ea6defd630dc8dd130b0271cc3c1c308cc77582bb360696d4483d7944b475955df861296c9d031675bbd75ec0ec542cf39740b929c72166b364d87a234e8ec0f5d9e20878337861cc07eb5d4f40b0f7aef42841c3e209986fb8216118f57bd6f6378720bc30f4ebc39b03b12b8cdb6836bae44d8f52f59e19e2dcd01f11e1836bbd6f6035c4f5b62a09dc88e6c4d3911f5d903)))))))
(br 87
(lc 136 0x155e60f 0x5d808faa232b8693195a8dfe605a3422d370cfbe657b25da4dda1bc45bef27ba059d7c16536a3aa2e4f7453591d964772647cc27c8e533cec9aced3dd54ecaaad2d8f759d65b79d611bc6b0b416536df0c6b7505a6be8983593f336ed2968849b74342c9b04ecedd0cf4ed5d89c72bb1bc9325ec70467bb2bab10e49db786760f587261becf981bf35649b26e4cc62cdbecd79b75775a30bdcc3932216044ecdb69b3e6694b4445ab42d0c08720de8d0b27dba65150ad51c80f299136d6c0d889ed56a4984fa83d29d535c1ee1913bf33287a44b63b35a6eeff46562034d4b6592d611bc840d07b562ec2fa1ab5e0ae5ad45b1f3054b7547d314a1a99fab36a6110d40fd688c985c9
(lc 89 0x1999990 0x5a9d0de93197ac1c7ce57aece26d952d4c3385b4a3dbf5af58eb36eb3d85998f373aaf441ed9e4bcf3427592f13617fb578b621f49fc842bf8df941e94a59acca53d64e259add75416a583ce2f0f9f5ec9679e6b2f587ad6198f39ef98df10c96e0cfafce3d221faf6165306b7de747a17767531f38bc219add05b5253ddb6d63e9546f0884c1bf0a2cf7ac530a7323d5325aa0b45cdd9
(lc 141 0x1559dce 0x49cdf56dc3acdacc986f8d36e4b21bb30977b70af26440145c9b894ee85d00f2b49b71cd94236e5a153ba68dbaeb4934d3949daf0d3d4523ddbb5e11bdc076569a79a5b7149af293c6995d630977ee7582f0df60f04467c27b5239059d7f6d67586f3481cf4eeec4c4b3488dbbc465ca622dd6a259d9e816db20e2ecf998e652a1bc656b6dc6dedc9372f3b204593ddcb2a9148d5e6d23b359cc98dba4f08de7b44b26d8ec66d6375ad36651619f8ae26118ae442bededc9b6dcc4d31a691e808c92c4b4594e36ec93dd0b43
(lc 121 0x1599a10 0x13aaba587bd67d0640c7a37a4c55331e8c8fb1b6d87bd7840323026dba7587951601666c31ed69f6572ecc78afb60445ba362f407152b9ae26dd2f48f583f88776d8963661ad8134b0d8db1527aab9fd0663d59d74654b390de1055c96c3787c5a8546dd9e55654d4187b0b419e81637f5d9037e509c020f8c5ef82727c0fc98c3e223106c5860de7ae24f4e7ea0cc73d32fc6ab90fbf51d4f64cf6c33abdc2c3ef7706ed8de2a5919ad7d56583eb20dd639624b3afaad8061673db2b1c4d77896715c31b3b
(pair 125 0x15559cf 0x62c330c7a6ba19ec44ebdb853d6291b2ef9ac13ebb23ac0edc459e9ae021be6c9b7584ceb3da6f48c7f69e0b735cf469c25d6186f025336fb137a4a5ec9e341f5b7134994c4f5d1ec8a2c1ab6dcbaec827b90dbda2d374f06dccf0e6ca41984cf4a5ec9fb48b08b279b02611bf74431ac5d45d5a42861e81c2ed1c80c99fa43068de09cc325a9dfa7ee9ea363e83493f83e07eb8456e9c36b13bb 0x15999cd 0x366b116a3b7b7096e4cb4f165cb2b6f440ad972ca469fa0ffadb7ed04f557239db852d613dcaab6db7a2056cb59cbac5b3aec9954edfb5a81b7e780a9f85482d5d0a7ac6f1db93801ce937f09ed4805b66bcd4c3ca4be206f1fb54b67635b5c30fdaa76f6520cf9aeaa90455b4ed70b91162b867b03632e1b095e235ead419749ac27ba46bb7ebbb13)))))
(br 91
(br 133
(pair 135 0x155da0d 0x294696e2633f3eb0c7b067e47624e054954020f64883db6cb63b36deec4bbd6e04f387406e2568c92994ed8a90f762ab362de4c01554709c3c9 0x199da0e 0x619b60dee63d86d4edc1bcdb73495b8076e64d6d01a23783ba6b088e1a4c9807338dba21d90ef6db022bb9876a45b9541c524e0a3392c45272331649afa0307076047b1d8775b52516d81f241db6d4a4d51e779ea5c43245de7523dbae1920ec4db393b4c246c8751db13cefa064c9f9944e639945af26925203b840724731878f29934674291d8100432bd4d730cf6d0c731b6336105736bd110e4395eae0322ef390f887b81f1e7645d4c9620e693cf873a2a6ef2f447d1275b98f538ef8cb0c250219f5e3b730c783c640bce48f3e10049e1ca6d64e98a880d491ca2893ada37819a0e3c8b6ce421a8bb4d7b387548d741e29b0db9703d172a9b43aa5372588a4d64924f13599928a5c4aa4a1d93441311fbc24971034b)
(lc 141 0x15d9a0e 0x49a5da5ae6dda60825a3e5698312c4763c654926c31503d9692201e028fba07604e748b2648986323a9903aeb84061bfeea40899076dd9db89986c22bbce0303bf3b0b0f880c45c0fd6f37dd206dd3d6f300857d93127860300e2be6d2fa44ca6947a4cc32ee07ca76321922e29ca769626d0fe4cf30df5da6dd68f8b1d7cda5b65b398563241d8280e93112ea6074a7c407b7498e631e731d3e9132866dc9635ac964970625bcd6488fb264cd22925acf98c838aeb0e97359db838a4e60539949122c96332588924b4763c3631e6b88b59886dcc24b988b59904443fbb9acedf2d1
(pair 145 0x159960f 0x448e723080f6e28ae9472b12896c8a90329767cdbb48afdd0ecd70a76e3b8303c4033e8ebf3196261c999749d65334d17b8190756f85271a75e91a7ac66a88d29f5828ca3c5339bdd2e6189661b1c96f70a7ace795883dcfadd0792fcc664c30e34fbd6324b5b810ab094403d7e632f596cc9cc8c9030b8a911db83ce4082b7883c7d6193a452358123d62604ce629cd94a4f6e6524d9f399943 0x199ddd0 0xaba9aa32015651f5df7de91498fecedfac320a2aeeb015233b714b900c97b9d672650530ec83b02e74c384b2ded80991fa61c65c80741b130f2f5811efbe539c203db8328a81c3d68b2596c88723d9c9dc5c5dee4dbeb5d0ec3beb6df2b1524984d541d0741c88439dc98512a46ab924c26d2aa3e910b64032dac95a09951396c29958e4b5129ed80605303e7caaa0a79f2d813ebdd8855de72702151d2223e4fae484903d62aa58ab65ce9274522b975d66d0b6ca5da3a455479ef3bd4692740e507edc01e3b8bb2c11d795aea214d2caa7bf5c963c4d2c3490e74baca2c3dbf11bf3)))
(br 90
(lc 138 0x15995cc 0x4de4e6059ccfbf2b73cc7354e293d639d1d24d9cf6e79799cb6ed22dda49f04d940a7b651ce88f748176f0e2904e17496e7979e5eb02299d6f3389cf0f6e04f0c6d0270787b72d37524c304f2827b70b8266db6fe62a06742689a488bbf5042c3d13490a5e83d0d715681f3d20f1cc6579a3c39e57994fdf6e32d105bcc7a431ed360b65259ca3cca07fbbef4a5
(lc 122 0x1199e0c 0x2a8989dc96c099cb502da29b73fbe453390085bc81701df2f65b156d3cb5e8b126cf29bbbc5539d9cec00e58ecfa26b61974427767b0595c32a8dd3b50e6c65a6cc81f56b403e5a6db7730c5aa48260fe70804df796924e315b28b9f3e169458a93ad360d0cd5399d8a7ce5
(br 82
(lc 131 0x155958a 0x5a4bf34190473830214d68b63b3df11cc02fb3dcc9f72c73209d96cc20adb92def0ee9fc9b73d9e5ef1ecaa5a23982db7dd
(lc 140 0x1155dca 0x3cc932793b7d8298bf68523b8bc9b3994f602b6e9004154bfeb69f648d7c733cb9edbda09b778ab68fb730ad7a20a7295051d728dbfafbf330df610f4b0de6fbea2a9465f37d92fcc1
(pair 136 0x155998a 0x24bf71e43f8ff8fc3de2a761b7e7e9b6d39fa80237f8b977b687f99e138c216e6aa6179f5c7c0e94c973b4e87d36b98e64781a2d7 0x159ddce 0x38e38a6ee3f4e729514d157c936a669fbc251bbf50739b79bbd041ae87e54c7de5897cd1075773cd3a1f1547bf953c95adde79cd7ebe67635d843a2512baa9ff31fb05866f2c0779aaf595094cb4852976e3cd84a727ac2181679b577f24db77beef00ee7e218dfbbc7681f523b1b7bbdabde3a490171c3e5ec28c95eb7585078ba88229c9e27d8070492a7d4ae39945f63cf6e0855e64f13092c679840fa90621c1513ca99de3c4a79531672df2d79c76fbf312cf2cb73d1526179bc897194332ccb731cdb6d20b8f327e43038f16f8a92d4d16b894a663fcc555e877cc7132277d8a5252d138e1cb10d45e65329db8a7e5ae5)))
(lc 127 0x159d9ce 0x2d32f0cf20a5b3d11b973a45c3a899cc2875b52607a73c2ad9cf0c52591302fb45b593cce789cc0cec18d53673299e41a7365810d72c6552cb1071716a4dae69965b0f43433c40f9de81700f6984557bfb4971a05d26541bb4bdd215c9b0b14d6e370c2d898e2974992ca6d963ab09e965965b82964d0c6dbccca974a347b6124c5a1465d3c5a94ec35de3081ca3e82d026d3ead85cb19789944d49b56bc0a394acb5b6401cb3559053916c7bc2841b57bdf735d072a573a212b2d26658db253936f64b3b728f64a14059852d927882da15d1b8417ad6825e1518d3cce40b394acb9de201d264ee54a72250ae61b6ce16a0855bdd
(br 107
(lc 148 0x115d589 0x144761a5b04eea1a259b0b6519065e2ab2709959a36b0e0c8776de89f582628f113b54db9
(pair 136 0x155598c 0x1dde90d25447a21bf526ca05735cd7dc9b286f51da16494a490b43dc21ec103962ee959745cc7310e2f1a9ace64f3cd960f10cf3937da5aa412ce51abdf65a45c5afb6d28b5d6c39d8f2584024116a5a207a260fbd0160f01fdad 0x1599a0d 0x12b2cb64b1d6cb07d4e2629efd5b0b6bb1dc3f06a582fcc4afb9b0f48612e59cd104b77b1d7654bb20929f6ef5b16c133b720bf34de18a7cb3a92a58e396eb01d2ceb1967d75f530eefbbe4907b5dd86b25a1a4cde11857ad5045eb52d898c2e283d4a8a2837bc87c14a7e8ad479b7d977bd0709af0b504ebf0a6811c6ec09977eabbc791761fbd3f177c24db3c1e09865aee896e1835daf1aef7d1414d32c7d9afc3c13eabb07827070b59f61df987ef535e3cd724a0f13cc96b70a58ea836189832fbe14180e4f5e5))
(pair 102 0x15599d1 0xbba50582a235c15f735f300c4b04dd7687d92e5ddcbc272006772ce68b987a25cb4dbac2592f33205d2506438bc654a5992e7543d0014713f9c9059e673edc7815f65703fc0ee5e1b45bfa0324c20a7a6103f30aff6d43b050760a7aeda2e430f51db2d16bf9208e757dd63c8e6ee3947d11c8e62f39d52788605a0a4951e455d72507cce4c8e472643389afd029cc3fe3c36e5eedabc4d9dcb021dbbafd21e131e59e482fcc0b820fad02be67daee2af3c3d426d132de50d2728da411ea180b92b68e59a04c2bb9ed110e169b75bcef4286865bc9ae8e18f4d730ccb826ba6ad8d74b 0x1159a0d 0x6449668af8bc643b5936c8fd6324b7b85696fac6497250607cc078c80f197b80eb0f9c966a8b6c737b81cb2c892065696c0e58c796f2cc94c4cf32083b060995cf3516b83f02706a2938f1baf3cb759252fee9400fe3f098f0392752d92404294ff42d19e6ba09ecb653447309def9))))))
(br 89
(lc 122 0x15995cf 0x5b4bc9301fe8b6730bbd6d1796213e80f5898aa8beb192da988bcb0dd1c30f721e582c3a1165dcaad8ef2e8916a6c4eb2ee1b73061992bd60b25a891c20dbd9842ef73e07d8f864b61189faebc361eb961f7db6fdcb27dd617161864fd6fd196d81bc3259d584cb5539b1f49609facdb7bc363be193609fa877ad89ec30ea86def2a9571d365296275541d861bebc21ef0b5976aebc32a8c89d778faeb61b5fc227e4f20ae592de5885a623bc30a81e5
(br 142
(pair 82 0x11999ce 0x9b6a4e7326d4fad80363f814a8795b8283513ad4defd086be7342038ce8e13cd9619850ce1c79339b02a9d5fa8945a35531a96e6c076d9a9b65420a1bcebb3201d871747a5cb02e014253ca78e91ac284cc568afe765fcfc8c3e70ce37af8856f9113ad8f614147f98c3e66125f2712543d5b97454847c79d64b226eb529ef3c67f126c07c78962be7999ee73ce38a679d9d4c5d86030a644cb0391f1e6b573b 0x159d5cf 0x1debe2eea20c76c9e7514e8b4a29df2238475fd56414c67d508cb952d49c5e18f638559d0b08674e3af16faaca128e12be70ec9b3518fd51fc937d6378607703858606c03d78488bb110cf6f95c82531a30f514f6fa355b8601e64a467ba8453087a4ec012242653a0d666321781765c2287cfe0673ff9fc336911079efcf84734e853a7fac65d0f6e9090def41cb4dd91d053cbc7454cb1548b49983ab3c8b9532088eba86e770879ea1b3315be72b87d79971e72a7bc3614e9f0e18559a642a4b3a5bc459ca9fa431d1d7aaf17e184436a211398ee103)
(lc 77 0x15999ce 0x18b0c582c2a14c1c2ccd03a1cf74bd63098b0e2cb66182c6c93190ae0efe8eb9afdc20e7ddd476529d15abd7e67ebac4b7ebae743d10e7a03eaf3b0ca21d8eb1930c7a5f32588b1deb0f3a28e25bf5d73a7992ba99c20e14f50a7cc4b8b19b10b4d4666b65f0c0ca3f3dd1066971aebc357c91675d5690f4fd79869e68f5156b51a0222fc8e832d296f3a2c4ad010cbcd1c31d7a4f26b3f5e5a7ac1c6b197975d5c3767995455f3073ab99af969058164ad603e5dfbaea933a8f45379b9e9daad3d764fd3ca8cebef25e79067c083fcdfa1515d3bd7263500f751da3a512b9857af4847e1b16dec4fe6359af909e2a298a89df7aea85
(br 82
(lc 136 0x11d9e0a 0x18fc5916cb27cb62389cb673cf2a22741e87e5d6e3c2561bf7cc1573136b62b5b962da2faf4843f1f96694da511de4d49b5b39b9ef71abcedb177b1da9cccc41c31ce88cd6c252da6ce6770d4e6777bcf46a731aa13de33ea791fbcfc537bc55a9dd5
(pair 133 0x1599dcd 0xb6aa7b18f3b7bc5b1d8a2177e8ef1e0113a6c570728bdd55a8eac76a2ba584e11eaf47e1ecd4c81edbc780ea93b2d84ea2a723c0f7b9d00c98a212f67e27ec5e73e75ee1b67736c67ddfdec7d3b52c7d5f33cdd601c2ec7cabe7e708fc1cae7de7b55c7c585247e7bf318ef703a588fc9b8d4e89b4e817bf5a5 0x15999ce 0x2ee3bcb0c7e95dcaa2c29c74b4a619cc2ee8bc37ee592e88cd6ca7a2c8bc314ff7aceb16c93ebea1b63b2b96eb154af76bad1601a7d6f0c41e58ea0eaa7bf58834b8a4af5bfd196eb07c0ae77960b759c59755d17ace824b0af5adddf17f3186b630fa8ee16730f7c316e4d843b764592632eb0385998070b3dd54ea619877782c39654f38ae5232a6152d8bbdd52d4c754b15c2d4139955ce6aa9324c47a5f4f926d21949a1a7ba8851632e2c77a4978e1a85c3dca8ee85a70d2cd80cf4a51e7cfadc5955a453ed07a0e7b96d562e2abcd161729e185b4583aa916f7fdeb7b))
(pair 102 0x159d60d 0x16d17c13522fccf64586b2d1acafd1bb2a3cd367b2be7043d76c3df216807c82dd7e65de88eafaf38c7e5cabee98f6ec5cf43d754296c8f34da9f639519657ce2102dd7e68bb231c16f2fa8b61a09fa79a881855f6cf26c6701717f7353dea0ebe78f1d4cdaf90af5bdb694456969555cf27dcd74fba9d60b21f1dbaf9957d29f2dace2be01e550fc74ad06f542068f756eea7435ef29404f23b5ddadf706c5c8b1adaf3a869f78d32e2da205d6b69e85 0x199e1d0 0x458a8a6f3c4e72906c75f9f38fbdda6de71cf377e10b79653197583695cb0d85577f5f991643f2cd46acbeb9b3ce1ddaf9c30fbd475cb4a01cc8572c612a536b3603b845be7e414bef5ebb22d81b6a5b3c9dc94f4796bce6adf38756a8b96cf40bd171ef9df429d5f719e32fcff53a0606dd69b030c715cbf34dbe82d79a54d9e7c48b80cb38af9bd619997b16c3de21565d57ad109f5daadeb057accc642af95cb0dd10bb5dec72a3dcbf307a83eb7b0b7d7378643e830995557a206b0cf33ee5788fb17b61aaa996b36c7161c389f5a6ec8eac7035176577961ceedace2eac30ea0795cb35dd9ed2916128abefc55516f612abf8541e7b06ddf5986cb3999673027161c6cde103deb6bce6095cfceb3e882dfd210b4f6b42e9)))))
(lc 122 0x15d9e4d 0x751ab9458c23d8d85ac3f6cae74456fe87a6141fded0cdfd6a11f167336153b021609caaecc21b7bbe82cd831b736f3fb1672040ce95b6532fd9ca2e8e58f2bbeb1e56c5b2acb961e8512df2eb65feb51fb673aacefdc7c54ec4c1d8add813cb14f6eb66dc6c65b09f4a8dbcb3982e2ca7366dbf4f7996fd13017fa516bf7e43b00aee543
(lc 142 0x159a24f 0x20c9fec742ab80faf04ca609ddc82131108f9335d08a0ce2b6032c96d3984a661e22088b0f120d96b2844c7155e1f8ee14d0aaed7d10cf26ece0d737c1708a88dff1c23c9af89ccce9fce39bc8297712fe1577cbc09e10326ccf9f8238f4da75ac19aefcf90e65cdcbfad839e3c269b6b0890ef382b61ac4c0be68f4f82d0279fe9e5e667803470050fe426d644dbba9cde4f3db3595c05fd04e45da045a19c3b1c1991536af7a6857f08d935f5e592d10622840613a428396eb131642912d49c5e0552de5c1a15689865e644b242c347ce115e90821e5f510d98bcefe213ac8f5e9a54531d84ae69bdb8e69b0e38fbd029d71e53429b6a051ef1ec74da3f926fac6c4122530b704468879c42b746082df2eb23c401a39a9db1
(lc 82 0x1155a4c 0x5eb6e834988203bd41f986dede0c5afd24d67f31e62bc07fa9341b6f072c0b234d78a73b09daf98fd0a4a727939aadb99d4c2dbaf1007cc14b6f27673824402ad9cc136e833ce73042c59ff41741801bbd6c148b2b960116ff50677e62f5a82de647b473791cbcfe639d9732e2bc0e59e66973712221c95b705d2733f57702e9cb2d1fa4591e07c85afd1ee724bc640e5f6d1
(lc 147 0x1599e0d 0x31e82d29b68a62d0bfa83196558436956130e9fd41f686b308b72fce5b1ac6bb71d4572cd50c18f36a16e583b72057516eef2f4fe8995a0eeb484f473fa395d8cb6e6bc4471d6da1e8a85b20a8f4286da8dabb053bf3053fd185afb5ef2c8efcdd631fb453f3065af53c3b5f24410f1c7d846b399988393349f439b2c2a1f3f57e9ef21cd6c2533f4e6f7884c327d53432214a24cfb96143ce84441de5adb6410a5cb7f46d43d3bc7cca8f3f6f33f43579f9f89dc697305b4fcf715e2946e8853db6949894a7f724de51adb99c0f70a0dac5488a6329326f6e0f69f538addda56c24dd47b96530a3a852dedc279b0ebdf79ea104c148a4fcb543
(lc 127 0x119da4f 0x2cddc4a9b2d9dcdb794d85387ed4f29b2d83c831145c84f37be3b8772dbae1fc588bd9e2daeb08cb0a0b704e5ceef4f8cb39852dc3ffb9e833d978509e8bbb8ef02b98a64aeb6d9ecdb25731e6ed0a27fbdb53d7bc531d7d7ace262eeeb8b1dd34ebf38bded099294cd46be77be004f4068207d0d3a21c1813d239a6918bc050b1af910c4426cbf76419844c8241cbe072c0afc4b6ad113d79e3413658e788ab4cbc09ce7bda106536d20f1f3d1420122f0545a1804068300a0a6d193ea0431cf6b57bf2cb32f6ccb1ab4bcd16e2f6510f61f418d54faad88672539ba722c4ba413eb26f84427e609a396c1e2f42cbb431ef18f42957745cc439b1b
(lc 111 0x80 0x0
(pair 102 0x15d99cc 0x1dcd6cbcbb1133c4583e6d3c8ef2ef7996c2793c81a0e88d39a05c18bc510a8b02a88158fe0115f9ff0911ac5bcb26d2c14dea1dd8fe728944169b7379976fb3dbcc898fb1c0336f33dc588622ff4866aa2d3964589c47cf1e3908b98726bed118b10d6dee545de7b59ca9e7e7a7 0x1559a4f 0x2d96484ee01e4aeb0af7a69d6db398ec25ad0a167b0d68522e77f7096b42522e4ee050fa0f80fd3f76d67a7e879dc96d1218bb8d515e85a4f13911442bed65cc71f3086e6058bd5fc6b0168e59685de0ab673cb39438f2f46b5eb2f8996e62732c156dee5435898cc659f55a260a597bf178a3960b04c17645e9285bad442dbeefd1351cb0a87a80161e0b36f42d44e4d6098ad55c4c8af7ac6c6b2ef591d835fe70dd113721b4b6b23bf3750e2abc18990fd5719a377974e9b))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g30 : ClosedState 218 (0x40005280000000000000000000000000,0x2000000000000000000000500002002002000000000000000000000) :=
(lc 87 0x19a1dcd 0x4575e9aacd6f31e67dc27ea4b11846172eb23a6fd79e1dd8331ee38d702c46336df6f0fd0b928589a67eede0d21c25194683d37e8f753b6e19a53dc39b09b1231cde1adbc05e0e7dbee1a497dc20931a17a8c1c8349dbd89361ee3187faf4c72dbb5e1bd87b88e98db87fac634ebed861344ac6484703f1d8e28c7633583aac2c4ee9f9851ee2346af5b7a48a38a3912e07c2052d15220ac5ed3ad8f4d9cc1e1d9
(br 82
(lc 129 0x115998c 0xe05e38970a368eddbcf3bee120e1679de83cfb6f5027ede42cde014e93792f250712bdc36c092ef21736ef226f40b03fee181e9ae7bb0f6f13a4b8126d76db3791439abe75ba942e120042cde6d1da30f74adbc0a2be47b97779f3a75bf60cc7763eef71efb7cdc9
(lc 139 0x1955610 0xbb893f61da309003db775184e3c147eaae1ddbe021d4942e7a1da34de5e84faafd18492e183d7dbef2413378270c2c3326f2749768fbf51989be35bbf617d61b79e9de3b8af931ce665ee3b48dba730eddb3981bddb924e70c8cca349168cf1f24a8f1db421ff7730a11a0b573ca5e4a1ab34c463cd188db5379f5b70175df85bc8da4636a48f68eb4d3398e66d9bc6ded28db7319edec5
(lc 79 0x15599ca 0xbd4e66dad9d60569c69f41c3dd0fd6ab2aeec03c47070b7585027afcc9015cc0aebeb4663
(pair 89 0x159d9cb 0xdb7319ab187a6a305a50f71b47fc43ea307cbff63e816f7c3eb0076323e98498ec31696ccaac11c312a8fefaeec39d858cad472536c9d11e1ffad183d91dcf8ec31ceab1dd0e9843561ecef7503c1c3361bedefd7e463b998616f21b7a6ed51b98ebf6c30b79070c6470b8a28dcdd66da2e9d585 0x115960c 0x7dc074780eb60be620c461e3e9b40b0a514be6511113866daacb712bbf9570f0fb6185d6fcd14bd4543c6d470b4636ce5e706368cd3b043682ed9cf68dbcb873da2204331f7064e768e707b6f7048888f4a4188f583a2e18a7a7497a50e6ac5a3923818d0e7c8a76bbb42e230eb6d1e9815b7ba8ef175f6368e82f58bb9b7d6d73c8cc123144a236e9705fdf20a885cdb93b9f1c617daef1c02c9f75f95df51060bfbe272b494cf0ab085ef60e6122edd06eb08b984bc53cd5c2c28963))))
(rc 88 0x159de0d 0x5d5961db9d56e618a83019f2ebc23d96db56e2108536c99aeb65875b40a65a11345a5bc6e18b241a6bb8385e10f17d30adbd6f1e617b6f82039b4c692b702c5230ed831179a8f6f136b3c188a10ab8cd745bb1ff706668cc8b680df9bae0c1cc768dda41f32276bcc0db58058c888cf3835d7b0ebc88eace2ae0c798e916d0b37809ebb96f250892849247efd220e0eb6322ab076ddec0f69f9376e0929773d5c68dbb1910b7a2add0e3e108d1169b9d37838167369a105bb6e22c631b4c2f0711a22c60f5a6c6a30726c178f86bd95a0f76f170f4b78b7edc63ab8d18dba44615b8885e057dba356f438eba08e28037376e8ba6b7846fdab94fd1a49424525c8e136eab751d6285bcd34289
(pair 137 0x15599cd 0x51a481915f34264a748d59237d08e2d4e846964e11867405ce8653a539b66d0c910f5d96a768cf407698c9ac55e1ccb950b51b9a0af1b86c85a399aca8d3dbe1bb0bbd3ee6b2d3057cd61ea148865d8435e7349731e341b159bc0d30f68f6740961474de84597d82c38a82c8de8d6db925f40d96b6d1 0x1599a0f 0x16d687897aedf1f7f5928e7672e3e86c5a140a75e99d7d4736bbb1b41204bd8bb77c797a22115d3e84bdc7d090707365a4a1469d6060c237d118bfa8d6cb0465a53b2d74080e2eb5a49128de61265bcbcd76f46c9b799ee6b0fad60f86b7d7b08446fa13d4acde7559ef279cd0b434eb7d610c27a04c2fa2db6c03a687b41ae346b5be043dc27d9d0eb16815bc245bd653a2dc24643f83dc29706c36ce86b34b42405759392872ebc23af0814b90e020fa66105069c80e96c85b5d85787c3604330ecd6b220d68e871ad9b36b780d60f86c5d37a7734cba5c4b8f65b5bdda9bd3a05cc0565e1cb6699ac09126c4d3583e7b0ba12471b9bced6165d8f34cf79b8d21dbbd0b4842d86c43ddc36d6042b534ba059716b69109a3b7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def g31 : ClosedState 218 (0x5280000000000000000000000000,0x2000000000000000000000540002002002000000000000000000000) :=
(br 127
(lc 132 0x115da10 0x34c7bd9424a3a6b787dcb7a3cf7d3db11c7bea80313f2b1c8bb1eae983786f641b0effdc0d91e0446885a6b69adf0e23844b7e3dd8c69d593585b9164e537d76e8899473a6cb39ce803d3d36371de1188e9966734de97037b982e77ee0de3989115bc6d8246cdb118ee996f1546f04adee62df668a530846c5d711335e594483348e8fd8f170dce6c224456f024c5cd67ee0720773c73823782f0937f5c44d311b2c6573fbb19d0e68e239cac9ccce23de6b6885308499
(br 136
(lc 77 0x1159dcb 0x2281d570c5ddcc46e195cb2c777c36b1ac9ac03f0cc623a1f14ce29f277358d6437e7c3b69f630970ec9aeb42c9d0580b4bebbe196f13a456ff0b63197c32dfa6b38e6196f2c81e632de6726f062166b63ab80f31d12dfcf954e4358b70cae77e1c1ae88dc1d16f833781bddd1a7243d106c4d59e07bba370e181
(pair 81 0x15555ce 0xbbed81d77cb2078d781ef3a67313ae6946f0124fdf76bcdb6303e1c797275dae3989c71cd77c2ded798c0f8730b4c04a3cb7e99cc34d718b68de2de7d0b7838de2de6be11c9ae5bc0a3ff3e36ff200fd30775dee731ae125bd28c67bbc8739af64e6379e708d73e98a740f3e11e9f0393a6ba5036dbcb53a05d76ff33802e679dbd6c0900c11bc2d35f0812e609d3c7ad 0x1599dd1 0x1a6b79e64d79c61b9c5ba7d742022ca2e10ce8840e184ade1db87a663590730fbee9bab9db868b1a69a081c822fc8b0fb1e74798dcb48cd327515afd7c21ad65c85907e75f7828a3dde4c33a15cd7c1027fb7d3f59184ae73da42eb0efe47a6056f318630b117616b95c3183bee5f7b39a13dbd77d0c7d716df40b2082df4d363b2e11c9f595841f9d1f537967aff7091171bdb7823020e74c8c37d3e11836c8478bb2cb78efa3dc26c37839cc5f4c3712b7ee8ca2defa9bc8c1b1349b2322f856f087a8574d80e99845b06c5d3a9a79c072ba6f3cc6a746fb70c8734c8c162370c1bc7797b8e66319ae60b8d4d121af6c9bc2faf7a21dc8c61bbc859ccca39b5cf35b399d04873137a82238a11baf86008ee4ae604b1b0c370bfbb1))
(br 81
(lc 134 0x151558a 0x34d94ebdde69b2b922a74ca655df874e8175cc7a281e868ddc4064519c3872201b0d645bc36aadb47c593d3b96def77
(lc 140 0x15599ca 0x3c112deb3e9f66191bc30fcd976f10b0eee798d8116f090e7368df8ecacd0b4041bc07b4270dccf318a1092ccef167b28de5df0dcc9d35cf36dea1cf283f899a096512e3ce653d976ecc04ca1218bb447b7666dc763
(lc 133 0x1115547 0x6d9b7ac96425ed941bb6f1b721674db7b96da5
(pair 141 0x15555cc 0x1b62473fba28a7b0c6e733deded31846f85ac2c716ff3eee1874f4fc4603e26108e1c5bf1c74e36630d553ae7b7e51946e1bc46c31b7aab9ade25fae18fdc81b86b1ddd764418f59968dc8837c19d1b0b7a121d8e77837b29edc8e61cc2e235bc1c2d0b74c634d0896fca08b19cb1d8566862d9 0x159dd8d 0x6188fdb3dac8bb86f119cbd875e1c879ee0f7739b2b38a318378216f2d22d99c4c243b1e9f4cc79a18dc9b7da5bd040a3c590dc094d6692ec777799c88a4763d8eb3bb9ca3ce243bcce46e125bd6631f773963b7f2394d334c0437f6803b186f661bc4855c30dee63df6fcc6de5a9d31e0df6f6386f4798e27e2b5072ff1e45c86301b0cb53a01e5bd04b53a01e5aebacd2e39b4cc79a8f2cc82059b77cbb6699af6c71846eb307308197a59ec72ee98f607f9e1912296e2dc5b91b3e69ace1e76acc598396e458def771b))))
(lc 141 0x12599ce 0x109f403b3497b2039f76fc20579d09d36de15d9ab79d418f2b9c81e50c7ce819f6ef6629b7ed9182dab8b31bb4fee598a0386c37849f4cbdbcb618fc40b8de0e73656f823291f65f733412971e677590de18637b0dfdc2c3bce263ebb606f66078232b9c8f4d7b317ae0eee43dd5c1bce859a60f789f431cbcde4e8de12e62db6f720de17f704db237b6f34c48b6fab7ee81b2d89216999abb6e8b4c6ae9d0b624e33a374de0e626cc13e9e5d174c4f5953a374dff71978988162423e1d09dbe43eef9ee370bba684b996e6f8a34eee9d798594d69b90d34c488795c650d721a7c6ee0dddcee1c31043b8e06cf6e61ceb2cb6fc3c2b791
(lc 131 0x199d98f 0x638404d3591f4240663f7ab8c3da0971cd3b4d6b2070cb31459c70ae379e78af8406748c0f3879a1d3d0b48709f7b4c20dee66be743cd3faf98e0bb5f041af4c3be532a1e2597690b4df49d30c853a77650de102b7800c1b0d9b092cb280637851e97308496e7b024f58406366b0b34cc63e9af1f74cc7da614b8034df8669acc534e74af9bd73296c3deb7aae55c9beaf2de045b2ce3824afe01d5cc66d2e8f037638d85ee8c5b786e7b2281b8620b9e3863dde2b9fd04ee2af86c2630dea8471261f9bd8dac8c623cee11f0c6c737120e9e3e5186c72d015b2c95577ed69b2b591
(lc 121 0x1199d8d 0x9bc243713ae68d025cdc66f0def49deb88c5d25c7a036f58e23c3db1cc3d1b9542b9a77a1a1841fc6770c88d9042bbee32b32746734ef9051e0ccdeeb9a60f7874d1c4b86dcf0c8e5186fbed98e12c306fbae6014de19236ec11cce7f310cc11b915b
(pair 91 0x1555e0f 0x18f36c3063b32dc49360786e41cbedd5de526d8fa61d7c6ccc6c73be97228bd5bfcf3740dbd451ecf7db9b12ec79a2c96e2dc37a66eb090e77f2ade610de59c77dbed14f66e51982046984bee12f94b64f047bc874df58b63ad3765665b07738d36b2db6855b2b3072d86b6f26c9b0d6df956f16cb77dd0e3beddde1950ebb02650d83df9f36598da5d1e5b86bd3794d31b0706f0ddc4365bad8d787d027ba1f0dad6f11d0e2ded66996e3623cf75b822cc5b83b6f5bc5eadeed0d9adb7e1ed8b23be971d6eb8af64b7cd8b77 0x11999cd 0xe0363b6c39bdb4dd6cb5b81147c319f0197a2386f6598f6d3598698671ea7b26f4c87d9a39a6b70716f13e3996f698ad0de5bdce7ab7619865bd151f1c6c08b196fb339e516e0363262458c4237087378d9ad8d318ec6d33bbac0ecb5b8e6226308d9e51369705867d9a5d2df66ca0e0de2dc8f14b78c65bc2fc7018166991ef70c6cc3063b33be9706f11e733decd879a0c6ea647b667322b777)))))))
(br 87
(br 131
(lc 134 0x1955589 0xf62eb0f29a61428eee9d54176f1ec142c01f3beca03f4f8630c161ceb5ddafd8a3a73d12956d68d9
(lc 84 0x1155593 0xdec335ba2b9acdaec1a0ba30b736876f055e73b2d8f39d8ef351bf369877698232d0dca98f3b28c852d90ecce9c3d8d8113bf335dbc6a6608cb40766a81195b262bb8a34d8e7bd74c7c2624de6a7bf331f80ece5
(pair 74 0x1155612 0x2ed36b2d319830d47b69b28e9fc9f016a31b86a776f4392bd83d85a6d8ec3dbc0b06a8d9199d8338b86786b61742c6385cd8c3b7a37cc6cb23104aeacd18c58d6e3e845e6a3250ddecd32dca33b31dd803b3b2f66a8f62efb1a6d466600deecc5 0x15959ce 0x186655b889f66688d3d366bcc22257a78d06acd11f3aa8a5bbe8b3a6f0a34f295af6ba6986c067dc26e9098eba6eb1036ebed4c445ed6e018d4858ede0b39d8cd74c5ec4d310a16c61105b5d969ec426336c34e29c1b2dc761abb786f19a1dbdd58f661f3989e636aba70b698dc0b1682a8451424d16974882d25f4c9ad708f0583e5d6104da3fb52e4a4606c60b4569f6f2282844161d8ee5b9282a2a3fcf31c0b3b3d876eb5b8cd3567c440716ee03799d06060a45118ee35eab852daadbdf42235d06378ab96bec6d9)))
(rc 125 0x1159a0b 0xc325fac43b018de037c53b5a9183d3be3edee4a8e03aad55a844947d43e230df778b86c831b34ef855c9d8c8a8ecc4de77d47948a6ab246c2b704a7bb4c4f0615c837ba8c976facc369bf506592c83859072b83c69ada6faad4d317bfad3ed41ed85f3
(lc 132 0xd59589 0x32edd092256634dd1da0d6528cd1bcde2386cfddb630a28c5ddb63c2a8e0dd27ec485efdb575e17b
(lc 134 0xccd0c1 0xfb
(pair 137 0x115958c 0x6302bed37aff97c25e8e9b7d93777f77c9b057b86326f5ff2f9f610e1cd93777f77c470ee6dee663dcc60664a0a8ebbfbbe057bf510baec96737840ed66f4db2bb3e0cc4966779bcd 0x159da11 0x3ede7643ebecede6b2c2b70bb9f44bcc2381ff6f37bb33cc8e63b2f70377115c7d67c7d2a030aaae030711fbedee767dfad844bb787b0ed77a7eeb15071b676352af7330b33d0dff67d81c4f95b33600795759bc9b35470de66bd8dc19e111213090cec906f4926cd711494eede5ebd85e893b08849ddd68ffa7522e8fc63fab231b30ccfd124691e876dff717ec60c7978c70f9e637625933fc261f2a7da1f590dc6f07dd5e361f51946634bd41c2866f33f49546f318671a7e66f3abc318579803eefbcccdefac4dfe6bb984ba240c3379cc31de3e2391092a0e1b77a186660ad66f6f0cc1db1eccf62412158cdd75059bc6e998a814ce27477b9e609e1c548ef6b736f55e032eef7639d43dc70374df7a9d07f990e4a3b7b16601938a92899ba71b)))))
(br 132
(lc 81 0x1159a4e 0x1df1f63709224143cf7a3c7d9ed1fb617422629a6d8dd06c61bc0dc280c66dad40a111ad9ff619ae884d4630a0dc379a95b21b4d63709cd8a4188efbd068f20c933a22123659611de0186e59c37b1cb5528c4f3b518cd48e14368dc06832def60b4c4148cb79982dedba6357b5b8c611cc614764142371b55403368e8df65c83705b24b78546ed5da599ec371216f2235b52cdf6f70226ac6496f1f6c4546ee702489ee6a091196f0de2f1ee379dfd506e0ddac1bf9c7b80c10c7f485b4742311cd43b2a231bde990f6542ab16312e92d7ec1a8dffa018743befb7bfd5921564fd884a8dcc66439cb46a84f3d043a4a9d1bc08d1f4cd4840ecf9
(lc 83 0x1559a0e 0xdb3785bf29ab4cd33de4a504ac5d7c9022c437966f3326f199378ccc6924bd5017fdda642960894065bf081d76b74db4d95ef71eefb156a220298acf1faef1da5122e88f821afdbee054e9b46f027756f1d6108c368ea9e6f0186d9bd89983b5d876d5ed6e2a8df65c894495511b1048de75e3bcd60de5bdb476ccb35b84a3a2331855cf7f63a37d9eb005cda6b236850060b94d5a6b306fb2943eecacc6d35c9428de16f296f37c11a615f60fbab95ec6d4820a2ee98c7669431d9a5c482a071298c0e496fc3967e9f73783362c3247ea0b68fd827637820fd8e8de63b22e87667c73fb9bd840361920d9641474246f7b0b
(lc 75 0x15955d2 0x18dfa0ce479aa8f6c0628ecf04b7b98e69bcc62df072c0732792dc2c487b4bb4cda5bcd3b23247f6048da138f465bc9be6c3be5bd464ded728cb379900bf7c876166618c4865a63701777b2cb7016c6a307d88169181d903285a64f0499fd9781e501c01f0c688894de624ea6f037b2a0e8d71ccd3473d877150db4d8ccb5be348d22240ec6ecb2a1b398cc466f1186a41111ba8c55c49ab2cdee61043fe97937f69bf85b2d885
(lc 79 0x19999d0 0xc504cb63074ab9d9665d6e86c684241071b8b71201b0674831a378dab7e11673a468921109570e90d3a083a05e75576d622cdcde416422edb58d186416c65bccc1bc3b0de03b3837dd32a486f62313196f333281a037b12038850fdbe32acc12740e037bb3892231a6319dde12a0387baab9e5bc88787858b787dd5cb7c9111b9892708cc3982c75ba244ec91698b68877df0b79828e08e132e088d310b12c63104449ee6a0962e6f20c5ceae631d837b0ce85bd85
(br 77
(pair 82 0x15999ca 0xc48eb92664912f4eb998d28e412096a7d9d99bb048240b1d8ddc8a88d7318c2d2bd83339f1c53e73b9acc640c4919892ac13bca1a8cecd15a6319843b4f8d7f31e5f228cdeedd8d20a9f4ded7730c697892634ed6e38e68bfd8585 0x199d9cf 0x1f09513ae60b4a5939836161401d6d2e85b9417b198761ac740e99ae990670f0dc1ddd73ca3ce1b88e6ba6b9bacc76eb35f616166f0c7f63699966bb4a0c9bae65dcb3782d6d29e824a4106d90ae839534bb460606c9437b31c8c90dd882e60d998508f733ee28037849a158dc8b3ecc15cccc35ca35fb3206f6606ebb7618ecd76f7166858f942ffdf0761975b186ff65986ef61d9cd6633ca18cc96f762110e5f2e83739194796632e784532eb923adeec79bd7c3b5d8d3c26155d34633de685ebf07c0ecc8dda7ba79cb70183706d8f081d9992e1463bb4d3b89)
(lc 76 0x1599a0e 0x16a081d66320521074a7d30ff1d6da1573e858e7781d73e84d473d3c7c6a420f240342e03649afa602a9f249357ac1edb504af02d5fb67469a39ecd33ada7f7454a34c161a5402cea0e980d9debfb3b4728b6566464165dd8d1bc05ccfe18c2b2f9a69837ed4923036c64d11832b3b1accebe3b91b9e0837eec68d32de48d30acab382dd42240d8cb19db24da34dd6da1b4c76473a6460212f36a531c99d0329c790a037b02817330223404ce0929e792ea79a666653d9532da61496740236cd873a6b712d988a72da82648c1b4cc100baba364ce86bc681630090483f6ca3731eeb1
(pair 82 0x11599cd 0xd308b360ba5c744a35dcccc12a3448750c906466e5248c7b05199b537a483325a6b30c86ed72e91f685bc90672ec65da179266631d64b2514d372473a4e937249d72325dbc8c7994ac9323b428cd9918bb11f2b94e8e5da46016678d0d50eda3b24cc0816f2652a0c8e8663554ccf2210b9d12e9d2ce9dfbe197c9eca995c995a6b30b1a39c147bbce5049f796b44af292872c7b9e459a5c4a4a1aac60974ea2f95bacc39d8c87d54ecc91c108d59dce6f08b998f3cba7633cbe8c0b0392e3769891ae0671dcf37bb47432f1bdcc378263dd 0x159da4d 0x65134b3abc1ed8d7423ca65e3bb38d4dee7197ce74d06e493186e9b5708c3775e4d59b5c0dd2fcde140379d834ba1b80d4d0dc2b9cded30b7814cd05282c3273058dc3be324b82f2c1b9ec1a390ba71bba698748d4dfba416e85bca937cdb982ca71532370646f941d6e9ef79cb7b301bd6d1b4c4dcded306f1bba635d422e846c60d59aed3efcd9236d1a6379a646a3820ce6ca3bb28c3a232509bb38cb9255d7b063331539320eb9876bb966f08d4618f74a35dca0bb5aab9671d23b20d66d7333491ac8eccb415c6f32895cbb4b3148cca26acc8c47e2baccce4ce905ba9263094de51aea103)))))))
(br 122
(lc 91 0x1d99e0d 0x1f59403c1b1eb1899af62eec72b90a255b65dc70ef76668068f9423c176807440db96dfdf90b6c58462032e84b0a385bfabef5e9854cbbd8038e2a315131e0795cacc7deb03ac7da601ddefb09c707732d575b12be58c33fa5c4ecd0ca5ac4061245c061384d326f739840ca8c4da09c3f7e43683b9bcda0588486255666d03613cbaacdf7ae49d636d10f7f1c0f84790eb698c2e9b504c6e5e6af02a977972eb3696818f3353b274b7f9452efbca29af5bed9
(lc 92 0x11599cb 0xf60ef51baf75cb2a89fe7288218811503063838e44830794cd1766a04bbc3a0dcc0eb520c572b1bdb903b62f63acec8728c576ca04f961d761be28ba7236e608439faf9dc186fcb962436fe381b95c997acb613b2ace0ef2906f75737675cde462091760d7a0ae420777282a045d6536c1f5cbf3
(lc 90 0x1599dce 0x1ecaccc5843b13c1a0901f0aaf187c9cacce8e58a5ef622818ab8ae073a2d20dfa179968a0b668cbf39db31ae03038370914b6f26ebf72d8c1157277342f1fadd8b805feb74ec772df9a8d980e05f3b84071db17d049cb28b3e107026ae5984b5c6241c22d18b2de515af8e2cf841c2f2ccc445f965b79072c9d966638f9a6071e6127a6276f61cc4b0a3b9c3b7f426ccd3c21b1a34cd7c8c9d6db451fad3f2f61bc22aac989d8abfa3b7f5efc81b9631f29e77b1eccf6363f6cde596b7e60a34f67b263e39dde1dd93b86c0279d920d45abdb96d
(lc 93 0x1955a0d 0x97bd9e4161b110091c851792e546e80d92eb9821e44406f7e6dbd88f272c59a2e82f34c1d942dd9b29ecf33d85e4be7659d5e2259a182188eda6556618bda485c689
(pair 89 0x15959cd 0x30998a2ce28625be4647969bda9e1edb40c15e84339aeb3cb6d1635f70fd9665bc0588c522f96226873f96218c6628fa7bf207443db1228b315d62dfe50b6f7dc25463151f4314257088bbabecc8eb07cb795c3d0ea8877170b79a858c8a5b088dc11173b7d85bfb3236f2dd7f7c6d98fd6165df4c6ec313aecc62cd2a41cbb1e5184c266285577bec2c2343ac7efcbd89 0x155a1ce 0x4bead752ac446a0888f7273d14f7e957d89c13a0af4ec0fb63ddf637965b1da763ecee0c4255cec8f5d99671c80c2d0639cb83b138a8dd98877d8ac5791cf8e8ec7772c5ec7dc575bc8bdcb08f5d99c8077390953ec6da0b17225fae0c35720700ef7bbe5f29847b0e644f78a5b79a26987b75bdde5f459e590b4e08b306f6f975ee4b872f79b1a256f)))))
(br 137
(lc 81 0x11599cf 0x251df0de655d9687b05d3016eff68c6cdca44636680fef44a256bc4a7dcd9d02e35ed2a82e634a6186f32f3f35872d02b4fdab361037a731c386bb1a759a950d93134caa5a438aa1f20bb661bc4ac884463899a3b26cc23318c78eb3cb87bcb8471c32d330f7ca9d32bb4899564f30f8c203112d35f88e21bd91d631ee15f76f9820898c93b4629a123afa76a74c273b0d8bd950d7b191cd60ce54e397610c79761423de74413e98deec72db2652efce98bd9973896cab0ddddcc995f601bd995f605c743b5e18cf614b7763d82e6976f2ca64e2056569b8e188ccc66fbf8af00b0f929879795652d08ccd7335f3a618fac3252a25ca86cb9
(lc 124 0x1999a11 0x35c4bce43915e9497ca058a8da378e4571da369c10746692f25044a93b7f285bdf765e49afd618f4aeb7993a611815077b1bcc7db8469c90b7f10cf2de69e192c34a63b93d057b0bcade237d1f79272c30c6976df66bc9f48c0c231db86e203c37a7155c379f4c3da1f41474fb05335f60b947d0695c32475bebb4a73de319295c23286feb3c92f3685c6336f6819181a23034dbc43708f08f6080e9923bd2d006546dfc3712d057c3711a64b8617346d518f4fa1b9461bb9051f546d32a85923a1280f95a7c5da4d34c8d15dd7d5c8dadc32481e12487397cf7a318f4e091105283b847a753191c63c179c0e3c88e1632a0372b918e546b8cfea75074bc40afe71ca351c491133c0e970e194692061664d823ec541f0c901bea1
(lc 125 0x15999cf 0x6b32c12c3170a01edb0a1bf2310286d34c231b3eb02bad08ed2133f1e208eaae01876b413f0e8774d92c6aee15086c4806820daeeeb2d2cc65c6aee15095c43ca8bbb0d883acb12c6aee84286fef24cb410cd050f9d4d95a0ecce776f817210cd0674153626eb40b3bb7f5fc82fbf346319ae313b104f655476618dc4ccf2246c9bdacc30abf50e8c61d2a243998c4becde79c79e6fc3422d00dfb4cf8f8269dc763730b1b2c49daa361fdd885bd01ef5bb928910f732a51bac73319528dd676666b0da6b41d7f07b7533e6b2a4ae6152b8dc7b3acec87a53583d99ea3b358facf95277ee4d98fb3dc1e3181e8e3983bf535ddf66a50f70791e1c4703cec291
(pair 129 0x1119a0d 0x1af482d6121cc15b610aa9588b40920b163619accd097d2a4951848de21e6392bd026486f83842894bd82255ee11f4379885495f7f0852f54737a608f826bca6431cca6ca8294e824ac431f39a894ae5a0945735b7f1e2519fb814af3a055f70a084ade06e1eaa0a1202a13896c1a30a3a7359505bdb3 0x159da0f 0x31844f397873282968f623015948b888d8f0a6c252d1efb4219bc949bf2f81dedf9bf5fc439aeda3318c3c230c4a8e1c312ac29718663840c2531e5052d2228c6c87ad845469bc37850ae58228ca89bef47db2c38bd15d570ca9133037851d1c4fa032a1be0b5b98662df9463c0d242b91a3b33884def78eef70e9b0c7bd4dcde113091b193623a1fe192319251f8e5194c42de337a9c63b2e16318986498deca84631d9413917b92663a9eec753c13e89bcac77b2b66194348832b9b891c31ce3e98d9c9330b34325379662a272215138e6677a24ed3cce9378486ea736de8d59afa465990f3dbc891cc633339ca1c5883dd6ef056c01e50e27db34dc919488b70ccc0dd97619514ed66c1baccbbe52d2f5d6cabbce91b599))))
(br 77
(lc 142 0x1555dd2 0x6194faca1c3758c9791c5acbc3806dd2a19a8b8d983ad3834a16f038140ff63a5541d1bb6b0d84a12421d95688dcaa6a55dbc75e6a5a970c1b80cde17cc1559a8fd9f62cfed44cda8b375a2716199c3991c43727007e1c3acd1c1d9acef9851cc90e7b07566f330e1d1cd767ac6231938c5864294424ae64dfe6b215cc301f3e3193c0da35a7878442b27115d670e0c23d8a1ecb87779dd81c79ba6218cb407766a18f4cf6a734c414aaa57a7474e2c4cc3b53c9bcefa8cd7cc47937b5312d99c70dd6b314a6a320a398294fd335f30d625cbe1986060b64ab9
(pair 147 0x1599a0d 0xae186e5994f952cc4be8da69461a8da6667ed9acc3946edac0dc1bcdec30be60cc5537f680deccafe99106c7f3b0aa0d6c423b8760f8b74ff1df65df55d4663107866351b68e2e7f1b861bbed4946b1dd3f0f2f64631df5dcbbe9bfcc18eef8d9896c48e746f610fb2f0e833b144b506b66bbb0c624b7a6f0d5ccc6670dcb209f3c3b91dccd4ef847b998d6c0dc4aeea3fb0ae4bb611f69bd8c76141b906473933fe781ba3fef980dfcdf661858759805d359bab3efbbef0d9eb 0x1159a10 0xc30dc7dc90dd861614830c63bd9866c30a165999eb01b3599b90d494e5da12638ee9cbbe274153bdc6c72d6162d84bacc82a0087b62667618c15ba7725392b1e3886f4ee46c1b96fafcc091ac7733798b66ba7721b75dd8cd2ee6bf616eb02d9a1b80f9859bc03dd58f26f8790f0aaee4a8f661384ef36a4a30caa3bd8d8944e92bf60858d4cb581d51a53586c4a7b8336b0f1cfc39283c12569ee8be1a3bec2c25d312d908e946e11d2aee8d37f98526f1386e0521d6d1c1e666f6360c767c3e1bba850b076632a5b326b0f63bf98eb859a1d4a18c6e66875f42d9eb07))
(br 82
(lc 142 0x1599e0f 0x157304bce6b06820df6f186cbc377369a5037b2f01730dc566f1b7e3c6a8f24907a7f704ae7f76985137b9937f68c34adbc0337c1f98fd496351828656c4855fb8ec65b66da3d2e3980e2b673ce2be75287606082483630976f36f598569c920a48df872c79dea884d9d51f1edb03aad1d99b521c156f6f0916c351b7f5715b02c266093a99953324dbd8f0379bc3b0dd8ec7a6f6f6a1a78633f302edfb7da19b2d44764383b33c7f9c24a2cb1919adc1f21a64b07e6cb0873bf24cf59063cce706a38d0e3ba37a0c024704c601076071ec211b766c41d371c7330cbc0b8e1b1c1b906c6a342b62a8ee081bdce6f1cd8c2b9
(lc 147 0x11595cd 0x137f77db6f190c6a3121af9ede76d330c8336fb3dde69bb44a0ad9b6f313e6a26cec3b3524992a66d3f2353b5841bd4fbcb0f4c3706eea791bd47fbe69b09449e54654120e091db504ade58531cd4e676bcdecd319837d9c7b1ee0c37e3e762a51b4ca3f33dad8cb18d1e971a6cf98fc8c761c1b55185723f507e628dc99996a3b3eb
(pair 157 0x1199dce 0x249fa76662cd2b0c3189f92893cd0f82dbceda61379db67094173f303d36b796250d70b6db1e6a767d92bd8a3496a1242ee29bbbc93d4ec7e991d92953369887768ecd7cda6cb5bf234cec82411b84a8ff425399ac189bf6ce7db864eb0cfb3edabce6bede30ece5de086b24cc35dd6ae24ecdb1fbd41efb870b26cc63acde4eb1fdf16d87b79f713a5cb0764bb64708f8e87dbd96357e9fb7a630bf214f31da2451d998fa9f7799b4cec4181fe63ee7dfec74fd4d9cff58d1ecc7770b0c30bfbf961434d0e3d7eb2e0fcc83b35beb 0x1219a4f 0xc7519c6ef72714df91504d71bbdd4cd0477658c641cb2bb7865e6731d7cd379679f95b20c16bb639ede45420fcdc9e679b9fe5363b863721de395dbc7b0e7779efccf34de582d5eb6fcd47e56e9c14490df082a243dc3663aaccec55866659837410944a0d99db4c192ce820507e69b5bcb00b3bc7cf351894ef1e6a1ad1894a8829b8ba6f7102fea76661dad7d76dbdab2c6d9a8143f9adf9137924a99813bec4724c907e6b7d6091379984e5e0f72425fa63eb18d0e561f3f4ebfb1b8c3d7d404e9e186e51fef985b53efb8253bf7e6f13a1673633ee972c03e1f753af9b2fc8507)))
(br 92
(lc 90 0x1599188 0x77c46fcc0b79f56d335061dee8647319034dca6e8db0626be904fb8309048385863b6c1f985
(lc 123 0x1555d8b 0xe3e5d69bca0eb7d4ec9215ee19507732cae1974e2f311b2f2ede06ed411950de6c2684d924606dd01c07c7287d9cb5a7cc301957b6b1f47b1f62fa730cc74901f867bc79272aa955b
(lc 125 0x1159dce 0xed3a4bd46cd6ba024ed3a366b491b86a76f63309b333b35bccc330cdd3308f03714a12f6187464d0933f2710961f98de3c14dbcc31b053cf1e6186e1270fa86e14c30dcdd21798507e25c7f9c619988fd8ff36a1ba3765850ab0c6c48381dcdbaccc79e3d4ecb1b358f319b5067d43a3af583ff383a7d6b85031c6953c8cc8f61f50a19aae2ee19ba0b96a71b12f7
(pair 121 0x159960e 0x30e0c61c19d8a93a1740c27746d813515bd003dd5d619b60c6c83750bbc37573416d81155b00d8a85c0a8c47861b8a31d9a8d96dec19806378f06cb78e2b95c81dc1e22778811cd19b68705bda2bb5bdf20770473cb8932ce6fa04ba51d094dff17368db98b3ce8070cc761b6e5c185033e20355e04e5dadd03665027601cb83eb 0x1559e0d 0xee20c0b88dcdb1c1d1d8a3097b1bc79c6a9874e0dc33e23de6afa318d5749223c3030832de93943720c28e82b94017d418583960a39b79538165e186e0ae76f20906e27d2f597014d99e41b89f56f329ed76573313546ca14650cbe2fba426d0a1b42c102b0cba260c268eb340e58d60a09ca651ac9bcb4f8e83728dec1c40d1a0c9c94036b949d01d51b16cd628d07861bcd823e76c71bca00c76c71b2dbdd3b973))))
(br 72
(pair 142 0x19d95cf 0x2f708e75ed15188bdd795539747559c2a3e73cb2d65376f0abe119f9c49c23ae12e8ce9f4e34791b795f2d464a8cf339057399d727ce75e2be9e151834a05bcc69d0b07f469b6f0ee1927980305c81577e688dc45c2bd99d46e79d66d31ee6bf785e6492de377ceb369e1799e72df052e59845bccb2de7d61e749dbc5bd270974cc23ede95e7e43306904c79720eec5be1e19eeb9e22ccb31cbcd141b19975986f062f0cbcd665995184cd674fe70cb4df1b30dc74483a12598e716a6c936f1cbcc1a303 0x15a1a0e 0x4df902df866c66e3bed3a3366d3cb07d3387e4e4a8b78b78389cd45bcd734d1c7d30fcdaf939977c0f8c3cba0c83bbea32ae42af96759f3f81e54f26a0f866c73d7646a35cfb615bff4ea2b44cb9e679f9c20cd8de6b332d2e6891d4a9fa9a7545d0639399df471a9e78e9b3ce0d2e1851fd36ade631cc073516a0f2e4be8507d732ad33cd3620fcd37862de172cbb0dcd351857269907e6b3eb5b)
(pair 75 0xd91203 0x61f69966dfe56f 0x19a1e4e 0x7dd8f3963974c72e80fe85a76d5cf34102bcc37f4926bc0a4933c7396d5ced2df16a086d11bc925bc632d234ec41b20572ecf1c331262f8fd78b35bcc6ba178ba18f1e5b16704c78e5ae718f2de3a320b78ea579e58938ff21bdbc331cade59a2fd6e813f2e73950de1171d0df965b0dd9c10de20b57524169e76deba4706134cde683fd0cbc8f396964e6af0611f55e7b68e184af30a49418ae41fdcb7f58dbc94c724b35bd06107f72de49c34a769078f2def70173166dbe941b96f15de7dbcc60f9641669048e8f1876463b769faedcc669405c98f0de2a31fb7b4cd3827ea9eeab7a39cf9c203b2587b784b2446c618e0bb5066710654e60dbca38f28e0fc6b3cd072c65e71e570c7d66de6306f2b97f7134bb6e8de1af15e091b903))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem closed : ClosedState 218 (rootR, rootB) :=
(br 105
(br 128
g11
(br 130
g17
(br 85
g23
(br 126
g30
g31))))
(br 92
(br 122
g7
(br 90
g9
(br 127
g10
(br 95
g12
(br 129
g14
(br 85
g24
g25))))))
(br 120
(br 94
g18
(br 95
g28
g29))
(br 95
g0
(br 90
(br 127
g21
g22)
(br 94
(br 88
g13
(br 127
g19
g20))
(br 118
g1
(br 127
g2
(br 119
(br 91
g26
g27)
(br 122
g3
(br 91
g4
(br 121
g5
(br 88
g6
(br 93
g8
(br 87
g15
g16)))))))))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := OMA.W315FirstRed.bridge OMA.W315FirstRed.closed

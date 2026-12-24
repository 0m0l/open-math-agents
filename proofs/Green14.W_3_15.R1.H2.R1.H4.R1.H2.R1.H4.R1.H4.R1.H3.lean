import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3: hypothesis H3 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4.R1
-- Credit: @Cameron-Lyons
-- H3 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 116) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 116 → r i = false) →     r (Fin.ofNat 217 105) = false →     r (Fin.ofNat 217 103) = false →     r (Fin.ofNat 217 107) = false →     r (Fin.ofNat 217 101) = false →     r (Fin.ofNat 217 106) = false →     r (Fin.ofNat 217 104) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

/- Extend the prefix with a blue endpoint. A decision bit in the tree
   covers both colors. Each leaf checks forced AP colors, with three
   further splits justified inside reject3. The tree specific to this
   branch was built using the clause weights of Ahmed, Kullmann and Snevily.
   The bit-parallel checker is Michael Siebert's, with the first-red
   endpoint argument from the merged sibling below. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/668a52cf96302171ede59079b0527ef11a8adaaf/proofs/Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.lean#L17-L1400 (via LTS Wiki)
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
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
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
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def startR : Nat := 0x100100000000000000000000000000
def startB : Nat := 0x20000000000000000000000000ffea0000000000000000000000000

lemma red_start : ∀ x : Fin 218, Bit startR x.val → x.val = 116 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blue_start : ∀ x : Fin 218, Bit startB x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 103, 107, 101, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem group0 : ClosedState 218 (0x300110000040000000000000000000, 0x20000000000000000000000000ffea0000000000000000000000000) :=
(br 95
(br 138
(br 133
(br 155
(k 7 9 0x21451abc117434187ba327722d466f15541d421d4a53f4eeab15d296861fcaba48b6954a55250a47450e928e955424745968650e938f0ee28d0a47d4d5e630be1f85328c3f318752bcde07797aac97a0c2c8de2950aa32b9232248529252529ae82d98d54cf03)
(k 7 9 0x13d4c45be4a27b55545072f0a350de22ae5f471460a3a4bc4c648ca314a834fc9c2146f5189d93d26a8eb65c52922c26a8e9214656d19a1cc44fc6ca1ca506f70a8ced4626210b5b9da8cbe252214bea304098d42aba482bde250d335ee526327d0707))
(br 145
(k 6 11 0x9b1341ac5347d4a772321551d4da8428b27a4bec0e73726f57509258fbf40b17ecdeae20c9b97c0c20e8a2151f8c9fa9f0ce7ea0640e1e1f27ec963e15762c0c8ea061e4778fbf66eab)
(k 7 12 0x24e737da0f1d09a8195343d37399374191940eae4795343d1f23e8c8ff3729be492936998f941d064dd711534dc46072f16240e5e12597c0d362771f2a7370a72f7c847e92f92868fbeca4bf42f9061fc83638a4bf6a7078eaac64d43a3907476a68c91f475fa9f)))
(br 126
(br 133
(k 6 9 0x9e97c3a97a41d5749085838af2ae7a83127838992acbd9b92762c742a8be4191fb985edbc1dc833aaec85a38bd11fb3aec85055a8c0e6e1bc47d492aa8e6327e4f25)
(k 7 11 0x2b32546c4f91f55c64418ab99a3625ec526f3329b1f818a9aec9b943b2a84a992e18c8342abd1f26e62a3f038c8911659e89162c651b26f1f92bfc7f873559072c47f83c9cd56c5a38485422f64aff2367faae6626ea4b15258fc740e6ab8d89f4cc18c5da66ab26687b2a84514aa4bc7e322ec4dcfb2ae333328a544559475992c7e0723))
(br 98
(br 142
(k 6 9 0x5d9dc87079a488777bec25c8118d5e0cb81124795e839aac2ba0ceeff21642e763fd075e818eca792249757c852d)
(k 7 11 0x55c847789bbce5290c3c578774183bbcc3bbfe6f190a39b91f14a28cdf3b4a4bd0a51f68eab90c2c41c818559f49a4190f2a646c0e6f1979cb42f44299ca291f370c6063b2aee5a87176ae97a8f9dde63bc57cac5790a8c98c4895615c6b8c9ddfe15625cd625d274d846c65062bc8faaceeff28a23e7755c8c8f88319c99882a29de6ef3818ff083475061725))
(k 7 11 0x3ec8ca4e2bc7777bfc3fe6649e172123e47e1e4ec5195f3747e16f12223cc418f777c450a09f85bc449ccb451064c833c8512a58e8a8a3e234ef2469b99bfc4baaea889894b21999450af26e6252d45278fc0c0b689528a551d2790c2e4abd))))
(br 87
(br 133
(br 146
(k 6 8 0x27cef23e50c2bccdde7709f8f92177d1c31a26778409745b4d8ef41883264a5a4d1f171de20640dfa8aa0c8228c4662e9322a4298d1f37)
(k 7 10 0xbe3bcee9bbc4778a387c846287d42bf45586f2ad8a5d9fa1de7f21e11f379da95e31d052663174d9298983189d9dc9b4907750c4c24d873780f53331a58a324d135597c949568c92918c88aacee17caba933b4f898df5298ba0e0e127531563dcc71307b2ad463dcc626294bde267712631a3ca492918dee56c31a94898ba0e6f15))
(br 142
(br 138
(k 6 9 0xfb25e20c9bac7499dc1c11f179ba9a45c28b65adced37a4bf4526ce08f31cdd130c62acef912e83290644c8397a1c4c60e17c833baac17d463ed071744b1444d1f55929226ab97a2e9b)
(k 7 11 0x5dbf410620d76ef7f9fa1fb2f1faab0ee4cc63778bb41bfcab4509bbfdde23e9728a26d1999a3ebb7ec940fa16642ef4b8ef13f77c7de2a525a43c4656f55bec998c622506ff15b8b88343dfe56e0f212bb2d3090f0870cb3741bfc2acc689927075d9211e499a3e2ac93bd91c7e94722649cbe0e20c99bf5217fd9420c53438de1bc7755a252ec5))
(br 139
(br 138
(k 7 10 0x81a1e2c6524506f418ca910ba550a33b91e2067ca2506a515623d26126fb2b90724c8397854512a57cb147d94d9b8aa0ab0ee4da4a4a23e6f7748bf453d264b52f3ecaa3ec4095c81cbc43cbe41a4af948858bee629b)
(k 7 11 0x464a0c847787cd6c8ca5c5185d8cc0d6a3dc89c0c78d041de067bcbd8b2d112aaa9aa38a32fa8996a3e3dc899068912644ad52e13347e5ab523254e5ac58193d2822bcb4564ab5542bf478881937acbf63e136a0a8c4dd6341bfc52522428bd4bbf4f912f20c0d8b25))
(br 127
(k 7 9 0x3bc9da4213fb1cde328313320e0e47c3bcde060779b9de6308f9de6f031ee3dcee2167a838cbf412155c0cee27cab0ee46d8a7b7791e15631d0c949418fc0c54e37334d89bccc638634bc6ca19df110865d92b1773762c650725)
(k 7 11 0x28b1918a4bd2e8194542bf45e8ef0f78dbf50a0fb1b12f0f23f035acb42e91377848bf63f250fd43ea647c9fa38f70f75187ebdd065592737047d6d223153d52c7e762441fcec92a569b90f1de2641a1c44cee418c74daae5f1504fbbd0a0f730c64ef5a8ef16a99c0e4a27cab494839568314747d561570397a6e2b11)))))
(br 99
(br 138
(br 77
(k 6 10 0x11f7ca072f08f97a3e9311f9187c8498f63f81c965e21c47a4e2eb51138f8551ee5e2d52318e2ead0fe44c929fe5e1ec7ecbcf907bb7c763eab)
(k 7 11 0x1137ec8c3bcbc9f13e8313746646408c27b077489f60c691123238c9fab524620cfb938837e8950f6fb3f9231bcbe25e91a2caab11f68387ca1caa4ec94857b2a9b238c85504f8f65fa28ab2309fa4c75fabb1037c91120e7723a9bbec8710691a188fbe6320751950f230fe1de5e47cf9a29541173ba4c75faab))
(br 126
(k 7 10 0xf746d1314d5a849a06b596a4b1f093c7e063dd060fabb90881aee4aff049c7d6a10a1f48596a0d6212f1f55c5c21632a39211064b562857b87d10692a6f1907727e5f135d8b5514a2cdc5a90a77cb41035595eb3258fc8c3fd76126a5aac4988730aec156773095455c963f1d)
(k 6 11 0x254286662553348e3e23f277dd1445e0e09fc4e8af30ab071eeef8887bbbd177c841ebe6f0df2f3bc1adf31f81889a66244ef49e3ef90a19df4588a3eff25e3fcef998931747b8fc0e4ab5)))
(br 119
(k 7 12 0x7dab9de522ae430b12f3b83b92a5f4f93b1e4ab0f29f5a94513b39aa70f21eb57ccb42d4a2c4df21062ac57819362aa5c39a7dfe23c21e99d649151c81a67375a9de172512f4ee32207212068f83ea167b197fbf41e52a13e2f9e65a3fcb09ec4f9968a01cc8f905267723ccb4526e8ca93257e885a4c17d7a8f9269713b559260a7538790f859dd8b1d)
(br 79
(k 6 7 0x94a3afb1157da0e770f9969238ac647f878912958e9131e21634994c1e2b0b2928991f7f9213fc8ac760efd)
(br 71
(k 6 9 0x488751dc2e2a21d2d42c1ee4685c558a4644de332342dfaf718a12530a4e47e3b2b7ebfc456164fd151271d628ff42dfb07)
(k 7 10 0xf90d697c647caf48fa5e48e331521e8ca2a799157cb1447df2fd10a26e858c88fa6e4a08393936bd8e9072151f11f2cc0dfaff0de4ae5e24c7ec8cf38f824e3a79c7c939fa62cbe0e226f909b819137ccbc1f8f72307b9687710a92a6d7af3083b155691c761e08ccad0640d1f14597cad372508350a3e838a0a6f190fb2181bf447cc61ec9995c75fe97)))))))

set_option maxHeartbeats 0 in
theorem group1 : ClosedState 218 (0x40000300110000000000000000000000000, 0x20000000000000000000000000ffea0000040000000000000000000) :=
(br 99
(br 86
(k 7 10 0x2063690726a3b4298c25c8b8fa5e551164392f1171f4b8854f88547bf42aa4623c9f2db1711620d3e20d1f237ebdc2be06107437b9f60da13e3b429a49d86db6955f2254308da3b1f6f10fb4bd0e618a1559563a445490553ad447b9491f3511325d4d4ab6d27288a6b31272a4c762e7f)
(k 7 12 0x27cfef927a166f996c9c45cba9b176588551134de8ab17c84cbdcb11ea34abe2efd048a7e3a5888e9269b55a544884b52e4fa1445e7a3dc451ee691765a9108f94d2e9e87ca5cda8931843cbcab27ca6a067bc8c1ee9126a4f1738827cd28511325cd2897e89793e5d06944bf536b5))
(br 87
(br 139
(br 86
(k 6 9 0x3145f09ba48fd3149bada0496a0e7d842a5cbe23b91a491d5dd071b14d3fbc415d1e1f28f6188751881295060f95998ca6b0c52ce420d1e4c974fe0ca85204858c247503392d52737)
(br 82
(k 6 8 0x244c5047c1e6e4e5291ee8f629b4276fb9a9072733785c747d818737859748d8f93dd8a4de166d4789311e7f2d5573d)
(br 90
(k 6 10 0x49a24629466b09bb148511155a254677112948ca112fd78acc7e897bf5e21f73d0671c5eafd175568306d1758a858a4aa2f5245fa8f0ba23cab11e55bec9abc5fa9b)
(k 7 11 0x17447a369bc2c3ed1e0f5244fe24527498d891788519fcb1272939bbf42ad362049ba3cda1b65a1a5390d2f97e84d8ab6d0ba3084daacab558e9390ca6d0973682ea3d3930a042ea6a855888ebec3ed271b29e8e8938d89ca3afd1039cd366e6506fa7bc4bea6a0ee3ecd641ce4ce811063f4619b50229a6d43a3d22c5))))
(br 133
(k 7 12 0x4d89499d6616a5faac5293159bc68f0f0c52b66247821516bf131af932b38da52f713ba983f91ea54665223c1dd6aab26af17e9552963a20441aab1b25e9dbc55b0715f9e8634ec997e83f4f655a8c931262151eb1047906470f7319de762b71d94a458a24c7bbf487cf56a11b31d44f90ee10693a892230d1e2bca44be7655cf443de2a9a72244aba4c754a06347b14319327f27608f3b544c67ba4d5b37)
(k 7 12 0x55a6a4dad41fcdaa5236ad186166f7318245eefd106499364ed12c509b34ab50214af721e43e8a1fa8518a5d1b66e870b3439272f1378fb0d1e224b529556f9129489624e47d95c7da0e9121ef13f88fbec7da77073c66a3c443987371e30f2370724d5a4dc9d88f1766e989491f745116b3a76ab9cc7c9787ca242e9e5570f122112ab9086f948b3aad4d9cc1d8b1d)))
(br 95
(k 7 10 0x13696c8c0ea919ec2c47a6e8d8f508dd25329185bf44d90b4c86d215621ee94c2c94877449ec85a5232a654609197cf29909bc74ee246794ca8d56c523647d1b8e923132276f742c2cda4743d8f9618b13de466d4b87bd341fe6e558c53de4611b479d4ab85cf43f8da1663b9fcc51e255956c61bca18dc7522a5)
(br 93
(k 7 11 0x79129918b555cb49690a1e47ccb56a9f156156c58e82ad8b1d129264ce26e677ea3b0b478f1214b54fc1c0f962c3d1f5193229ab14a86d24662a052e1f3450b52eca53e276a9be413eb5388a2a6e857e8a362c8c099ae9b4fd9bc2d1ef7)
(br 97
(k 7 12 0x48a947ea4c46d4a2555a7f0852f821562ad29485a3ac59b88bc2cc54a91b29452a253e14ac527d222943c9fa54455df65a0f37d8eb152f070fe4fa0e46c9d88b91cde3e3149ea95221fa831fa45d8ab306d41a952ef7)
(br 123
(k 7 9 0x5d948ad8d8529c6a69f15a38cbc428439132f4993ef909f7e897628c51fa6297c4b9c51e2147f27a3ee9e8f0be478fe930b59695a10a917ea7e362d52d94c5c528ae2952216b1b4a53e4dcb522e214f57ea451f0b)
(k 7 9 0x48bf423a6723b1b48a943f92ead1fa34ad4628b52b4be8f58eb162e4744d25ab528e25e793fab55611d48a94b510b428fead4fc3c315621d4fe4a4f52529bcb65e888b38ab87b163a3f496cbc21546b12a69ac444b9231d0e24196a3143b90afd475230b47885bf44291b3f88ec6d2ead11d48a947ead53f07)))))))

set_option maxHeartbeats 0 in
theorem group2 : ClosedState 218 (0x300110000000000000000000000000, 0x20000000000000000000400000ffea0000040000000000000000000) :=
(br 126
(br 133
(br 87
(br 155
(k 6 9 0x318c50eeb55597b1f13d62aab1705ebc4aba7a858d8bf1467723e3e4fc44bc62f35153af91e2257a2727f568adce4bb62c745e891628c52089cad48ba151f25)
(k 7 10 0xab1135591399c5ca3a2e2d45eb153d1ea48d95e31f044d058a4f4c523e839e247d950b21089044aae727d7a8bb11e41d5f55ce58b1d0aca92858d841c5d1e2f4b55585fa928510a8f2aeaa17a41d261f5135b23e8bd25e33505fd1dfe2162e042afe8eff45eab25))
(k 7 10 0x17b279b88d48acc244855988f99d762444ed4621522b3075264ab33aee0e2444de6a9190790aedee8f1623f8be5a94b2d48da15222458641c1f5e255861c1c9b7f99c83a26f75da7c4c98a09f33bfc91a42f74287f91ea1092a42c513e8559a643aaad2209ccde068923647d031e55699236788ab50af430830af45ecdcca47a349a935525252b91f49de218d1e48d1f11292a64bd9ba1546bf))
(br 123
(br 127
(k 6 10 0x12b2567f1228f8a4d55418dc8420d3e2fcbb30e3e0cac7234594598e76d2f859977459b8a0d1431d950685508bf1c41648559cdc2458a5a8af98d1742a0d5f19)
(br 139
(k 7 11 0x27c1632d24cbe24cfe1cc4d4bef507f2d692914fc6c9692e4656a24c821dc4fa152217c834d5ea8f1f677811b357aa5cfb8db0c4f50a26afb1419e8ca8313d5984f50a9377a5e363144989341a149747abc10685578f5599321cc6b0853e9ea7da26834f85888e89a0c3facd262b458a4c9a893209eab30c62b45a9f4f5959352d4f513e857da0d1ec7)
(k 7 12 0x3ed1e142fb4ae8a10e8f9baec47afca285da84ad15f3188d43ac50a24d6ac71373bd8e1dea130c4c97a9f5fc6c409454f89313241a7d8f131275a84f926af30cb3428bf246618ef5253f5f056d758e57cee6a15342b0c28a852b449ad58e23d765fc8c10a875a849a3cc75d89ba1c5acb5662d4c557cbe3218f231459a8c791a7e26f9)))
(br 93
(k 7 10 0x8fb1ca3c1c3b8770aa9777844aae0ebd0ab23c26556bf08930bbe5a26c4de72492728911e4bd3b9ba455ec5096ad58e122b51de47d8e858c8812ac55abc4490ac789be42663e2aa5a465135a855c0d7f2311f5a97a2643fa8447c48932c58cd44aa2d492a428389f5d63abd1775093e85339251214751246499a6e632a699a1c43a0f3b48b144de72224c5908a3a83218391f11f4bc59cdecb3d8ca155eff)
(br 98
(br 87
(br 139
(k 7 12 0x204b320e6e9326c8c9fe40a444794d4891211341908a4a464af103c5468fa8e5edf65a23c959bca3a0e4a4845d9ea142c52f8d92d40858b0d1e25f1b23c0a5f54d5a97d1eabd0ab1d44a5c2a8fa16244c763e2ac47cde664cc3ea8ef127a9988f418fb4f5261127f51cdc7e41c31a3cac8fa8fbc454ddeab27a999564f51f5193d0e28f49cdeef39)
(k 7 10 0xef26e9289dcde331f24224c9218c874891f25e55c4c24d0224d56146a9d6d1f079c84bd534991ba3c1c258ab30cef1f4bc749b93d419565651b4840a36542903190ad3c8811e48e44c752e27a3ba0c44c95364651d1539595f99a7a4754d9b98c20e328ea1c418773dced22ff))
(k 7 10 0x4bc8f25e4dd1f514744888ba5f032f415c9190a3a791255ec6d2eff14608548acc8fac4a78719c858c7dfe1c55b8ec1d2ec30857f8751fe855884d90e0ef4f4cbfd22122225571d081932ab9bc8d46bf))
(br 88
(br 87
(k 6 9 0x45c1ecaa7f90308b394d62e40c47dfe19c77a3e2f393ead477a368987d8f9372722e3399ec65fe2ab3911f51cb49b85d3496a505eb3d023f26f51f6d29ccd62e85)
(k 7 11 0x1ea8508d3f91f073fc23c8d88b7fa152ec320648dea46cff42afc7f89dbfd2342a364d496926b512624cd233a1459ab224d379abd62e4d4536fe1fe6e7dc5c2d6a29f8f59ac4c18430a35eb1da384bcdc2151e4bb0c56838a256aab0a626a8561a267f8a2a1496a7313919453d63a8b11a0d289236459f56a48d1742a4e3ec7))
(k 7 11 0x21d171fe8bbc443a2e45a5c16cf11f2918e2975aaac2aca39b88d2f64abf1135e85ecbd3b0a35aaadf247533137b2a4292c0dfe11eb520626b137da7a9b16aa38babc4f8464d251d3b3e88f8b92544c4b4d2227513ebbe46b56385687d5ad44ac96a25eb50be9da166a92a2477a6e928e33d24a18e47cdd0a31c134fb6928d6af917a56c755e93))))))
(br 90
(br 99
(k 7 11 0xf72c51b172260933deda24e9b518bca4ae9369387bd351b11016e627aa6d1a2063d4918fa35263d4914f577251032ae2e2ac46c5df224ef540c3e89146c1c09546c1e2e7cc7d262349f224932235d15a4a9124648d3bd26857b83dde71308f4be330706918869429811b51249c9b3bcf3115d88347d1110703176819ea17de7131197993188c1d632d)
(br 87
(br 133
(k 6 10 0x1f49bc6413755be43bbc4fa273195683bebb115ecd42ac97d26ba9e8b317b492368ba0c3697b3798844af53d94bd43bd262e8671ec3da6ca3a2e2cc839ba4d7b25)
(k 7 12 0x31458a7c9315c87a3c628f52f52d8faac0e2bd5581eb474da3277c7d2628e7d0fb43038aae0f2d58877c6cf509f1de971df5d8d8ef47cb5ef111de2ad3611eef1e29b137294988d91f2d7b89e9f423e320837ca067d4dcb5622a34d4c5354953d23641d1e1f5572d62c5c2b67ba0e322f49eb164aff))
(br 93
(k 7 11 0x3dcfb191193e839957115ecd448c4ac2d3e1e4978892727d1114d4793f298390b4444468b297bbd4255de0ab85bbc4fbfc3bd224d81deab3cc3cff4f9767a25c4b90610f43cfc674dbfc0ee79559feef5ec944460e41e1e3bce61134b9dc8893f0703bc3df2ef558ef1f226e464649779c3c1c4ef3e91979c1d1f2d)
(k 6 8 0x12f3ec46c1c4f481cb62e1bc8f8391911e4bc95fec50ee14a8d928f583847c95074fc2c10f1928abd9a847c4485a8b297a849885234889c53f1b08d24de60c2ada53198ba3e5af7))))
(br 98
(br 87
(br 120
(k 6 9 0x2250f4852517aa6a62126bd2da53d7afb9aa4a224618914e48951c1c05348ca67244c0e5b1717a2f662214214ef290619de535d08b5290abd9a820cfa4bcee2466f294867b0b)
(br 72
(k 6 9 0x94cf492c5c3390b43dea4dc1ec5df64dc3dc6c81236408633ed743788f3d8f60f1d0aec2e6a42c3dbfc7f853949b67a21e8bbed0710e2ce1eff8ec8446c3b94729838f718651c1c40c0e2f2d)
(k 7 11 0x10f26a7aa4b0b0bd92c5c2b41dd568983841d0355a248d8a9a4c9b4091e858bcb41f67d9a8bd859fe11755bec44d0f1465f55c1cff8e87f9ec875690b10f4bbfc44cb4da0fb354a48f2524ec61cc66b170b34b93692bfd0b21)))
(br 93
(k 7 9 0xf342c43bfc978bd7fa5c0933cc764211ef396a640da8ea3e0e26e839ec995f85ec3cbf4dc43a3deea30bd4f6164f5fe3fd3f8e88ec3c17e47a8c778ec1e5a09abbd133e889c1e5a8907d83a4a96a55e2ab)
(br 95
(k 7 12 0xc348c8f85ea067927a85599e2ff2324d93b4f5fe8592d8e892a428d21e3d61690cf443d079fa364ee431d52a4412d94c7c3c67a2364a244468d24a4ae8596c3c7a8f143d1996c1de6272969570f11f96c0e4641c918e9254ec1de3e7aa07291358c88f92a142f9ee81c84224bd9ebc616a3)
(k 7 11 0x21485cdc23cc643847c5e5a23d0b90bdc4766e2424ca1dfe4652113279cb5ee910f525a48c1e3a2f4f5474899519bcb4495e222455c0e5b0f08f9690ef78b892bc4262795e88daf67a8ec85fe9701b527217791e4dcff3dd66214ad3d412aab4de2f2d25a48c749b8fef75182ac81ace422cde2ff08d4c5ea0799aa3eab11ab1969fe23f2d2cc918ec1d2ec3))))
(br 122
(br 120
(k 7 10 0x22eaf0b331c44abe2e4d459a360e2542262eaf8fa4c2ac9b8789b91aec5197608d48acc8fa6283aed3e132bd14a558ea9111d4caed7e4a44989b8f512a515743d170ff378e8639e9f4264fe41d3749af55f0b)
(br 150
(k 7 11 0x2ac44d668d13e639261079aaac2adf28ea2683a7d769501fc9b49c5d5e18e93558ab44d0f1572310fa9bcd76083cd55644c89ca53ebb4a8253137bacd1a91051d66b113b47aee1e0e623e1ebb16281afe460e64798ebb166838975f98eb17993526a93b1c4f8a3a5327227355892718e8d27d0f7bacc24cb1163139aabe2e85)
(k 7 11 0x5997f295745d8b304694b297bafc7baec54e52af85cf48e852aad5e156c72bc4d95f1f49889a1ef348c318714d556157074ac75762edee2acf710a2acfa9f02366342c3d3e4f5eeb32360bef70fe52294bb79850894acd4b3d3a89b9f556bf11f8e82ecf47db88f7174a51f65220f1d13e4760e7d55abe1691)))
(br 94
(br 120
(k 6 8 0xa52162e4d51d8fabc14b1d5f88fa6e49a94518b60e2a5215273557c2c5b53777857ca60e9689b195351fe87a641e4977794642c33bfd0f94a563abb)
(k 7 10 0x49abc4a84ac6e22f71117b9de4090f41c47d514abbd56bb04bcd5ee1eea35f8f724b0b57883cd443d27475fe7f15e7fc2d7615f0b15ebb4b4db2103092ef7146bf04f98deebb0f741e528ba16af908bf12604ea585abc2be1e10f4dabc9f7faec22f378190b0af4daedff219284f8d61a4fe4bbdc222a37bafc4a52622335088d1526ef7babc9787d4f9021ef1313f0f39aee5a85))
(k 7 11 0x57a4c8393f5f95e41c319562ccaf2ae0e7f8588dc1cae8daaf49837c1c13d5e3bc57c1cfe0e6ef49c2e429102adfe518a2bbe2649abe3e2cc8fafca31de3bc879de89a3838a8c938f8ef22c9ca4e261a55b0ef229fc939babe16f10af0529fd5ef185962ad))))))

set_option maxHeartbeats 0 in
theorem group3 : ClosedState 218 (0x300100c00000000000000000000000, 0x20000000000000000000000000ffeb0000000000000000000000000) :=
(br 133
(br 78
(br 142
(k 6 9 0x262ff27f073144dccf0920e48dfb271297fa461e46712338d54ea26e8325363253555054a282329e444667810cb5d92b3427c41418967f90d5ac5584141d1dea09999ecaff51cea282811c54af1)
(br 146
(br 79
(k 6 8 0x2df0929451d0643984448993b9062cc833cb340867714a67598a5518b7cbcb8c3c87a9d4741a140cdb8a1566295462150727)
(br 121
(k 6 8 0x11f2a65291b66c3c2b8a58fa9c5be5e2cc669dc3f8ee490ee6387d1c8494a15c9b66bdc30840dc6125ac5594641d1d9a5454b37)
(k 7 12 0x8661214b3aee59dde033c0eee8797852d2c2ba166e27688a9aff938611df4d10a9ba4771504b7a4e3f9d49092384c468e831160ee81a8cae15c669dc46830c250267206909d556156ff28694bdc26dfe08533a6c429dea747052d460642cdca9c9cc640c28516185366710a819d50e3349bc0d0924649e7aa18859b8b3a3bfca38cd21d2751dfe949039b98d070f)))
(br 134
(k 6 9 0x429ea9f3cc4f852c85e6a714147de73713d9195590852852d566721243298389dd54a3cf5234a66e51c318fe28e0633455b8d564e83)
(k 7 12 0x818a533855295072123f091fe1ff559087988894a43650919c643553a94152b3429eaeb342847966cf49392fae86184d262209b939272fd244585328cf24c887bc502a70a3878a379cdca19378d82ec0c5a98c9f939274de468398830bc493c0ca89e29f94bd42ae6214d7fc9c4be4e19e072309950e472121217c7590d1d0612f939273d6473112741a1d3efd))))
(br 90
(br 65
(k 7 11 0x4fae3071e68188952cdc4d88752947127aac1d3e10a611a42d9e4b10ce8916bfc10e67449461c442ac53e6521a4f44451a429863623485948428e29f2528da6c46d0aa53a8339a48890d46e8e9b1094291133a9512571294287ea7a86886984fa9f294eaf1)
(k 7 11 0x5314243536b10f6ad9332ce5e8926a438f650819d6687528f113f29a06a725e31c9d3629c50acc8da1a16657296ff24b0d33a6e8e752221362c4f71b3c5ea1368d1292b9fea710e4588dd1d363da245394a4da727592c3c53835a15461ec9a9479295c2834792c34f14dbcc28d1a26afd4950a28d160ea6322cb37f85d6a3258681d50ab328e5224e799d5e29f))
(br 102
(br 81
(k 5 8 0x43c88a6a94c1cc5987271e24961b4708a2953533917371e227294a3441a14aea7)
(br 69
(k 6 8 0x4d54eab1564954210a532466720d4f3914e2ae4a3287926c55912a73ac7441a4624ac320e1a55883329e29f)
(br 63
(k 6 10 0x8709aa65e2a7081445ea0cb0d4448192a843387624ea399e4a41821cca673de5211f434873f08a8692f9a99de2087338a6b31ec33a0e6ea513d205362064d99d42205111e641a6f35222409ed1aab)
(k 7 11 0x8744a844684be832544833bfc8d3aa7c338a644a3678821ca68d558f64d48941a9c3dcc64382b871439d426c7f9371dcae8328a254a0ff46e5e3fc6534a242b894cd6b641ca3a0e57419de754f833ce49f0a681a6c7b12978893a6f5551c7b0f29f1d93f4952911a294ff9ea231b2ba0d4e85))))
(k 7 11 0x10ac318a44a9410b41a3a6c28e674d8f17a9091661ea164b0f1fa84909a587ed04799c861a64a529de31d085448ab1dea74d8f10f68952a0c2ae6a2ad8a4a4da0c221f479cc6c0c2814592518b1d2973546cde1240c46d379aa3493a1a20d1d9b9944d51aab7e8c50f72bcf49aca441c344a66a92894a961b393f49bc250a20486a944292761cd45ecda9a886a050aa7315e2a3))))
(br 121
(br 78
(br 98
(k 6 9 0x10f23e9190fa8bd49ec24566132d13781848eca97cc4a294539d061e4b410ae28d14b33a6e3bcbe13250ff1123cc24e71d)
(br 77
(k 6 10 0x56d6d10699a3e4cc96a3f5b2ba99db68e6726614d3341a5c15e1e11a2830da1c0e3ea721a0c68596bdc8794748d2f998a707f81a5c515123fd1b518f91b48d330b52bd0def25)
(br 70
(k 7 9 0xab2061d6668324a19d5641b34558a60f79299c9a0777fccd062ac9f389cc9690929e7a2ae66425ee13130cb45a9eb0923e919ef212a8f766d7c1233fe676d4261a47c8fd1dea24648c4dca7657fccc66c7e4b51)
(k 6 9 0x112ab1624743cc46668312d1e61e2ac96a9c9f88a3a731560ba38aac99a0caa494f911f78c754a15c409dc589025d214a38ae7139858c3484cbc58c3c28e1a1e30d40d4e9293728f0f98c7ea27f))))
(br 75
(k 7 10 0x2d4c30e64d0ae7f8618f68d9b8ff998a39dd0326c3ba068d8fa9c1d51b86a5a3d51a428468a52d25b3308db392d5989bc36574784ac488a6e29ca38af258688690992d1ca3a96a20852d66f0d0819bcb43490f4266e7f91b21a3948ca6bfea325468869fe204753d85f2bc953641c0ff256686547d6a29e5b0d28b1125696a4630c3f91230a5a8d9bc266af7)
(br 90
(k 7 10 0xe32510d12d3988dcb50d33d1d36b108d4f90d0619aa154613538c442242ba164aff02ba668992c3536f71119a891a4aff033c7cf7308a521a694267a8528e8da253609b849032a9513491f14c6940caf0d12541bfd1aa7)
(k 6 9 0x51d5110346cdcb388da89679ac7c9ca4226c9ba361257d350594d93927c599a9850af723a4c90a7880e6791b66e8d2363793791a1612c51254d87f2848688dc951a9f24a46e220c32586a6deecd))))
(br 127
(br 78
(br 142
(k 7 12 0x8d12362a0c9b1fa26cc648d060f2fd4853247c468ca3cd944dc348fc8ca6972aa23e999c6864cddecd1fa28462a666584a423bcc53c89b0a29e4eec526691a965166efd0ca408ab3cbbca619490a34329e4e27315951d332666528499bf7022667117394a66650e24c98a8d286424cd1f314f3271de9983994c711de3bca7653a853264419c54af1)
(br 146
(k 7 9 0x46a1a8308586a121070997cac41871b890995c8c2961a8d8a51164bc8d4d99e5611b1b10a88a36f74f9031de46c6cc50ae4bc448e28d4dccd075515146a4e54c5585741cbc418ce94a358a18b2f14e7ba3450e568195d370f)
(k 7 8 0x25290a130f11a9488d9095984a0c88a421def111b1124f219eb3448e562671b48c53c7e6220c418ce39041b166284d3642fd14794a6611a93c3c9f5387c98c95bf429a061d5568d9b84852753cf45896d4251b3311a4dca5070d)))
(br 98
(k 6 8 0x4851b1218da8e83212588929068559cac90a1211b0992c3c7e88494c61a9cf31d08918c3cc74b3112834b887a248121453a0d36af)
(br 123
(k 7 9 0xc322d5318c5288d53b342950a294a766831a6c9086342a5e8e7521224709459234d909a19251c6372b12515d92d0d1a14348e4a634dc3c42885469492642fa15fa48c8b23687acd6a19d35099a5891cd636fd14e19c9992a359a9f)
(br 83
(br 90
(k 6 8 0xa9ccd030cf230b1258ce8793e8b0ae46d473a8718788b10fbad0c22ce31b4f9cc49491a1e6643487c4487c967a48c4590a33a34929c65283)
(k 7 10 0xe66d0e675075204e641954267557790f8195c4764214d1a65d1f40dfac31363c63a878a512561a1506af0670e31b4487320c8d4b88d1541ac53469d4f22c68da8e752529f0f2731863bc88a367a2424e4ce8d94a0d0a2249288e8e248cceab9aa344fa1516cd))
(k 7 9 0x16b35234fd23a47696710a13693e8ec949c857bf4cd8ecdc0ab3526a858488b1429aa1c9b9d435906857e821533aabf55e48cef1fa7126624a2c4355b2f833a5e6e27ce2730ae4b8851fa714fa0d6ab1)))))
(br 136
(br 78
(br 79
(k 7 10 0x14ea38f58f8a4a2dee7311daa87120dea47cf79284b52183ca51f19af7afa344b50f0611c64251646f59493b276a38f9254b44952d1e8a5dc523a298c96a4a7a99a8d7bc9c146f7928849cc41e8b2914539bde5aef)
(k 7 10 0x3bd3d0ef41d1d2b23f1d2861650a3bca64747545894bbd0654d034cc5a8ea8b1475a8b7c0e5247666839790f4bd5f11d99a1e8fa6c40e5299c9c94bbe468719a40eaa1f7472530f23f5f4d81cccd8fc7415d4e48e3f0f107aa846b35ea4264b47a188ea9c96a1f2912996d1ddeab))
(k 7 12 0x475250834b8918e630d2351e369784896a372f0a38f66721d364b47b4bc8c4b68e51446eb7474be861cea6516469f5aac440e5a484b59489699b071f277c9c1f3235a99a75a38969e4cd8e877d1c66902948ef2064687286ab8784368b230efa29cc46b353ea716a4b8ef19b7128677d161e51ca32d4cd2121d42766dc49ea6a96d6c39a6a0b68577839c8d36236b538d153ef7))
(br 124
(br 134
(k 7 10 0x25214e4da7e8f0f27661bdc2d4a5a1946618335ea52aacc39b8b53f64b1f04ea668608d4ea8c5990651d1d3e1474733587271fa9b8a2ad56222499106b516a8d3f54e1fa4a53d93dc4ab14758d153b23)
(k 7 8 0x1875b1234fbdd1f18a514b59684ea7e4b470b53aa57030b11623d8b129d3f2d5a8438734f956a72524fbdd9a1745328e4a54b2f25a51ca7a2c8c5291f10ea791aac514f59892324eb59692d124798ea7d3b0f))
(k 5 10 0xb10ab7e828f1b2052ec53c8a766c1c49de30d0b3a5c46a8d4e1354b995621e58b09))))))

set_option maxHeartbeats 0 in
theorem group4 : ClosedState 218 (0x300100408000000000000000000000, 0x20000000000000000000000000ffeb0800000000000000000000000) :=
(br 120
(br 133
(br 65
(k 7 11 0x117155a89fe87a9c29e8e7a8a7295478e93526b29475ff4309328c772f8a31dea3131172e6a1ca66a12a52c3c4aa7a388a53dcee3aef08590a624a5ea4861a22c90d942f9169dca66b0705550f8bcc5ea44d397ea1a948f515a338a3bca544993aa58e822ee65b12652b0e6b37)
(br 142
(k 7 10 0xbf1743c43cf2a70b329e1f430bf1303dd1ca5899470d6a54d54629c35994ab49c7c9a90f2ad4a28c51cc51314643eca28cab9cd0d2aef02fa8dde28cc33b8a559889a55764d49516d4e2547a92a7916d3a1392fbbca72cd2737)
(k 7 12 0x274a0c8455ca41a64253662fd23e0538ef47b2c7d3d8482ce1f1709b498c643e831f98849aec8fa7e52f513990a2e09f7ad1c3ea4c2b682a58fc342d9214a69647c4aa6d562cc77b0c77a9641cb6934f83b94eef0ef074dc41d2b2147d7735)))
(br 127
(k 7 11 0x4090a8f87990d948f826c7e7253642fd0fb8b9734f4fb30e3627a61a0d4e20d8a265764ac979211f6714fa4e3f3509d25e125de611df539ba5626c40a9d359e850d2a9b3be520fb4f5de4d89b0ef4a9e42cb4577996ce45a4e3f1d)
(k 7 12 0x15a8e8a34ac2ad471d4e85652b2d4344e6b2fd097d4656136614fcd4328ef3f4a5bec9a4b4c24ec752625a8ea6c8ebbc8195141a3a87a9c519f6214a33f881d4c8ebed364b496bedde9394898931a0c3c1473da74ba831599cbf4408518f661cae9e0e29510a4a873471294a9bc3c879a9a4c599faa9a06732d084ce44250a5995861d1d2b256fb41cd58b17)))
(br 90
(br 133
(k 7 12 0x23f0d3fc8f9ff2923e8da5255d04598b349cdc2c50a1f5292c6724a48fc344e92725a5a7c08992aadde4e47ecec55a2e0e4949da4a223351df25beaad2943429e52ffa593b3e44cd264ec944a525a188b262f949666496075510d1fe5b7c9163fe4b399ba0c29e728891b4de6226c7b855d76228923620dfea72220c263a588781a764b0f)
(br 127
(k 6 9 0x23f0d0ef49cdc4d9253bd261de4a9369333cac24e969f05994e1dd3b254dc3c4d84dca53a24b653e54e26c28f11778e3353f56283)
(br 139
(k 7 12 0x21ab13ec28cb34fbdc81a7225c92a1339166499263608346d126f182349ec60a4e1a272819f493225561eca5a070f1113d8de18526834ea6c4cd061ec58a16561569bc7c55ac672fd0954984aa4e3652c974e93d47d56ef)
(k 7 9 0x4fc7c4f8f737a8f0f09f4de3efd21e276938dbbc1069d978a3a3f0f5587da0eb10ee59bdd3e13f1f1562ae5b0f0834e88fc3d563dd3f434d8830a5c1d6244cb326c309c5ee9f9a92d12d4fc6c8d89f8faaddf11))))
(br 85
(br 78
(br 142
(k 6 9 0x794b49ba5a3cc241bd1218cee225fa16536971124087fb14f2216773fc3bc7ca1a2649c1ce2bb18a85a6e42cc53c8ff22321aa88da6cc5969849b89b92e5dd14f23f6aa4465aef)
(k 7 11 0x1174352d49485a5a610ce3c85fa0a5b0325a43477c44ff42cc220f1710d494fd9bc2e075511f96877cb4c24ba7c4b63e41c51e5aef8887ec1c948ef92cde1610b92a7a833edfebb23e3f87ad2c9740d3654c4a6a72d7790d0f34512b2d7c9091849740e2e40d437f84c4bb84bd4424c642432d74c220d7681c96170f))
(br 60
(k 7 11 0x17526831063bc670e285c847ca232d5d93528aaa8fd34c74a29450e64296d954f06f7cce58a9501de8f35838fe4951d778f51113fcef431fc4b8fb4fbf449941444ca23a534abbe3e097071068790f1c841a4e83173e443ca6516427ebfd8a127753f61689)
(k 7 9 0x3bc4fcd426d06c50ef42cca8126a42e4a22e9b62a2422f47496d209b58a671113651d0f62c5e5a9507d4987aa4cbb40827e3f173fc4d68232c2d12c10bb2c50e3b8339c433ac43b906bb2a8772728306299d2e25ac5126731d1fe50616bb4084b94c8fa169f1de859f6a0aec5db0512fd)))
(br 125
(br 127
(k 6 10 0x109484126b38bb8792926e429d306aa0ca25612ef29225c25c92938484994642c53cc745d8ca20ebb176c53c89b12a428971761263a933cb161335)
(k 7 12 0x814a4ef2524de131f2365152d4ebe44852d94a1e13e5dc8427eab2d7b83de5a859a84b652408419ed3b2f4d9090f7499861ef299dcb5df11087c6dee26cef949f23dc44b14f22369b1354b94a4990f216521ec938db1642204ef60847526c5093a889aa15ef1b25647e3a817e91d4a5411069b1292829b7ad4420c934a8ada1449a55de08144c758b2d2428ebf53b17))
(br 135
(br 60
(k 7 9 0x10d18a77a748d82ed3e9d38828c834ea7ddf111ee3ddde102b30a39ba1d8b1700c72559bde8624284869928a78ea0c3e5254753a3e44e95b1d4bacd8aff2421f284a75ea26e7faec255027fce63a177094e442503371025050b1b09959bfc429668195752cbb40cc60c6b37fa764b0b)
(k 7 11 0x546824be5a9d27a8d896bbe531113e4d8a5a75de4dc8762c5c328b1a194318d364951d12f92a3b0923b2162bfc254658493a42884a0672182ef9482069d2ae9ca164b437f840b0492a3b090a53fe4a196129d9bc2c40c7b8b9214344a921428408f53b257f9177782ccdf1703d928658e925476124748990bfd8a97))
(k 7 10 0x11b7e89799c2568e979dd8b0704fbdd2f4292a2760626d1f86be4948bb7b93677c44256f71871f158a8a9cb11069d2a83e99c2750a929ed3644c53a0c13e85ada4dde25303040cbcf6379dc56451ecf1d7e95b2761281d4d8b17))))))

set_option maxHeartbeats 0 in
theorem group5 : ClosedState 218 (0x300100400000000000000000000000, 0x20000000000000000000000000ffeb0808000000000000000000000) :=
(br 93
(br 127
(br 83
(k 7 11 0x76419e70304e63a5593833c96161a51d7ea84316069b8314f3250629e67b1d79c3c8f83593641c0c9f2164de4cce4744da7de723252033a0652c59e898c8d217e84d9d4a9a5447cea3f3ce3a19c9b2648389f79a566af10399d46f0e23bcce6944879c9d2943c348ae37cdd234290e4445319c94c1d06b5)
(br 75
(br 119
(k 6 9 0x44414ccd8e8aeaef1d84bec4e8a2cad1f2c3338ebc41a4b1cbe3e11f978d325848584a7331e28493a668fa930b094c6799a0e3b37)
(br 155
(k 6 9 0x2428ea4e63163499872b14c449095688e98e4e23a4762bec2b6ca3f56218a84c947ea529ac865e4d4d2212314f2ad0f2998eacc41c285253199e4e16a639a9470c3517e82750a48d5b2f19d8a83)
(k 7 11 0x78ccd03081214c7230c518b2f49cbea79e2b3078dfc7897f91a6cce26a28e617e97cb3153879e217d4f91a6e5f2b04ec764e090a743cc24bf1d628484f25f1371109b2964468e5f97c266afb1fa4d5e20d28ebc41852a92c8d363143c63b357dc7c20dfa0f375425271098eb15f64d49ac85e307)))
(br 67
(k 7 12 0x13b0b3144e8f25d1c44ecf50737042cbc99598cd1329d13a651e5070f132276424d59a18b1d213353282763ac513f353cbec13ac59e81aec71f1758fcc44ec85fa1668fbf420d2a9b8e87da5448d2a9f2ce6af103188f357d86725442cfd33a750625e7da156623eab91197cd50d25691c9536b5)
(k 6 9 0x10719e3a19e4aa105099e3e19c4c92650cde3af109abee5e1f72f3ce4e1370f7b84dc8cab9362e71d77bc44d49354c61a47278ebecce24c7e83aa527d9abc44e89f8f2719abee0e9f))))
(br 119
(br 133
(k 7 13 0x10919a849dca09093fc941714d64a4d63b09050c96127f9baac314f220e521e412a779bc249d8e851d06040a14e7533c95c0f479216122861e6a6634e9dc2866e559fc54cf20d343445569f92c3c4466a43c9b26243e1234aac55a6a259273792ad41314eb16520ee2554e4fca66a0a7b587fa3aaa7509f308ea4c45968e3f94f3940884d1ca3a7c9baae7749a5424c84a8cee2554e4fcd63af1)
(k 7 11 0x1370f2ab11f5584bcef477d92b78855946509de6f0928e4e8a2c75f657c5a93a6f24d561472925a1e63a9da74097a9cb4deab87be428c734f9f6514a2957350a19d89d050d1d3aab92c3e1205f4fa748fa8eab10742557355a8894f425c559e87d92f3da9a04204c32913b25d263ecb52a62c7477d833d4d2e5a97d3e9d12e9292f5a8959484a9e497aa6b51531ec849129f2f8a998caa9da3aae5b11))
(br 123
(br 75
(k 6 8 0x13b2343c49513a3c344860e86a4e21e4b6129d125a3a3f0d4dbcc2ce5e8f8ad97d0747c1dd6a1bd2f969564e11f4ec3d230b343cbd3711)
(k 7 12 0xf942c4e8f2fb09b97a1a24b2f27e8fa5f274e9254b5292770d7c859cbd0f85ad43cd8a21e163f43dc2d421ec3e64685a1c42e0f0d5aa9c7ca222ce1644448e1660ca432a1f0d50885a1c52e6a51d7f20f4b938fd26d3b7c89b79a170d13626c7a8fa718895d85ca56a4b439cd494a6df69f))
(br 131
(br 79
(k 6 9 0x5066aab21a9382247f96aac38bc66af304b4c62d4e2ab9a83885ad066aab8f85acd50f12a3f8b538cb653110ee2266a8892952d6a2434724c9093f94cd5e30b)
(k 7 11 0x18b3716255cb43ca12a09292ae5b1f2525592f96896ca4c3938ab3fc4496896d1c96154b31dd024b62225b1f25a3b9667f9a91f93bcc8f8434e2b530c87a0623e779a8feab8881ed6a26a77559c44b52e508974d61a23f3578889559fc23a7727556c5798812422763e4d44ed067eab2d48fa424091f9abc616a7))
(br 135
(br 83
(br 133
(k 6 9 0x519431c4f72344490a4640b149b9474463e91bd45590950839095a1c8c4aa05e250c98a7250e4625502f10c540cdcf31d1292ae622e3090f2546ce0eb512a35d9ba74848951fde6aba3850c250325)
(k 7 10 0x1255903a96b0da18b39da7c314deab083a3837a8d362758b2310240d5615703388819bc9f4d92923e91a1c9f93c4496a3a34827d1c9f3981e64a6923a550892668f513f945079969828111d2aa764e1d42ba5c1c512b54d81dd2aab1ea84857282731a64a54d41968818e9e58af3))
(k 7 10 0x735aa6c1fd0b59842ad536870f225afb94879868fb0fb23912b34ec9c246a3938ab14789c3438a768647c44d45e609da3d0c47d3b27888788718ea542750955a532526c449e288ace16770f249c571070d2ae5a48c9198c31a648eb149b4e8264554ec9c4ea469b88834acc1dc869e2b3a3d44a892d4085998d3b2708196840d1e121bc4aa04318ae854ea6de697))
(br 120
(k 6 8 0xb2a832d0a39fe8a23a7523b45a189927d379ac344a85aa1c722544fa1e462629c9fa95315021e419c794a9d66b0b)
(k 7 12 0x4ebcc4d9021ed3b231e60f74710992a06163ce5a27c1ea1afd91a84434a3c0de61124f1fc988fe811fb35858f94d43b8ce12a673985513e9d3dc2c212794eb142248150bf6461c50b444448f3434fe4f616c13343d61662a76822424ce1af33e65aab10343646267237e9350f991cfc38a7e2224f0344499c35e6112ab25242a7c7b21a436829ba1e16b5)))))))
(br 97
(br 75
(br 143
(k 6 10 0x4a9e612a6293f1d3ccbf2d02558b6512a893fe3a2248d3f53efb13e28492a7d1225a91a7c50e5af37b91d629dc2433722e86842c5c972d798792ce1fe6f0904a98b0925cb63aa7)
(br 123
(k 5 9 0x44c95074f9254dc86842c3502a71114089f86c1de72d1377fc8c2347ec5d3efb)
(k 7 12 0x48433ce42ac4dc17d0b0d79a054f9695b2124d61b5f53de27f25e3fa7c4251a4bd177e896cbe660cd8ec9c3c5261bd4e8d948854e495cbc9ba5a4b65f1d62c1c2cd1a1263fc24fd588242cd33a34a111a7ec8c236857e8909d5439a83a99e3a23735476521354699c859ebc54e3ec53c8cfd121475f691c244290695bc58aff)))
(br 81
(k 7 10 0x1297d90b252fb83a4c5084d6229f7dbdc1bd0223426f079f8818fc749390b2366ef35090b1234d51a26e40a34ff1778a9c4766e9488eca4a2a532315a3bcdd423dcc52124263b37183297d90923a2b612b10399e50e3f446c263ac55592d3ec41d095692b9a9fac514f1d13e27e528ec2de2ef)
(br 96
(k 7 12 0x7d833bedfe3c48d83848dfaa109e39bec559277da263e1267fbc51f1290f59a9d5e30785a7c2344955650a1c4d5e29f85bbc4f89f10b94bbd37509f6f711b4a9de1fe23a4f9ce3f0b2864763efd2527fbbe461ff1d11f3fce70b9b8ef15a9f0ea0aa83216779d542870ff859de3bcf23fa25560fd49bfcef4f48e9ea4351d52849a966a1070d42c2c77a0626a857f820d0b3583ca5e2a7)
(k 7 12 0x23e3c51f08541c1e169f0ce0ce24b0b3ca4d423fd1f11d78c2d3eef1de21cf311a778ef91a7d427dbdc27d391d91d3c892a6eff24a9f9ee8f892a0d1d9b91f7e92527f1d4b5de7350896a544a89f41d1f0ceff469e445c7b469fd562944fcd47913513f338f31d85bbc27d324d5333c9390d29f429474d4a53fc5c26506474f21439aa34a1a64fe484b687fa290b46e7b2942bfde2a7))))
(br 127
(br 120
(k 7 11 0x10f3fca40a74693e27e168594894c3c8785f568ad2ba5d8b3d2169890b31642fd11b4f8418fe9f8598a2d49911a85a1410b3d526369f242f353cd427d294989711a79a7b352954e27c7f2521be6e4fa953b1d)
(br 125
(k 5 7 0x1552c53a9aa7c24256c9e3a11b42936b19a84cc742b8799a89d8ec8495ab29a8ad8ec258a97)
(br 135
(br 98
(k 5 7 0x11a2364a1ce3aa7145928998e9290a4a653b1d9087923497c9456c761297)
(k 7 10 0x1fc9f13ab11499785f47446d9a0974346d3b253b81e5831d0da888fe27ca113684ad4eb2543c2c25f3d8884fd3779c852986814a855a9d46090b216924ca7c26d823c8a11b51a7f2a21b4991335146829a92634da5e4af70a8a35277982b65327e173d0ab85c963627b0d153388871a51a595ee304a3825a0eca8585c94217094e8379c59a60c7686a7))
(k 7 9 0x833cc556bb1d1e63ab0420d1d4e87146b345688ec2cea0caa511d85a359a871fa17d1a234b22c5e622f353f490b155a9705d538515eead24a24ea78e9d58214e833cd9a0bf252b5271f24249d8e8ad7bbf52ea1085c9662a396741925798f72a29cc2c858e2834383cd097ba152eb5))))
(br 123
(br 79
(k 7 11 0x46d290f21c51a27b1b4296c7e91a9724a49433a0f2705fbaa0f2b8692b07142d26534b1499292f08d9850af328a97d2c2bb290499ec6d0a5b5a849bcd170fe4251b114bcb4259671298694396be42764b0ba38b5528334739ec6d292162a673a1a76230f135908f57e8469465acd622fb)
(k 7 10 0x43ccd4a49792f7d95a932221fd2f49be49789796897ca5f64a4a8a4a95c361e0972fcbc669fd271714a928ea569375a81e8a528c9d36a932525216b259ba1e1f0b16a22c8d8789d1028d1210ea52cde1a96836cde4aa13f890c344dcbe33469428a0a04ab2d09acb6132f03f98c4e92e8e46e221414be4b4340c3d2ef3))
(br 135
(br 83
(br 133
(k 6 10 0x1569d14a4a51b88b3446e62f527230455a768e3d6221569d52c7494a36182ab21d02103092ac2d4792361371236305564e89c559095a8494e9d68e13e3354b55903534a62325)
(k 7 10 0x7916b2d18b312870d0969da7c314de46d4aab2524f5294f82d4e28d55c442e8f5494de529290a67ccf44a6b2a3d451a2a64f99c4f529ad886d6d0ea39382a94a9d29e2e84e502674baac8762c5c55925474529471a4a5a19fca291d27d3a78c9c2ac14d2e6fa3a228d9e8a39062045d5592d4951d37a758af3))
(k 7 10 0x10714a25a5ac9c5aa368ef90b5939244287f4eac4446ce2f8a5446b614b2f4c48d92f49d3b117a860bd5110831fd3aa58e91b4a48916a7504b8494a2ae4268e7749e229d92c2c49c9ba38fe26c88a527f1361e72d275093fd1d6207f4095310278a1caba36aba3c5d8a97))
(br 131
(k 7 10 0x1295a9e30b062c5e526f10b79a5a3cde242cf34748ea941a616c106785b35567f1358491123535968439fd8a126979fc97c46664b43165e3c52d3fc5e529726a19b2d0609c47f9ac5e5212993a724a50a43696b52629089fd35353093a1573594bc6169f)
(br 79
(k 6 9 0x12d2d44e89d9eac42d52d7c860a4c28c939cd1a9d7d84688eb0526fb78ca43366a3055f2ac1ce4e1d50a9ca0c51d5657c8386a534b5a886c9d211ea2754b1d4a4a389fbd63b3109320cd5e30b)
(k 7 11 0x5599c40cab33ce45a93511ac57886755bcc47487235573f11b504ce46c8199e724d527109468848aaf14eb15e63142c64e898eb47067bc8b53ace478c767e11a7ea84334ce4baac86a52b53c6be6f106438a579879a5e5a0c29cb043353a6705d294969553a60bcd56156830ce9a94b1d26a62bcde27f))))))))

set_option maxHeartbeats 0 in
theorem group6 : ClosedState 218 (0x300106000000000000000000000000, 0x20000000000000000000000000ffeb0400000000000000000000000) :=
(br 127
(br 87
(k 7 11 0xa9574908832ce81789f47c9f6ad1622c446521528cece464b1a89f33d0958c88ca0d62fd07e912f14093d2826d52c944ac8e2e88fbf5094b83cd9452a3c54a52892457e51509485f60ee9522e972127ea3d571d)
(br 75
(k 7 13 0x23f1908cc7d520a78fa44f146845d66852428c9498da4ca397695c7d9b35166ab9f2053ca4a5b1a44bb8c89114e55a34aaa8e95a96433d0b33e478a94da117a4a3e9911b789268fa959a1035389340d66914ad1b2512516719117a4d048f8ce7bd35322571958bf45288ba0c8b8fd3acad63092c684884cdc8da12fb3f87348d4e2c6790b119b577dc6c122fd3aa2f09498516c6790c6959198bc263f1d)
(br 72
(k 7 10 0x26af12a4ad23a212a5789ee7f0a578a3c8193d5348ca36cd474ee41952099474ef491293bc0d66bf03353279079464ef1f0672669a2326794c0d7e27e5266aa5066c6e924f607297888c99c1de3291c7c8ca522121dd54f392c0d1aa7)
(k 7 12 0x679ba0e474ee8f041bc51e7f1193dcfeb31263c51ead11d0e4ee1e51a47c4de064f63e7f47aac5f9e25250623e47aad5a1e49303fd8cf31f8ea9c4c8f147881a3d5647c951569953aec475f64949923f1d5591d3c41dd32ab3dcfe0f641a657e11d5fa654ea9))))
(br 95
(br 142
(k 7 12 0x264b10a945884ac4a54b93f538a514e52a5c4c91aa31164266e55aa44b6529126c7c8f8f20762463f4924eef465f62442ae3e997e87793fb889baa5574927e7ec7e16112a91e6911228d849dc25d3225c96a34f21e447e468b12e83c6c4e6173754bd42acf212e892364250b41d564ba95520fc2384645b079ca0522af)
(br 121
(k 6 9 0x23278a44a907ccde3e27f379491b47e4acd26e4de4a294a925a918c828eb228ca53bcdc48a3296a9e3f031ea1472d8f88508d51cb6330703990b37519254f5355296309)
(k 7 10 0x3f437a6a528997ab347e94aaf23611b4cbd59a578cd3ad1c28d1a589252243d50338a8d4a08f57ac48d2950629ca514aa93ace404cc566e78d354a132466771b0998aa12aacdc1f51940bc66a1468b46c90abc83d8c1d4cd5291b3994a442966e2bd4d958174ab23e6eaf4189712e997e92351d2b12b51a24106779da068fa959af9)))
(br 87
(br 142
(k 7 10 0x1220e2953bc1c83aa6b1212949092131713940c1d2f19109478f92947e8955da3e3e1e52d42484a8296c5c848812962a2a6830b778612a432a5a125fa3ca04a583aac2acf224c499f4890fe41a556222e45e3622e7f2549755aa494a454a09724bf4790331298b9253b9ca4502fb)
(k 7 10 0x245f715122245f6f11e20914d5e27d9cca414783aacce1197ecf49a8fd4b6569cbed06b11564849ac55f6139419f4ad78a944ddee20e52a3cbb08acddde835587d0479f523350fa56a95e30b040bdc7ba3efd8c84095615737778818bc55f6f9))
(br 119
(k 7 12 0x47d030a58e89693b84c7451a6a0ad51c55f225b1510f098e9966e24ca523a52a44bb4082149132a8e52fb15a27ea794846a9c94a966a29c49a962a1074252519a84cb51aa72a43b8928cd9a99d0949a962ef122a21c8d8b9157c887212569de3a264f9095224ee20e8196c7576083529dc3bc5c1d50e22c84aaa22e82a523e993bc7552ab)
(br 123
(k 5 8 0x4b44250b9ba3691a3428e36fb042ac6720b1969eafb8d9f297)
(br 83
(br 143
(k 7 11 0x3cd1d3349ca045699a40c8c4a67225a83ca52246df21e509132426ce8bcb63a972127ea72213178e87c9a47c8778ea540d4f2995d8791293a8758ea542872342d7622e7f568798ea643fa9441e728ea359aab)
(k 7 12 0x2129199a40a3446672204fe425033d51e9714f2f91e2648d294fe2073911f1d4baac26a914089fcdc4fe6b0b06998c251a2069125d4af1066cd493252f5788bb5582dbc47895613546bc4468d739156ada797c46956214914ba3e2e1bd3b3d48c88d2ad1e244df2d79847a5c5daae3b07))
(k 7 11 0x10b3733419a45d473752bc48e89aa3ef3474f242c52a3e85ab47aa5af34754642c3bc7576ab26290a3e9582649ba94b133d362a232b17e849bc5092569c9f48fb366a126b14ac9196822a799b9f6f51621c56647877126b32c65f2d28a5587da5a710c65f23eb61e494a8b191632d4ac7e3a97)))))))

set_option maxHeartbeats 0 in
theorem group7 : ClosedState 218 (0x300102000400000000000000000000, 0x20000000000000000000000000ffeb4400000000000000000000000) :=
(br 138
(br 119
(k 7 13 0x12657be44789bc76127b8be9b4479173fb34a91637ca3a94a44af3287cd24a906749b347cabd06fb10a3dcaf15f454088528c8e91d32abe6e24481d44f7122af94afc848ca1133747894c2d1d23a8b6685c63b3719a15f373ee3b2948a8420c5787faac75522b4579431d48aac568a92be9a28f3504f90693549352a55f4d8587d93784a4c9aa2e426561dc8b9babe3af1)
(br 95
(k 7 10 0x668cb3549c2253e48d5541aa42647ba463214e51b342aa464e106cd19a4a49ba4f3b8c85332a44fef90f1339192229ac6c48947297b8f1223559394714e445075514719838a70913b87757a0c4f5661fd35276f93bd1c244632adf22070d3365225291a6ce66f0b054c1d27449273f87f0ee9241d274183c637275386327683962a913b849fc5989d942894d5493bc2e6f1d)
(br 83
(k 6 9 0x7ba44af1ee8fc643dc78a0e8f4891d0a18bbc55e48c526364752ef1938a115e773de32551034899a1de3e23ef98c857c5de27f)
(k 7 11 0x59bc44d47f106a98dbec938a116348bc6168c8fb46454a4d2e236a9106f14653f0726a8ca228e82ad531d0b150a3278c2e0e11e175067f13d474aa20d62a1152fb11d9b906475522a52620c3ecad268fb41ced253fbc62eaf24629a94abca112e15f3741be6320cb352a4939523fc5df6f7))))
(br 102
(br 123
(k 7 11 0x13d85afc91a2e4a49ba8446e76bf85c944e61614e1e63dcf5064a5273fcec79c7d7f0d13d49d294194e252f33fa8247c2a53ebf918ad7dc4427c83a08ff24477a0e9f948ff1232911739a9c5393e930ea9e8911de9f94a16ae4f5292b62212986a7a568971d43ba14979fd3f634e63f19)
(br 83
(br 143
(k 6 10 0x479d4ad29240e96bf03f3ba2e2fdf22b607370a227e53859de1551b2309aa530d2373d2b43fa7ec65067215450b063b19)
(br 133
(k 7 11 0x38a14509cc41850a0c50a267e1422fc8d9a8739ecfd0a1e2533f95423a7350883a4556215e2c109ba33079da231b2221232920723468ff46ca8ca4a19df234dd4244494c0d7e0de1bd271d0ef49cd5e21113fa64912355667)
(k 7 11 0x1254348cbe486c5c869ff1d44445df207f55c5e061428188da0aac23a8d9ba4e8dafca4a07230de428aa81a23197fcf481848c0e2e0cea13c4888ab191e22ae06889fcb2a2281a35fe4649da228ea360e1173391db2a92ff11778a330740ddf29)))
(k 7 10 0x4690659820cce8f9bbfc3c517465fe19e06ef09f25dfe22dde27d0310377a844751efb04fbfe4a28e6ebf44c7c48ca18f8f18393b2468d06749a8441841ca5193b89b9de3af17784f87127cee9113e850ce19c854f9060ef1f40d468923e1de7e0f13bd1c78c9d372a8a8a52f325f11339fd7f0b)))
(br 142
(br 120
(k 7 9 0x2be97173bc378afa5bfc849fe478ff49847c5cff4252e608af0ee46d9652a70af5997e594933048babd4e0ff50982a7112285221dd46bf1fe519191fceeaf9b83bd5d3315f3f14229c84a255f431525791a51cdddf0b)
(br 84
(k 7 9 0x11141a0e972bc5791a5853d0eb474bafc5f89b8e2bf4b87d92e774984f86557beca087fd149bc25deab14638941929099bafd131f09f26e7fa0e32212909dc44abd562bd372fe57c1d2721a9b8ca558ea1e6ab1c4a3449dd7f0b)
(br 96
(k 6 9 0x11727e4efb0ff938b9bfe9719232508839dc4fa3d1b1f106578ff07550c7d0747c2c4a62e4dc3fcea25494a44ab19252253393a9179ea4f0b5088f2328fa4556a7)
(k 7 10 0x12efb17f0b14349d2ea721611a738f850d1c889428fa9d2e2fcfb1f65fa8c246a7a1a5cdb0909dbed1f498a12469f2bc4488c9dca13aafe162464692985a8441c813ac654e1268d155858939b9f6a1908a12348bc644d66e206333d057cde2e465de112ab5fc2c464ae45c753b94e29d2e14f372ac5f9564f14e9711c7e1291))))
(br 134
(br 83
(k 7 11 0xbf08ba0d0b1909aa6e838bbc43cd7e8c9293cc889e66d90847cee819d446a6e40e32f326a8cc5e1245de2970af409294289c9e691c2d19508818fe8f5583fc5c4d62e93c2de2c1091c0d562ba47cda4a4ab0b509293fc4a5ff4b1e6535fe8b92194cdc9491f84c8d1a0fe7508184ab27ccf529026c7dfe13479cf6161e64d94d7452e129cab240d5d949563227e8191757c2de291)
(br 95
(k 7 11 0xf3122548ec3a9f211f31a5c892767f79bdc54ac47988cbcc891d5e22ac7f10b7d9cc2c48952939371128528e93c841de6e93aa6161a5450973a92223e6d799fdef250aa3d5118d9225788520e93aa56210aaf08d9da44799328caa5ee83)
(k 7 10 0x50c2c49b047895641885a8e6f07106838489de3e152832330758a5c24b238f89cc1c41a152320ef185a7c1228955845d2941a4c0ba839c88354ac63228290a2420e839a8a1112839bc5de2af0a111f4b82b5fe1fde71f9b9dcb326e50a2212985c1c31a533757a0e32f7)))
(k 6 10 0x8887f2343cd7e29abf57c2e123dc31cd48d20e17eaf85ce41e6bf9e8b14f51b094287f0a79b8a755c2d821324862efb1ee5fc8cab15e0f31d64b0b5fcdd52234a70af94c2de2f5)))))

set_option maxHeartbeats 0 in
theorem group8 : ClosedState 218 (0x300102000000000000000000000000, 0x20000000000000000000000000ffeb4400400000000000000000000) :=
(br 86
(br 138
(br 136
(k 5 7 0x20ca998eef23e152932c5df2310722e7f0f2538feef96aac22e7f9a899548851e495a85defb)
(br 124
(k 7 9 0x46c48a6a91b1c478937789357cdc31e3231e462be6e21c91a3c91b1c31d6249cdddea11175787f0ff3704c954fe836385791721d1f5324e91b1c5ac51d1cfe1472d2bd273777bec3fa2e31c465fa204fea78f92d2161e4b7a463f3509153c8ddeab)
(br 142
(k 7 10 0x2ed072122c50b77c8c578b184847ac60f371378ba3e7ea0e28ea12172320f2d77aac49893cb450a3c32a5a7f6393e204932855e25a810b0cb4fe49b3475102a396251526a177bec085cdd26af29e2e4ad0909ba04fefb638c726e7dd84499434f54540c25def1)
(k 6 9 0x3bca90fb789fc12265498653f8931fd323bcb99463f4fb4c9fd573510655841c8d27508a12ad46b11422d7378c83babc9178a461dc57a043bc993baae6a0ef55a8d630b))))
(br 142
(br 83
(k 7 10 0x5521a499d4254f22554626ac71358fbfd524889687fce63e551d4549469591a3425aa29e43ca56221fc8d3b84686196899234ab3510919b2d3992d16d2233446d9446984f2950fd3c982424c12d8ee758faac304eaf1)
(br 88
(k 5 7 0xff11eef07da6e6577a8c16d2a2ba55468751df4550b1c7f9de3bd461d42acbe7785b4ac7d8efd)
(br 93
(k 7 9 0x25455c2c20d261fa85a4e7550bfc9b850cacfba3823ceaa19e84393455d2484cdc4c8ea3c956958fb1c20c999b87dcd60e2644aa6efb8fabc12a813989530848be43c4729919a25aab489e281b2855cd67a284499fc425428f27e23c41a4ca1849dceaef)
(k 6 9 0x9f19aef424b2abc5647f91ec13aa843bd379a84dceea91071d51ec14aa34276ef26eff4684ddfe77cd5567896511746cd448d1a95498ff18247d9a9f1fe425e266bbceb0b))))
(br 134
(br 83
(k 6 9 0x15458a14750eaf10336331f1232d1566a0f14cb1c8f9f2cd3aaac244a92a84d4aaa93a911213353c49b8aa5067e968834ceaa4b5099ac8d0a8d)
(k 7 10 0x9f20e5b1ee63d2c43821c1cb62bcc73de9622f4b0c758d7e5aa1216f123e10ebb83aac58857c2de242c85bfcc7558c73fc2f8fe859fef746cdc27e0e7f8935784ca230731c83a6eff5d884bfc3a8a1848968b34de7a8f42b1d624dc4feb62bcf327f118390b3ccff9bc65ee83))
(br 102
(k 7 10 0x3ec2ed0b514ea1d69a3ec3f41d63eff53a16ab9aa646387524dfe0ff26ac78caedf62ec23efd3a8ff0d24a9193ac7e6aa755be44a9654f68a25ef70c29ebfc3fcf741bec23d76538c7232a74aaae6b11)
(k 7 10 0x2ed0b1fe1270729e168d0954085f23d1f918a151a16284ab1fc2471f5591950542c77fac447d2a7791b31cff53811b5b63bdc63ac5f627a28d631742c42e471f55cd4246856393d7f81f56285232755088cbfd173bc29c9f4b52a29d2d9ac7d56f9)))))
(br 102
(br 83
(br 70
(k 7 11 0x11918e4e55678cd44fd043d8ce4a523030f525b479492d46d1f123339ac1c429077a88c8ec933d66a04fbd43bc7e6a791fd570b2368fa1612d4aca44a8958cc7e0f1d1233dd074fc444a67a4a91d3dc8e93f9499e4a20cf71294299cad92a05a67858798ea4eca4a419e5291818215259491b9aa442167a48e4a273199aa7c508ee4e5174d4f31d8f94127a8ec6622ff)
(br 58
(k 7 11 0x9a9e4a3a5c3f91f7ea823d4779aaac2830d5f83c8d55643486d2d4d1177a9273578c2c466aaa2a1a19d19a68a3c7e6aff1194b91955848afc4caac4d51227ef54c922f185885aacbf1230d091a4a06f1117b1a07197fca4254e223e9bbfc33c8c7fa3e9ba54388799ba455607f3ca457e1fe4faaa9912e9523e5f88dc7d2e918cbe45fa924648590b3becaf14989384aaacb6499e63f1d)
(br 76
(k 7 12 0x103055c7d273fc34174ff1507f8a8834a50a4ac644b87f558ef3c4ab4fc5c47c48d3e73508852442a8ce1de369495d7e1743507f2e9dd563f44fe52f508942cd5e30b17e4b485c8c94c65762a4559fd3f1128a2566a0f9494f3352068f9069a9541e53e95a882ec9535448214ceef1e27f0789164a9a892d25114195652ff24a2a47f8a92917f15368792ad2a444454f2a147cab1d)
(k 6 9 0x4191ebb2a821d7194c649f4a81570bb2893c8d2d8aa84bb110ba2fc27643afcbb1507e9492e854885d9a4465fe2ec910d28f034aeea2718faad2af9))))
(br 123
(k 7 11 0x10710a0fba48812365a9748acc7ea4a3f5254989bc7c8ca4cf59a83fcee49cd48ca469f1237a9274723e92bcd32264455329f24aa5bce22a911942d761177fc94495fe6b24d1a49c2fe1677ce4a8a644f925224615fa36522a48c9711857e54a7c52e4a96bcc85830ca4998caee22a1)
(br 93
(k 7 11 0x10648847e22fb4aaac3f63a88a844a906207374788f4f88f9f6c726e465f6972228ea327ea3d42ff04ac452e20c3fd8e9713f338f28f12e4191e9111d96911222972f8977f8773f488c651e95558771197fa228323a88a5c9691d9ba327ea3d4211155cd44a4bef10a1ad91d0998fbfc9fc452b194fc1c1be3a7890b4f892a644cc2c478836392510b9b9f7150779b9f69540c7542ef)
(br 133
(k 7 10 0x1253faac6090aff598ab20cf183a7c789424644c88d2863b3754bbc819258f855a355223aa307747e8e40c8a9021c9de6eab4c8495e647e3a48a8ca9099929254565219c8a8f63aa144823f473f8f211b3726a7148aac1eb07096571fe8d90d9b9dd3203bcfe6f1f8eaa4eabf)
(k 7 10 0x4748d107469034dc81c957ea31f620e27d257fcd47fc751aa90f931c24a8d7884fa3632ff5987798e265222353e1f71d3aaa63e9314223aa1598fb548c723a88aa5262a410359906911069963aac939fa265f225a9988afcff15)))))
(br 122
(br 70
(k 7 11 0x5893f072fc3f4f122e678e8bf79a9cf712146c8ba0e8fc74f35380eafd8e89acb5e6a74a8f308d9863afd1072fde70958a5c5588ebc494a2285538791e64766ea74a8799548ebf428506799fa8558b1c4f88ea22fb638c7498475f642b1c46e3abf589070fe4350e0758da0e0e2c47f9bafe1648c79a3b3731c0fe4193f179a84c53785c5e3af153826f358dafd2304193f3531df717242a38fb4fc45eea9)
(br 74
(k 7 10 0x45429cafa69158ec2c20ea98eaac8e83f48fbcd4e810fe9a830c75fab14b93526a790a9ac63afd55cb42530b1e9563f55f4b89f8b8fd25def231fa958a6ac52951d064d53e18e7f4d4a9889177c88f82ee2afd478bb4fc1c54a2e948fd8fabc236b1548af2a42a62a7ea5ab13fb1e3afb)
(br 62
(k 7 11 0x28c8eaac0f33fafd463f48f0f29f3dd761762ecf2ab0fe475fafb2fc41e16f157a6420e3a1e3072fc5fcdc9ba0e16a121626b2d428505567d97f5b14242a0dfab11427885daac5dc742bd763a9945d94d4d616f14c85199562a9)
(k 6 11 0x1fc86bf4107179a8fd91ac43f9fa6092d3f56244552fb1154ca522a45389ac360e9985bc40af18cbb3d02a67ea713994bdc5d906af9bc361622eb17ea843cc4561a7ec2d32222833cd62bf))))
(br 126
(br 74
(br 125
(k 5 8 0x7bcd4b120e24d62284930b124e0e8babe2a4543a8beabd62ab0995d9094b4af58b1e3f1d)
(br 145
(k 6 9 0xff5d8c78acac7b962ef1f211e3bb1e3a18e7527d1a18eb12ed561628f4bc7c272917c8bb038c7df29155848c7d1720616c718f9d52e27d1a22aef0f2438792ec47a4497558794cc7e3aa7)
(k 7 10 0x135256b10ab8b8ab1629aa5e36f917610e12f1f55a9cc212f074cc558c7257074b8970c2ab5dc7d631d0f72a447d76b17f854ddf331df1514d7f8989febb55c7c41bddf251458858d2d43163857f84098425ac58e0ff5592eb1a2c7e3b19)))
(br 70
(k 7 11 0x1250eea903c60e83247254f91f10d10aff46d52755fc2c3ed521f73559a16142bf083a097eb37fbdc5491f3bcaa3bd350daa140cea04bafdff5b3bc23d2e6711763a0d0ab1078cd52212c418eab115231eaa2a64a0ab591a50b4102463f7191891559e3358b8a116558a6b1f078d1cea48c0dfe594a923e5509131d42498639363e750f254919268ff42c2ae471f3ac963aa7)
(br 88
(k 7 10 0x14e3798e3be5611e53c8cea23d76a114e1c42cceb197f8f74244787fce54e678ba5c4b93285826a714bbfceabf0ef918f73bc77cee3285855cea55d33230ea0ea6149def197f849a5d2312663893bddff19073639358dbee2e83)
(k 6 9 0x3dc78c2eca554f72aa5d9457bbfd0b3a8fb22af12c625ceb5917eff14e23f1b3c446e4e8fbfd7f0b9aa641fd4e2cc8c8fea74b84952d59bdc95a3e1ff1977aec2771915a9d42f9))))
(k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem group9 : ClosedState 218 (0x2300100000000000000000000000000, 0x20000000000000000000000000ffeb2400000000000000000000000) :=
(br 95
(br 82
(br 78
(br 146
(k 7 12 0x3fc999ef090992cd524dd9b0b2147f8a74ce6e4cc62a6737026cdea329469f231490cce5e16743d0d2f05b2ad0e2d4f92a9033785c0c0aea1c81819032a55651c2e6e0c68ec2e1ef523a21e81d4646234c50b6892a4b48ee46aac85a8e6e78c7c5548d5490f85a3208d4666691bdc56194449028d4648b11)
(br 142
(k 6 8 0x29d294cc52c948ff5d9bc2c4f453cec9dc1e1699c44446aa6093390bd48c9e21434ecee7328e6e3c54f1f)
(br 122
(k 5 8 0x46cdd094444be0608db992f039b8a1c36972911a1033893b2ca365321)
(k 7 11 0x2327347c4dc1fa9e330324219622253214467acd2522768cca60e4a54b465ee235193c44ce4690d2c3b899c650b83890c45ef7f2283bcec3fa6685c0c216779d8546528d252b12530b81d2c4a4fe0aa4599919858b142c8d428f1065234ceab28e3e232f915194a34948558cc2cef659b9111fc7ca6c26d0a1573781c2c4a48142a354f0d))))
(br 123
(br 102
(k 6 8 0x20e530b0779d895a3e7f9bc344a61e514692243d9fe1a4a441cee172526a948499e8833a93d4a494c3cff11)
(k 7 11 0x20c20dfe14b9da0cbb3d23e6d23448e12244a992829e7b19153258fb14608a2c4434d74c123e912786d0a153b0436a44e626f1f057114b87f26f1f026d74ff11548b114659934599463b0ea26c6d1d88591b3752c9b2511a4b98239936a726a9487f4f4aa9dc4854b3fa3676243554644588a0d0b0d))
(br 83
(k 7 11 0xab0d474871ea436067f07f9dd0346827cec4261b038c91d78a0c474fe47c7c9fd1d8c91d629cc26cda46953102399de3a20c4d8fc234ee7b86a5c3987f8e61ff3320cbb3d129536a61a50b9e9b440c768d9284de160ed1a8321e27e3e9b07ad451ba98854f9ee1ab508c9b67a46d35485ea206b1c7c39a72f910a8fcd442ca61a13f3d1e239d4c879fe8f9de3ac1)
(br 98
(k 7 11 0x6d24af123210f4d92821c8dcde168f9de3aa9046652a6c953d369294251a21e83ce49dc263a9107d0ee8d9a90f51c770e687103468ee1cd0f379e8f513746c7c2061e21dfe778eb0427b0f4dc858a4c7e8af194885a92770779b88f1f8e8a3c6c4a63f0f42c5648fa16679bc0e4acd)
(br 88
(k 5 7 0x52a3c2446a1e838632068d9b89bc348fa371112ea5ca5eab51115f48facaa6cde1a47e3aa9)
(br 133
(br 68
(k 5 7 0x11f2066a4a51b2a28dcde4acd1510ef1b9bc3433ac61e29b9dd4621c9b9dd52285231d)
(k 7 11 0x236a933478a1e3365e47e7e43ca4906f1b3a1c788f13b8cd2449e3350d494cf4711da4866c74e21531141c1c2a84fd1bbec351d5483d903bec356a10f1d60838a448ea1d9b3725e8f9499f8c146c889e2cd4368e094cee1a7a98c33acc334758ea42436aa78cfe0e153254a4609e2304ba2cb499cc743c52223f3f46d521433f60c3424b518191f9f8ab3bb366e7f))
(k 6 8 0x28d1d23a28c3138ba88ee1a0b52a4770d3dcdc3366e435e2136b5336863c51d54881b3478c36a325)))))))
(br 88
(br 90
(k 7 11 0x29c2167a918a291b53c7e221f49d2175194bd4469362348723e859a42155273222113453d4698fa6d4e152871475488f469cc25cc63d5523d51a7b9b831c2c88aa43de229b10a7aa35070d0830f6a18c8539cc8da0c9b0858cd64ba0a9d45eb0f42446c368e4250d18e53c0e4611a41c7bced0f38d0c0a72b906618790383c66232d)
(k 7 11 0x3fd450fe46a14a284668b033a90b1cc186ca7d42a0c1fd42a28b2a847d514ea4b5095150b37152c518a468639f42a92d222554ba344ba161224641e227d262a8a355213e871527320e2349b42eb65f11f8895194a3a2a30f20707969c455d0b51c5f879094c48ea47439792947496c3494c0e0e8311e438206067f558a390b2fc34429752341851d0740efb430ea2ea8f5139cdd3af5))
(br 76
(br 98
(k 6 11 0x2064a48fa07254768a9d26a595458eaa49a81deca43e4642e37314a5ea2ac8fa530f1468fc2d03928a49dc469463bc7e3acd19a2050a7aa528e89ac6428c6244c760e03148c66072d)
(br 102
(br 133
(k 6 10 0x4a5551069ba151d0834de6294bd447e8e4cc86aaa78cfd51839ee0778faac3ba8e6f3523e879122870f4383bd04a90bb5590f4ec468e2b3032ec8920628cee9d9b911285ef25)
(k 7 10 0x26e92a8c5191a247110ae16cfe5442dd0ceeab998929dca8a8e3e9d1563d463c9411aac9ba428392586d44fe19c42a1d3624a9bc34b48f51548551c1c23d318fa965b65b119aaec42a5a26e8a2a66a1534114254c3454a530f2524ec464af7))
(k 7 11 0x852a488c2c215592231daa89085554a17112b3039281d632f7075a087fc463b33a2dfc4748e956aa232f723b33a29512a28d2a50b92d2c8e854a3255a284196c8192e789dcea5b478c749123e1571f444b64b511819564a121469465b44194f458895428e6e419f50b651292532d11f868506430d3a92d94a154e04d3ca7f212532d0ea4b652855d92d07d9496627d774323e8eaa48ec2d3af5)))
(br 85
(br 98
(k 7 9 0x24a8ea062065a8925a609034b5e227f1f4b63a119a8a4b0323e28b1981a05f29d13f1de6e4e87f1e49f8ec776683ca0e87b3494929a8a129d7a92524b2319a60ca6061031d4a41a66b0940ca38c1274cd40c1e5a8d)
(br 102
(k 7 11 0x7aa4488902a11ea92a6a4950288a3421c445069f2355240c94bd5227511d3891d20f353f942bb10b7a91f92816c859dcfe4d9d428477929337aa36520ff46a17254b492c7e3a24642d0246bd5f220c1c4eb4523ef5266418fe1c49b42d020ae338ef4746c96229d)
(k 7 12 0x9ba3440d1494a66539294848196c408c2779b8ba4dd5511f9b96c78a164695277299d440e5240d1d1ff1199a1626c54a342443b955473a9032a51b651863f251523f854c75115d8912a41fd22a746847cde919418e90d46c98c0d451473f9372194827d5345889d426860d04e24da1681222948a3d449f3988148cf9267298191154a353af5)))
(br 78
(k 7 10 0x419d47bc94cd10b43652852322528546cb47c99a8e94e234f127e87a171d92c7cb8a322a68a20d0b5147d11a859e4969c56a4944f50a3de4b0b2a59b110755d897ca4ad90751c7d1a47d525c52f21ca741e16f5)
(k 7 10 0xa92223eaec83a229491aa727a1a5198692d14e26def0d0f786c2df24a4a72121a4849767b251ee1a64a5151b53c3487a0e0bb1941d4e2325d0e246d36697bcb62241c44506244869fe6992888984309a65af721e8d885869fe1848541a9d1ab502d50e9b5d888ad44961a21492a86229b29aa9222153114190f0c31192a35ee3c4929067713f2f9070727616a839493b92bde16cd))))))
(br 99
(br 88
(br 90
(k 7 9 0x10910713f13a8a1249c49d1e9fd2e22f5083246a77f81c51e451074f8f741d1f4d8c853bfc9f14d25a228f5487aa9cab4fc4194eff2228f46c345587324e8b0e6429ed4e49e7e44d079787bc4449a231911341e529ec9d3e4cd51212c513a40cba1f52688c64a8c9d1f2d)
(k 7 10 0x4b44b686286329ec248c91a51446a46758490921c7b92e1fd57452060ff51509d41f65a3e497a2a153b0d1fe818da429524b5094692d2a556c5089ca6a20fe9d2a43a91a9488d84a866e28625d034685d25e4e9d1694692922f479388d4ba165af5))
(br 85
(br 98
(k 7 10 0x4249c99a0e6a77f85266f1d8487f2932f4262611978a344decb1d83a4c0a2cdd3b194a67a4bc3e69e8b9fea702a9fe6e97ace4b03097c4e821264e8849fd1b1726b1b4766ef51162fa3a818468812365ef58988ea64b4a661de52810be24c4cf16813fa360f2d)
(br 83
(k 6 9 0x1fe550ff88ad45acd4254555685d3e56b1924a283033a8f97a9030aa4ec451d569fc45d334a61a40d397a84b66aad12257d3af53f8b98feadcf478a33074f91147488c35fe8d)
(k 7 11 0x468938e9f27f07fc34f5a0866d0c3fc6623070996682659a7f9aa3225ecd19ab30fe7fa0d1a0a13ac340ef41284eaf504120691868977aa34445061f44c8bacd3b84f9fe830553f9fe77468a5a070d22683bd4e34325a2361b194eca47aa9e223359f9293b87aa5a8cc449ad443d4e28cca60ebb)))
(br 76
(k 6 8 0x1662a5071924a46566465769714e25d3a29c9aaec4ba74919e27586ab41fc2849abc4bf07135868f12860e8f5db345389acb45152d5992d5391d54a0e32c5)
(k 7 13 0x46ab488ad489a7abb1073c47a99aa15d86091e8d0348fa630d242a35071327623c8346c1c0f593c4d062360e9d2261c60ebb10d348e211949a4478916419a51aa75aca411a0ca42a0d5b198699a3e410a83898871a4e254c4429c8f49866a4c66a141a59b110d32d41a356af7))))
(br 93
(br 79
(br 90
(k 7 11 0x7ba449d3350d056e3249c7d23868aea6c26e470f41e5ab124e42c47cc64dc35ee1370d23249d372d87be453a46276264a43a9432ec94a1cb61e4edfe13b5d2933f0cd3488f29c2a50e479ac973ad163e515354a43e92938cb60e2741753b2520e7f91ecd10794cb64f11)
(k 7 11 0x265192a41dc38a9e3eab3c441d1f8ca5c5581fd564bcb60e0ba8f434951624b4798e909889f4574e2548990c6f90633a8bb113c83e9c52e9d87bd422685ca511508b37f894a3e27a793fc9c495670b1823dd42075438ef1d10a4abe45092b113ca6e1e25c4b9567f050ca64f0f05f0771a63e959abc60ecd))
(br 88
(k 7 10 0x9b434ff5aa1c4660e5488493b0d12d4abd542293114a42a66e47dee2231983c3438919ae92783cb56a8f11e143038384e9ac9b23e1e4b5098e909047cc65f8c90f4da741c5134dad61a1fd2725a48e120bf272229b4ec3dea97)
(br 76
(k 7 12 0x899664d8b37f9e2870672590e09bc959aa1939110cdb4bc4968c53d535b493f88aac8e99a4aa860e25af944469285ee8f1217a8c59687abe61a4852d12d629a63a2b5e223aad2a6c51ea1be069d55896bd542a70a29547d16631d951d8c8b29542a9d47f4d41227893a638fc755a1073f93c4e91d4d60e636684765b0714793c3dea97)
(k 7 10 0x2328f1474a8fe8c9dc2e62867f294766eff0979dd2e0f16299b1f2a21de7e335032910b3bc741d55a6696a595294ac451f071124a8fe4460613ac524696be44b56a7ac444e87f568951ea9d62c761e223037f87742c3a87f1de3aad08ecb52ac52064352d7ca22b50869ea7518af98190d1d511475213ba763ea7))))
(br 123
(br 82
(k 7 10 0x9f21a934444f84e9530d49a228321a2730d4685a48d92b36230f0a714e9f8684fc342a225e8fa5a0e4b654992911e87b3451436d8e1e27c8fa5c9622b51212d50a23420d3eb5928878949fe6f0d08910b949fe1e2ca7f9bc959aa1)
(k 7 11 0x25a95c649112e4d50687846a14f94d65aad0fe4683fa4b115092914540be496a8a11a2fa764b1187b348699a4b492a1a96a4ca590a96cd5f212f52e4a282a5c36ae9326a1a5272d468cd4a487a7e21a69a5c941a6320c2854d8e20ae6946cb4a28d292847d2d9b2788ad451506878554b9455692d62a644781fc8d42cb44de12212a2c665a4da761ab1))
(br 127
(br 98
(k 6 9 0x1090939ba6b191e22751a4c88bb3557251271d055d24ee2762d66f1949c4663b094990a8714a465224a56a1e25aa366a26440d3aa592848a4e3aa7)
(k 7 11 0x1d442a7c909352763250d1949e3aa52828883749d3743d4a0a59bc661ab52327885448d55cdc304fe4ad3746bc59a43446d4a6326c8d91e4ba356a24e50de31d0ba27ce21548b46d1a545192068d86ad54e2949f47427eba4282451aa78182360751137214bc34a18f12964e2068da872546b353b29126848a9529192a42351e26e5f4ba761ab1))
(br 131
(k 7 12 0x4b44b52ef51224e89112e559220a746c0d4a9d86848847a5d0a2c4ab2453b2d7a89c9d447a3443cf553a944892d2328d53834a35269f5a8879069f66ca4788a724c9cc6529223218691914a66aae3a252b57ac2c4ee6a8ea5a1d91d11d94cb4e24a43c50946cd44c9632d4754ec5)
(br 135
(br 83
(k 7 10 0x2067527c8cca442d3e4b5621330b4e888c2c559634746bd4349f29488591b2511b2d8895912d9ea53114fad420642a753203ca653a48df5024a492a5a992c68ec521a2349ca8494bc63a0695591f3d234f52530d5a892c2cf944462a1b2924e78c753aa5)
(k 6 9 0x52a162f1949c4eac4444ea59d0621d17ad8cd19a7519a4893aa58e88d3351d0ee4c62e20e4e9d7a848a9446ad4cd2ce49e229d92c2c3a91a465324f810a8151d3b0d10a56d3a2748da3bd56297))
(br 83
(k 7 9 0x1114b4545214e87f0fe40d5657d2e8d96bd4789194f8a1464f13f9374ea9484937af852a751a1033fa755613aa578b1457cde19c974791923442abe6727a33a3d4a222446528d252296164e53daf99d3eb5)
(k 6 10 0x2148c94a9d0973c59a1368ca144459a869d46091e78a356a5885acb4f51e27f12d89c9c96c653b2913a66842a7632142a5434988a589b35e219c86a849d29652e2621a69418694654b92a4d6b0b)))))))))

set_option maxHeartbeats 0 in
theorem group10 : ClosedState 218 (0x10300100002000000000000000000000, 0x20000000000000000000000020ffeb2400000000000000000000000) :=
(br 119
(br 138
(k 7 10 0x4197648caa554c22ec2067224d12af3cb1447d2f3c92d4bea6154349029163ab4a5087d4e5a25a499f448ab58e126914b496a727d57ad42324fc8e7a48e5e9b84894a91afc8f87797aeec629628e6f2910288cb523878a1ca50f22e204a51bcdc4445da053f2d14e2852d63c8e3a9d)
(k 6 9 0x25a4b576ad15a469250f31d4eb1412657ce4bb8991f92837c3c8bc7e5ab525e4be2644d3927215f378ed6d8a20c9348d179e9390758e94344ca59139cc8d5ac71638caee3efd))
(br 143
(br 99
(br 86
(k 7 9 0xa766a6c4e646fd13a14f237e8a796ad444d762349115146ad421a5b9195f9b9d54f3524612c779893b9c850662334698ca9e7a08d60d743bbf49dce63a27e97c4c4e53f3cad4c19ab143ea225452d2764619b394084b20453d7d2315)
(k 7 12 0x3049c8aca6ea5c7453a7e4a7aa3440dea25d15098bf64a7ad8d3e46498bf57612352e4afd1497e937158ea745389b29846a329d8c335388f52ec8ac753a13e8e9773512d8ec5532cd135b78a79d89b2c6a74f8891dc1dceafd07d434ea9b0773a9821dca727cce8d9c8a71dd76b50f266a5e24e2e9d83b8cf5d112fd0794cb35151024cdfe49a469d8e8891fa1e47166a6443abe1ed3222b2340a7576c5))
(br 93
(br 83
(k 7 11 0x4ba641fc3c9d59ac519a7e8992444659a7e9d66a0eacd30448d9a79629618aab4568a892e71668677e88e9e61e4d5153f63248e5a950c215a39858674b5fa1e44c4d29562ad450ce262881c2c40b168210d40cccafd5e321e4771c439943439ec679187ec8e5a9d)
(k 6 9 0x26681a3c6288125a794aabc274c540afc5f84a93b2f5782764abf226afab9dc3891e3f58a11eff5a88915e774e95a25aaf3fd2a8711e316461fa9511e3f49d97b155e1fb033edfe97))
(br 95
(k 7 10 0x3f9633723a9c827cea91929ea8d13f8ea761fe2a23aa760a9447546475fa4748ea3582c50c2263253d606136810ce40c8e2a1ea734548ad8d3e25af543429e47158792d25a314ff7e9cc9ea5e8894991c563a9d0c57f814c9b434384393e879438ea743ca7287b1692247392722062a7f0e287a3a9d1238e88d9cb166e13f8ea1e236722951b39d0d030acc748ace6e60a75798c8d4ecd)
(k 5 8 0x29426c49ce5220a33eac53e26d0b87ad40ee479f6791fb198e91514b3d4761ec5))))
(br 135
(br 98
(k 7 11 0x872fc46d9a8aa9c9ea2a1fca71fe53acc91aee3a040aeeae27a7f42e6ebf0dea79d9dc274274ce8148c9725291a9e2a246ab8a53fe6ebf13a9709d7fa46a79ec0c4be2a6091d4550222a9d2ce87918bb4b89cc7491cc54ef504b8f37d204a58a82966f154e87f9294654a9d9e8c10f3154e63aaf)
(br 138
(k 7 11 0x8f2267709d4089d88acc888fb247135da5c488bb1fc9166841c650b25e85df49695b0c34397c443b8a4cf48785937234e87f1123fa449194342cca40e329d52afc42d114e84be329d5288142c955d89b26f0b5aabc52850d666f4e85fa74ad17ea53f936a7)
(k 6 9 0xe2a8966f51ea475235287aa748ca947aa3566a721a2bc91cb56a14b190feb30a58c966a766ca49e8fe12da295b0d0ea94b3496ad632bb246aa888afd4a3345a93a2fc37a46a766cc5eb0b)))
(br 139
(br 87
(k 6 8 0x11d8aa7452b04419362c53e43441bf6aa22a7d226fd093236839b8fd89c2e72b50555f7158e8a0c4c5cd1d478a50c28f555073727a8ebee72c5)
(k 7 11 0x16462ce44b63a9c9bc609224b63a19c46c0c5b9ca3c4753a4691b529fc479fa8d840d1f379989ba9cb19cbfc5889d2d4cd9489d5f481858814462a9f1fa19b55494f55385453af527224e5ab512626c7f07f338f68d53b365229c7acdc6692d5a9557ad445ac66662cc9307f0fea720e6efd09d246ada7a6e2a11581ab4498937ea2b1d0fe1bc7f49ce58ac7))
(br 127
(br 102
(k 6 10 0x2528d824d0e63a0e32b313a62848e33035dafc8e89dc6449c758a267115dbec85a320fd99a4e3a5fcdca093b40e164fc81ca5378c9378e89317320e3303918516533b4444a68a5166a88c6636a7)
(k 7 10 0xad43448a3a4755a236ad11aa2c758ac1053aee3292860ccd4586850c8d332945793749b142865228666c18ea748ca364cc4de173925299b1c42d3e5da764a0af4ee73292765790b92a473386ad446c92a5e4ed8b19599192e64f5432318b1b5f818a778d8c58cacc85afca08c718a699d8469d4955089ec6606a7a182fd22578af9cc2d23464304af99c766efd))
(br 99
(br 151
(k 6 8 0x93adbf424e6f15050afc20d2596a6e2b23286419559289c906939b91588c0c1ddfa16b19998cd4dd19949232b4bb1234dadf396291d1fd234662b13)
(k 7 10 0x3f5454e54f2324648ebf3309d7a896a45395a90366ca42367f56a7244e3ac52be498bf9183fb352218b530c55fc8e7223646cff5f2fc62abe3a29d5f1fd5b150bb9a8cd8893918acd8d85a9fab10ad39a724459aa70b5222cd8caecc5918c548e273f))
(k 7 10 0x31418b1b59d6c2759a62aec18afb5d89e9fc4d4ff15091c553abb19a275770bb39dc888cd3f539858496cf0b818a8a5a8cdb42bd064dc9448867418a55564b432ab5b8aa1c28d351672f14a4766b3b8a818af52bc548aa9e4629c48d55488a79cc560611afd2464694acd091c0c91bd59a9111a2358a2468d6690d1656f244cd52ce61737)))))))

set_option maxHeartbeats 0 in
theorem group11 : ClosedState 218 (0x10300100000000000000000000000000, 0x20000000000000000000000020ffeb2402000000000000000000000) :=
(br 79
(br 90
(br 133
(br 87
(k 5 8 0x7d042a32932bc6cff14b898851f452c838b9a5261f5630d0a5c94c24a489cbe2a9d)
(k 7 11 0x7543529274a494931c8c4d47b079869a67622b1b11f0d88947060a3ee7277aa0c3093aa31ea1d64a1fa49d3b257f89522a7aa74cd9489114f714661abb041d2e4a8ba4e24ea710f8ca4e831392b8f741c95fe2969124e297577bc3415cce215eecd18244dee8d948a4bdca8a521ee8510a67106733ad04495fe171a1a0def1943e3643c929eaa521ea5a453ab3))
(br 138
(br 119
(k 4 7 0x3ac6c49cee9792d1de469d28abb1474b53aaf)
(br 77
(k 6 9 0x43caf2910657c347a9671b07d8fa4e25b277a90ec71265786959c5c96a36478c73f64b2f0cd94a1a28497bd57e0ec428ea5b21d8f23)
(k 7 11 0xa752c3d1f09d5798f2f23e46c9315e8ddae5e23ebf2be41b1e4631c5791363c7c436c6a38af95bde6a1f6770a1ca42764745a4906bf14717f23a4abe10b4724cb8a8e9d41b1c237472373ba48a3a5ef72750612252a76beb39398c23e31d273b8c94909d63a0e962fd430a15f98f5f1133346963a0e46fd)))
(br 148
(br 70
(k 6 7 0x3d441bdca708fa4eea1f49b126a72b8f510a591826941b1c53834c352649487c3676237177a841a4cf729e5ab3)
(k 7 10 0x12d25ab1166a71febb03f2b8c7418ff57a4c7fa7615e9d9289dc3e1a14d498bb6b9691321a55e36ff11e15f0d518bb3b9f71f9a94910da1a0c968834e841c4d26c70be4aaec969fe5d9ee4b53ab39398c4e5ea21e8ba465a15e770a72b9072724e1d86829e72850f5938ea910ea4b4f52e6934292a6166820c41c4deec71137b8fb49abcfa9b))
(br 143
(k 7 10 0x1fe631fb491494ec944349d91a9c15f8cbf5614e8417f9474ec21cea4186aec4b45751cc69d9257f8a32c4359174da4e1a3bcfd4eabc29c446929298e8645d2f89889c9c929497ed2c2362f2d14f194980ea5b4d9354b51aa75244ba2246c9646c7)
(br 123
(k 7 11 0x919d50f4644dc448c88da8f43888c789cd4a4a76246c7898a49d45995f5f0d257cec4ac4e6220cbb2cc1a682a116663a4c95a5eaf8cbf445c98b1c22eb33ac6dfa16652d8e75469490b34894a9314b1129652abd3b25088d7e361fb17928a113628f5731abe56514a18bba5c464e17e6317e8d9dc342fe3624ca350e1a2fc97a4743638afa2f0d10a50cc68bc6d672d)
(k 6 9 0x48c731ea831137eb1c7e8339f53677abc48e4e18ecd4d9de4b61e1de9d136c789842ac4445367e89199e4e75868639fefd18f2d25b0f0f54e98f130933ac36a2bb))))))
(br 95
(br 78
(br 122
(k 6 9 0x44458a3f0f17639853dcc52d0d0651835cec1bd25a1d1c9497620e8f2331c9c6690fa8a342a3314561e099599476107919d6651d048ac8e4f0b)
(k 7 12 0xfd2c48c90b669fa52486c468a751224b64e858771471f7ec9447e32889194468a49488a0e1a232a4ca51147e3aa524e878ef28663888a38f8632235b9687d56d451453b87d8894a444b4a94c72711f52c667643d1952511859253348b11152a0c43e2296ace5e464439321e52f1433887577d147f110f21d47913265a2a5e8c9de4715))
(k 6 9 0x42e4aa10a728e4b1f16229d1af511a8590d8a8f70e6a760a943bc8f9d429e3e3bc5448d4e56ca785bd5221f4419767517648d4ef54c89d8ef3abdc51a2439a9d4acd))
(br 89
(br 135
(k 7 11 0x51c868ba7f22a9b42c8d182428a3c362aad22a434435431548a947ba1642d06204ff0fe97488c1bdd0b5683fbdd4a4452d1eb0b29d1acd0812350a2328352831c9c20e7719a2846a165a08366a140928541a961a28a752963a51c9e9fc8d27a11b5198c2dea0ff2d14727052a1a631e8a33fc5c3ca530b0775191e1e6873b161ad945899134b83ccf495ca4a1a274541cbe2a9d)
(k 7 10 0x23697bdc215ee8a8691fe1a4bc7f94c5c7e8f74688ac6d5aa10aaa0c949154953b2f7b8854ec970ea528afa0ca742c344b59b298b85161a12e95d163a9d093284ea3289d515434f50afd22253865294ab91b9da1506cd7fc6409d9692d58bd45295a0f44894aa89fd3b158b9fefb))
(br 93
(k 7 10 0x973ec4ed2350e1b0f1de3b87344cafc8c9150bf423e1e1ff231de7fa5dfa950a2d24a725536436864bcf589875264771de28d1348e527fa552ecd27a968efa28758693d1df1d28e9199b0d23277d162a42c3b98dea095918ef1f3bc8c87791c4d2e49c93873245de91c55f69d)
(k 7 10 0x7da4c215062961ef710a47d437a8854555a4b88a89d589944987ec5e2623d1b14f4344d06858c84b9134193ab11137e8855893a09e96d0a8d538972862aad91825a85089c9d069d58bd41069d8aab5f6c7)))))
(br 82
(br 95
(br 138
(br 133
(k 6 9 0x83132a310615c8f12987d74fa4661ab51468893781b349b9274de5e4a52f2b8a1a9235a76834395f2361fd661dd473ba3a741dd474c9464e54720c38a8cae4a4991d4f648c8ca0c9aacd0e91)
(k 7 11 0xfe9121e8fabc87ad25aa3216b0f465069d0812a8912d481b36a216a8ca0d3a40cb35788f929a8d0c51ec6833dcbc29e0628cee0f54dad49128e364f4cd7b9373dd1d0ca5ad1d3a464550c53b8f5979df1b0913bd44276919e99af73d9032849119c81886a44ef51206a286b51d063bc9b5a92b8ca750f23))
(br 102
(k 7 11 0x11f14e28a9da3c450314e88a5e7b0c64b8ef1bc89538f70591d53a489dd66222f7222a73d85740c4689d9c48d9ea9c1ce7646606c52363492788bdd06ff206275fe918a723249d19a2c0e526287f314470a791a6e3e872464ee6e4647f1a511418598911fc694187751ced119a88328c3d9467747d11057136b2a1e1eaac0e7b0b)
(k 7 13 0x10d1fea73dc438419fe1b0b2521128d9291f08349c25ec6757b9621cd4eff1455889b53c8c4a4759fa4e9cc2e1ab5048bfc8e8732872786a1d4e0f72311d4791aff12787a1d8a4a535273250fa92bd4a388724457a0e730d85b04102878c9ea40c5162249e17472065acae4a21e8707736895c4506ff12b7fa5c8788fd454522c9e1a47c8fa343fd238cd163a9d)))
(br 89
(br 127
(k 7 10 0x86a1e7da448688ec64fba2a7429d3a858c6439114751a2a25914e910ea4389d2445a27b1127aa2aa33b23a0e327db349ba7688aca18e8a4dc34a9c23e6e539d45791e83868419273acdc489128d11248a764ab5)
(k 7 9 0x4644691b47ad422b294e846ad48a903a8a762e22d0f0f18a15a47831c64b54ec561613a7da32831029ca8487a324661ab58babc9e90d8b90e43d1713a4459b2f8c848a7acd21a88c3d1a18c4f49307342a1e2a915084e91e2bc2c47a4c6690f86a1d6af7))
(k 7 10 0x10e4ba3cfb4643ec97a08972563dcfa83206329d11d43462bec12481a058a8e88586c6506434a73bc4de1b0b50b047a82ca1e8f8a8126833bd1f153e92910348947859df2525e26f4743e1610f0b256a4a4b1777c553a4ed1f3fc87894a0dfe4462f1906324ca5c4d2222f13117a3a733741c2e1ab5)))
(br 90
(br 93
(k 6 10 0x1230838ca1aff0971fe85a7506bf1234e8554b926c72924181565efd3d8f74988cbf5fe49cf7858fd77a3c26ca2a5286a0c49a3e8f7b88f63844a5c0d72333a757e42c9b0838cbf5fe87)
(br 99
(k 7 9 0x29c11b37539ec29d16246a708520a4ccf39049a1e46232fd11b0d7f93711a88a2a8797846cde2e15ea71de7ea841373eabcc61f50e939c8bf1273507d49b1444c96284933092d93bf488850a1c938abbc49a368e83)
(br 95
(k 7 11 0x29277a6ca71393790f45c2c949033a82bf39819d50d45853c3462a8efd39bfc14273073a394cea1432309d8aa2c50a467333a1c1f475a481752331a866e1cc509eb23539ec40ca392e7b979030fa46bd6462230d7f87f8f586a6c2bcf5a3a761683)
(k 7 10 0x23f0d0a38fcb45154e42d4649cdc77a5e1eca31ea938b8937f845e5a890a3a747795d26435fe7d2ccac8589d9888f2a2a293b4bc85df4fa9d8a91714628ea3199689b86c3c3f53a778ef0fa4553a86a1e7622aef28e0fb1577a1f37859152228ad752d256f7978fd0ba428933ea3c85a5a7e85b164f58aa748c94688c362e0439bc96fd0479b88795c35fe83))))
(br 78
(br 95
(k 7 10 0x142fd03ac65fe0eaa1918918fe6586d1422c9ba3d4224f1128e8888f2f14323438a12ec2bd06879f6171522a49d760c69ba3823cbc47441a365b234384bc713186541c9d3721ca3865234c643d4616f5)
(k 7 10 0x1fa3f48ca4ddf2705f3bd06f711912f8cbdd06af0ca28af728aff8c9f6870fd21f1597841a06fd7f89b2321562af712b7ebfe469711da987f51cc64550b22a98a4dee0858cbf425e3286d15feb308abed663f51526e7dbd5061fa851423ec555a3fc8f1ec23e465f11320e327da1d7624ef511986d141887624cc212f4bc9e5a45df64b4930de24cc2a191c563ac7))
(br 126
(k 7 12 0x31463d44610f75d89924d8e13d7fa2f6957a1425e14e8524eab2363a341df2712347bdd7621c7523420cbb3fc87a2a158ea122e0f742c65fe25a91bdc21632ff5d90323224c4c6728ec7e468b11f2ac6c1550b2d63895a5e96a1495aa2c557a5c9a891a5d032bd8abf)
(k 7 10 0x20c24e8ec7254464c72fcfac510d02aa5cf625d0ec75684b926c707d8cabd8a6d11a9a90f8687baec7a87d56b1c514f59ea1aaf8a810d4ba1dee5d823cfa86a1d8ead0878797645c8bd1cbb63bd65a85))))))

set_option maxHeartbeats 0 in
theorem group12 : ClosedState 218 (0x80300100000000000000000000000000, 0x20000000000000000000000120ffeb2400000000000000000000000) :=
(br 88
(br 126
(br 90
(br 65
(k 6 10 0x3dc4fc6c43c0c3dcea21d264e51922e43d05421eca10ea850c21c4879e947939a67651e06c70755052b4bc30a7b3b8c93d27681cc4979189d3de4ebb11938919258b2c6440d399bc5e7aaf)
(k 7 11 0x47c48d1619d26ef0854f9231cd033aa9c4ad162844c547298a74dce71f257033a88b28428e752994719c9f39c7c95c0d0ebf266255264ed170f610f514999e564fabc24cbe1ec755f9330894289f3ea4dde4d9090e650a0675206ab0eaaf8ae1860e7b93d504f793ced1e23e81afc4ad2681a3c81a6d0ebb))
(br 95
(k 7 12 0x1371525092b819d447903438879588cc7e3a0be77a84a0aca95c0cea9d18e4ad2e8191d0928357b141ed76419193151f40c5555faba074123e8688394e6b0ae41bbc9ca5e33650a98d9378fcd4ea2749f234aa98a46a4f410fa5791fb4cd5321cc4bce4b2ac647e56a39d481903ae8e6bb2ae8fa7d0e85)
(br 85
(k 6 9 0xef25c7428503a1a0e4649ec8dde23aad15ac51438ea548e96b50d4f238fb1c0a184984ea2068f2a8509d53a4d447ca130c7441a3f2326e1cc30c763f194aaec314558ba3a4766e31632b3)
(br 80
(k 6 9 0x730939ca541cc2ea0eca8509f4754e3dd0723091a333b42919107233a82a93a752468ca168226e5053a752ee213454e4ea4ca563abb04bd6c8329cea10ef7429552334522e8cd943ac766eb3)
(k 7 11 0x4f428c7c47dde1165553a348fac2bb0ad21491a5443b158e1d447a14955d83a98b032062569ccdeca855991d2142b4f742acd1a2b427606bb0f75da5458e7613f3b17675a2a824deca0c246d95ee850854b849ced8e2573b57b150719)))))
(br 142
(k 7 13 0x75a28da21caa47ca3a6650a3efb48d8e0efa2aac2ad42555dab44395ea5091a5cab1cc936389b11941a555ec5041abc43926b352875212930651652622506af62aa4166a10b35093742c36ccccb5525459a96122a4889427523277ab48c8ef91b1c8793355926156ad50acc51c5068e872bd1f52afe8a9d)
(br 134
(br 90
(k 7 11 0x31cbb0935d97c508bb0f6a92068d9bafc398521262a50e2915d5497c114e621287819c57642c819c55e8f13340d5e13324eb6bb2fa6c4f936424694588b3990f8181ce8e75093a3a7d8e43d5ea713d234699d933516224cd0b8195d1524dafc972568890981a1d760b4ab12642aa40eb433490395897839c44aeba24c85a3a358e4d49d84bcad29a1897277479a9c42fca794a2e9b137ae9398cc2d5e83)
(k 7 12 0x4b91941aecc728a3683faed0a2166b091354ad0620e1e21410e321d48cac6839baa57ea51195054a03f4184fd27aadb54220cfa7510659a96a25549595bb2cf61226d6512e419d4b2a46c721e49c9dcde32b32462cb1926f41548834dafc8fa4648d1f3aaae8a9d))
(k 6 9 0x2bd1e42cf431caf2060ba8357c3e7ab50fb598854ed474188fbecbf9595a22e8322f2b0b34295f0fb282bccf2b1175798e3e91a832b66b09))))
(br 82
(br 89
(br 142
(k 7 10 0x50a9c29e2250cfc14f112867e7f0538585953a2c42d7e14f09508a13ed19236f149a445583bc3d19889261954124d8aa90919c887d051917f0b5489ad0cb2913371f72978abc7d893ca50b5f9564cc8c8a755855c3c9b0b889193c49f49887d051923226f0f85bc55e9d)
(br 134
(br 78
(k 6 9 0x5716b0b08d9490384a442ac931bc22a16822247120654a3c85468ab24c6f2328524e90d1e168308f878429c6329f)
(br 83
(k 6 12 0x1d447a0e496863a93eb519a55849e76711a56a28eb53a8a690394ad4a148cdc0cd2bce28f41c55d0c2be17394193e425354a52319046a3e530f)
(k 7 11 0x11eb50ae8b1195aabc27283549194893b5a848914aa4844d506aac649ccde7e4dc3ac1c8f458bf2d49cc655f0b0ad889192530f2fc498ea56cdc4a449c666e4dd5e5f8feae5043ac652916a4e652a1232548a39d56b11272548894a50aafa183aa8a9bafca2ad426f1949a0d1ef7)))
(br 146
(br 102
(k 7 12 0x872d48ba1618a698c862bc53718b199a90b11b8bbc4a8a17371374397e2775553a7a215553bc665291094bc45388f418da223dd1112b46a5f2909d7b98a4dd2b9491e322ad370937bd549aa533985a0c55810af7b898c53aad060879ebdc41a76221fc9d29c81b1488a070b94c3c4e8275268d8da160fe837b8468938cca488bdd1e4648da86276332913b0b0b651d3909243e732941bdd0a9f)
(br 98
(k 6 8 0x17ea4926544f12ab4d81a0c498f140e5687aa447919419031e27721d7e1e3290873994d1a9105d8c854a0c915f8a990fa0a75e2af)
(k 7 10 0x4649b23646d3e8d236a3a9a43c8d4488d2ba6d2373951d270b1472a622a68872351216c8302a51f4d95c644ae333749bdc9b927879374648595f0f534ba139be9270b3684a50a93cec9c92287c0c2693f1146a9c2453378826cae2451b294cc446ba87c2e0628248a4e4e9d)))
(br 102
(k 7 10 0x1411ef19444a190f3f8f143d8a43c838cca411ea7878488b28d9b8fba6887a3c53c6e822866b2b49b93b53a2f4114e21447419172075d48ca63225f472b52b3ec21e164bdee4854f0f13e0f7aea0e5f1988cf48d90b418a4c6d3e2373b9084e50b3a926851398593729cd28bcee322370b232a717e8cbde2335)
(k 6 8 0x3ec1649146ca45495f414247b81761e2455a839b887a749153c644ad520837dab449cf19da352335)))))
(br 95
(br 142
(k 7 12 0x11b23e55a44c112202aaacee8357855a12a9244af8fa246691b5055260922266918439dce6c11524b923098f8632ac2e8a9244ee8357b148d88488db34f1a9933779ed2e48848a84489dd824cc489e28357a9c9e943948a985892a4f0b03bb351a516833388885a1c85a66631de42d333baad5e4ac3baac959454ceca18c75a59ce3e9d)
(br 134
(br 65
(k 7 10 0xaf122ab066a7285244cf0324281903a89d43ba128890b12351426062070b57a9c4a4c64a4635786b224669162209aa14c62a91a690c7459dbdc2a43dcaa52d3645a093e2528508222c44424774ae67034684650a50c57a22551ae075551e169d)
(k 7 10 0x12e25ce6f71561ccab1da244ceca4b92b1490321e7755a74558a9a889d9cc5549b998e6757b9032644889b332bd121b448ccc489123baac9b4ec943b89b1de6627e4611a912869b8185522281a6ce6a7))
(br 102
(br 65
(k 7 10 0x46cf711b92937908552763218b290c594c6e927727a4f6323dd0b9291b4f50b3de6a14f1b2747b8594e98c4eaae8d94a14538aac961624e39c846295585c669a10f929199ea4e46a743188d53844cf6166794c0c51cb393f1b538a0a332507146a333d4e813a634fd0def11)
(k 7 10 0x43c3c9d903a6c847b98a47cc53de9a9ac64215de27e4a46d431414ec0e7a43c9f3b833b144ae4a9d29a4ea6ef746ca43889f7b94f111222530f62848c94399c442e1e774e848c0c469dd4eab12944965538753148790f39a9c4fbde7607527e3687a9e9210f27e36a707129c75a1bde227b))
(br 98
(k 7 11 0x40d0f2a49112b8fa065790f15e81a0d3a54840d1b2948c8509057cad822332b54834a3e8d48cd44d95e2a4ea2bc4dca61e0ee2669b0325c81aa42829d3b969465419eabd0615c479a48d15e5360613a77237528314d3691f469ed2325)
(k 7 10 0x94a6ca8a0d4d2564d93b4189b20e9af71114ed0327694bdd062666720d1a890770ae9f9e8da5f5361d50f27cf63bca08de4e66a536133b4449da5221363a6c0d06a712223e714f91140d362bc85922a086594c0c0c75d9786344c45069d)))))
(br 98
(k 7 10 0x283210ee5384e8d25d3dd071909124254a0e3220c419f5e33505b4e8934b95653406f78ca43c66f414e9dc87a333d41c945588321260aac4fa5824d192caac44a0d5206323859189534502ca76cb094852f1d)
(k 7 12 0x3f94e24d570d0fb498f1539433ee531d0ab8fa522ac83106a718e6a20c8fc0c458156c67b41a9c27d0631a4e321228f122a7137ae95d9c8a724e32838587743c50e1e7b0ee4dd119485d10e4d9ea0ca08ab20c9ca8f0b86a248591e5395607e2e9ec9f2527bc64ef22284c2d069d23220cc60699ea0c6d77a4e4ab5))))
(br 98
(br 142
(k 7 13 0x51d23247410859e5324eafc1e55a4c8792653ab3073232a0b1e860a4b1ca4d8cf231d824ed1428c26460fb506bac745e671f2ce31897778a913a25f454cd1b3cb344e8f29759858e3f5b24a77923a4a3f4163a4c6085dbf52a1e4c12828cbf502af)
(k 7 13 0xcd0e660c6446582043a3c952e99a14f034953abb05d15e81a767b0f7884ba24c113d3ead42ed2acd3aca411f56d34f23d87b9088caa45697690b366a206a39035d90387a7463a8e8783492c858f7695db364a0969319aa395a7713a66921a388c92d774d7ea64878f23364243c19d9b21948cd049b364246c7716a93848b53350747182306424ee12ad9a863ad49d206cd1260f459ad4eb4743e4a8d))
(br 142
(br 78
(k 7 10 0xa123711111418c73bd2612640c64ef9eaec90850d0d1966ca4127075d88d1218894275237255f89b8cdaa9d487a36426af2559c2c639373eeca2ccabb1c86afcb7a04196aa92a3542504fb888fd57ccc84891a9e96999091fb3392891a66bb1237ea66c74a94120e5518e66a54b39de839231dd3e750797e845afc77549238ca668b1f)
(br 102
(k 7 12 0x13e153115f9d41d5224c87546949444075ba9ce8691a671f6381748d92a8566a70ad2649591879998243353aab48ca5622494951239f933190c2fd50aec0c27dcdd1e1fece3182994f1f639334a4306ae53c2d6693)
(k 7 10 0xa188b9191214e3ba336348d262471f212615d8bf155495424857f0b09f9194e19d260eaa712554a257f1f46bf4426220eb4d247638f8c159841a3c7d8c69344424d67478c64cd8f1f1114189749bbd76ad)))
(br 102
(br 136
(k 7 13 0x2b4468f245a1c51d32bf12f43a0e7f1337d8831473ad1487c957e28a7513e87c95669d0755995a930e201e4bfa39d5321e55b419a94127e3226492a745093ab3858b3125a0d1c92c3d1aa712f3a85acf453c961631c97d1499dd41a5f7631072c6fb41cfe6abb)
(br 148
(k 7 9 0x1fc4d67a3bc2ca592a1765542efe31cee9904c9e2c72ccfe5045525cbf122b38c88f926869845f96653cf477859d43f91f5391f2cd2616453a442cd27350f153ad67a05b5983bc0d7e9d0c79da3e2d49143e06a70fe4186763a4e4a8d)
(k 7 11 0x5ac642d54efd21e8589f8fc941de1a232bb2331fa28bf2ec5da764a1769511fa287daed2b211238f97e255762fc24d063b9153b25a6a643f8929fa23d1bb1921a3a354e5d8bf1fc4ca92a73b93718e51c7731d1aa715a4a96908f7da5532bb8f91f1f6bb2168111f63a352735)))
(br 126
(k 6 9 0x1232ec5dab4aa8c7538c742d263c4bf8f89d9422b54781a66a70839286740d7f0ba0a344f89f48e6a224a715599899c0c8fd169a9d5f92f14e8d0ef0b599412b49a85f94e9da092d7699)
(br 134
(br 90
(k 6 7 0x126611dc8589b391259fa6626741a294d14f4534c444cd3a5049b24a778f9392671f26711169a1c0d4e0e3191418bccc8cc2c348932bb0348ca5668d)
(k 7 12 0x4466a424eac70939aaec212b310b41afd1a13e4648a99a28879545d97f111762cd222ecaa4b85525e432903dc0c819545f97681a465225c5509340e529190a135513e1765fc7e820e253c7e23453a885afc554a13a8c709181afd1a26e81a3583294442ec8f8a9a3afc8243c83152bb2ad064a9d))
(k 6 9 0x788f148cf43b89348a74a28ba13130c3d694241e68a2086124d06999d53b1113a27c8887123e0644a1e164ed0326a84c454e4cc9312681a22a7246a0c7d8e8d))))))))

set_option maxHeartbeats 0 in
theorem group13 : ClosedState 218 (0x300100000000000000000000000000, 0x20000000000000000000000920ffeb2400000000000000000000000) :=
(br 95
(br 78
(br 142
(k 6 11 0x870bb49deafd14b0920e1c5ea212715788393e8323c8724e5b0632cf229193ef508f20cbaaf328ef1165d26e55c8d4315)
(k 7 11 0xbb9bd745a507414247b8f7328439075d5a8b7a1e131113749eab2912949d0617e6e0f583a0caa8bf37a8c34a0823c875dcdc57a068398bf428ebb5787d11ebb5087b966a510e4f90240c9630df4819377ac8e5225f230b5988ab5353d91d1c21d7648c59a14a521d3e262f741c5cebb270af38ad4a682ecc543ae99507551317ba4e51c5f3bc8343c3e2315))
(br 90
(k 7 11 0x3aa533d3f47a9298a8f526e87a699441c938f79498ce210e50aee6e1eaa514a1193ea7dee3d60f1b0c64394b3741a3c91a0614d032488c917392ee6e50d354cc14b55579ea88c1caac9c22dea9d9769ccdc505ea88d1d070d)
(k 7 11 0x41c344d51d6290f7ac244289aa3d8a10a6310a8352c5494a12bb07d478af46c41d5e8f8e9073dc8f88357a07378693d424a6c540e3392255f1d6288895626af709f41d34ca7d07da8c3427e2b1d086d1d0fa8a35eaa91524791d47d0311eaf628a3a3af54684de6a24c343190e4fa3d0afd)))
(br 87
(br 90
(k 7 11 0x13d2269bbf51f1fa51ca324e1b0722aef0878f94b839de226559f5369f10d22e8651e26435138b91577846d4645dfb3926a06122e6b3986c648a9564ce1b4b8388ac6d2922a8ba53331ea40dfa45e1a2752f2e69dcd62b470a38a177d362a45dfa51d1786ce66e830176635d2622ae233d7a92f26e11f374eca62b0f)
(k 6 9 0x9d1377ac3c21e18e6f154e9fa0c637cddeaa112a1270720eef11583a0d3aab10911ea98e89cc5c5362af78c83ed351d1353ec248ba1e1ec8f21d078eaa4a0bf556c5))
(k 7 11 0x2762af72ac4f91508352aa44553e9d83849a2283285ef192128e84a62250bde2a2a40c231a86834fa75eb0f1ea2acb513a508fd5583f13a535ea7ecc47e9556a8f8390d3f4b523221b3f26d6a872324dd4208741c1c438871dcdd6a8f7b88f126879424fa7426e7d47ad4878ab13a8f56c75debb)))

set_option maxHeartbeats 0 in
theorem group14 : ClosedState 218 (0x8100112000000000000000000000000, 0x20000000000000000000000002ffea0000000000000000000000000) :=
(br 126
(br 99
(k 7 12 0xff0a342935a5c5c4d4ed838ad2354e4bc9a92f8a95b1263fd250b5f25a3b65f4b5988bcd445d0b2d1672f41c6c2b50a4693e042cd542b34562efb26a8d821546ad8a851a148da844544713f4b8f8a720e36ad7c9394b4f910b158bcec20c47d468722a1ccea990ca44e2a3aa2d5a0eb551133e88f986b335468509464fbed071c459d6c7f9f683a0cab932518a29b4998f9fe4fc4c2769358bbd0b23)
(br 93
(k 6 9 0x25cc23fd22a1075508631d5223fc4d53b5086d4cc8dea7d091d4d021234fcee367f9194b4914cb141f7150917ca471322a44df244e4745408fb0993e8fb1f3135097c4ed5e838d89cc4dfe85)
(k 7 11 0x46c8dd144bbd4a28ed2ccf99a91b5162aad043a2e551b52e0d23ea7d5a3fc8ba771b48b143e4972768bbec8a9f3454089cc4dfe4d51526af941cb321656e2ebf1158bbec90a5a49cb35c4c622afb8b9079da0e36852468c877277070774295b131f61de2611f9dc552356d150244c89a0485a361a3e42644fcecbf0722e91bec4688ac5d0abf08d8ba9e36a3)))
(br 138
(br 99
(k 6 9 0x632249313720cc60ee41abcfe9142bb4226a34281d4da831029f2656e0da993fab41234f7691329efb123a28ed98c7c4fa456e0ef1f14336a9c1b56256becfe95)
(br 81
(br 74
(k 6 9 0x4f94f1b3d41fcf2ad0c609f29cc69dc1e361fc4fa4652ed12e428b79f8a73784bc6e3e1daa6bec8dc7cfe6d)
(k 7 12 0x17f3d1fc589125f889a8ab12247aa84bf318feed12344446d23489365a15e5f8451e34d5b43190f372fa268906385a2e9136b148d92229a2155b35afc7da26116c51fd0b9b9dcda1134887f369dc119a1c2e6ebf86a94515297d877429161f29490e858c86923f450cb3522c4f8ee2773746e6a856287724c8b29c26a8562a7e160931950b9bbecfead))
(br 93
(k 6 9 0x6f25e25cde91508911063d49b906915098d0aed21654c9ba533f14f2f08d98cf22dd229f76a54578914f8990e63693285a454ec5)
(k 7 11 0x43452c8c4b830974974490b48834a044cbc428ab71fd3e29d1742d327905e5169a6d568992b456c5c22c7e0ae39a2cba1f62b9fd321fcf66d07f8b8633d8b2c34f914b41c5cba91528195da911ea0812694332a45da632424b90b48b145f8655987aa64ee2fcf11e28dd242fe167ccdc9a24c7aa64be1226515af1419fd0aaf))))
(br 134
(k 6 9 0x2169e92951a9412e51c5d1a1d55a13244954224ab1725ca352bc43a91f9aa4210689abc5d9d68a0f729112a321651c8422eaf2a8daf11f279d154a91)
(br 122
(k 7 10 0x59bb51f48c6390b9e9db2920641e368988da8e460b346b1e2e1294ee37070bb518a13155f1318a2fc8dc1d1351c8c262a35f82851ac75989ab1e271742cb43ea7a29d1a0ff7d7f93d91859a1451a76545f74d8b87d0fe3ea9445a3645d8e13f1307a378fea751a36520a34fc1c3153f13063d3c63acd1a3144ed468d89c5e5af1)
(br 118
(br 144
(k 7 9 0x28c63a3431546ad04fc6cff5d85b931c2c0d8e951064b8a32358a1e7312844b662a34a9b46387b226975d82274d7fb155e0e66d03ac4d038da5d4e1ec3ab1d669113e12e9f5d85dbec2529f8dc4c94afd461fe970c6438c79dcc55e4a4733fc49b1d6685)
(k 7 11 0x1235144ee0e859458db1457eb285cd411f7da473583ca431cfa10b28d96631907da47351038dd560e47c77a375523685cd5f224d1f059d0d0a3eabe320ef2de6313053c7e06534579de5bcc52389ca68a91166254a2ca63e1771b18e2bc553e81be36a3236bb4a98a911764ecbb9485da7caf8d91b4c42466a3ed653b63a160e2142a84faed2a27d232bcb342ca6272d))
(k 7 10 0xf928a911074466e15ead8dc842bcfaf12321ff454891713b21622859cc8d8a75dbfe422b64c6770b78cf48b90720e852ed178c91b146276bb9b857c4cb317d51afe36858885246f51c4c1774d4ee0e10a9f89c8c28d7e538af52d3b89c5de32d))))))

set_option maxHeartbeats 0 in
theorem group15 : ClosedState 218 (0x9100102000000000000000000000000, 0x20000000000000000000000002ffeb0000000000000000000000000) :=
(br 94
(br 121
(k 7 10 0x42b041c64f0721a1be5b1318242cbb22e0e30567370429bd46a708cc1c9a98aa551afc4684d4d54a27c45e1aa5669350eb1913e469135cc6f4dc35827f13714e17ea74dccc51e27212324d94553cbe1a1949e85f3089b53a165a236bf2cd4920e5f0fa3b91b5f9673722e4bc3ad35214d9768da9e6a97)
(br 127
(k 6 9 0x2523ac643a8750fe9f428bb075536429762cf43a9452367f4f89b5d8972ed2990bd423697216c1538bf11b4b94360a9d473a88c99b232fc919218dd6c55c7f85cdd3e24240a9d7735)
(br 139
(k 7 11 0x2cc50e6a86a9c60bbc468434fe9b529822848dce52e7515e518c548c62966af96ab444e4244e5246c899fca38686692e91a14a391325e46c5968b31214690a3f87f3054e5fd6c425828cbbc4852e25ca551bee6a9f)
(k 7 10 0xfe9f2464f9d451b1449d662ecea2ccc1428ad2a29f1d54b0d0a727e4627b1b86851a7c1469f91aee52f5129ab8fe48d825181fd7ea514ec13a85193250c1cc15d83bcb74b107aba4251c8c9095e41ca551bec0a149da4b62ccfe14a771f547372fd3f35))))
(br 82
(br 121
(k 6 9 0x13149c20d37aba77299ab34536762526b14d89cec1cc7f17e4dc5e9b0366c949c829cbe25d7f330ea919a91b28a1d48992a434d819212263a9129f23690afc5f91a0db4d3b9fe770d)
(br 139
(br 146
(k 6 8 0x89a7c4bb14236af4ee830d0fe16c5a4b63facd3e22640e372948b34819234d4d620c9f12989a469627d360c136a0c1b57e9127e774d)
(k 7 12 0x2bc40a8650e523bc538eb094c442d226289b2fceb193eeae9db3423498d344c52936d55062268d4fbd41fc9f9a9432ae57cc55a2762469efb097a0dea57857a0e7743a6c545f9439a84cc9127a9e5e0a89030999cd5421828313f2f1434183fa0c51a7d0b357a8a72fca1a0d1303f93f357ac6d5e20d130af41afe770d))
(br 127
(k 6 9 0x123123a5ca6324a53713794c65659ab34244b719c489ec89a2c46a06a08bf9ac6d9b251294b92944cea46c94c4d3e46ca6a4294c4d06f5)
(k 7 11 0x27eba91cc427d47290a33e890abc9da8d5a28ca3a5218257d1e5f5d2773f2760ba9157c869b15081a771b14657c868215f1524227f2f277218ae2c8a8ea6da6c341393fb36521f4c508d132339de52cdab84f95f297a890abc4c9fcadce446d2966d541fe8e608bf1fd9a7521a4a59a912b611aa37d8a3839de19b559ba7e7735))))
(br 70
(br 122
(k 6 8 0x4d4359f685adc3fd8e27e859ff3554a0c509467fce45992951e2628ca97d82656694c6dfe1e4b71fca928e169f)
(k 7 11 0x948ef20c9b9284f9a4939a885acb294b44f84fc5c8dbfe53250fe418adc5c55dff1b42d3e27c8912942a7a611fde73559894c9446e9285cd42cb358587fa3685cd525b1a7c4b65250ce54ecd0599e68513e4bbfe4a28d4710751bce5a26c5252d4facc8b848bfe9296a9c166778b85bbee5a97083bce5a53a8e6ac5))
(br 76
(k 7 12 0x9f1525183fcfe12e7f9aaa4afa389f226ff5d9f42f90d4285dca5ea3d5291764309f2d8fe5f0f555d3e998fe899a89110a5f9de48c5bd1e269f8b844e8a9a89ba269f226bb20deb29046d125d4f88da9d135dc95fe2d299cd450aec2fe7e4a60e16e5a1253fafe06b779b342bc579f44ed23178a8750931deb7578af8bc5652ad)
(k 7 11 0x2143ea849d89b27dea0b6612bd0a2dc2fc9742acd2248d171e73d0532ae6399caa8950b345d907669364b8f315e7d11796b3522c50ea3e8b70bf25d0a2165ba7ccab313627cca0899fd3eb342b045f90b4193e7990b5da84154859fc8953824d36b71034492ea7489d59a2143bd3f535224c62f150609fe16a29178a9d55b29)))))

set_option maxHeartbeats 0 in
theorem group16 : ClosedState 218 (0x28100102000000000000000000000000, 0x20000000000000000000000012ffeb0000000000000000000000000) :=
(br 118
(br 99
(br 74
(k 7 12 0x1771146421d2910e949a55a25b2948856c7ceb4f1394193f5d9152253ef5122244de1a4f2246ad2468315a48d074d2885794813e569fe2a88cdc48c7c56c8d0e2dcad3acc4455215492948581242691fa1962b31568968cb154883dcdca196f1141d073b)
(k 7 12 0x7512343ab43b90a7aa0c3d51a2a47791b48c2f9f4de2466f54a1576246ef56a8c20d521e48356a6c2248aa0ef554894c1c32c55829f20e908b307b8fcd4858c84ed523b146ef16e9b887779949da0e2a91))
(br 148
(br 72
(k 6 9 0x3be0755103aaa342dcef8aa843be2a2b45b9dea18189f2865abb14f8992a44c958f91312b1f4f8a51825290489a2a6d77a8c3f85692a5525ca12b9154b51940855166439fc29626b726e43bbccaaf)
(k 7 10 0x1ea10c9b4aaec4a8a14855a25450ab5462ec51a940cab70faef5da84db152722b4aa254ad3f85689b18d43450974a95a50c85760a58ad1d392a230a4227c4fa5d2a50aec9092a08150c55dead51a145184de72a5908a30830654f9c64e5bd160e03fab547aea9452c85329472ee8250d162620c852069d994569034ed4b550af3e8b7b18ef4ec3ed268a51a862ac1))
(br 141
(k 6 8 0x13912a49907411067f1527a8c128cfe1bd1f1227f111528bb4aa7ee26323e3d51fb881bc92a93f8a917654bd53e752324bd761373ba5c9512aad578b1c842552efd3053ebd)
(br 155
(k 7 14 0x54bbe5b110ea3b9065895a2b47550922122288f225542871523f883294b34b93e52535509d6e20c15688352bbcb59fc3fa469a07f56abe77152465e854a1e772125a2ec5db36220c72719a4f89f1b55f0b13e6698221d5eef12e7f07a3ca5a9da462a810cd8888725c1448777abc182efa2a7c5693e6689f609fc668ea9d821caa319633fde5311de3fd84d23bc9319ca1b8a462a65)
(k 7 11 0x4844f84895afd8fc1c3be46a387792743c8c50cd6e2244ad2969a51c5f524839dc543358a0a156a8cbb77c448c8ef8a89325e56abeae106af25cda15a238419452a50abc8aa3e2c4b398a269727dfa1667515f3b4891313e2b49f8f8ad2852d15b3189bf415b4d2927515a8791824a92a19a9499dc546698a77c468a81)))))
(br 136
(br 102
(k 7 11 0xc713d368613168b2f18e979fc4dd5e31537b489bd349bcf4da0c20b6953cadc408c52d8c536a1e8a2549b05ba052a6b6384aa1c309cc2652ac710e4ccdcfead0a9abce616c6d18aaf099a9adc09b714aa2a628c50a12562a62da4b6314da9740843a54a10393c90e41a658ebb)
(br 86
(k 7 9 0x1211deaa97657cb40ca83a153e2657610aef09dcb4cb3746d4654b141d90b4a9375bd062548193f375189926a65548a19533715283638254c23c976810919bd2a45d234ed06c75b84f9172ec6157a0c519533712d4a69ea2bbd4315)
(k 7 10 0x16e6d2a431d5223436a949e91aa9aabd432a365352d57b14509522544a91a790ba3e91a850c74851aa97a884a24a325a23546850ca0ca998daa58a4254548426e5f25cf24d430aab2d42a8d7a9f0992867a5352a4849ac6c2653e733e91b2058a2464d4a14bc6c3c9427314540c2425c919cc2ab2f57a04be4d49550cb57abb)))
(br 133
(k 6 10 0x28d3f237a85ec9c9f8f50a551af53f239ac2427e7793f23a68792842b4f228d42810fa2855a659ac5428cc11b44fe9e3f8a5518af286a1b989f9dab62a455eb29)
(br 99
(k 6 10 0x9525a9da0c3f9321232f96153cf67d15a4e4a913f1b46d666a4e4ad10a3f95e8358bf421c54cfcbe13626a54fe2a4162952a6fe7f11b5541844a353ef50ea535322051b28459a366acd)
(k 7 11 0x3d42c4893bc57b169b151824b53957bf428ea9969fa25afda097a13e32bf41127f418654fbd43f57e454accb419552f54fa8c27dea4c62a25dfaaf0a49fa915f95ecd9ac6c908af0a1429827d096bbca1518b757ab62a2949f28deb29)))))

set_option maxHeartbeats 0 in
theorem group17 : ClosedState 218 (0x8100102800000000000000000000000, 0x20000000000000000000000212ffeb0000000000000000000000000) :=
(br 102
(br 121
(k 7 12 0x814349a8c5a18ff3725a04b96e9612f4b88cd5fe86c5c1353e26e9f9d90d4dc7c51531166c588825d1248acca57cc6c5993211a4da153550888dfc8193b41d543fcdd4b2914221a94ccc52933450a986a5a9135911103371113dbfc98c6d8a46c258eeb4c344353799c24948a59d97b0b137034484cc444c8722f499a88bd0ca39a95130d08ba355552ca41dd065490b59cdcff25)
(br 72
(br 148
(k 6 9 0x1034b481c647796e6526681af658c39a9cef20725a5892a6e3717041d2d6e46bfc46865286ca4dc4560e99d56762c725276b1c56070b)
(k 7 12 0x11f6297747e4aff24a464998690d8b91742d1510347dff19a6a9455dfa4961a22a86cee160a71a50b171d49923606b91c5eb72543446e3f197fcd48b90b103154c91714949a06755984351b2ec54aa91b3fcf28c9d54e515374d5551174ee2a651154f438a63558191b8fc654af9))
(br 79
(k 6 9 0x50994811e49bcec8898a45e7649433d2c9b2529bcec54c6c935716e2053618b4b1e49b248b8c46762e3110997fa22c58dd147f92349492c36160ae99246bd3e636fd)
(k 7 12 0x3d54d4a484a32bd03fa957a17a6d3f5430b038a257b1b06d3f4f64d826f0da59ec9b99893152731fe7624c7f8589b1513694524a94a98d845a364351b4d90d24683c648d21a8953af4769eaa908da5c7f7c8938a87f8691b25c938ca9672750ed445523fc4dc444992988c8c4a50757a230b2469b94520f294367220e868b794c2eab3b094bfeae2a6a0be67688c6d4a25c3d552fd1fd3283))))
(br 84
(br 118
(k 7 10 0x753cc1f69a1f4f53aa2d3b13e41883289151b4419f69a26ea0c0c3d6be1b69b333a92547c2830310b81ce64b4f7994712192bcc99a42839dc3423233c2e8e2147aa0c33ae219c4650b71ad98c20c6b2254b4d1234290b7a92106791c9606759c899c951907da0a669bc85e6ff)
(br 82
(k 7 10 0xf507fa6c5616650fa929479e90b27d397abfc40d3b24b174467a45c4f48d85c94194fa46cd4aa93f117aa2b1b0ea9b9fe4894b12f3779847ceb3720e321b53711b7aa0c2dd1b41c5c90aab110daaa9114191b12c7b9bbccff0d)
(k 7 10 0x651599aa170d26aff13945ac42b232c5e361232c54142d6c92a37197fa343f47ed05358d84bbf5fe1fb4127a96cd47e99451e422144fc7dfaff4c84b6367fa65550fa2ea7c2665af388b1446cca1070d8b89cd6dfe48c7edc4869fe3fe6b474c90d26a2361b1710a3e8ff1fd1a45d151fe91bf4eb47588908fe990fe8d5542ab2146a7e22f5)))
(br 87
(k 6 8 0x1b4fd3e87ea4c314f63f6369742ac4454973687b4ed0b22b1b42a9445cf95344ed172a91b3fc354a1153dc5c9ea958a91)
(k 7 10 0x314425313d4daa50a52348185af4234bd308bd3c8316628bcec17aa3b16231b236225325e8810e25752c2d0a9f1455e907628a2af4a59093b088a366ec51028684ba4a62a366ebd8490714a56c35cfe7a13f2d27e83cd4c2bd04c6372d88b144f886ce6321311ec0d0796bb50af31320ca996293746c858f92324d9ec548191a9bc354a91))))

set_option maxHeartbeats 0 in
theorem group18 : ClosedState 218 (0x8100102000000000000000000000000, 0x20000000000000000000000212ffeb0800000000000000000000000) :=
(br 80
(br 155
(br 118
(br 93
(k 7 9 0x41d230eb1522a0a2af23c2c48891b4891608910de758a885b042055f1541848a5eaf1433b945249592cb0d48a7e0e631e6484f64a892a42f5244ea06d28c54246767b57883bcc7d122754faa442d8244519838af07549c2e2aef)
(br 84
(k 7 11 0x36a670d1256683a9e725a8aba2462a730f339a66368ac20cc62bd664853e3cc59a2a910ea9715aaf12290a7c771b2aa12315568b379a2c9d87aa1a6daa89dc855a08742d65224846d244ea1bc53c7ca5bfde67b)
(k 7 11 0x613bc90a331b42c8ad543e8f218d0a9f09da52618aab485845995de494f928f2d4841ecaf1531a4489a7644d153d8af5647d8d85793e3b9387b11f8da7d1a20f3b1edde11b0f51eda66aa0c3493927216a2a3c9448c5616c108748887554913cc1dee2249e639858f321ca74689f22a85a0ddecd)))
(br 138
(k 6 10 0x8756857ab4336aebb2d92208758ab547350c15699a3349214ebb2bcda488ad51ca4252911f416e8a0c6a74f522c1529191470b3bd5af921652854a7c0da9985aed9a0da51c2c4c90eef2a55b11)
(br 102
(k 7 12 0x16e3299053c6576bd23246ca492a665486146bcc464918686d264f392820c9f52c3429d231e7692d8bb3ccdb25a08bb3cc495692da7d7a09152c344689ca9d5991c940db3f9cbd6524a509103691de538a791a0e11a9f17a4caec4fbced25b11a919ac2c4f8b379859a7c7a5155a2a4611454fc8d26153715386d13248c8f1942d7711)
(k 7 13 0xb14a45497d6611b292227c963551636542a8a2450911aa91267cb066a2a4ea18c88c850921653a444f8633fcf30e69cc2d4ec152c343bd5a7984f9df1115b41cc721125889070c6146972aa9cef9ac2576514a5216425473a91b0b70b4f90b5dc948c92784a4214ebb7f8bb14e27ed25b28e173560af45da12468c74fc9f548a97f851ca451c24a91069c89f5eb0616f5))))
(br 145
(br 119
(k 6 9 0xcd17a2f4a5a0eed60887668cd40d1424e43c555a4941d55b15107a289b8abb58242d9b290a39c9165387510f1556a22c7)
(br 99
(k 6 11 0x9f2cd1f122a5c4c9c84fa9e768d88fcd5361d517046d068d8b9334122eaba3f357f8bb26a9c9d4a0a5a3e85dc4c5d9549ba2a15f2fd0bb4d5321668d9485696c8fa6e2e11554a7cad2ee22cd)
(br 127
(k 7 13 0x2667325c672b4a4a7d2517af5094a7d36ed059d54ea5693efd06b8ba82092a46e27576aa47697a2f4f51f29abf63e2f4a8a4219e8aed07aa435f2f4999abf626bb14b8b9323f4a92528d8988dc5c85ca56644c50e36b34b8ed0ce4d54b1713e5daf439a6493842a446746a72a2ca54ecd)
(br 148
(k 6 9 0x91122ad0ed898bd13ca79f844d0aed4fa3ebb24a13e89ab62a27d2113e9b76b0414f439f843a463e0ca8c9228d102444924468a48a6d3ecd)
(k 7 12 0x14e8396e9f1db1f0fd5d88d28276bf59a1fa26ddabb143889facda2a041d60e3b4815382ed7a40a9e5e234a922a2364a538fdb39171fb6766acc7e8fd59d9a3351515283057498b6106fdb38bb3bc953619afd2345daa54f43182668cd46952214f529c5e976957ec1d3f1b)))))
(br 140
(br 118
(k 7 12 0x1e48dbf4850614a94a0ff4a68e6342a0c4290e94ab4908949f62a79a8c2431b3fcf20fa30c6dfa45559115949f50abb2b23ccfa1e6851d61a2b2b37faa426b137f8851668aa0e5b1665ebf6360af5f4a47ebfd063f4ff4a576cd20e4190b538a510ab3135ab9358fdc45d9598f9d45992ef38d842cf53512e4d5675f0972b976753cdfe0d3754b4ab93589c565291)
(br 102
(k 7 10 0xc7048a94d63d9352953f4dca44893599853a3441e66992f63614a494cc52a46530b13d5148d17699a082cdfb514f4a2d657a55d1f9a814e9152857d1a9120d677714f3f94bfc2be6625230abe8a6392916683ad25b2264dd14c74f85a4b663cd44dd155a26aa2c1d7711)
(k 7 13 0x20ca74885f2b68324ca76082db049109157c2e2aa510e5b8c126a5290a3ac7d3610bcd9bc85d7e0e18e578674b15e5b5991b42c4f9fe304a959884bcd0b83d6d0646d130ef44e530b8aab4a08ab88523627417f8751fe15e5d1d6369511b379022cd1b7fa15f2fd087569e61fe971fefd2367f9e57656ca714599a2e7fbf48d8bb1d65227c3ca5dff2525246de627d4b85816cea977fcd582bd)))
(br 121
(k 6 8 0x88a350a2ec619aab426d2e49c9b5daf44d53f44848aed2e2a5290bb88b1e0e0d65f04096d362451a9f59b3405d91523079491329c8f92189a5c54ace36ed)
(br 118
(k 6 9 0x111514114cd8aca42bd0650c11b0766ca4bd4fc6c41e8a4543dc1e522bc2530757a0c59a0e9f8dd1c0b679408a1c55071df031512462b13948971298a902a72422a62b1315e4fc1e36bb)
(k 7 11 0x15aa3334538ad9993530f3989c34998634555e4cca34dca49d859a34d64d4991668d4db1c4b9354e54e09f7acd431eb681d64a7a4c57a05671b0286af35c1c8dacd9a3bc54c1c28acd59c6d554f85164e102c725d36cd0228aaa7938974d87977af57641c52d668397c2151b5995b2ab3b83a0c51431d065a4b735bfc4cef56c449d8612c6360b71b4a863a6d1f02aa448541c3446e6afd3bd5a2ed7af9))))))
(br 75
(br 150
(br 121
(k 6 9 0x46d4e13f135d91b2ed622271b54bb41769507f2aa649b5b87f5488da4566cd1761195d97e0e2c48f87b2ee26a33b8bb5387f599091353348d2a85f242a742c348fc6d36bd)
(br 93
(k 7 10 0xc510a26cae1b4a340af44a883a36916685720e655ebe44d9214a92226c2c52a5114f4aca4bd8d82bc4a9229f8dc1c3c8711e52a5892948877146952c441a46ff133284fc1c6293703252388919bc6c519221467910e91bfc4d02ed)
(k 7 12 0x11b3e49187d3d437a8e36ed0889f25892976abe36226b13e40c7698dbb6723e4ed12a54c8c88895314cd9a89512a634a5db1baaa0c8d859b36524693225453b35f24e4949ec94a6c9ba72a39473684095e9594c6dda9122620d1611f44d2976a54c526476aa408d94a2e9166acc76876c1d133b8cd59af6369f)))
(br 145
(br 94
(k 7 10 0xb3236a71fe9b08dbfc735387fa156629c50d2f8dacd82166c1a39d4899161823b0ca3f71e53242629fab38da7cad90228e261465523651b14fd3b83f437b150aff26e629fa815386f2228127e58bfd36bb)
(br 126
(k 5 8 0x14514b2ee26ff0a19333545c9cc4dfef5054bfe721f226d624cbfd771f)
(br 102
(k 6 9 0x62acc1d499235fea708b22b1b5988ac6d4e116b328a2352313b2a4c948c52a5da3fd322726d46bd410253a657614a4c84cda44962d153f1113622c94a6e720b7a2a7ca726d771f)
(k 7 11 0x4f4499f44dc738a91522a6da685d9371f14a6d9e91ac50a95287529454d34da20c7fa3e9b1828ad34fa2364e5fea946bd447d224f826e2a46c1a47b53bfe429510ab15d8949eb0744c52a93271668d23e176517fa6d82083a2af5afc6c4f9253d48ccdd1f9cbfd52ed))))
(br 94
(k 7 9 0xff08da15665c47b1e6722cc7fce582752727f91612a838ed44626770771950ab38da7c12142a9dfe2142f23ea34dd218d929242ed444ff89aec10a24d161221642242851373793f095189b9fc42a9c469099e89f236a7236b33acd582f3)
(k 7 14 0x429f41eca1c6c4f8f9489e7371168dc1cee4448dc1d062444192279b054e4451f4dc3445c9ebfd113e91ac521a0b157c4dfe4cc4c6a67f88599a36af47df2fd0a74ca2e3fd33605f23e41775353848aedf31b8f9331fc45a369f0d24caee22cd08148abe0ee9f1592a6e22a4ea94a463e8882a4eb3913757a0c41cb357a3e919982d91b3fc48aff535d890aec41b027ba3abc4a59b118981347754c7de6ed))))
(br 70
(br 145
(br 99
(k 7 9 0x1de83a2215b1114e88c1e76042d967251273297fbb444d3e29c9b8f913184b127225626931359cc7dfe15a3a90f310a94e60f3b76bf42225b4d841a4d5208349aa566534ed444338992144d99d3f6312948d542e8ce2d92942ce54ecd)
(br 102
(k 7 11 0x20cb314a4e491949132cc9120dfeb701796c9b99c92a325249bc0e53554885ecfc244b68dc5c244b61b549338ee72a7166419394b51b167373285118b17408b3252837f839cdc5ea122651792bfed241c49a3f1912949a2622eb37fc9522132ff13583c6dfa9f)
(k 7 10 0xef13b4a85e9bd0a1cd0ead1da8f92977a442130b9ba528da7c7a89a9ea874edda328838ca9f8d88fbf4f50ed3f4f533a9c7ea7dfea90870699093784a7c214a34fc957a2528724244cff94a7dda0bd5985ecd60f1b3fdfac1)))
(br 99
(k 6 9 0x11f1532d9a8913fd5942c34599137fbf486a0e10a5f11fa0a53072be94ace361223fd52b341de6ed1361dc935489f237071ed4e22e7fa4566cd)
(br 102
(k 6 8 0x3b488c6c2454a30445a167f20e914fca42225ea7e161230b9490b244fd8d9cc27d8244c8352848a954e2069127c88a0d66ff)
(k 7 12 0x27d0a65117569221234d799ecada36888434d75b79a170710a48a9441cae8b3a7c2dda2cc83a7c658d9070859be0e5997c27e0e0ca7f59cdc3cd0a3aa9c968529fe2283868598b320d4b0d0a52892239bb422d268dbf5fea90afa7c519594253f355e9374d43ce3ea52f61a3fdfac1))))
(br 82
(k 7 10 0x54c549e9354f6167fb3476890ab30b8690d60854c544a6161fdfecdaba4c3fa1a1cc4dc99859294d9fcad236a688594a7d9b11143868f9af94b94a2e0c12469729122810a2b3696ff898409fe5121a5749c98e6f4d45c3055166a2b29858cd3b476872336af5f19a88ca636af)
(br 102
(k 7 11 0x9914e23658d59859dd3d4fbe4328b37f85f4c88ddfcef2529b966ff7ca4caa95a1369f8d897a453344ddb2d0791a55a24cff1269a8e67f9a52a0be3fcc72272d28a55daaf10a3c9523e42bcbb769444dd0757945569a52a2369f1376292341efe1fe7e7314e93a6e3dbfc9a87b4de7a94b1d3311)
(br 118
(k 7 11 0xb721d111632d0854995a444ff4ab1c4a820ef342d665a0fb2d88aa42153e0a28549842a4d622147d5488dbf446d3731a524a6265f22a28f13838c74a4fd1e43fd1b31ebe94a1662514a87fa5421d5a42acc42881629ed22af)
(k 7 11 0x1622bdf2166ff0f60be3dc4cb37fac43bca75d85d2c55ef942bf4488a91f2913284b522f9264aa3a8f92c475428bb12a3a8752676542be5fa2c494aae93122af093102af89be62aad1fe588f32c65a889115d915244b14449b9024cd1b7ebe55ec5)))))))

set_option maxHeartbeats 0 in
theorem group19 : ClosedState 218 (0x50010a000000000000000000000000, 0x20000000000000000000000082ffea0000000000000000000000000) :=
(br 125
(br 74
(br 138
(br 87
(k 6 8 0x2c42a486534b72889d944caad27c54c174d73b218870d73b328409bc872255691044ca64e144fe83)
(k 7 11 0x215033d415e0f3b0ee4bc9c194f524e77276939fede779050489bc7665a790c589562b4ab7787aac4ad3f8ad15688bbc7f2185dac49dab49daacaa27691a23552930523e20e771954cfc81a227a9398f9291ea94d1c4c63e818a97ad7cff1b03f8dab1129a7a7e97152ab5d8b12ac49ddea941855a0426d6e6948844a453f2d))
(br 150
(k 7 10 0x46c5d4a4668359bc9f9fd522c44baa496f312735855bbcae2a48dac4fe8320e2a4af359032dcaf2b8af3fa444ba228d8428d65f25dfa9f10a3bcf246d3f368b70694793f2711990cfd2e27d3f9188d95cb74fc58a3c7ea7e0ebb)
(br 144
(k 6 12 0x46447d694b8579185725ea2551758181ecaf0323b11779119b9fe5243bd56578f9e4889fe56d318fc6c2aca99d8f58da233f1064f89127d12af)
(k 7 13 0x57c1c34883288af7fc6494a4688c0c8195e1eb294288ccd5414747aa828cd4539548a3a3ea92228faacaf66c6c57907057838f6839d8ad09a954692b8ea27e5741cec82c0e4640caf8d8af8e841e6a2465198a72ad0ad8291d3ca36750d62bc8e9e4be4ba7e3efd))))
(br 84
(br 58
(k 6 9 0x416064dd357ac6c7ac747a8f58d85d9bc7f0ff2728aef81c84b893b5260a29e3d67e9728c54237357e8a2c6c524fafd82a3a4162b1f)
(k 7 13 0x28a24106518a9b48a9225d20a20d22ad0399088cc6d2112d1e45b8f9072455e459a84753b83cb5ea13f1f48c2ed4991c0c1fce22f84fbd5071b82858c6408357dfea25c693058a9f48393e9f8ee17d37236558f90315a3e9065b2aa799de0a05fad8559ee6e41c6dea8d11548d764888917d3e2be5f41c6b222893c8304feb3468510d6454ff0507f9093ef31fa8aced0685))
(br 72
(k 7 10 0x23a8ca8c8ca0a1fd5e414cd96863053559c5378fc6c0d22cd93358cc848d91b1932919321a2937146ef26f1b2baa2a5b1f82c0c21e4e47cc612f1f2cd6e2b49398c5691f4f87d57adc5595e5689727e44994c9269fe6e52c3fb053f4b45b9273593f3fabd06206ad15a579948325a3a90356aaddf15)
(br 86
(k 7 11 0xeb4526a3a9ec4689f905514f240cf723778792bd06fd2621968a0ef81a3cea11e792068fa360ac11f22bcc19d826e6547936ef09f57a0cfa106691de9b27ceb15103144468ff6f56451d1a3b0fe9f9b88f4449ea464dced06137451ecf930491a8a2bd464dc55de85)
(k 6 9 0x7aa2a16e8fa7cea0ab819d4ada3e4b637054687f26caf42b041512aa0a8d7e8fd0632fc54454aa416364fd0596aecf310679a5d0ab1)))))
(br 129
(br 85
(k 7 11 0x908a926e360779994e9b91d3c49522415234690d5fd1b4dcac96a724b51a3f4de57c1c1059eacd221253ab055f166236b3af9fd1a2ec7708d1d4feb354cdc41c953a92225b07468c10ac3249192c6d3612b233244aab5fb1f0750f2ad4d9151d512152794b41ed073ab051a0aafd15e2a8bb96aa43e8a3989e52a1258fb043dc8d07057219316095e96c5522ef)
(br 100
(k 7 10 0x16e96146fd35c7c3f5155887ea8d5a26e9157c1c7e91a256076858da352e2bd22b30ee24a9127648c851a08d969e41bc761d576919383aa35faa71fa568915784a925469e49153bbc1fc8d7e88fd248fadc8f85f16f3390a5428b2390ab4f2236b30fa5188fce4b6077493bc8f98646ad4293308d59d7c3b92d9991f2ba5c3fd6653c8d229b)
(br 130
(k 7 11 0x25c953044b9de26e8d59aa45990a4a833bf515588305234d9e41d5369705f59a35532b097478a33e92b4dc794a84ae467954aec236fd3051e214a94a88dbf494877a6e3b19cd298b051a099a6e8b2315f91bf48da824cd1f98b04f2ad0ad478a9183275393714f237788fcc4f214656b051a0a938a6c548aea74b87f8932a52d97a356691)
(k 7 10 0x8777853cf6873baa495ac490a7223c9b9da523f5621fb553aab4609624987e9d6aa2464ab3092a465221b55494eaa701d51a935994e129c2a9d2a58816c8da6ce211f9ca56ff3d9d5522548123416ebef312726ebea78408d2a79786d11e8558aee5a97))))
(br 121
(k 6 11 0x41c8c92f324f5868ab88c847a8c926e64cee1a0a72a5673b15953827d073712e4f94e235675154bd408d53ace9e4ae4e56e6f2d82866c9c9faa6231b)
(br 119
(br 138
(k 6 8 0x28c9c255625495a292ad4ae4649d2322224e8a98cad07050ad8883a94982c7d111f34f08b7ec7646ab)
(k 7 11 0x11b072468cc8456a0a07360993058f82366ac90ad2360a2ec55893c1a0d2a192bec156542c660e131535067b15ac907b8c8470e74b8fc144595a1ed2aab95853cec8f9263a90e26c9f9ed079da343a8935895ac904590ac920d62548516c21f6a33b56c14a389529e5a0f657464a2a331d8faae46fd))
(br 141
(k 7 9 0x324ab20f0513312ebb429051dd262ed4324d3624449a3448c64ab12542b256757095d155110ac182bd4495826695225caf92e245573509cc1d56958c82555a9b1fa51522a7648a0aa54509f7e92b27d529713e2aca756b060b1f)
(k 6 10 0x48c16654c652612b1928a49c60d2cab358459834b4dc163e12e4daec9ca9a4f52b828b3aba4c29ca5a6d633c8a7608b12b5171f91bf46488d3242563f1995949129428ea4aa4e4721))))))

set_option maxHeartbeats 0 in
theorem group20 : ClosedState 218 (0x10010a000000000000000000000000, 0x20000000000000000000000086ffea0000000000000000000000000) :=
(br 138
(br 119
(br 130
(br 86
(k 7 11 0x116bb50a06471279fa124ad164cd4e24437aa422d5ea89f4fe5d14d95895c9c48c4cba0ff2b0855dd4ce63ec42dc422d632ba7cd420cda4c850a0d524885088b23a9e6d58adc96a5e285f60fe43c26571113347cda42955a8850984509b43ea15162ac304eb4d0754a9064296d4f23)
(k 7 10 0x6f2850f2b23e97916bb0fd1f67f24d0608b2bcfa830af419fc2bd069395850a2d090baa921241a4c5ba6a21844d6ea19f9134ad167d1314c89fadc84caca22149134cb5764246f25a1f562b71065191337a4c96c8e3a95))
(k 7 10 0xfb12350be44dd7626f074c857a54424635da84750bb50a65f62444cbedf2cd26e42445c8d6248d2d55895c25e2424af0ff2d7d848d1646576a10a791aac42851e5b2747d7619441d1cfefb7c8a6c0c81cdc91ac4508c2ab11d4fcda429623fbee22ad))
(br 125
(br 74
(br 63
(k 7 13 0x4b49695ecd15e4b56e54bd4a48668655bd555e4a4cd96c9c9689acb4ca64c7c98a6a2a2af29ea8cb64e15eb72a49acb44b56e55041add5e6f9b8bb3267e192b12bc60a12b716e4191937aa47daf8a94d42aadc8310615a3dcdc8e6f3267705152568996688313f0926b2d4fd1f9d8b72865bab44cb368f1111b2dd3e23b4d5696211d3aaa4b14b8f50b14295f3515e7aadc989eb114188eac44cab59317)
(k 7 11 0x25a47d3654c7409996adcaf8eb347ea0a3f5110aeaac150611f5b9b42aa155a1b59223c972124badcfd08d92e9e12e3ea916e2de2e9391f4dd2725abe3ab1096c9c1a48596a7c5492796884d7d53ae92739c7c3ea5a4247d4b5360fa9697d533f8287ea123f45bcb69e8f1229f2131f8e81b65ab727e8faa622bb))
(br 86
(br 63
(k 7 10 0x23e530f92e8f945d0255a449910a2dd11aa88ec5d921a5222ac154dac94c840b04470ba409569115664a649b3723e195f21352ea449912237a3b3b82c4c3260a26e5ae7f0545d5e09f93be449df34716f17968af414f90b6829f3371922dc8f2ac5d3f9d8b31b62283)
(k 6 9 0xa3059b896a2337a791110688aa67e6f10e21e6e1dc8789c7c11d969b56e0da3f4a2a12151141a3c3090a184859396e28c5186d43c7e264fc25a6342a3d06b1))
(k 7 9 0x146b10c924e8358c5c64841cacc93f893c6d7705147588a130481152b18e8b17c84dbe42a67b1142bd41d4998e9f250d2d4244dc444b5f29123e47e3a23c8388a65764448e89b2adf29129a2adf24b63a2ac8388a64fecd)))
(k 7 10 0xb14a47a93744cbb56be44d8b156c447c8f97a92a970ad9d9392b5629488fab5f288aac4bd761b43acac4ae5e12eb7213238faed2a26e8f13747ac4137238f8feab05d899135392308f24576b79b9bd5b051362c51725e6707f599371b2bdfa28ca705529d367f5683f9b45546c4bca8c7c915b8ad245362453145d113fcb52ac9)))
(br 130
(br 93
(br 74
(br 126
(k 6 8 0x226ff12f44c7398bbc4be268d87dcd647070e6838871ce463ec84ab645c8d4248c7f9ec8d9f7075587512d348a13a94f231537da7d2f1f)
(k 7 10 0xad1f48f894adc9b91d8c0993ccc42fc8ea2a9029e6e8fd96624bcb2c7d2e4bc5b9364a6bf1f91cb43a8fa174a8c8d5248c54c1e5b1b103569370fe93a5f03256ff14d4dc833dbbe661ec5ba5c99a5653c8c4752e1dc751ce46fb246568fb28b33a6bfc3fcab3dbbe3f09))
(br 86
(k 7 12 0x21253cdc1b45f9fa5e94c4d070a737a5e46511111b2cc407978a12b747c8e6e0f2b725a1e453cb68a1527b84c8e3f030fe47a0e2128f1fe6e1226b24737247138f9099fbec91923246060db2341c26e470378845c7dfa1ee12ff0a8c4d077e80ba8383c4de24dc45d3612ef)
(k 6 9 0x78a8441ceaa916254a063ec32656ff3bc48d137f91377897c4c9dc6c7dc8e0f5109964907117235092d22c3e91626cfb96c8c9f4bc7dfa85)))
(br 88
(br 132
(k 7 10 0x79cb49b9fe77c7448cef3ec7f9d63b1f2067d9317787e98497a3a2ce5655b29031375bbcc24ca195bfce649c28656b708f95c0c5991d1568395bfc0db3123bbe661f648dff1d8fa345bc469ecc21de8fa54998ef45a84daad)
(k 7 10 0x3fab429f2764bcc0ef1f64856d451a246ad3264f031de4b65623aff1f73d47e36a914e9592340d4f23681acc498af41cadfe2b4a792d939319fd6df62b422e7649c8dde4c4989d4584aa459453bcfb1d52b1d1f6188ff146fba794528a2591b247d853c8cfb96a360faef45ab63efd))
(br 83
(br 70
(k 6 8 0x7ac744763efd0a147e670923b1b0ad918ad8f891c75e2474999ee12ef07fcce123fca69eca8a12426ab2356c0c849274465a2447fa6af194883cd5111e284bfe66f3)
(k 7 11 0x4ccfec12a636f305f4fbf41235fc3fa46072d6489da46ef8e83a9b41df0396b244269a1de4d96bcc7fa371d9991d06f3ce072d94a549188fc26665251147cc98d88542442a6e7cc6de6277232762acc991c7c2152d91bc447d8223f3b4ccf709778368992d9239b9e44c922ab0f9489bc4469626e469b8ef1de9b3c59229e9b4655733096c8de260ca451afe25491558ef49cfd64c7e06ad))
(k 6 10 0x52d2327c46830a7c549d52b2b2561372b46c2427c7754c6c1ad5212e8516e54a345ba56562bd93030753252a0f64b646a946bbc1668d789de1821463fd66c148a360729))))
(br 122
(br 125
(k 7 9 0x1823c884a5d6e4755275222849113e6369f324899928e99a20f1b26cfd429075488dc44909fb1d4aaec79a0623a8926b511358bcb50354854a3412d9fd1d1af3848a5b24a3a0d2d04c52b2d8fc75fab1)
(k 7 12 0x334fd11f23d43373c48f8b1428a77891f7eb2450be42548d908b12edfa083a15764682375f4ba1425e2e8d58bf5920a8a362608e9ed922971d284afb24ce8d99a9c8e952bb78bfc2a28d8188dcb5522228d29a46cb61240c6487f2a25f9ba5b1301d642a19b8b196993075d8948ff2d2a49a9428524284921424326a30344c4d6670796a354ef3))
(br 126
(br 143
(br 125
(k 5 10 0x2ca995692a12b093ac7444e6a113b0cd4958b898a6a30b092be9a4c523438b64ba563ab1)
(k 7 12 0x4747ca1458a2e514ef8ea54284ad7c8b2c75df2d11a3349f4a95225ca11429b5d81cd564b9165f12e4588ea5696474ad559dd6252c4aaac8e9565da844d6728d538bb0a192be496ac6062a43aa843e55a58d3f8ea9c2868b5688e95456a2d4223a8b46ac5df2326a14f234764a0ef91d153526a4d5453aa9d5a3e492c8c898116a124e8ab191bbc0fd4222c9758bfd0ac9))
(br 93
(k 6 9 0x41d031df1d27a23e0e44ddef90ab8189aa654226c9ea855a12f1912358d452a3bcf912e99025a6aa14c8999ec8c57c755093d4cb250aff)
(k 7 11 0x15a993e446646ef0ea56855a84157633e55b03918669d4852928d4d4c98dbfc8b82aaad26ac9adc5df6246f97783aa842cc6d5092581a344c88da9e2e15aa5c5e3245d92857f889c5c3884ba541071738a16322148d10a9764bfc324ab8e89dc65f24ec55d44216ca0f6859dc650391bbc4293508334a5459446d667e4ba162e4b4a18ebee8eb1)))
(br 102
(br 93
(br 125
(k 6 9 0x509ff0904ba851f28aa688dc7e6b217fa6441e6a2928fcd63627b3181832a8cab106ad1079a90a9996be4a494d11299508a19e92d1074ad8d098fc749a841a7a9942897594b2c7d2b11)
(k 7 12 0x9513683a84f91e25084b66a7c8feab284f1898939564844aaa3274bcb494a6af183bcc8493214289143078e9f2ef1219a8ab14f272de4624c2528124a9977a85e2254236819a522f92a29489ac6e0e285de26a552548553891d5d1141a6632ff))
(k 7 11 0xa111b28566ff103469e257bbc4ae064b942424f907584c75f615250bbd271f1f24a4f94884da32ab569073e5de13d1d4f31b0994a4839f31f8dc6455a960eb2981850aac7b99bc44c92e4751a8d95623b612067b2ac92a071b9e9098f91f40cef23727081c6c7b2928199ec647e728d94c8dfea7))
(k 7 12 0x4ce124f49e907949dde6243234a51147c78abdfe23e47e46ff20e508618cbbc53523a3a3efb588ff12996bec839f72123e07923296cfddeab3d89583c24799f65146d7fbc576246a716291c244ed2d84816e5f83cdd135d8c926b2d44478a154ef313288962324919d48553c0e1aad))))))

set_option maxHeartbeats 0 in
theorem group21 : ClosedState 218 (0x1900102000000000000000000000000, 0x20000000000000000000000082ffea8000000000000000000000000) :=
(br 93
(br 94
(k 6 9 0x11f453f495cd4949317ec4c2525b509330509382865133509d44fca34ce0e60ca66b0b2121366d9f875266631d)
(br 98
(k 6 8 0x48b2419caf496272913127e89948ad8a8408ea66c1c5183eaae7657a266b0b2268a83c8ea8b0da3aa4d521cd3f1ed074552222b3d22a899f46d08b95a4a41cb789cb51305)
(k 7 10 0xaf2de9f292122166d9f88f142930939e9f64da647d8a39ce12818ac748398241cc1ac81d49183d945465a5d8985046f36cfe3a2bc99a0e1dd6151513aba4c8594b14b99d3626b78ac1424b1308953926759488ccd49fc95324a41550227c933acd61627ea115a499d49293f9aa663acd)))
(br 98
(br 87
(k 7 10 0x959f735055d5e0ebd055d5e0ec9212455f6a50cd958c93d92924ac944838c848ba573512b66c954aff064d2e2627c498fe1fd4ac92b4919d929032a448334c5657051121928994814648a9489a5ca60a4245193919266a24a5abca43e94b219a856a8c91252810fa56a962b0b)
(br 81
(k 7 9 0x25699cb415b4d96bec99c244248abed26a525699a127d8857e9333ec95c266abd08b949572166a11749cd54a0a584cd57b0b042d7e69b1884a631744c2b72d8ba4f234f894a4e6f0fa48a4ca51163c89196c8d5a41c9aa97172063314a91c9440d4a4b50334a2e5705)
(k 6 9 0x368ff40d1aa713f4b48b40ab40bf9aa67173f9164a50b81a944ec7f22cee0ea849fc3f9172749849cac48e7a918188b4ec22e4e9340d4aa9)))
(br 138
(br 82
(k 7 10 0x85a0a7f2143f91d93a4c45856a14fec110a23b092fc7dc9c338ad1131d84d5d26a3029b27459fe561fc3fab43e95afb8b8aa93e959fc41844a8d3e7d25644e52ad858123619590c49913090ab9fcee55c9151c2c9ba6a4d483244931feae93bee3aaf)
(k 6 10 0x7f22d524ad5f05051e4efb14657875a7c2e5215e7f28a424fe1432b22e4e5192b57a4e0a22c1d527499fc49850c2502a308b3294e44d2b24e8b3fabe3aad))
(br 133
(br 130
(k 7 10 0x49a943f87f99a2c56a630307f0853fab6662b606c112b3f88ba567f3e93f8e827d824a52b4754a7f5e8609fd5aaf0935e842526bd10344a94ce2354b4f8a54892b14f3d127295689bd5c3f9425ecce3aa3)
(k 7 11 0x294ab84fb044193ea53fabc4247f9593ea30bd98881ca445c86ca0a7a59659f8c1abca50a2944ed6e2dd4a1191a56f3b9fa2cb2909306aea320e609122523f92990a0d4aaf9ab3416e2b4ff3328c44abd9a2bc9aa8d7a0ff33109ab9095ea8c7d89ac5d561f735ab94d8492b1dc2ad13359fabd4b1d))
(k 7 11 0x1173312b3392b45c0c969f68e9134c5072572382a8c41d5a26a8290b075e89a9ad0320a8ec9d4aaf1325ea0a52c82a8c669452460b03918a314620b4b57c4c15a48b35fe82c0e520bd6084e626849fd9aff084b066a0fe48cd59a2142f583357ec5c14abd3f925425471d09b2463f9ed5a136ad608499425ec74ad51c1666a7)))))

set_option maxHeartbeats 0 in
theorem group22 : ClosedState 218 (0x900102000000000000000000000000, 0x20000000000000000000000092ffea8000000000000000000000000) :=
(br 102
(br 125
(br 138
(br 71
(k 6 9 0x2bc528a6995465157657c9c19546578935286321d42ed065285461d4995d89ba4f4d57c742be6f17)
(k 7 10 0x14d12ba6d4c11d33a8e9b471f2a3a1c1daa10997cadd76099abbe4abc744492717578a510ea12bc57be42ecf257c768a8117621ca15183c8bb50cd443bb55e40ca51761bcfead14d4a89524c8741abca304ac754645d5e43a850245c2249351be457bb42857610949a9496a122ca054622e28ca2a50b28157c74cb37))
(k 7 11 0x40c79a3aa323aaf091518ff93a0693044d354a4c91d16e4766eaf84c2c0ce937c95224d4a8187ca3a4691d32cdd4608390a94f91f208328c84418cb2752c755ec511952893d154608f95c86064e44c64293c755eed2128589ac25217f85190650c85197682bdff197c9210264f2af7fbe456e12142ff93a263abb))
(br 95
(br 129
(k 6 9 0x194ce195167fca45b8b70a5204cea39b8b741c8114a50cdc3a95933ca5da0ed44a2c937fcac1124095194c2e4a14252bb642f3)
(k 7 11 0x15f37768ed40c1c958ed45bfc94876a2c41a56af7fc843b60e2bdfefd02bc7352c74ff62c2448a12938849271d1faed508991128493240c74205322254af9578285db0742666284f991c542bdfe2951d051a9512810a557bfe12146a10a3528670a3a24cea340abc5095eb9ca62b0b))
(br 80
(br 93
(k 7 10 0x51a0494c1c4782dc1e52f308f90a2a0834569a3cc852dca60eed1daa2876c1d0b9483ca3c40d4e7b41dff1923a2531d838475354cc1e420a89835992ca490bb60624a28e6abd1131d84885c7442d098e837872777694485a662b37)
(k 7 11 0x2b7271378ec2479c0c4ac28e6b099bc2c8e884c744c94a848a38ec2e6e91c5442e6e4390b518ff28e4e22b0b81a4c216ff22a81ca63211ea340e46a704548e8f2ab29489217981166f1e65bada7729839072672924293bfe3210e85a0ea312928a94a1d23031075290751a0727918839fe20f274554a8b13b83a16af12221c8f79c0e6eed))
(k 7 10 0x22a8e9daaf1f2bb20e4548a9cdf3450ed83857c55f230499a9457c5617370a5426165e829aa590c2d5eff0a55794525a57c5445977073fe4f291fe518a37e822e0ea39384390b5bcac4b65291818ed0a340c65859db3720729052a4ca781bfe328d))))
(br 126
(br 93
(br 85
(k 6 10 0x11322b032571d0af4a91625f054762a12b137c8ed6084ac4c8ac768e7720a30606122c189a9cbba8e1db2d4643bc76762bc40a8a47986564b5472d247caede4560707)
(br 127
(k 6 9 0xf93054b40c60cac51c937c87ca634b89a0c44c53c7ca5c9d824ad338394d379312670741c14226857c899a160ec9)
(br 71
(k 7 10 0x12b474308f993d4c41dda0f94752b4d23b458ca848c94749e2a15e2be3e93c563afb0857ca0ec90a120d2a25ec11278a92b4ce0e8311d19eae454c1938abc7c42c9ec247c306575740c60c9e8a6f22849d0af941d9305)
(k 7 9 0x24f150950c924e76858cbe47697a8c99224e6f419f71d24ea59277d88fd5c57a6727a991f49c2d907079dc147c8ed4654222649e2aed7d81d626f9648c14548a8f7190fb98a2b1d15a3994215f1364be6a681))))
(br 87
(br 85
(k 5 7 0x834aac420c9f244fa51c40cd7074abb458839a7c84a0d2a1da38a7d52c5)
(br 127
(k 6 9 0xc910799afc24285509322feb67b042b24bf085b28912eaf70576882a0cc958a2c20e4193e48b2448afd8a116bf12a42a0d632b)
(k 7 10 0x93284c927695a0cada56bf22a8e9774eddafb16213b8cbb5421f24f922c508524c919dbb592099abc544762b172aeed7d8c545464be464893c4d157dbb68a81142107b9cec509932b2384f62e2328722e4f3b20a62882a2e8558cad06056c151d49c54b109fa1c9cade3e93bb5f68f)))
(br 96
(k 7 10 0x3e50503c9a475828791033aa852a4649f2b45087f41ccd7aa7103479fe11f479943aa0e22dfe206751273ac551f23508a5c7c45c8c81903468fe2a4ad45bfc20675508a34695a8f82851a048a8a3d86068f7d907296a308d28e83a1c8f3a846a1ca748c0d56ed)
(br 84
(k 7 9 0x7da472710a0b78fa4c3da9ceb0517e21df613328a160a206bf2470513f93beceaed2969584c667053f88fac483a46ed459311624ae0a7b0b729e7e11ab13b4ce2c4ed45c8e06ff10e839174fd464142348b3ebb42b28776a4606ab)
(br 85
(k 5 10 0xad6290958c5c11ab13e446bb48f8fe792450e28f2b83cfc48a0b03)
(k 7 10 0x13f3e429eef0529652e0a5f88ad1df6ed29a15aed15aa5a9e0a314a5a9d7b2316e13991ac4ed5088ac74ed0bd76bee8a810ed24ab11624d8b12fd86463b48e92624f2b76a8b192c68383288742bb68a1634541d158ec8d4254d030b19a907769151bd072bf1749cac6289b5691d5889ec9d3f14f4bb089320e8e942b129e8b238283fc54a3bb44555a8eac48a8ad76d15f68f))))))
(br 129
(br 96
(br 118
(br 85
(k 6 9 0x8b1128f24a29eae5b0ad3b9052b50ea324a1ec8f494ea29d4b2123e439f629c3aa1c45896de4f52910e169479566f25ac9153ea5a91)
(k 7 10 0x10ea928ca5085948ff12d4867693ca64647c3e94b2112795977254566ea10b294b3747847d1e2a15e8a94b2122aaaa4452a8e52fb2a24ac56c7e8226c488f2a79889d88937de42956e539c43cc622843cd12a32b4ca8794821cd2aca8445a945b88b5295a57a466e246a528cbb14611d234de66ad0639b93f4ec4b4cb37508f2216674b55937a451f05))
(k 7 10 0x1150bb29c252a721d4228d570b92af42350e2b51e06d19d1a5ecac5b92985bcd120da479bc5951eff09ba251ebd028bfd1e3b92d5ba55760da244ae6f1760da6f56a3c07999a569a5e95aff0ad48aad4f05))
(br 84
(br 85
(k 7 10 0x4442ed45257153e8bb9687b1dd4a42d1b051158284560a7da68990ee8b12b829f67a1e69996b143f87f0fe798f6579b84aaec514f24fcf652bccee13f3dbcc91145079a3c54f6754385dcb496c560eed)
(br 127
(k 6 8 0x508851d52b3cd7e284959e6bf92bb4798ed2f6449e4769bd7629a6d1e695a34a6ab6122953d1f495a3e9ebb47689b9ee7e91ab68b05)
(k 7 11 0xad88c5448d1556844bcc2e913090ad5dd14a2a1315a69153142dd59bbaee5b05056c462a222bf628a6bcc3da46ad1595361662c252d2124887d2443ac255b15828bf26690a726722a2a88d3eab48a93b909d41f51a484acc954291048a1d425fbcdda294529153e915126a714e7556c145255a3e94e2b4753c9f64ac4290ef307d459d57e1441f62a9287919e427550bb68a73)))
(br 93
(br 138
(k 7 9 0x94a8519047cdc5b8a147bec2848b3caad5b110ca29ca2add1e25aa7558b724c5dc8f4512298b1423cfa4b47d8887949a566f050f225679262b10f2950da917d85b5148f09194a9f2d25694bec1ed5e11e8b375089508f3ea5a3da4556ed)
(k 7 10 0x4de12089504f2ab14255c465abd0bd84844c465a225f64b592c512207b55a53130ab11d2a42c465a23c4ab24ab09555cc642ed0f64482569a5ec998ad489766e7b27a11e55a9c47cdd7a898481dc48adc44c266e650a69ec89228a69ed312266e8f0539e4913d8911dca744aae5b05))
(k 7 11 0x9ca5abd0938cf2b2457e55842cb592c50a55f89155855a94ad88c54112c5137afa96122de2a454a112d9f8738a9e55a648c91b41926962a244b4c962cc456a7a53c89a2a949b9295bc552305047ccc8a8f2fb1378aa855a094b14db2128a1633141d26856483d8eec912941d426491c8a8afaa71f47a7628444b2652fb0a395d073e90752aad22ed))))
(br 132
(br 93
(br 94
(br 155
(k 7 11 0x1352b296a549312a2547b98895608b128a9f44c14938c123e88a24ad22256e3aafa291f30546fb081102794792d41c3b9ed2a4941b8f23d95e3053e47d143b91e7f44aac83982183454f8446de491833328d1ea1)
(k 7 11 0x474ff5148e9fe830751ed4e83aac11142a24c112460a8e8e4d4a393bec10ac10fe3fcb63fe66895383f8af29e6647a264f05088a84fba38799cc890b75340888d1483933449154d4791f0893fd1c13e5b448a3a3c1d572d))
(br 86
(k 7 9 0x7dd3441cf2ab88c5496a660eaa114eab9f83acdcab28e93bee2a2768aa848894e3badeab83c744795628c34a466e52451cad332dcbe5e423d4e5bd3447e6622257cae7e11e579272b8acdcf62444890a6913347a768f9d58305)
(k 6 8 0x1fd330b7578ab4de2a23c496b33799cb485a6647d599fab65353f0eeada9b333d8144f293a4cb78ac749689522441cee754b63a4b41d4ce8ac75f622a96a543da44479569695b2b33f8ea260ac5)))
(br 96
(k 7 13 0x15650d35178aa941e67fc654e15e51cdc28e6f3585af428c2dd457ddc53e3fd1721cb795820d4a558a526822c6f3eccb371068f2ad5a7f8a85195f3d0af8baac4689ecacf3448ad27f2b3ccff378589da168f266ff2ad4f05)
(br 130
(br 86
(k 6 7 0xa7069398a72e88f1cca73dcfc1cc852169141942a513e1167f2e87f29469514e6216399a445a567d81e4ff37859751f15)
(k 7 12 0x29cb19f9b44b6563ed0b107332162aeb33f8ea244cc931fe5aaa89a9a5224b53e24cb78ec5412a489b6aa26689091254d32d08933895419b65624cb716e1edff3f8eb144293b9591d9faf47d848cf4238a742ce6489b6aa42cbd1fe1fce65f9573d95865156999741762a911629f850a3c738a9b63aa5))
(k 7 10 0x534ab0db110ab9ec5c488892842a512ab9b88597e55aa63223e7329a55c5450a77277dc744094a9e843bee2aad23a14b1d0a58e9966e4f4246b71d7f82b71d32cdcff7d8aaaa4794b45894a14a599fc7556c50ff14b0b4290b1fe85ce43cc749b8f64d4834294a215472b5f91f093b166aff26b0b24f1d7d8a5a248e8c596a5411e8985895629e556bd))))
(br 96
(br 118
(k 7 11 0x4594685c8c5348b93849e533383a1737226918af8592d83aac2890e21c8f348329a4f25442ec85abea26948850d22bb09198c7cea0ca8b0d242ccaaf0afa2a631f52891953545319b9cc5d95e96aaf292de4b45132a3d0b0525a122751f54223c94d1c5093f374287705d95a52d34ef472dd4619c3eadc2447f52929429293ecdd5e53491cdc24251a869296ca64efb)
(k 7 11 0xba98cb485850c2e52226a392993aec55a9c4a5f6559fdf21768f91c559742ad2208e49ce6bb0913290a7f3495723f453acd52382ab4106af538f91f2ab11923e657c85129a658bbec558832acba0caaf1571f56c14fea5))
(br 130
(br 155
(k 7 11 0x1129316256a0c569bc93873a28b723d2a515daa115a378ad41855266569f4144fb4550a143e9494468a1444c56e9962896adcab22434aeea1a7c4f8b6519cd2a1f51d16e55deca29cd5a7928a5169a4c61647531a9898974953b55628b4925b3132aa49892d9a8fb1756e2658a2dc1ce6a499a4b0951939755a49c47bec775cd652572d15e6d1edda91)
(k 7 10 0x2dc3ecd493bec2bd3393d4c39849bc957858492630b428ed24e732628ec2d2329127a9a8a25b531224ac745092b451274abec93a52a2ccc8a4752985a3c569113b52a254ed2255242c85a454e2164795f2b07785cfe0eab))
(br 125
(br 118
(k 7 10 0x25a55c4c429522048f5099c5169a898ab85d1c1453ccad1eb70a13a8aba869a16b3688f4b4479b522a194c9c24d6224d521452d2ac650439aa3a96a22794a8ab4b46d488428db430cab71064a50a6712236a3d4337)
(k 6 10 0x1292a644d2794be4958772de6e47e8b1123ea38991d55b142a295e6e132af0af9bd5447a3e4a881579e52dab87908150abc94d1e4f1d2520db292ac36d15f22b4a92ad458889913291132409e63ac5))
(k 7 11 0x22649e52f926e4b652ed2224a5197c89108e444771da3b378588524424d2283ca423e5610a48ca60f2d03aa7e4e28b47998690b74ace67d2443ac76173776a849f8ed9691d1232d959f215e5491d5688ea840a6778eaa49176cde16ab))))))))

set_option maxHeartbeats 0 in
theorem group23 : ClosedState 218 (0x80100102200000000000000000000000, 0x2000000000000000000000008affea8000000000000000000000000) :=
(br 126
(br 75
(br 74
(k 7 9 0x4089f4e4a225f13131a7c0eb23b4fb19155ac89b20ca22ac8fd342daf65e1d42f6a28fd6426e3e8d98251be8909a4819eb1b23f090752f4c2a9d44bf2314240c9193f1f2884d9f4d213f13247072464fc7cb705)
(br 66
(k 6 11 0x106b116250a125b3d40aa75508831065158d7c4194e9921290af447e0620f2333a122f6420eab138c64588a13192b20c8da84ea17c834cb241f64641cce84822d432327d9305)
(k 7 11 0x829270312360a8423f351e2f52a8f547cea488ed0f52aa6542cd12623703ac902071578ed921d438a36910a7819ea554cb1411e6d0ce13667479d415523348ea835087f20d3241d02bd05b15ec9828475ea752463265683c15423c48f9d446e3ec509623d1f9ebd5327d)))
(br 83
(k 7 9 0x41d92254672a6363248fc143264f7b9998c475e28994b23282c7e3619c8fa4419d42811428591a7c3d9921ecc912250993732d8c905d97c14de47d5610a1f07b35dbc64c9c414de64885508a127a99a799e4703)
(br 131
(k 7 10 0x1572b0ab959ac32499c164e8309964893508a1266611095093357c9d06b72468d838c8c284ab45c6ed220a42a0c82992b11234a87541506a1142ab3091b414c90429451608e8324d2aa193a3c12233a84ea44c64cacfa44cb647d130619aa8e95c6d561851315755992712a22375755a56469f)
(k 7 11 0x304833c42be857cb24648a695641c6441bc656236a5a7e263044953f23042cc460899a8c8d3f13ab99c578933054209547b060a6481d583053263f2722613691265924cd2312a2561248d372b08ca468f4ac7c29693608fa4081f4956097cf7135085095f190fac915f05116999055448b30c4d06b7))))
(br 120
(br 94
(k 7 13 0x1214651efb13e4788327e4fbeccf4704cbed3e2b428b1913f353383fab6625f1b4c147cdc22cc5b4850cd5f6204932655e0bf352653f070da3a8834d85542c835083ccf47f20d3209b3ac74304fe99cd502a71061b4898d27d11e754d8a2c74bd9454868f358c9131239ac1ca294f48e6a62cdd0220c7f05b2ac653297)
(br 98
(k 6 8 0x19a9f14e49a44ad11b49844b355e2bc57a266a812067a92548b244d9262bc9b24d5a5749bcf49b8af25e267d1526d4489eabc53926751a52305)
(k 7 10 0x974da84a9106217473388f9b857d360e4ba648e9222054214f0311981d1429c41ade52f523229c41c4d6f250aa3ed0b41d5e12e44bec57c1eae1070b08398e431b7acd532cd05bd165219c85cdc368f6b70ca1956e932be3a26c8994927ea126f0391ade0aad)))
(br 132
(br 130
(k 7 9 0x3ec8fb044aa7c6094d44a3c4491d4a88f9ed5ab70910939463e958e85b5ea5c08933a5ebd2d8ada682e95b4d8fa9c5491fae847abc49df699c7e3a2668923e57c758a4f448a8b1f1265390660841adcbf335689ec64318952258b3312e6086711f59449fd7b37)
(br 94
(k 7 14 0x50b048d9278190d46e3e486569741c8393e18aab135514aaa15388fc64908b69b12542b152f23093a5e6a26b2723a24e6a979086723c62a6b071479a8892158a97a2bec1131d6284f68b1942c3ec9742912c51fcce113514f448c970b118d2e853045b8c89522427c5b4ba158b454cc2c49f4b847a0489559feb219a751e50b1fc3cb152737)
(k 6 8 0x2156227a812c40dcb7509d63aad1567d9424cc499d63a216a112efb88b3448d07a28ab1194a89348a5e3e224691074f51234bee22c5)))
(br 102
(br 147
(k 6 10 0x17aa711e5382bd2f2b48d071920e11e60cac4bc7d078c92514f0b0408d2974184752599d651e4cd4e559ba848f95a15a1a4514ad34bd91d48512bd2328e92e995788e919484c69723d42fb)
(br 129
(k 5 8 0x28f2b4799c3a94d3e5234c8479852a48a9c23e2aa3c42a9e32a1)
(br 141
(k 6 10 0xc547a5ca70c24b93e52462bd54f2312b4b95e112a1318255569762bec9284bdd66a17b4747c88af32909f29c63228a7388de8a0ea970978fcd4ed0979aaf64227c3aa5c25d327cc7d2319)
(k 7 10 0xb72bcbd0ad112af41bec29d2327e4595f074c92227ea727e5551957c1d2aab0fe2558a1d495a083d532b727ec59195112218b3f4aaac62abdf647ced1353eaf632971072bca7858850d2bd24a4d52a42bb632a1))))
(br 129
(br 83
(k 7 14 0x21662894bd411f2521582a28a990bb4bd50cdc9095b86836af5364858a1bc5b315563d412b4d54bb4bd50c8c255da6284de4eed48b2412160af64a14542af61b191dab787f24e6d0f6a118a429bc2266e9187b50844a14df45548852a29386fb49b49795b9fa6e911365b86b1e49793ccd8305)
(k 7 10 0x7b509921823b5213da866e1da4cc852eb71ac7c8c1508ed414f22448c88582b043b52a48cbd3d543214ba6c58890b150d8c8f5252910bd92b0495c8486c6448a4224ebd60cdd4218a7d256671da91305561272de3e4645795b279bb060a8f))
(k 6 8 0x12907d9d63af5053936f591890aab5713654bd5f6ed073538974d9294963224f1d7daf44a8954d8954784a9229f2328f83812abd9abd52e47c0febd9abd54f05))))))

set_option maxHeartbeats 0 in
theorem group24 : ClosedState 218 (0x80100102000000000000000000000000, 0x2000000000000000000000008affea8200000000000000000000000) :=
(br 102
(br 83
(br 141
(br 75
(k 7 9 0x52446bd42f5e28c8bd296722f494d249ea0ef5aaa0c4c9e25e8bf48e9288c74789324d4d227a948e323468a9c663e911199e83b8698bafc99a529ec8c1c66a9ebc69208d59ce452e2ebf03bd5431d6e6af17a91954e3e75)
(br 51
(k 7 12 0x78bd5032b488c742872378a4c1e54255a3ca28993d8a1368730e74552a0c8890b1c4c517afd7889f5f8529fa5550a14549035f90b78a24919e23e4ada272981a44928f54764641c83d1c85a9e3d60e47d5494ce4a99090713d7ac8dfa252f12532324652c0d228d)
(k 7 14 0x990da3aca4770b327a37d6eab2718a47e3218a54a334f21694c1d1f90a66489671dc3c54b4b095246b250511a1aac449f283afc3c4c63c6162fcf16288fcf488a3f4524633871b89520c7aa063b53d2a54323103918fd316aa20675a0afede1111528324632a11ea818835ebc44c888d0d2a48aae7e731127895a1faf10a55e92988c6506af)))
(br 129
(k 7 11 0x12133867358f6f103da3452a64fe2648d33aac529320d26727e39891c64f29925556ad14a769514665246456cce60ca6aa08d919275f99c529da226c5466534b358929e409991cf6428ca524de4a678586f1cc3c9fc7c88d5299d5691)
(k 7 13 0x23b232ac8c939559fa2927a9573f12947e731791d2c35894bc6961425fc8490bc4608a53bd2c50889265e33f85abc0eebf121b9bc45e9fe172707330423abfa1c244c9095287ea4284d247e9e2f53a9118e9ec3b8952367213246964758e922ab4b88f11b092de8b846bd5fb411174284c982757a89ec74479cc1d50a52ce57af13f83dc7422499aa92114d2f6435341afd5f33)))
(br 75
(br 98
(br 141
(k 7 13 0xb2504e2a520483a6627cae266b34281d4e2a515223aa94ca2efb23b1322e102919485f1c4eab349d5c38929908a526506166812653e4d4205672948871246a92cc8527e7c9dcea1f7470aeaf075266b645df691a4e3b491230ab46bc6521e27505b59a366af511712b90aae822573d28b477da331115255aa6152559d656232a54884ac653f1f)
(k 7 10 0x11348c1274b918832442bd7f1d999ec7aa664f8772470922691c863aab083aa84aa82af8e9e21473acd4a5c76122329123284d1c49a3e2951757c764efb0af8ea3215f3f4cde223b4947c8c93f11938f5214671194988d7aa3f512233f0e2af908932228d242998939a88d88a96132b))
(br 118
(k 7 11 0xab0fe112fb9fbcca991b2b27e0fbab9d52622451579431d106284bd9f95f1909fc662617f4b9588fd348f9d42a6969391bf48f88314991d6d160932863abf08f8fc665614a2beab19171294ea285e71d7dc9c4f47ad3c2f4f59ac1e4605496693abc7424d5224d1f9ac85f628ebd47cab8bd16757a3848a563e570fd5eaae8fa4e331b)
(k 6 8 0x95afcfb133247438ec244ad7e23b454d5f7271357dc6c468755b85b91b3378859a2e4e4d5110bf529211d49159a363616e65256466369f1217d9298da442dd7e0ef0949df6294a98d9d63e93)))
(br 87
(br 125
(k 6 9 0xb3278ea244fd2b4c82ce6a2ce3b274990926b2107f938b3ab8a5256431d44c2c19ca28ba560ab946434d4191d24e226434d23b1749893a42834ab14242839c8254ef272ae3aed)
(br 95
(k 6 11 0x295130b18a09b8812264a38a951ec533cac4798a2652649d2118b1b42d3344c7424e8d99d8a498316561de660ef330ef2185a951283)
(k 7 10 0xee41a1281c2c85bb44a53e46c296122cd270b1fa28ea590bb41e427ca2957c857e36a29a54ac541c643b86712a7ea43194ddda12b33a3c4ddf213f1983a558aab0b320cfe5b844d373b8839aa9441829535abcdd66931422af4d0ef295293289858a29132925620ce28ca522564a636839289f256839aa958af1)))
(br 63
(k 6 10 0x1270e64ad1f0315b3b64e83084cdc2cca53e66f03206ed47aac339822cd162b440d1aab12619d2981a958a26417a8393a7e16f12129aa723b6921844ace42692a898f8ad29449bb51efb)
(br 69
(k 7 10 0x11d9ba4abf1235b8a1132b75f8bf0995f94b78ade529310749cd6214a52d290a2506106599d5192067abc56e132911f29f142428859a848c0c8fc9e4a8920e49cce5b9062aca93892721a95c0e6e755fc2c3f60e3588541830aac9592155d1f8dc651e5b90748503040e8a75548958ba4d50c9d7eed)
(k 7 11 0x22e156c50f955c7cee3d48591f8cbb491878bd556c5838933b4c5478508349228d47d4a9314a3e4ee2ad2983b157e44c2f63242e470705ea94ab76878a94ab62a3c7a91207388a958abf33c6c4654a14ac5788ed508f914733bb5561672b2aa95c642b4f685bc56e035a3d4ac506747a2414ac506790bb51e49cac4951921667529f224e46a94ab19ca2a4b1b94a457f03))))))
(br 96
(br 118
(br 129
(k 7 10 0x1692aa216eb291eb21126ac91a59885d448d48c941fa750ea8d4b88f91e753b9495381d52ea923e47a366eab0ce2b6524dd255089999d564dc92c7d2b15659a452e0eb49284ab53c8c8f84d9673395846acd22578714dc9bab44c64f2b4791f08d44d5d94a44508a17e94a47c98a4d1b2b5b8ad09b3b89b93a454f05)
(br 126
(k 6 8 0x284af0bd8da4e479275388d15750a3e752f52f23034a84ea46855d5ca5ac71f125b1a35222275922741167315692711f46adc5ea5e5705)
(k 7 13 0x1274742f8e30709ac160e8b0f57d9fc0e32782893bece6494fe8f054c4df64d4ad4960aaf1254d63e15f210909d6ae7ac75f6152b311d2a335839217a9c447a9f259182bc4ca0a8b1f04d60f572d8295267114aa92be8a3fa7c4d4a94ce8b2b26a92a460a9713e11d4bbd6460f39abd416e6aae8ada2c7e0aa7)))
(br 83
(br 130
(k 6 10 0x12756c0c7e9e656c6c2b6362ba9181ca41b69a869fa15e1d52f0946c94a944ba4e50af63a17b0946c8fc0de61d43aaad5b33)
(k 7 11 0x4a44da5cab8184b93447d2e752471b06d5095ef18ea945791f55a1aad0753cd4a8d91d78bd447d035588fa327511912f1d3aa852afd033c0e1640d56267030fd10b8ec9ce640ccea10fd26d1f8ea5e461cd0311d39a8446cea94a5e323d43ac743fcd47e8f328a849d66a12e758eccc1fceab289f0fe759aca5e2bd))
(br 133
(k 7 11 0x5299caf08f468b72bc7ade46128d342963a86ca414267142949cd1e3c55ebd0672bc8da7d7a8923619d567d893cac9f04995f2952c74fd0a58ebd5e27f07e917078d925474fd938f50b3469e2fd5b89bc243fbc40ab33c0d279bc947894a122735088d46c9bbc57b1d11d78bd419d032ac8192aa19190778bf51e75)
(br 143
(k 7 11 0x40c819358dc6446cee971161fa732de061fabd4ba84528ea7abec535799395e4b83a9224fa343a93e9524e57ab5fa16f2b2b6061455e857a55fa9f0de1be6aad8dc147a81bcba951598e93e8da068d8284d8fe971164ba84af0fe9382bcff058da7d7a89)
(k 6 10 0x5087324e9752bec8c81c57a46a7c46a44ad82d5c4684692ea58693305bd751a9113747ab60b0311a369273a93e09f8ea360a13e851424f9d41c53f0514a25ca127ceb1d5e87d1b4750fe46c155af1)))))
(br 87
(br 126
(br 83
(k 6 9 0x1130f95fc0c568832650a28499b59ec42a8217ab3789930b17aa088fbb49915abd8c881264bd78891474ad829931b)
(br 98
(k 7 10 0x15b93cac20e361bc5ba668395c1427c4991f075ebc44ad0620d3e1ec8bacc8cc1d22c91260f6c948afc479074aaac39864ccd135591347d7b1058e9927320e8fa7e361634707d33905324e2204711f43189655ccc8f650838da7c589054a9ce5697)
(k 7 11 0x17af11f259b244a87125413f5183c6e0a2f42f4a259bc616932829a89f20ca9106918297a106a2b2444d168dc155a07f12e63afb2428e4bc96271912e2ccc94586f25c49a0e370542842a7e41c978dc644b89383c152aed20a7a81b57e995e885afc4957f2b22e1c6aa4ac718c899cae0a8320a2a92b22f394bb250a4644c63f0523212e7382a0d2ab1)))
(br 120
(br 98
(k 6 11 0xd2a523292a435d0c92568dc15133d1354884183d45c634fcd54a4c53d6491b4a45b256449fc91829f446d9282ab42cc73958ad06739cad1e11b9aa0e854f846d0a9f085a8cad2ebd)
(k 7 12 0x13e464abc9e3aa512b03742acc93a94e210ab33faf452a0aad11b5e95a2b67aa714e1fd664ac45a0c38a7d4a2f4a68bd2429f936ca24eab92653d2c6f948910ab2115b1fe6e1567789d5d12a58e81f63b5707d4492913f89a6e52df71d529fdeb0b))
(br 132
(br 130
(k 6 11 0xb48a505d41a24fe4895508344cacda041a24db2b47562166a1c6d4f3d12218aa51277da253e1ec37942a556c7c9e93d4183696ec52f6565344ac558f7376294f3f8e8c529d5b33)
(k 7 12 0x156338fb388fb328932563248858afcfb368bf464ab86a94509193ee3aad21626f0b5f957475f612e95085accfe858caf415555a24b12946d9e95a1e4328fb1f6651664bc650a2b4693ccd40e68926683959561662ce56798cc957a25485aa47905b448f248afca5a7e85c6455d5620e24ece795ebee3ac5))
(k 7 11 0x14a0e26d33afc76b245298a17a52b142846d52844afd295ece4ce5690d10aed64c84768bf0c55f99e5614e76c155aa918a23222592324bf1932194a961a216ab06342889ca43dc858ac9768ed17e35c7c4994e15b1376d160a91))))
(br 84
(br 129
(br 83
(k 6 9 0x2c42457e4ba648693922f41535fa3cd4d7aa34489e612e753cd7e12e48c949c95b4d91bb4598ada5d362a299a6f5b52cf68d8992553714d33a349b86da69bd5b05)
(br 95
(k 7 9 0x414264a53ac2c998fd9c8fd95ac41224dd35e614d92a6c4bcc63f426d34ce9795b144baae5365e0e28b5b89ba8321045d6e6f2548cce12f251664ba962ae6f217985ba2c459053cc459d4e24352133a5e56ed)
(k 7 10 0x8d9dc891faa39e643539898fd59936b11e28c9224152114b4d2ce56c51e61d53da0897cac91918939fb2b3ce0a46d1312b82a469b3d83f60b2b1dc4ae0a91a6cceed082cadda15a8c94b82a34a144cee13395a349bc2c4952b82bb566b7)))
(br 120
(k 6 10 0x25c8290513282a35eb1b0a3a3afd097a5c7f8ebd51a20b4956ccc1328508d97e6a757e89ec6c8da35310a78d8b745c75eb0b24a499ea0ff1b3d47e95a25e5e3fa4e0ac5)
(br 75
(k 7 10 0x23e0f59fa4a7b23b1b46a9c8f9237a84251b3ac7d2ab1119499237aa3e24d1f08d9c63e2371d1672b499d60a3d4a092a47ceb1d1eb2b5883c9498da4c1d646f52371f4cb14899191b48d07789966a49d5260793d89b524ce755084acea1c63a8b46e3eed)
(k 7 11 0x8f94f0520e3b9661daa14193e085829daa15394b4ad7e167053fc9c938ed838f547c8fc64498778fc156e5248fac42848583bb43d495a15622148fa3a7576ccd7e8b2462470b3144d4be8fbb60e49c4d5ea67048d1b1d7aac44891d41ccec55f89ec151f0339331d91bd54f1b))))
(br 98
(k 7 10 0x4a6068da9caea7a9aa044f50a494b329e06c91025b8fa89122648c927e67a68f520a6d3ea9424b1b5994e46c934f8b30478da9caba3846e62f50918190b25649031eb5149424cdaa52ae568d11b529213f48f5587da37554188511b429853e106851242153e529d4428c23cd4656bd)
(k 7 9 0x11a235ea1be3aa5042acd1a3faf428e997e88d93f46e3af520640c9b2524fe7b1b7ab251a2bb0523449d427ac74468f58eca54a0ea1e61d6b68d33ccc93a0640e522428599a6c4d4f5a887ac747acd4ea09b3b87546bd65226459a14484aaa11ea759ec6d7aa7))))))

set_option maxHeartbeats 0 in
theorem group25 : ClosedState 218 (0x100102000000000000000000000000, 0x2000000000000000000000088affea8000000000000000000000000) :=
(br 121
(br 120
(br 98
(k 7 11 0x234c998a8c3f8a551a7c2966a89a16818890eea5518fb40c15b34a628d96a8e2eb709bc6e0a4a48d8a6c9606a5669050bd52c245292944c2c5e8bd4954b1751afc23293cec4de125daf66a1472744c5daf60a1568d2a49f8bd8caec23c4acde49e6a855e82f4728f13f3514e6f13eb74692b2ad1364a8e5b07)
(br 83
(k 7 11 0xa314707105969058190aad20e86a3a2351d94881c351d60a944d5273f94603fd0e6a8192d534a6cd414a9ad6cab1d86a5e6626f3111b978416b67b1024362e9b99a5d7e12f235569728c2fe6b0b075a39021d5219aaee0ebd)
(k 7 10 0x2041827f5ecd48d91221466982bd3fa942f505938aba8d1247c1c4de0650a0e20a369fd5a15b274351d528ac9374f4d32740d9ab71498da0621b37206895182faeea52b626b5152cdd7a40c8193740c6751a2426ea35e937819fd9abf1050b794a6acd032c648c9d51e4faf60ebb)))
(br 102
(br 95
(br 141
(k 6 9 0x6721a28c6785a24ab8778f89b23c989f21eeb6a38b8732168899c9aa3a4454a4d5119f90326a88d6e6226a897ca8e6ec5)
(br 129
(k 7 13 0x12b24a9b22e3a9258691f4bc9299ca0cfe521528d2443d6627ca6442465a8a522ae7a86a94296522961a750a53f8810eea551a266f0b08797a0e28439834a34893fa9446890a24e6a99bbb44c5298ba4a1299e92992c5e96253171295195707968a911e22e84a765b3fa942227f4c8338ee7f46aac949f20ce84c954a214a78e68d88a8e6ec5)
(k 5 7 0x434ed1569592907f52aad470b0a59b844cdd462ac52cdc5588ea228d9ba8d8b09)))
(k 7 11 0x46d570b0a38db1423e225d88f90888b160608f93bb485aed420a193aec9aa4e7684fe6b21143275da5df625c23e2a51f2ba5e4eed04851eab388a11029491e9793aec08d5ee230327d56c596c1c4ca4e41dda0be47c1d7647496a3e42d1f8ea12811da3b52e213275da3df6b7))
(br 96
(k 7 11 0x1378dc2c266bd17676c0d2f071ea5d83b65a82cfc4b5da26e0b1f81adc25ebd0855ecb52e14b0d508afaf43fccc99c1d568285e85e9ea7f9baac3d5f32d26e96839a7c3d53eab85852a847a84f4294a978684fcdca10ae4dce66f2ac3ba5e0b1f8d88c95717081295ea83cbc4a4f5434ab9ba5a8c876cdc1ceb2a110b39839a554615c859cd226f25c29522ab82c7e06a7)
(br 93
(k 7 10 0x5ea8462b24909534121b194143151e3155610abd10a3db163225c5e98a8193cb428505478f5464c94144a832c155a3258b2d8fadc909da123192a61a0958c96e8f11f21d6ec9119628c553aac769275ea5e5b0718a4b858bd455a3aad23ac50514aa8f8c897c666611eab62af60f09)
(k 7 10 0xb111196bb421ab33f843616778fadc8f837a623b52f1f8d8234de2352f1f86a9c225312de3e26f0b47c47c5f6a30b9bc354a12d8fac4a6a1b0b7a820a919ba8b4d1332d6292b223072573714a4460e14a892366eab13f97907539211576328b3f29690a57519bc35dabf)))))
(br 87
(br 118
(br 147
(k 7 11 0x20c3f69241ddc2b67e4fdfa81cec8988747c64c4dfa44e0621c9fcee2a8123a285766493f41a3c2a54211eb720aa13b93e5347727d821764b5073f1769c93b22a878e9dd9a2772181cdc8c8fda0a3a097b3942fd14b030a2d644fd066e2153741b060a33425d2a33506fd5ec6c4a942a793e44d2d07f4fc558232490a728514690b0410297304f91f26492f912392114d56e8ac9555120ca959ca460729)
(k 7 12 0x129446062230347864c0d7f2f16e4c61628a832af1d6693715285cfd7612fa2aec4ed6f158190b50c55cec40aa7191569782f92b579dc75fa3f427cfaa907320c7e4f850e5b414a43b9434fcd6eebb18a4d552938dc1c23d6e8d99a1314a95a64848c144854548a73291228fafadc24e425690548b160612643b24912a66497c55a371319258d3f491224089f2455627cad8da55fb1f))
(br 138
(br 139
(br 74
(k 5 8 0x14d2b40caa5204fe1028349b04144999087f56b344e51f8e88da4e0a58a6afd)
(br 65
(k 6 9 0x192c501fcf34d64ab44d63a2458a4ed264744766a53696b72ae2b50a526973b3fa942a5262b43e94d1f69642a94fec10c94292632448a058a21562fd)
(br 155
(k 7 14 0xa513b62a44c90655b98a276653fab42a49116ea3534932960b73b91ea6d2e3a3e9fd4a2dc2dd026493b529fd5a29aa515ac962bc424d5a15a6524d4ac11f228e564863a28d8a0ca672b52623c47aac52994fecd)
(k 7 10 0x25c852c43c63a3c53e215929313b3c63a1e2a5215927f0fea693e18a0ff4d52a46c62dc5699a9915a62a04909824eca7cd5e2a58e94d23a24d5af115a42bf59224cb72629ab34c527a9a98229e25cd5e2a514a62a7c475e27eb24bf5b13e32426ac93fbf50a0fe676686694d7883299cc92f9fd4a0975299cc927c3c53e3c49f26a458b49))))
(br 147
(br 148
(k 4 5 0xa52b51d15a24d4ac118a568852553ebb)
(br 142
(k 7 12 0xc146c4cacc4999a2ecc509360a9459a56cdb08c5112cd09f51aaea58485299a9911f5f14a6099b3b90cdc7ca764ed9a0a35f28b3b52d243f5021cc90a7d5a112816693b27d0520e5099a3b8a14f9454a830654788648963ab8ad51a4226b090965dd25213b89128d214f9212d72b2be909f29fa2909099a4d7e3695)
(k 7 12 0xa4cecad1062eccd9b8a578cd4a48cd19a8719a992c4aa99a60a966e2645089f5ba95e34d1769a93b419350bb9aa8484cec2569a9695a55c4fadc4aa85762b4a5609966e5445d87eaed43358d8931fc84a949d94a294ba294e68326a4d4a59f8a12de569547c144d6361b68a2aead276a56084ad45b4a04518952fc833fa3d9af9)))
(br 143
(k 7 12 0x21cc9314a50ababc4c558de1322eaee6a244ad2b8ad52a54b1a769a8ad549492a7094ed8b372064f848a6e9547adc46ca32452a57c9acdcfe21c9719b37628f54d4369235323d6ef919a176cd9a855aee4846da9aec56b358b1105bd7e8a4d53b2c65e6af5f9b89d8fac516ea528a95958b757cab16e51cdd3e4d4266ae9aadca2922c5107b1931abbf6a71d)
(k 7 11 0x498932ed45399215585dd8c95a77035b8932ec2913e9fa765f2558a1ac8da4c49b049f83d5de8abb828516569bd8c24cc59bd5c27d7649c6c12afd5884ab358a3f4b749d4c16da99ac7ea4eaf3b8e894a762957f5249595d8c9b9663c4526e6ab95d5c5289162982245767e8ab66cfe1707))))
(br 98
(br 120
(k 6 9 0x14b2f27e94a43071667e92924248acc8917aa59ac9c9095b4849cb25fa24440926bd96895902bd094d34bdba99aa515b96a466b17)
(br 126
(k 6 8 0xb132464aac4fea627e5a47e728142c8392e24d2f4f44bc7e3705049d02970972f8812a6734ac1e3e12eab0b14bc6c3c92a2ed2246d271cd394ba06b71d)
(k 7 10 0xbb2b60a1771142cb41263fcb60a88aa46495b4f6232125a0df2d82a444b60e9ea3e4d51f194ab8592727b1f23eab122245665451f9fcde0a11b93d6c399568da3f078ec248591b237197c8a52542ae0e8faec9b906ad88825636f915612aab506429388bd6e36a520ea293d8da063acd)))
(br 126
(k 7 9 0x8f2cb1d0c9478a8c1e370515a5591727b277884d52183a4ef149c2c25d563046092e4db2855935136ca1e299a8c1e1609ac6ea30727b27236a49514ac7e0abb1521ea815e841917a9a3c9fa0e8bc6d0a025ea71d5dc7c83c2d2ab1)
(br 102
(k 6 9 0x49c32ab48ea2446e3e46c47a7b459389a9848fcf6228eaec9a93f8f8aec7484cd441e566593852977215591d08549af45da0e47512991062971749c38a4c4d62e898ea95e30b)
(br 120
(k 7 12 0xa5a865b8fef517a7a81247f4669717071a5a772752c74bb0a5939760b39aaf455c089adcd6af210aa596525d52949848557ad955134b8b95b243290389074d3f917ada264ea58e84a62f1d2141131d8b9f449af5eb0b)
(br 132
(k 7 10 0x10506d52c74a8aec12a890bd4ad129f12d4a97abb2b60a2324156e93a548c9192de9613f3793a963b1f0a547e3a2af1f5586d0ba95a944f64e8fab427e3ef5049cd64ebd17a194a152852d469f8fc766f0b)
(k 7 10 0x93a945ea0b2d1ea12a5ea7c4895a9382c7c8e854a331f06fac89549c9e0abb176176f9939177a848c9c0e737568b716f2b294c944c7cb111926e43aa49b89547ade3e4dc449458f8932de529593aee0b03))))))))
(br 93
(br 91
(br 143
(k 7 10 0x3052d82c0c4b4c52b60a27cf58ec54829832906f8a896c558a1e4c126b2d4259a25a849831d12d424c18ed4dfa811153066e4550925a245458a94584c148a89f8286525ea6fd4a87ea2a20b2d3ca555a0794aab44ad033ca659a8f)
(k 7 11 0x12325c968ed316c27e9e284a7c98a469b95f959232469b9dc7ea132bb791119a88c8c4a5db5f81a3c335f227e3a22b0b0a13793f1d03b9bc96a7e2a659b8ed0c14fcb4608ff03948b7879424ae93137569155152aa11da9f1154b66e3369229296c548ad15294a9dc2469582c0d1f271114259a54dfa12382c0cfd3283063aa9bf426622cd19a56c251e12d8eb3485b15e32f))
(br 79
(k 7 12 0x3d48caf41c50aed0a91227514254a15da25a912158a18d0b304127a8cb66a8fa4446dda62a152b1517af118a3157a23e7508fa54893198abd8ec244ad1fa48ed292a1a292b18a5e8e32378860d164e2924d52a8ac745263ea8c144a8715ebb636fd)
(br 71
(br 126
(k 6 9 0x48d2f0ab2c4e225c82d1476a0b1b4a9dc589ea11d5a2725f1cd730bd4b6ab914a9052f48e8d22057aab2121ce3a2165f4aa86932b0e24a855cb6364c62b03)
(k 7 10 0x3348f88acdc8aa54ef1d41481a2a2f49551962ed106236bd9dc66a23034a89199b7b10f6d27e83122b194543a54ab1912b4deae1de4e26e49d2a77a7851ac27d3046d0a3b287d4a9567e3d5e30b0306531b768768f1949957a2224fc992466acd0672492951af481bb5564256271))
(k 6 9 0x23a55b14464fda3c6c7ec8c588311c4c52f9193144e6326297e8f3f105445235587eaac849fb234391b4a48a9093363246cab629fa5fa3c7c5e911669114858a47d057e8633f5423f5632f))))
(br 91
(br 129
(k 6 9 0x81669e2c511e4460e19a409fc60a3e6f1520a3e59a608cd30502112f93051f1f18a60ca4528976091f11f489965211f4bb051eed)
(br 81
(k 6 9 0x8ec9c66c7c0faa58a91f23a45c918a9959b37027e76a593ca409899e2f0b7a8f56689f2243d63b1552867096a7e2e8d0f23d51246b258af1)
(k 7 12 0x8abc40798aa3e8a0f232a5b1512d57e2af93b4848cb0b9b8296770b78b3425432bb53e5484ecca769dc32c7d4ac10254a58ac5c23c818a9fb1f6083fa3f1704e47f9bc5e2a424fd8fa04848692262a8f6682962a13747a531576b04629da4dd264763ecd08d10246a4d8a8ebc64e97)))
(br 95
(br 102
(k 7 11 0x47d171112a43ba958a2932b22a7576cfc25d494888eb14ed14742cce48cfe0e3c62ea30839f275a48a522af948c0c3b4769c48e93f8aa068a42de3270a9122938a89094735272f94444991525f47a491122e93adc758b1b)
(k 7 11 0x28a456369305e993171230505f3c9231d8d956c51422868a55bb48284b9d5da235560651237a9d63a1de0ac5046bd63ab18d9153f491444388236978fd26570525647d56ed81aa451864a8dea32494992f529aa58a827d7a2eb354554a9714a1e4fd64a8d8a46c268adc6d2752c563a03fc54f217a52d24a497a7193a8e16f1))
(br 131
(br 75
(br 118
(k 7 11 0x25b4f47e8f1523628e8287d55c545288aa3a493ac6d52245230a394c0d1593b04156a99f95b26a57054bd4ea3d5565ed1c122ab9ac7e3648c97d153793b340da5127e75548b328cc154d0228cb32c51e40c65e3f3f5593525483131a9cad1d0958fa7c1d44f8eeab38d1e36fd)
(k 7 9 0x30454b349383063a7554c54969ea1bcbd415822a48ca4e415fac18f854a962a93025636a97eac455813f1b8ea0afd548fd14b3910252cfd2f15ba787ed1e7e9f7883c67e8dcd48fa4ef925e8fc749fc459ac5))
(br 79
(k 7 9 0x47ced1faf11fa414fd4983abf5dac10ed47c454ed33a4dfa2532723eed60c6c4144ac564e4484697a710ca56c55da12aab1315591fa2bb43b68b2708f9c495628952f48c96717d2b1f76c6dfa3d51504295c938bb1485c9de2a3)
(k 7 10 0xde498fd76ab43b4ea49a9411aad4988fab4a576c6c2b4898fa2a49c96a2afd76c0c0a517aa133c6c3f65648c0ddacd1ea3d6162962a2345912aad608c942d157e893c5478c2c66d6d1232421592715885f1c41dcbd3891b0d27148b34509922f4c92448290b6d388bd284c9a491b236914abf5daa3)))
(k 7 11 0xab2463d62b1b18a48d158daa48ea2a6291d3163617b1b1527e83f9f54b150fd4b4bd3382b99e7e25a8d3f4bd8db152e14abd0a5ca54a3d5130b0a52fc545297a456962f65a234a514abd8db1546f112746e3a8f8f524efd85820cfe20d26ad23a11f8ea054695090947274982ea0d053c4653fa962ac1)))))))

set_option maxHeartbeats 0 in
theorem group26 : ClosedState 218 (0x2100148000000000000000000000000, 0x20000000000000000000000002ffea2000000000000000000000000) :=
(br 118
(br 85
(k 7 13 0xa19fc8bbfc599239b94558e7f1129e08d7d9674f889ff1b08bafe6209346afe461524dcfe9d2445245f1c62e59e6e8d598468e61ec8da7c44bbca60f032821fe9d244f640cf54741cc873a9337a89fbed074ac445f89159c9492907af8871666ba1cb5520778ec1c48acd6e2644760e956284ac441ae9e5996c49435cb56683bd45492e25c9ba4a9d1ad6625333839dd1b0f)
(br 89
(k 6 7 0xfb48c3c96a5c45df65051d06b969ee8d87aa488883495fe46d524b89088d40890c5d1138a757e93)
(br 91
(k 6 9 0x24f2b0652563b07106448ef4b888cb44b88d518adced071d13b41ca60f0f0566df2d8e93b12f1108d51a9228d1224e834bcb61e21e7aa229714645a2642fb)
(k 7 10 0x499de9d11183a2e276c58788524a9a956429913a49c92bbc1a51d7d8879ec969f57ea34c83ea5cbf4faec839114b88397e5751815c7f8885f95c7f9696c0eb0f287119fa0e773d81ae1ef507b41c453e22488a3c3bc677fa22831de88a5d26a9))))
(br 85
(br 98
(br 136
(k 7 10 0x13d47441d3199cdc2364b2317e918a79ecf927a8d9bc0c4e899275020672fa74ff4192341d2a4f51d24659c951b0f145a79459493f48e8e26230a367b1b12341ce226424a3a953484753a4940887a8f690d6989319985f1ecb30e753a3c251b2d)
(k 7 10 0x23b09166235f30f05263b1b23b09599137ca4c41e6e899293e6363e61ef511b48df25144a925ae925513c49b8d21664a19de28d94c0c41d2a4d420e950ee9d87c750205b1de1f1d4c9132069a9027b1065f9132fc8c349163c8813d93538acc4cca7bc66a226f1948358d35b8ec1d1b2d))
(br 93
(k 7 9 0x48cf90f65f90f4ac443fcf98897e1dd51899115460f3511d7d890cd49aca490d460e51c84cd417d327cd46267f11d849237f8f98785f27e87a5cf98981fe95889a45965af91f35125a358969a4fa3b80ef65969a51d4aca60eb7)
(k 6 9 0xf90b3475feb72068b8a35f8679791b2dc97107237fa341ee223fc7cd44fe0773d8bb111113aa4a99548930938ed5441e227cbd42fe23254683d4ea4345d81d4440e4a20ea11fe597a903a1a36529d)))
(br 91
(br 123
(k 6 10 0x23cb3296446768304fa54759489692d9ac1d32f1113041a7cd30788824e269f7cad4089a234d4fa0cb33489d9314ca0cb32d9132cd268d)
(br 93
(k 7 11 0x3e65a8f12d47a649f21e818998984c93f2983bc42228ec1cf99691d099c74f996a4495518839e48396c90c4532fb081a45f2444f94fad4839079391d4244a51db1a4f0710f94c4cd244d2610f48be5ea2d43c93744ceaad2ca3a88fa388194a562297)
(k 7 10 0x1469525a9712af112eb50a38492d424b6444b3425162449690745a129f5a81673b84828d1b2d83cd44ee0f29788598ef2cc2ce3b5b2dcec59834a24424d28d519ae1e254990950ca898e9f24750f4c84265a6921287bd4afa1f1146a8df6c5)))
(br 79
(k 7 10 0x11b4191e0ff8da357e9311291a5e4a53583951127969e22846ba8c1cfebb123284995f8f11f244c1a65b1183ad4fe0f711548226f94984297d06b546bdc2464f5f254a0e1e21444d02bb7890720e8d0839f88f0f683918f783c447a8516a32734a22117272271b9abe56a0a3358853d52d5dc3c3588d8ec24205238791d849237fc6c5da128d84946e521234c6368313242834cee6e7b7bc457ec5)
(k 7 11 0xef36c947793a3e5110779dc3c8e93b7c98188c6d8aa303bcccea7b888bed8aad0f64988da5a8341c7d9ed8a0bf3b9ec937baa477a4e438839f237cb5f67881e4eb114b82da3c42a22fb08ecb51193892cb5de971260b68f24d8a24ddebf4e9130de0df2d444befb12eef1114758a41e6abf519233ec2fc1c7da0e1bd1e41cc7271134b8fb2a3139f849d1390cd60e7f1079aa3a21f3f92bbd42bb)))))

set_option maxHeartbeats 0 in
theorem group27 : ClosedState 218 (0x2100108000000000000000000000000, 0x20000000000000000000000002ffee2000000000000000000000000) :=
(br 122
(br 88
(br 132
(k 7 12 0x1052a68f2d25ac521a41c65508fb4b52a3ec9329ca6cb45367b0d44ad43ec62947549ee7e24f059892d839131525ac9e9a7d0872b3513f95251e4e9d00f6a925d57472de1e7d8b50812dcaa5acf41ce8e51d6e2be975a94754cb60a20f6d2db4704bcfcff3d8884c527399272f8f41e8939ce5a0f52d99aa41c57e3ed1e25c7b439273e9272fad69a8d)
(br 84
(k 6 11 0x12504517e2fd56ed11a4797e3e8bf43d362f2d1311f4670fa33cfc9dae83b6873f2768a1db25a89332dc3d8b3274bdcbeb3471664489507b9fa0e33a34e65253f224faed96c3c8ea6225b514c5131b)
(br 78
(k 6 9 0x43c196962fd0a3b52e3e87c90f51819fc4365a4a4ff2ac96bb6a22624b82ea9f2576d461e544a8c0d0e8d041c3df243c5096af93e87d1da7ca272d28a76c3cbf27)
(br 90
(k 6 11 0x92cfd0d24f5d21a92d4462a4e214fa51c1f8ab5b399271882ed04920b746a5ca4c1c46be6a32d24a0a746a1ea6a2493a1ef917e87a1a46a5c94c1e5b0305d3152713db48aba8a34be4fc96be4fb1b)
(k 7 9 0x3b555324209da1435b3b6be8d3144a566988a39fc7d7cc9c599062869e1f6be16683b265e4148d2d23d478975fc0c4b8a2b253d1f74720eed93864d04648c91768e145db6919276d451a0a759bb58b0f)))))
(br 118
(br 84
(k 7 11 0x10510643cae4b63ab722e9292b1437d97f1717f37908751fe7d8d89520e572ba9c85196c744e8fb41d2a4b4fa7b87aac888889e5f69681d4d68712e73089969f61e1f6369f09bc6c2877121d670f9284ea3b0f0e6519c8879f69fa248797e2fd3f7da5c43ace420ee4191e21eab439465a8d)
(br 78
(k 6 10 0x7faac46c3dc0d43559fc20e4baed3f2704c47240e5a43c43e0f4b4c6725f10f4310f9c8714b89bcc453cbf0781d45568d)
(k 7 10 0x11f0f5190f2cd0b2d14e41c87a255621e9f42b1427c43d1aab13e85968a1aac8590a54878fe559210fb25cd32d5b85465a2253f0f6292d096a35671b24a0a72ce8f259c8ab29c494a746ace5b0f64a440d2a35b8c54f8fb174811d55612e3153f0f034c3d4620cc54fbec43d6e4dc7f3e896c3d8aab44862a9c20d0f8da7d0ac1)))
(br 100
(k 7 10 0x1228bcb46712f2fd231b03f8ea44e5aa14287d127879358dce444ea64d4a10fe31acd0a54cfb2d4882269796adc59c0d1b14125af94bc9d6abb2661ac34cf51a0ba27b1b5f87cc6cb396a35223fcf907fce49743ea28d0a69f32d5d92646c8b46c9d6aa7)
(br 91
(k 6 10 0xb525a117075ac844860e42448653079b909899524a52a0bb0521ef95aaec1cc7d2ad6a11a4fc752281848c144c60a9aa3612c5)
(br 85
(k 7 11 0x10396a3419d1ab5129968fe1352f9e4349119e94712eff12e69a8ad42e89757d6a9146a9c2a2b53f87554aec7c8fa2fcff24329103a09427cd44fe4755221e5f54420ca38897f97e828891150d517cccc908971063fe724bc6c5fac67fc0ea32946a7412d27a053a274b54e51a2d4d244d313049cbe4fa4a44b4b594c5e0641446c46120f940d029d1398ea2428f3921d3a4e52d5aa361ec5)
(k 7 9 0x4153523446e0a4e96b2713a49c22cfe4ba349c92e3e64f1b5aca41f4a13f87d5489d7c8851fc24ef938a7493a22b59e93f2862764f0713f9a9131225a93afb93c6e52bb1278285dbec889821a47d7cad43050a1fe7b488f93e8814e488a144450abb2fafe364144485da75f260cf48285d8e9461831d41437902f941d6e1ec5))))))
(br 118
(br 127
(br 129
(k 7 10 0x2b482aa4b70b14b8ad2ec568835bc859224e0aef02364a9d588829328354afc4992124cc94f4f61d49528a49a14c13484baec93b2446e0a9348a9c26543429822572108d2ac9492c1552126c13489292549a343291b0f085a288d92b242628d6095146e8b0548acc48dde48c2465546a1c4ae467d54846afcef121779f53a0fa770ef4b93a7b07d38a92485de8d60861053c3e4a82a3522ab)
(br 73
(k 6 9 0x2361abf0852a49d3d966abc644891977853846a45671909159c16771b25611aa709aa451ab3152ef918974ec2152eef29c2450ab38c846b0443a757f21)
(k 7 10 0x4953f304f71f62563b2118216ead29c9cacd2229cb12cd3a264b71ec48acd522dcc915a2654e1663b48c84c134cec4b9de7b89f17f231de97908ef459192331b12e1a5332159841976a907b90a9c4a5198788c9a48d90acc4395a59b24435194955249672b19d821d5294a0b0f0a746899548a72fcfb8bc869285)))
(br 142
(k 7 10 0x3acdd270d01d49377c8d27a2854c8d2b11152304bb1a6760bb9f895aeaa42a49da292b218883baa49d1273bd3a65112224b354982c50ef4e877cfd2354a565b0f10f4c94503cd161eb7348176b74a859d7459c64399776162c3c1770f5b9de5a41d2691)
(k 6 9 0x5da7e5a48c96a5c538a349b060b1b2864660e608b728c3051951bec15d6e53a2c4f9de919534baee5b0f25a2ec5dade1e26f234c4932de0a12553aed9241c6b1de9bc6c82cad1b03)))
(br 98
(br 142
(br 132
(k 6 8 0x1cd1b11276888b72acd227526b32764148d49b0444556222ab3d94f3ec88cde4613749aad83331764d6ba588569568d2c4918912ecb19d9a65a2c44ecf434962a30919c8c139a35275b)
(k 7 10 0x20a934a44984a9267da2bfc48cfba2a5a17e934fa442a4bb132910b73ca3227d82699d8892762228cb10deb5a46ab1a42b9315d8732ee6648c5da253a11333548771a582871334c92310291a7cad8ae99976b734a465b0f))
(br 132
(br 88
(k 7 11 0x2d51139a34568988f68196a24d5d369cd1a127b6cc4fb050b3166779d8898182246d95a6273888829b5273d2062a95224f3129323828b720e096473b2ca8bac93912b3ee8f2717d414daa943883d65052a695a0e2246d2367f110ab43cbf9892b222fb9fd1cb295b8295a1ecab3ed2ba3c8ce72d)
(br 136
(k 6 9 0x7d96a36a342b5564f53e08336a8c4f4c29f2461163f51d3d30aad1a730b5348519851a247131073717698cf53e27439a344e88d44a6259cf4274f646ccd5687)
(k 7 11 0x27aaea7c559dc5589f3dc772888b2ac78adcd32d0b5788ab156b5156c13e860a7c83a6241de25a91360aace608b9b9829f48a4c4990324cea2ba96a54d2262919233ec0c2ccf27724c9692d9192d6083cbfd66694687d0ab3b8519672b246ab818b349a356e4f44d52334cb4468f612d9da353d60a4d3f05)))
(br 127
(k 7 12 0x27c4ed3e559f64ed03599311e22c50a46d26162b381d6d061630328b3b53c65111669da22445ee08dba90b170ab29d1b1978cd45aa1e2048d7883d9742d5626d1e28d3989948c941f6a227d1124d0f166b4c0d6a40c24636936092312b46c0cb71769f07911ac19184b1828d89a4de305)
(k 7 12 0x4c95d16f2d46953096a2e0e7da7de32915a21eb341e5a40c935b88d2472d24d3f050b5a288d42a1e789220854edf27d23203ebe67688a7d6af79a91b0bb3ebc511236938288116a22d4e8d12934adc828692f85f59a640d642d6e829496b48c5d956549825b8282cc9194a3491aa305789111354688d20e229f0b3469069911a5aac5ee8720e2358212955a35e21e4f10f15596c93829f65b13))))
(br 90
(br 132
(br 88
(br 150
(k 7 11 0xacc94448e236dec7d8fbb6adca3851c93add954d4bc645b88391846cfe2213e833ecbfa6d0c9ec9c4fe22a694daa96d828b746458e23434b89712e4ad6e93cfe7a4dc34942fb21ea70d250926bf14248d268fa39cc2e83dcfc7dc8c7bc1eca828f709346a4e7dd1e9a7d)
(k 7 11 0x750f687a243d92e25c7ba68a13aa7440e9a6d1565353748e068d0bf0d63dd1cda21e8917488937a69b67a26ea3d357d469cc9f83591e3ea4d1a21c498839989bc952717e498f747399b40f7478c9f69a1ec49a5e7b0512b81afe25d3f9e89ea844be3291cec1ee3291c0e9b0d))
(k 6 8 0x6909378bdc2a5ee266695d8ab0b727cd2bb3982cceabb1767392c44608a8cdc1d6063991946cd33d5583e8ea971ecb70753e8268ea979ea7d7705))
(br 127
(br 130
(k 6 8 0x1f495206ab20e3bd07a0adc7d97e9f11b4448dc0d9223693ca41a4f73d4fa9c5fa2617f3d2467d8d83ec6e06b118216653c8c94c4de223459cf42e91a911f63693)
(k 7 10 0x468935bca4c92bf110c927eb19dc3c2ec8bab8bf07b22cd2a729a2367e839d829cf69f9666988bdc166f711a9d418b12ad4f0314143d293a83be069d648833dd1a12b41bdc77c0d621de5faec64a9c88a06b13990f3c424d0394a3420d3381b252325))
(br 137
(k 7 11 0x1f4ab46c599072ce1e435f220f2d648b343883a42c9434126ab3496241d3f053e8f921eb116e4990e2c4fb051f22cd0f25a3aec52450a5a83274bb87893a7cc925a42a349d16e428d2bb13e415e28da4d2220ebb0f98da4c9da430d19246d1a48d1b58cb4fb2911a7c88d142f94f85d90b2d6488b16e4fa0c7c8d69311b2d3e91132464cac41ca49dcd44f8bb20d63250b3429521acb35dcb50ef7)
(k 6 9 0x20ec916e0539a5930fa88bb46cb794be4649f3251061833d25ac953896a5c81a9cb725a3ea529ea7d7705))))
(br 130
(br 88
(k 7 12 0x5440fb43d45fe073436a2ffa389f87da2bfc575ff474aaa4a2a622766d5163a1f44594e7d9de6da690f11d43ade5a0a939d3498aba2a46da69f4938831ccda20c731ecb68e047bbcf67d0954187d1cc308e68b5092e6d568518bf231527b292968a93695b142fb4b46d99a1c9588f284814443bbfdf6465515f9035743d92e5517e499b67a2845fa4c28d5640cf65508f4b8f6a916e518f66da39cd1b09)
(k 7 11 0xda59bc43b8bf81881aacd240d22c11829515643d2a15155a3414d30aad5b09304608ab84855ccd2a737f8ab26e23277c0d56ad0a31feb38d93e143090e32d55a3522a722621f2d24f03489522a5e2122788971ee127f09784bbd562a2a9226f123a89cb49ec256e2dc3ec6d030c248c55cce8aa905bcde3a2a626f109a226f10b78990793a46532d04bc756e2a4ef0fab7a3c252abb))
(br 86
(k 7 11 0x29c96a8a514eab124212e5da845b91b0321566256b32329d2c50612142506694443ac0c8553bfc7890a162bb0695bbde8a2ec4fa5a64bde6b1305091a758489dc24f115690cd4348889e4f13ad157642442676772131153860c3c60a4278ceca10de5b8c13ec5ba452b2d948ff222ab12d3494214e7f55825e6e1b52afb12d4bbbd6ebb077994ee1fd569d0c0a761a46596d5425e5b4584ac6671d)
(k 7 10 0x1062f8a13aac45892b20d92107b2ac50a27a6492650a0ceaff1621d4559fe862c5531310355813d2681aacc93f8c923a998c8a8d2d031f294841a53233e57e4a5672546a442647554854c9454a1e2ad4d81a0d7e11e3f92325c25e474d4699429a8d919d61212658ccd212770f8e8ab12955a347baa62687)))))))

set_option maxHeartbeats 0 in
theorem group28 : ClosedState 218 (0x80100108002000000000000000000000, 0x20000000000000000000000022ffea2000000000000000000000000) :=
(br 129
(br 118
(br 70
(k 7 13 0x1232364c4ce21eacc9491c85312a84ccc4f2fd043d2ba89551b59895954829f646a92624ad0f928553e433cc50e1647b3e531263212627cce5ea9d11ba083da761e7c833cae46cd0a726a0a0b3a8c94a73be46910915b4e21d4c5a486120a7520a9177833ab32b1332669b2ac3c1ac934da464ac1)
(br 160
(k 6 8 0xb113d3e4f21e4779f52ead20a669254f425cf6773aaa45f921a791ba1a3e24648e3f3923ec943e4a9d26246e4695)
(k 7 12 0x98c6c0ea4ac869a98d2c26ca7608a9244c12e232a75670f2624f4794c92a6092547c536932b5486148c143ba1a4ac95b1533c98a2bf44db14951363ba7491337124cc778d44d9de611deef2324a48d059884a9053ec8d5248c98b253ab123e1fb23988a1d5652122752721929b91a764af9)))
(br 98
(br 70
(k 7 9 0x48c971e494bc498a9ab5073899de8c83996d339a652c113a7889d98a42f519a4989b246cd9594325239cc491b361f2516922321336362ccb10695a91130cc61216b053e4f21362fa0c5465f0f4e8594bf313e4cf3d)
(br 124
(k 5 7 0x3344c5fa9ec3c265fa1069966aec3367aad1199e8cd5d889cbc4c69e6726299d0e1e9d)
(k 7 11 0x56a6c95123669832919b112320cf31828c119a7794ddc3c93a19a795de323c427506569dc78cf652166a6ab43bcfa40a5c3ba549e8f23f55299829052869989d3365765889ec486460c192c3c608af30502f19494d15198bf4ad2bc2b6622ce7a6912a4c86b1de359ed2e7d828b34c6232f27a2b6125a895acc8daa32315182cc5fab1)))
(br 78
(br 124
(k 5 6 0x13d47ca2b34a893950652f5117123433056a47dfb25)
(k 7 12 0x1113248d83ac3450e1b3324b1f3b8999e9141494daccc13aa223f47ed5466c953225d932f1ea10d38d04b53a90d19b5519b254c84ce834d889431223e89b91c3448e3efd649ec16aa0bf4f53d83da1e4659ac494a3e2b2a1c3e6620c95a1f250f67529a91a1c48cc12be8ca86b394a461a21dfa0f6b348c151534bb295992991c959a5b4b1283292523be147b2825045f33cc5ea8d))
(br 102
(k 6 8 0x8da1a9c948995f8834988ca6441a354f232360489c67a2367b94a354eb31220ea99245762649121eaaa354ef9)
(br 70
(k 7 10 0x21a7e9d4608f53e672958f94883a922c124649582b594a4c4ba36338ef47d472a90584833bf443c833d8cf053d5520eaef20d6ab10ce2b44c95a790838dad5361fa84ab43f10656c6c919f267348f5232a8c1522a7)
(k 7 12 0xc9182930f6bb2c43f5927c882a1a2464a41ca52616e8912e44bbc9e926835d88324c07141d0e1a3e5fa891059ea1a915387324c14f2338a5d62b51ea23e1eddebb2c4f53e8b11546151c829631f7ea5420e3229a97778ef21260c654e589192c44249730686a7868b11de414f95391b58cf4324f95385558c7dfaad))))))
(br 153
(br 102
(br 70
(k 7 11 0x48cb747c237554888dd5506a72269583b9cd06c50aacd495d06427c85ac3e233d23610687c6ceeed22224642243394ae0e21f1141cf93889143c3ed0f8d9dcf6f5094c4de20eeed4461e132a191c94aba4655d6e274995090918a92a74a788a3f1d)
(k 7 12 0x20446ce275166450ee42483ca502243074c81d6d2a741c8da1eb388cbc1075d9233c54f354353216e62dfc3163677948a0a9ca0d3462acc485f707889a44c861949073ec555418dd24ee1069d579290a987bb5ea2649529c8d92b0eaa97da7441d2b2897ebb889ec1f74d88818afba6c451f4b82a682538754ec456627a930a79ac7e471d088a648ea758a14148d32568935a8e33513a1e53249b1636f9))
(br 78
(br 132
(k 4 4 0x91c3446a4b1121e47e462bdf71d)
(k 7 12 0x12a932be52ed03e673297dbd43b59291c947d98aaba220f99cbedeb1d21a496920ea4697654a770d50876a3a6b1dc548ee7b18af9578a2c76220f6ed06554ac42a6bb1d0974d84f62be425c76aa6a22b2ed257413e6728d7ac3c1da55b69ea3b48a3d65e1530d4945495eed22276bd4f616d2a9230d3b47694b94897a0bd51a4444a8a1225ea3d55217d8b6d1eaa78952bc93958a11064a9dcaf7dd7e3b21))
(br 90
(br 70
(k 6 10 0x1ccb129c94a624266a43d099e861539a482a424163618b2b3490d14ead3bc7c8d8fb8489fcf492d761f1114189a4644d2b7889caab2384895c16369312ba08a6cade22a2c529e1e22282cf636f5)
(k 7 12 0x10d21a9305d27b2f928a72dd0f86b244a8661dcea2ccc9126759783bc7c314baf52bcf6236a711b1747d3fd44538635dcd41f61e498959f52ac534c1487a364d50d4f65e15ac529c1cd4e41aecf64241754f3d18aad434d31121ef920a4150fae85d1f453c3d099ea1ab1))
(br 98
(k 7 11 0x5d95cf4a0a4aed474928ed4f55d82a228ec3c4687d3d52e4ad1d5482269654a6c475ea970ee8d87b047693288a5e1dac127a76aa682256933d498b051a2828924caf282a90ea46b063b210892c67a1629756820e0a9a9a49e89ebef02730771ea5d1a2bc4491abf12657d6e3b0907d2b65217444eba952b60a24d1f23e19dea3d1f61270589d751af1)
(br 118
(k 7 9 0x12a6091d1f4950ce8d54bd494abc3e95a3e48d9c88f9ea970fa5691b396091f4ac236a33d09557d044a89146c94579eb1d54c6c7d8f51f6958e8752b4a912b47d5295a084a91d5491d609dc46e8291a4c0cefb54bd51b21)
(k 7 10 0x4ad1d1e32921e0cea984ac478a9c28aaea3b1b5488d1774d1525bc761229cbb78a542a5f63c62646d261079aa84a95d9621f4489e29b07b8eaa52a2429116233aa42abc51af516221f09889098f9210b191c261a30453977090a15bbc60aad))))))
(br 141
(br 102
(br 73
(k 6 8 0xeaa70e216a34d04ea1db1948acc5f838a0c9491d76a45672323a2eea2122a776889ad41f56b193148d948bb4e63ef9)
(k 7 13 0x5d0a1929ea8d27a25e5208d94be7062549abd6b625c1dd021572ea74794692eb3a3b1420d5e11ab3242fb7abb441ee6222970f533be626106a191aec4f63aaaa827c8c551d294f4599f2779d899508f97a9291439fcf6224e44d67a3e49eaccef3b16641a7aa12520835aace7b110f941bd51aa711a5062683894a6b634e42b7419ac4df31f))
(br 118
(k 7 10 0x565432a49cbe47d0ef3e9221f49129c7c245de9292a494ef3185109d359ecaaa4a4a8fd2a58a8941abc488e243e4a1134b1224e92b392989512a912860f99cd0df69d20ea941846aa44e9522a64a9b1524e91a9159bd45065623f419c8f58e9392ae9ec755e0f54ece483aecfa0ca8cbe49195260a352293)
(br 98
(br 142
(k 6 9 0x25c9d16691cf49fd1c44e7e2ce7b11056d127513a8d908a492d477ebd47c95b52ca9a18c14a47dd6e26af13a51dfa44d822cd291135bae9763bd2e22482875a0a6d5293)
(k 7 13 0x2ed471515aa13051f24ac3e56a54a7c40aee6a25e0b5d125a393b4fc9dd5525829234c55b1771f7c854abc4b977512aea4d1e82fd08fa6cee2f2aea6c3ba64d2ad132888457ca744fd633d82fe96a0dcd122233f077d2ca615b2eabc6941a243ea5e8625d261412fa6c6959834926549773b91cf424cf24e8c13490547cc24d4485ea9d20a9a9353d642444c2b506982b069623e7aa6c499f52e8d))
(br 122
(k 6 10 0x325432a45d192fd10f7ea5420a97498b52a56224c7ec4d767d09f2fca13aa222a331263112a329588757c890ca53d8ea74899215a8b17e88927889926714b88399d5214b3ed3a2254b5aca6728d)
(k 7 10 0x90d04425625da85110f92529b499418f8b10ba9ece55eb50a94492e544a3a4c3093b5aa8e695d8418c24b9a4bb1261239dad4d257ac67a1f31924a89b263efd23e30483253232275d30889c451f4b889a7d2342448e964bad457aa56241c949515087d4bc4c50c8d762eca905d9a5fa3ead4549664b91f60a352705)))))
(br 145
(br 143
(br 132
(k 5 7 0x4ad1492a8b0d08d4a9455695758d8b49256316930512e9c8bb11b1d498fd434516869cc74e6b1)
(br 120
(k 6 9 0x14b82cf44f54582ab49ea8a25e4fa5495a728d9a992fd1f627d412c6c52f9634e54ecd29652e0a29d5a26aa766939324c3a8aa5a2c29e8a2dc8d9cd8d2b1d)
(k 7 11 0x25612b2b8ed343354f3d0c2a693d534f223b4d6089b4ecc49784f9774d9894d9ad5c58935254ce414c520a4bdc52b4f82c66b5b44c9aa4abf12a7c932a75d8b564d44a895227cf231453ab5824353a31486a66c6274692c495264c59588c8a14aec26126a778ed147c9629aa4a297133a8a2ac517af8bf1622b51a5f0ad66a9c58a560e5ec56cb649a3419a43a370e8b0f20ce8d4095b6312a92a763b39)))
(br 73
(k 7 11 0x2fca2895a0cbbb4858cac7caeea2c507d8395119e869d91d19cbbabbb49caa2416c625c894ee973d1fa3e99a20ac5978774f4d225339468cd8ebc4334d233497b153221b294688d76852495abbb428a92abb163b211622c4b491d46d6d8b09)
(k 7 11 0x1093f458ccd12b78a1e56e136f21b144842967b3087b39bf67a0f690a1f3d66a9c29cbf9eaec948fda0a720fda59a4c2425073993930462c844695af142692770cd90841a76fd58846b344893a66cf54e0be7d0befd274cd13a4659b2915a66cf576a1)))
(br 137
(br 126
(k 7 11 0x2aa244ea5c338972253a2569d89aac46b0725cf91e22d49db48c289a8aec978937c8af5888c89398dfcd224c7a92c618e89715e498738eb04b48c289a387d0bb8392e95262f926430ac6a2c514d98962224974ed92224c14c44bb25e22c4b527c5691ac125e4c6aea5a5e0b1f)
(br 120
(k 7 10 0xa13d4254917a87aa356a2cd9a9323a23a7d4b897aa2a1a5cc153815ba1d2e3af544c7c1de4a9f4ad829ea0554bca59a15a8c8955ba5c898eaec928cd19a752365212e7d2b449a3e4ad254c4f241cc133a360ac5)
(k 7 11 0x324fb1ea4e6af411263d51a2dec67d94d13a9730697291528c8fe25cf534822d9a2b4f24ea5c5a93a89a09413ee3abb1293a93244488a653e1ea7da23418e8c1126672332516d4e8f2f509d7a89d305267dc751ac516a2bc92bd55216f515d8cd0b5868c182cec4353a66a84af94890bd42d289a397f35abd8b0f)))
(br 125
(k 7 10 0x12b4a4574912d6528308ebd6b6a3acc88a62304b1153318ed0c5d88790f3a91b2962bc43166a2c44155e07b77cf622c59592b8e84ac74c58fc245d860bd44aabdda47c6723e7b6295b0ed9da7e6b0f5629da89418ad83b92b7aa34fec509dd6c7f7abb56721)
(k 7 11 0x4a932629e28927644488ced122844367af50cd1a64311b9a0c2dc3494cfa474f13f478c251221290dcc0d2617ed2e0e930f52d64219b2f4443d51a334f5a8c853a15b091eafd5889b335211525451a50642f5769090a4c748cd45fa19a8d47563909490ea46c96129321e3c50fa492143d06f509d9094784c458ab3)))))))

set_option maxHeartbeats 0 in
theorem group29 : ClosedState 218 (0x80100108000000000000000000000000, 0x20000000000000000000000022ffea2002000000000000000000000) :=
(br 93
(br 73
(br 118
(k 6 10 0x41c8dacc7792b46d6621c59a0f2307ca75fa1de7b2ce423347cbbd078dced071912346d521233393b8da0dfb0503ebf56207191d5c869238ea332f41d3abf)
(k 7 12 0x46c7b9fa122669d636bf1135aa6c5a822ea34b898b599866bc5050fa889f2b57784abc4a11129185d1b5f2b54d844d8b191fa6299af106d334a09d6220bb297cad43c907a884bbbe130541adc12e1c47d264875fa144392350a55fa3f5ea1fa8510748d0695828143059e9351073b0734ac15fa69113226b741a1c16e5f9ed063d51b07f8dc160e779f56ab1))
(br 88
(br 126
(br 145
(k 6 8 0x85284a88699d8978f8671f5431304b90c509ceb692afc2150eb312b13a5f9f45f9a60616e7520b5149d3d5083dc3c691cd0a83)
(k 7 10 0x107263530fa264d22256941d425a5074c5ea83085509eab312ba987b4c4fa41d313489d59c6c20e622a2972a27acc4d225cb3a0cb3132107314eafd0f0310e2cc9725881ce53110f1907d97a8f05c184961f712644ba1e3596641a1c1452e59c16a607d509ac2d931a5a1e5f2cc2a4871f6d20a23ea849510e9d30a0e7713))
(k 7 10 0x10d0971fd0eed0fa438e23b4878c8ed77a7411b9dc6492c0dda2744fafc8dbedea27c1da36d45069582aa4aea3a4e8874344bc155b0913d3483d96e8b21b0939887c4c38afd0e28e2566294bd40ae8b5090948d134f9095752b053e90d0d23f87b1756e2dc5b2907d869d43482b8f6950daa13ec141f52a4ea1d06b5))
(br 100
(br 78
(k 7 9 0x910752ba5d1ee075919c5f88cd94fa12f91c3c9dc6d3624aa72622152e7ca6cef81bb4504539ee06206a720c871067d93881a4e754dc341d4a6a46838194227345428630557c842a0e46754d913226851064d90f3e8574bcf95fc0d0efd)
(br 90
(k 7 12 0x14d4f45f440e3f653e91fa688329e7b310da9e93d3eca44a52aa68978d23da5c8da7cfa14f0f0f5ad89153c6e7b051034888dd6448a9c9f0f6599767b250b7439221ecfa24ef54f8714654e485034dc34398d20c643a0d3622d1b4b8349169724641a6d0a20e9f091c7c8644d16414758da5cfafd)
(k 7 9 0x12e5b875106639c8972729dc4c837ea84495fa4841dbd45992753c0c7d48bb427c9ea867226c9f09f90a65da227230e63dacc19ce615c959ccaa15c9f7a844e4683a7cfaa17ea143a87d475e223a42ce413f89ade3af17a90f1f453c0c8520640d2242c85da95)))
(br 91
(br 80
(k 7 11 0x486262fc8cf91f67f109a687590a5c86858e47352a8f155d0d3f4ea1e53f4260a831238492210723106697ea5490a4a1a6221eefd7c85046d419744b92f419d60ab52061fc9520a7d898789f25d23a690aa7b9d506f5)
(br 90
(k 6 8 0x11334c7c7bc0c9793e2d90f7a89728a47e9b091367981c143f53643dea26e06f912a7c89727c44e1a9b3a93d3d415b4d107074ab34d311)
(k 7 11 0x3d411d4dc8d2a246952a481ab49932bc44ca3a0fa9b87843936c50f14cb3466c45f64244ac444dc0e0a79132254ad1fa78a649a3f48988497e46cd34844d5a44d2acd88825a55ea2b44255a1da694aa6c0f67d82bbe069718a56891c65321523cc3d192a7132528cbbc2549154a122571977a270581841612ad0d24a4f74a90743cfb4cb36223c4910fda09f6828693ede2950ed2cb054aaa5ea83)))
(br 79
(k 6 9 0x9d7d96a2d5ee4be1e10a83ad5fb1316a0d2bf29d9a16a8512e276615ac7ca17ec8c26c414be18d2ebf9190721efb20e82c8e921f63dd4deaed)
(k 7 11 0x2447910691a9c90acc03dd1647212462a4f725878fd8291b242fb1361a56723ab846d666921e236b3829ec21a7b419672f3e6768514e0d29792f62a1b235f892994918f64852532a741ec979087b929e61e2cc8d859d4646fd12b2ce5e1514367a833daa60b03))))))
(br 89
(br 88
(br 78
(k 4 5 0x8d3f411aa93dc3c4c6a2fb)
(k 7 11 0x24d0eed20a1db2b2a88198a11a4b769561e7b9031058190aed1eec54391b3ec4b8929ec8546c3deaa923a368b71ece623282cf444c744b8da8d62888a067510e8b8838685b9ce0aa156c240f7549ee1e898972a485958a1117130f7030977a83d4be41cf5432b0834c8550aaed2a51a5448b425433b39850dee498f7aba2c49cec7bc4c04d46d6cad3b4ab031421da558187b315ea0d65522cf742cad0efd))
(br 100
(k 7 10 0x1fa3dbd43d8711a51a15f0d2447aa36521279d8fd45deb1b9ead45a8852dc4287b53a35ea0ea272f546895a1d0aa1265faf703dc0c4cab407392956068d7e87723643d439cbd4a18a725f25a8c0c50dea3dc7aa4b1b81881c96428d48845a368d24a7e916267258d8612365f56a6c4c64226cfd224f6992ca0f71b9290f1361fe871ba295b11b46d7d1990a450aed)
(br 91
(br 98
(k 7 11 0x1e90643c88becea9721289a3a44e1e424998d70f082c9438d26132b4ba347892344cf2425034bab48e89d8b643d36797ea6444d068790323a79119aaa1e5243b927259190f89a353646456c8cf640c94c3c49a071915924e130595919424a49dc4bbd5f691)
(k 6 10 0x57522c1334117a09cd095091343dea2359a1357ea855af713b8c80d67ba3552f587895a5c0bd512a92560a3425efd2a6a221e95a35830581894cecf519a3b89111aa97ac85f6ed))
(br 76
(k 7 10 0x26d53491fa7ccec829591a44e9ee1e4152625e49bf453633219dcac23b333d8a92668590bec828914b89124caf5482349724d23570f6a3a1f3b42c6c256bf0f795898bf6aa8d9184dcbc4e91a7b87824a7b24b2fa8aa446a5e5664a98bf60b03)
(k 7 11 0x831824e8c111d66a76ab2b13a22c48c6d2e474609a41c4ea0aad9e771b41b3481957908a72a24e6d3258da451b231ee106f710692c86560a79d92e91272335554e676838dc642352b608a2cadfa0a946a463705)))))
(br 125
(br 65
(k 7 10 0x324034ca5eb1b5a87cc3c44a463d52f2126a3d652f10a4cce47095bb14252f54e905082d453ef55485b652f55a84c51d54bd61e21c5492e48e3a25e7ac50f64455b15b3f4b8879883b9433391c1612b116e4142753e27b0554882aa562f58d9392bc4e53357be456d5f1916e57ca61e13ea90f62253eaf131224779d88957897263537aade42ed)
(k 7 10 0x4cb3464a741f4f55a85abd61e21c0da953a93e0e66d56c1612b10995b84eac47792aaf8d82555e912743196ec1879331de4aab499ade42ed09516f137a93a226b52469984769b3321282a3b234a88ec8626b7628c112a27d522555f1b152388953991b9989da54a991c85da9b))
(br 129
(br 77
(br 100
(k 7 10 0x2dc42abc9995e8dad420c815686746d1a2d4ae1faad29ea18af8f91b94ad4f6a703aa73433d8a19ee668f8b55143e6934b48dfa25c1d54f231062f95a57855539ee1a9d07946867102574e875254baa361867285272fd1f229a613da755a2244293a87925419ed5e12e752248fbf4578959f45712e75a8a456eed)
(k 7 11 0x9d57afc4895e95c1415afd106a982854d448d14e7c9e61e0af0f2bca95fa64958f53e4424c11835982cac829ea20cc15aca5264ac1d56b0d095ad51af57b878a32831fa82ab420b3389c3c484c12d652426220a2790f6fd42446b060b2b628c11832b11f7e887a568d60c15dab7))
(k 7 11 0x1ecef1de8319a62a324456a1ed232129782888b145aca41ed5e94c15072b0c52d5051ac778fd38afc3599e5646d4b0d27ea1b1910e21dfa86ce49490ea58fd52d7e0d2978c90d91cac48e570541ac49592258891538832c448a9d1a162334afaaa0d2b5f8af1de53a4446d621ac8354cae0aed))
(k 7 12 0x628c57ec642bc8d62c3c29b4ba38c57ea363d61eb50fd1eb1d7889cc8c9cd2d2123af108d78ca5264344194226a43a849346bf4235e2f51f211b0f449263aad5ee2d44752624d054196a4bbf425c94d2e568ca47210454855e475eb0f2522bc9382bc58ab708d7e8855790d151b295efd5a8789faad222259291257798d1a4fad54e4e4974744ce430d23a91bf53ac9)))))

set_option maxHeartbeats 0 in
theorem group30 : ClosedState 218 (0x20500108000000000000000000000000, 0x20000000000000000000000822ffea2000000000000000000000000) :=
(br 79
(br 122
(br 65
(k 6 10 0x194951e42a317455628522e439394555657a743285f3a93a42b04414a393c9725a3ca0a5f3e838cb43c8e53a162a3c5c3fc150a2251a4852750c90a362874793e3c485438b86ba996ceaa9)
(br 81
(k 6 11 0x11b9ca570f0c190a2b1f0633ead6b718211b62a148da5c1ac7111b9a97eb6a4aa65a12e608b798d3cc98548e6c73f18343909292dca98a89503f17eb64adac4891a4e98c6095e4f17)
(k 7 10 0x4e9ec4896e5492721ce35b13a5489b60d24558ab3ecdc3da548b8f6a790e3047b4da4e2ec609136322a9b2c64c57626d162a4bb3c8bb4297ea663060c56861823da6c8aa4212a7b4dd0e2e21e7b9ed0713654c5442b06a673)))
(k 7 10 0x8522e830578ba3e9518a5b891a557612e25e46bb4285ba8e3e47ca18b741a472d4dc9c4385da552212a9b2d84dd4c2458a4aa8c4dbf49188751c563e153151529b88c7415c4a9ad560fa4758a4d8fd26d2b533990f47c3e96b4aadc8f82ad1295358c520e8aa553149cbf17518b721e83d4c4a60e1567f9b856cbe6b20e609fe2f1d07e9ef53838b79b89b1fe2f3118282856cd65f8bc9d06af))
(br 85
(br 87
(br 74
(k 7 10 0x274cd3d415e0699c54456671d0399ea98d4e72504a9c1c51a2e4cc73a9c563a671315889da87158e95543d411ea98ac483a2e2061f1dad88ac3d17089146869dc1c8a912adcfcd65550f10f44a0e46d0f22d04b122a2de6f1d99a0c10d06378892b90f4c5070ef32c563a91)
(br 78
(k 7 12 0x7b41c647ec7443c87d551240df220f033bc1bcf683a986f155449eca39d84ecf6ef32d1420d360f70754bd4184653b8673e8c92774928c8c95bafcccbe0ff032862fa24819f66e1471d207537789997c999f2890359bc890df393d939338ef3d4bb532867aa63170aa3f4ca0ab195182ad54652eced0715)
(k 6 10 0x514be818f29906521ef59c83bcf64cd1606910f5879353d63aa90a93e52222ef50fd26d02244d73b878654b63b1515226e77c3c2430f2a8879568a1530f7a85d3e451d6e3a8344b1425a2ac7532cd)))
(br 122
(br 135
(k 7 13 0x2b6147419685b9f49b60a241e4896283da5cea1632d3eaa445c7b2e832dc44e63644be4b897481324fa324f916e4d3aa445c6762a221e867b54949115a387b1de668322a4b5f2714da748388753d3b8a897106915b8a8a3e27692a1c55362731b1e4456a61463a58cb552951221ec774ea221524ea24adace4212a25cf98bdec438f93c92241d535104acee0e2a67b7cd0e5a8d)
(br 143
(k 5 6 0x3e54d2368ad6c456a69993932444a4607372a651a422de2a2a42fade0695)
(k 7 11 0x57e569986b2ae2a4bf4f2fca7abe7f9dc54548a1ce448ca4998df53a7c6c2457611ba3abf3322b0307b316066fa78a7c5450ca8d3e2b3b081d3e362c51d2462b5f3fcdc518b3a39538a8b1adf1d90896d1e062a4a8a8757484a3c0c475531b20653e375f37826e2b1d3257e1232d15225aa9a7c6c2c76f8ec843e52213b49599062be9ba1c54ff17)))
(br 102
(br 59
(k 7 13 0x3a9ed1d07cc3c2ec758a2364de3b553aa647c931a08bb4e499a929b87b38943a2c3ea61145995c87a228c9ee8e4e483166464f70f9d8a1d25378ea7420e8e46e720fe8fcde3a1d4b2b161e8d0bb1be9e0bba9a665f9f92d23a9dc1c9dcfc2a65a28e773912e738791d2a6671d63e95)
(k 7 12 0xfa9924415ea60e737246878ea542e85d5488d9852146835c740e24d8d75339a466727ebb4a862843cbf6318a8aced06990874863a43cf69526c4421e7b4d94921e830969f61e41be41d61e7b4c84b62aa908ac3cf69b4e826f2d7cd14b68f91ee6f15488c5468571ed411341234fa39bc5244da7896c460f0f098a6ea64c51aa0c7d2b03))
(k 7 11 0x7b4e9062744c9d5de47c4cbbd2a1224692aef1fc0c3252a47c3dc8c9cc6dde770ef41e8a4b4c98a947152893e491bf4918a999c550e0ef91c842a49b150ad7792a9b88859c3c1465525aef4e92d54c549da920f69d3e44eb05064aa3e47d1b2372377a6cef1d))))
(br 91
(br 87
(br 65
(br 139
(k 5 8 0x1bcfe912a44d922c50f24d922ad2427aa622e9154c56534836cc56241d310ca96c563a95)
(k 7 12 0x474f72422562a414ff372664cc972709bc5666938514a61f8310fa187f50e6e23a7cca5051a435a1e4f6b1224a887a6ca910f7a89b9be629528d4c908a914d4dcde40cba952460e48483ce4f7989822b70f3f498c8488a1ec523a90b3512162549f42a63a21c439acd2137108ba6f58a542ea727b8fe910692a91d35a6266a262b3b))
(k 6 9 0x43d531323293b778692a64ec86654accc415de4aaa6a1861226062067d64a6c0f2ef4488e9a47d4898311d34a452aa3))
(br 122
(k 7 11 0x4d92ecd09720d4620d36c12c40cea366a344b61e2362e56c389bc8332494865669a445c7d2f9053890f41a354611a7122e834da44145061225f43d361b48287b8b89137d3c48c7c1f9214752d8bc3d4695095519664b8b14744b63a7f23c1e8a245c474d658cee5b0f419070553de0e83087c84aa45d0f9684d7bacd1aa9)
(br 102
(br 74
(k 6 9 0x9b09ba983ba6c873340c1bc8b86f9d9a52211b831eccea321e21c41c898ea665a5060658d373dc4bc3e222244c9fc8f06d838873de2b0f3be7683)
(k 7 11 0x1111069b10633a8c19c8351936890ca2348322b034d8671f32d234a6a2e818f922c972363e11a7120e766951a448a91511a7559828c547541aa4988f223ca996c4d91f1124e3cc0d7650c269df334583e89119d1ac50ce5d955461f47c9114bb149d87981897889d48a89d89b1521e5b969212771581915889550699))
(br 77
(k 7 11 0x5248f02dcb51128c9dc0e564851599bbc264911d481a35de3244b62b3322ea9c0d2b1f06b8b9fa25a0eec560a0c958789d9de8312b2d12ac98ac748a9159d90f81846d24325461e606958f883234c521e95968892358327)
(k 7 10 0x12e9948423e894c54659bf48f966a90c945899106a91533396c54878ba56889518a315a9ca0d1a23f157c860c3c649831518245e423062a69059912a36292a2544ccdc8abbcef2d22a455322551551c7e3a91)))))
(br 139
(k 7 13 0x25536ad0819467b6691547e3aa912d8eacc9d857598b34382b88566c3c9112d0d62a32c74f6af0854693a7a89b5691d3d56628c488f922b1d4ea0c5989b955068757b244e88396825a8d2caa49d25a64a8c4a87b2549709729c550a1ee851cc8a9f4428fa630fa7b13f96a1d525452725a7d1ee874ea0dea1bcc90854a8f54c53b4dc5497d3a23d0e13aa93da0d5eb1)
(br 145
(k 7 9 0x25a8fa6459a3a47d929b01fc4447c0d52cd11654881be5764b63a24e1072751aeca9669bc819762b498a464e13a46aa49f93abb668fd4444e8ef96c563a04eaecad93a6c0bf3ba762b1d648950ca4e4b63251696c556287)
(k 6 9 0x51abc7c8838aab48aaa443e3ab308ac755a28c328456869d2aa0d5e455372be4dc3d66c911121f19153154189d059cb61ea90956483eaa507157a859aa459bf4a19065988351c563ab1))))))

set_option maxHeartbeats 0 in
theorem group31 : ClosedState 218 (0x20100108000000000000000000000000, 0x20000000000000000000000826ffea2000000000000000000000000) :=
(br 100
(br 122
(k 7 12 0xb50fd3e6260cef11e2955193b45adc9c96a475e27eaac3e68660e2646c2563a89a98f12d4fd558911e295222b55baec11ba8a0a8b9f48d98a5223459a1428c6146c75fab108d4f881cc457bc4fd11a7ea8c4696a7eace2ef70f94f9271667f26cfd8b89f22436be45587e9fd37175a83fd0c2c47f5ac5c5ba2e6d03d1466d5ba362dc1fd6f3b45c752b15)
(br 142
(k 7 12 0x5f9631f1164d84cc76a1cec59c5d5e45562ad07758848a371582a5448e8a4a8a1156a68ef44e471f7e84ed7b15757a490f0638799672fd17f2715693a440baab4184fa2e83938508c48b94655c8441947397eabc2fd0e3d94345c4ac7c8955a6e2a9d)
(br 130
(k 6 8 0x98a6c0ba915a8b320d5aaf08bd45357e8fd3e91722b3b07d4fad55eb109f2d44fa6e4e09fc556b4d09f42bf626bb)
(k 7 10 0x1631323e8995e911b44d850d0659c5d5f3d1f24d917043be6768b9fd5ead0aa7c88b93f274893b05fa1e7646556f905893e833fc5d5e17ef92627caac2ae272305f95e57989277cc5d369d041bdc2a88534c541a62b275784e512b511f44cd6264549f828e7f150834fbde762ec55cfc7bbbc7b9769f5083ed954528a4e5371508d215462acfa2ed33358fc4e46fd))))
(br 124
(br 91
(br 102
(k 7 11 0x28c9b1493d63e144a99564ccb61e25a89cd496bd43c912b593aec47c99c6447ec657c761e51483cd457c764ec515123e8b4c80a31f45aa221f5596a6445821a3e5a915d8ad1022d4d24b91755a442ea64fe4d4245465ad445a9ea8b099a8cb441abd1315)
(k 7 11 0x589275dad45a9622a72d5dbd48e96ac52622524daee4e096c9d6abb8285892d5dad5ea49cf511ac162c0c5780a25541a84fe2bc8b5889f0af4f9f4aa8da892658a036bd4fe832ec247279692d3fa4457869ae8913d65a8926626c57a0e4e0c74340c96a4e837a854d5e8321e8b899f56a22c9b2bc53caf3fa444886348cb39b891cb4af41c9c3487d26d4b2bcda48c4d5b15))
(br 79
(br 138
(k 7 9 0x1067d15e893049ea140fa834d95e28691a8e7d89ad43f95e8e8a39fcc11621fcd28589ab48fa6e23b4310a3ea8e2e18a8b304969836b117119d847577132364288dc4d6a83a3bd40ff2d10b13439221f45344c40a8c51c813e90e837a893a5a8ca8c204d689a0d5e9d)
(k 6 9 0x2ed1d13a147adc9d6212da1d1d76f51ea11b393063ac509b2bd6a2d4bb8288f98242a6c8babd8a2ec94c5c4d89b898c507f27496a14fab141d1deb1b))
(br 85
(br 102
(k 7 9 0x87d0ebf1148c7ac7c26a558c90f47ce20b58cc3c9ac6ebe91aec2273556c88a7e57ccc9ac7e3615f1d057d6ed6810afd16669ec461ec515a27f0f555320814c9231f0834c9233f5d8c51942cb0f9d8814dcb5194e91f23b3715525b1d9b95544e7f3b166a1c5cff15)
(k 7 11 0x113272af057a758b1d15f9c976f515e8289cabd8a2531b1231747deb031393a96a2744096b9c93960c758a08fa053a9b31415f4ea06728d7ac3c2d7394e8b52729d9d8b52764e5020ef50a3f3991a744089db2ab626224c1040a6a7f48ab41232aa6c2052351bbd4226c4e54991bbe5a9d8e89d22e7f3144ec442872d4ea05eb15))
(k 7 11 0x27421e851278aa3a87a741661ea312d428975a8a8a347f11e7d4ea0dea164509154e8c53da0d5f1716a16b278c91d16a96bd62e13af58184ebd4a3c743e8285de9d8ec8c106a33e9191fd3a286465471356cee2a87))))
(br 130
(br 88
(br 132
(br 79
(k 6 9 0x16a7d07316f1328cfa0b73aad47e96e959897c51aa6970a354e7e0fa56a8e3e7b2ee27e8b0d250984fa15aa328e96a3ce723)
(br 145
(k 6 9 0x468c2ab20c5fa2c46a8c5b8f68f11f2994614c9fa8c28469a3a3cde11e752b4f67315a2eca9af85da9f37938478ea56d1cbb9f83a95a730ea56a363e87)
(k 7 10 0x1d47782351f3f3996a830a336ab40fb37778bb2b67e0f64ba063e27e3daaa83474ad9d82b50e1ecfa3111a4bad4a78a1226779f8978f9ce8eab0834691f53c2a4ea368c43bd065dad50e1154a8b536a0d5e4741fd2a47916207371bd0651c5417d76594b541cc4fab7)))
(br 87
(k 6 9 0x999331c47b0f73b5583dcf4aaa3b158b8b296b155ba0c4f44c66a5bc7dfa47d1328c2d4f63fa0e2a9f)
(k 7 13 0xb7254a4aa455d2a30a2c2631f459472631f96bf45aa5a1768e9b428a5a4b50aad8a93122f512629da2ca38a998cfca88ad2ed1d8fcb5fa28c2fc5c51e2aab05daac8bab8ad5189fd1c4594c1765f3bd0e28f5137a8dfb230a996916b7056a148d916618a83990b1522cbe9f3ec4c5455211e8316ebb9688ba0e9f0468fb4f5593ea909691a97a3ad636f5)))
(br 91
(k 7 11 0x2bc7b166899134ac7445a7c8f8f53d848c4c96bd51a40c1dc4bc7e3a8711d8fa6c3c902af7e82be269f12a409321dd222548157c762a25c96a54919de5963e7b0614a92747ceb1d1468991f91a7c2ee916090320696c9c96c7e468d84b1444c99a6dde2a489bf6821154ca8c8ac4d338e87a9f48ac4d3e2be45458c63098fc74284fa12b1f4da7e46bb)
(br 93
(k 7 11 0x15277a121cc9f7ea5412cd2b51deb2a3a27c4fc4d1d2fc54254d247e3a7a89f2d6269710923ea8bf52a1d56a3bd1f23f1d15721e26116b50558f92d9fa56121022ea55225f8a91d05a9235729c4d2f5314213ea38f896b167e22a84ac71f8e87ed5c4aa8c27e2b51a5e2723)
(k 7 10 0x2772b0ea1f5364fd1c8993e3be3a8b89f1ed1d9dab41ee562a5154f91140c7e9d4438fa1e4c134ab496a2a47c3ed1e369f898a912e46c0dea12e54cb41de8e4dca4cb63efd10e3b979348a957c563a07b3ea7c4faba7ea3a951153e87b1e55a1478ec544fc8d2a6913f48d1f09b54c74ee25503349d4599592b33b0d347608691de7e25a7311f3ba5d0391a3612c5))))
(br 102
(k 7 12 0x254991674f08b3d8d2b515a4748b1478a99c8310681156754a94f117071172310f2ba5d3208b9fd0f90cb48391f4b6470946b140d22b9e4ea1a56a41c5aa5b1523f2323ea791f3151591a0415ed2a08f2754a90725b0f247212d296c5532bb03aa3d5a54953136571ec22a83569a40f68ba2a6a54936754a891aec459bc8387f288be834c859c3d1af7)
(k 7 11 0x25c1b536bb0625489722ca91b6122127b9553620c7f57c548189b4690f0da9b5d90f44caf588971d46d2b444a6c418fe44962af8aad412b150b54b56246a5e124742b4ea46c253611d4ac1c1563a3686d4a95a106955888e985031557b14142952a63a23f0923a10695a9c54da28e62cac2a5471f0a959c851af5)))))

set_option maxHeartbeats 0 in
theorem group32 : ClosedState 218 (0x100108000000000000000000000000, 0x20000000000000000000000a22ffea2000000000000000000000000) :=
(br 129
(br 118
(br 85
(br 102
(br 70
(k 6 10 0x83a452b26226347888b38ba0e7f256bf28e48e571f13a0a757d47b4d0e5a4dd4f7c80e6772d4a60e1665396e470f)
(br 72
(k 5 8 0x4b487a3e8391f10741936452fd4c26e9e4b61e7b20e1fe6e26e1e3d494c3e3ef9)
(k 7 10 0x4b5f243cf73b2562ff2ba89fc4ae3e1e47cd0c456867b87a6c4ac839189ba4683a0ea61069d12387a6cf61213aacc43c83928eb23a0aa420f493e9074191541c3e94420ebb20caa79b285dc1c4ad8b2314e1de9e57cdc7e89dc56870f3d891aec2ab498aa52968f30f7ca645d92941d238790729e83c3c83a3e0ca3c97c418ce51b2c8cae12b87a3f23a08752ec6f0e626e9e4b5114a60e3f49b91c3cf695)))
(br 122
(br 70
(k 6 12 0x87cb44b6729504b61e7b5988bcb60ea901ccb447df20ba7f1ad1f83ce6be20f3920e59c3c54a0d2ba8833a631f1670f4d8f943a74b892d20e7cc3d3a91)
(k 7 12 0x4d89660a444d9062b82fc3cf6a91370be253512ec96c948937091a995c117bbd665a829ecb1549f498a5a242513e4f22d32129ea988958cb552c519220c9b22a839c42f90f4b5128395ea63d89b3c90f1e50521e08928c56a647c7720d632d54a5443cbf246761170e60e4b1074ee72a39dd433f87b1e48387158cb552153a0c7c25b437c8a1a767723f533dc3d369d))
(br 87
(k 7 14 0x2929ba1e28c7b419231507b4da869b9df25028753aa8cb0f4de2a4ddf24e50f21f5383d143b877a888f99d3620dfa24b3b12da2a2b4777cc4a39298391b7c877c7c90cc48f91f87c1cca22f318292d4dc28a9bbbd224dd0747137a3a0a949434de770f8a9f44d8ef4dcb68fa28e8b0f44b140ae9b8a86b27277a0c9183858cdd414466295)
(k 6 7 0x5444b505a79fcbf24a4a8c162853c8dfb1f11a2451b6084a95c8fa356e1f43b9d448a5420e5a1063d2365791a74f6ef))))
(br 77
(br 100
(k 7 12 0x23429a744e82164b313d51aa311f98ab48a9f2af09d5d842a356648cf91234293b3156a1c3e5762344291b1759844a0c991f4495f29d57a4c20e5e12598cbd6624a50e1e41cbd5e7b051e3f277e8f52627c9ea23e7b829f43487b4491f4c5272ba543bd0fa89d5221f3270255132d8fcc4f2b7)
(br 91
(k 7 12 0x11f23ef523f272fe7c8f509196cee2a31448676896093b959de18254d2b1f12af54b848cb4c10ce3148996b3425acd48bd51a5144692e609f327334f30f12243c1ce62ef418fd25698b051a49c11c738fcc4f305)
(k 7 10 0xa743c831239895a8d0574cc66a9e1ebf0a5a474d98a1e4184bd67233351a7b0a9176cd87891cc60a154b35fa1c8f892cc566244bb1823dc9412548cbd668d12377a0e0a1e44eabc3ace52b0f924f230ea8aa4b2f4eaed7e93)))
(br 87
(k 7 9 0x3d883ced62831660fa933c8b726e77895aaa4d07050b14182cd3a2c4428acc59ca4cd6bf09dbf62e5b8913f56611b419fc41932fd1074184744bbc358454db1b1ed069d1de0f583a0c42bbe362dcef3d9f526c9)
(br 102
(k 6 11 0x2432b49aa495922b307b14e8d548aaa7492923539e5761e420e511ec891de8d96a8c4688d11b2d54acd6f0f12721d764ac49cef4eaed26bf)
(br 122
(k 7 10 0x29cb387c5c215520839dc3d46275052fd76870276795fc5d4621c9109710e9196a3566c90a9488468a9b1a462e16691166a90a362952c18281ac34a0c3fc550ab111ab36488310a4b51ac92ed7e931525d864a1f07518549d44bca3c3d5290887aa49196a35664ac8f4bc48b2460a2f051479d93b15d460f6a91532d5dc3d06b7)
(k 6 9 0x2a4c908d95adc4152d5388343887649073e4c9415631073e61f2d5baec5ba2e2a4bb0c58da36462dd9214f2314e235525ba5c53b060a93))))))
(br 100
(br 122
(br 139
(k 7 11 0xb1254b51272de5a6d1272de5a7d1258fa2afd16253a3422ab17e92a3f44a57e1068558cb51aa30fe4bdfa3f56a4cc2375196bdc96a968dca51ab3044ad65a16f2d3e88aad5faab12d11b29538a708528c8d96a263e16b2d3f62a9b)
(k 7 11 0x55c7c5997625cb349c9c498f62cca797a6c2ed222c5290ee24d371f5aadc16e893685b843c9cb726a445b8da89968af10e1b5272d428ab2721c65a9312d21526b13e81371f92ad45889b18c878fcb51af9))
(br 87
(k 7 12 0x44927150f945d26b110e4d851c55ee45d4ead0f61ec44aad22034adc7b8aa24a74d88bc6459a147922482c348fa2afd08286396a0d0a2dd126d11f7e8f724f1f23efd7c83dcc489a3ef9829f526b507998907869339282aaac2ae5e9b8a92726c89a3efd25e8fc944bd561134dcbe8a126fd1262ae1f1926e77157c8fd494155fa50d3625e9b98c562e9d)
(br 77
(k 7 10 0x25eb55da1c12996ad576b71fa2532d2471b5aa4c4490d918fd23f257ca745b91f15aab53892c5d3a49492bf45356b11448bb5988fce45ac943f64b057cc4c8f84ecf73322f1f4e88f91b94a3447cf69d9285a8b55d9f4a89e25aab60b3123e5465e2b487a5e9d7c81fcf6ad05721f2f8ba766315)
(k 7 11 0x23e94cb4a28bb5ac340a749c6d6b050fd23ef912a3e4975ac1526464fd16af91f24bc15564542ae3e96c5c25eb75d8ab0f95baec7796e935ac15224942ae3efd25e9292f86c4416ead2762a051a762b3b23eab14525e55224834eaedfaf90795a8568857ed444ad6f2d5891925e4bd2ab70624c96afd5dc150f13))))
(br 124
(br 85
(br 102
(k 7 11 0x56c64919234b65ebb1375689b15c6b87887a472f5d9114643155b17145546624bd8b2353cf48b8b7879458888d8c87aa9c4e94ebb96ccc4e9324b422ad5221637aa450f46899282810ce9348ceb2926e5d8a7a4424d2353cbc5687f48cdeaa14e9924426e5a8ca761f150b77a862a04b714f2387840a7453a64915d9153148a9224dadc53c8d5b1f)
(br 122
(k 6 9 0x23e895bcb40e2938f8c526f152bf1f9c8c5879f4488b75aa342bf1f4096526ea09d489891838245035f8fa36725d86f046d3e5a3148d9ca061e9d)
(k 7 9 0x62d3cbf20a948a8ab53962cbc569295a8fd4e833a758b0f1fa628c51d8c5246ad53a4b1f1392dd6a15ac116eb582860ad42448187a74274914096ead8a89b2ec4e65f1524a4bd5398a731f7ec4c1368cc3e2a07d2765244e2a830d2915a89b8cf3905b9f536232814ec3d8aaf)))
(br 91
(k 7 10 0x8315acd0b1305637a883a0c41d0693579ec22a915a8cd091c7e0a8d24641ad52621ecd11341ad51202ac7cbe25e26ad1194155e8311a0bd534186314594d4e270f62a6c4d9271198a89b2460b135682265a3c894cb523271072b71f96bd47b8f3135a89b13d20f2d87a0c23f2d488794dad59abb)
(k 6 9 0x82a4c4144ec3e761fc16a9d7ec3c5696b055da1c0857e98a838b83f5275a9150dac526eb522705a3a0d26af04bd6a4390557a4d0621c4b62ea387976f5)))
(br 130
(br 88
(br 87
(k 5 8 0xb53bc3d5072b14643c833dcc43996a1561eca6cbe76076935ba0e561de3daae1f15)
(k 7 10 0x2cc5995421b47468972cdfa12afd2b6ad8ad442b62a20d2e12f3f96ead235672d0e65a8a312d5dadcab24e2a7d22e43c7b1e8559772d46c20d8a4b56e7b5a845d1f3ecc443a5c43d4928f5146acd52f5023ce68d598af9fc1ecfa8f07d8d8b544d572f3bd0615695234599d41b6ba4ed5f49e5a11a87147939ce7a839588708f5a8959184aa3cef3d9f57611f559cc43887599b55b09))
(br 91
(br 93
(k 6 9 0x11313625cfaef2267a85798d048a8834b8408a2978488a9dc93c250e2043bc4c939b4315323aa5d2225723095284ab151092da5d372f29a25a3d9b90e11f3747c9dbbcfa47dea7b)
(br 98
(k 7 11 0x12b0fa49bbc95828d1d371f09b3a91f9592a26d5a3d44b9d5227b1562643dacd2212b41a4d5e28e49cac1076757c4cb1a62899eb1f4dcbc4edde2b63e13d23e569892d91c24fa0da30c241c556b57a8b3126419672b0ef519667a9ed224ac9591f2f2270f2c65a98217c5196a4e899ea4bd47304a3cc52384c7d368d)
(k 6 9 0x20e5ead2cc1d4608578ee2a834a8489411eceb47115164912e87b3acad6a30406d60c4e5e77a44425363d484982306b29b958426469b48c7d1a93)))
(br 70
(k 7 9 0x1ad22c116623f1360ca4988f6109a6ab52e0f3517a834c8c1fa36972cd22a707a7896a3047b968989e48fa1ec116a1e52e7d89843e5a7913b95a1eb57a81862247e46ad2464f65f2b0773a8fe97a3e1ecc177d1e12c5)
(br 98
(k 7 12 0x951d49921210291a6295264be6089512a7512e4da64af532122544da644c9371548cbe59893609a48f83bcfa9515a8fa6e127a95e7b07b06b89a5cfa106c12555e43c7aa9a1ecfa44c91cc5fb2b12344dfa751061a4758486989ab5372f)
(k 7 11 0xf6a9232778f23e8419663ea4c26d135489ea9e32455de912e8c10979f5df090ba3da6ceab51062444d9fb0f53896c3ca6c7d193f44b84ecf67d84bbd769523e979510d71f539474bc51e2a1fcef4baec304d21df5348a9e263bc7b4bc9791f8c89177aec3d8a7a3e9b464ef34a9e12ad)))))
(k 7 11 0x2c68a14291a5b092be2aad04d956af8a8ab23612c50f77789ecacab25a56aec22aef559ce120f6589b4ab5788797656cb47bc3456a5677c544258a2b5ee8d10995a26455de754dad448d2a3153222a91a549913224a990eaa3a54f2bb8785d92f6292d8aa644ae2a0d2af6283bc3d76955588aa0c4bd5abb24c498f71ee794d9d56a13d849374ac4ce86a3c3e5ac53dd1acd)))))
(br 119
(br 85
(br 137
(br 130
(br 138
(k 6 9 0x116499f4a9152990ea488a99a4b143d473ead44995e488bb2bc98c7c98aa52d2f85d8bb40cb52e9507621c1a52f0923e4bd428b3e92f4ae5aad)
(br 150
(k 6 8 0x1079da5e54d2f269f421d230c935cbd2e60c7c25c53ab48d78ca447451d4c2a50f232f8879021e51a7d21d2e23582c5)
(k 7 13 0x3b95e2363eb518aae9458e91aa930409797a2d760f293106af6283b24c7d10e11a611ccfa272762649598828cfa612a5625d97ca98a32de4697a5cc18fbf4948839f44c4989f63e57b14be24c12687a9a4697c7d2e23e57b1582f10c5146b13e91a126c5087a98ad97c7d2e11f46b158309)))
(k 7 12 0x4b63e9d025cfa78ad4448574bd2e9d8fc8dfac903ed058a3161e1234995e15f39a8b146496e4c450e77398787325c28935146b69dce45a8ea4ea6c2d58a2723cb163a25c27f5954717399a9f6471f7e9191538ea530f11d8f87d5a87d21d5a08e8eb39b7c7c51a84934ec8e2af9))
(br 145
(k 7 13 0x8fbf44b54f051fa8dbb462952909e212d82b14549264fd622b5f264c7c51cc9968469473925b618fa32ed7e8ad1e22547524c897ec7c46dfaed4d8ad20b1f20eed48826e3efd25a9c8a38c91b4da0eed1fa26d2e0cb0f46e72f94e815e3e9728c76aa43e942569114aa2d2d13952451a852d7ca7456a5a3e63614996be53a9b0ad12650a75f282a462b1d)
(k 7 9 0x6495a2562b0515a22b370953d9cc12aa334942499f60b09056c548ea6c25b1d8a9155a84ea0c8a93b1d62abdf212da7a77070f98ea6c35919505261ac3fa0c939d8418898eaa5157e915494c50c59ca2a7d7cabddb1b)))
(br 93
(k 7 12 0x4eb34b132451916849134448ebf41073ec4dfb05648a933445499be53a9b192828f94d99b3b76a4c04ac65fa87a6c4b61ecd7682b537098885aa3a9b10625546455270982887bb423e12f4f26e5acd87be428d634ec3b87756a6e3a137151ec4da5e13059984dc445a92247c8ca4d9af921e1429b1983ba2283c19260ba5aa845aa4c97096499f4259269197931123079dc1626b7)
(k 7 10 0x15223aa94ca22ed1fa2756a1238fad5261a4f90fd7cad4cd0875ac544542890578d8e469319a5694d5aa22f75b85691a4548b82843a2c47dfa10e8b8ac14fb2310f8f98a24d9a88884ac488831dad5e48d26c582add4713)))
(br 100
(k 7 12 0x13907ccedfa8513e9884ddf2fd9dc549b8b5498ed24c31c5e6295acc948ed9d87ec562e0a335ab611ab72f8f14541cd1a42bf507171264b51510617d4657a144895e938bc6d662dc9ac6d115dbd456a1a53420d0a49ced1710a7c8852dc2a86d428214bf654eab646877e821442cb4f144c5dea22a30a5625afd87c8c9f895a0d4b57c5c45dea56add664345bbd42750ef90b74b56a2d49d13e7d7ec8d7713)
(br 118
(k 6 9 0x21eaf1174fbd410ea92ddea8c92312349b3496896c5d6ef5468cd19b235facc27e8dc459a274b72464f96e7915222a83ced6e41cf2f5878cd22224c268d246511429269966c8d7ebb)
(br 124
(k 7 11 0x26e834fabc1fa8d15acd91acc5a8b55b93b24c5f89b1376321d6b2308f26d6a41d06b766aec8b9265782868b0f1391470f91a2cbb438215fa1fa62ced070f0c560a3421d8abb13b46c2b50b19418bb1fa8aab5422143f50aad468a5d34a4ca5174ec298cf235aa6d3e314ad15e46b34508a18fc8c166a18ac3c22eaf8c857d1ca3ca4a3c5e969188aca61e54c48ca44d926875dad56f13)
(k 6 8 0x18b0915a46b3411f8aab61247c5ac1d9abb19a508b30cd91a6d1a20c51e6244d2d2305f438cd4b4d233466d2d233aaed6b13))))))

set_option maxHeartbeats 0 in
theorem group33 : ClosedState 218 (0x80900100200000000000000000000000, 0x20000000000000000000000002ffeaa000000000000000000000000) :=
(br 126
(br 129
(k 7 11 0x2334d095a8a3225c5092e7b8fc142769a0699b8df190a725cd21f4f71f82aac608995f88312e93262998287d4f4a0a6e7b55bb44dd829c95313734a5e3216a972bc82cbc2d5199b9a662bd13a4e54114147e721ec6990d35122a63dce4a9d045a90a2155e485053eda4274ae578b5348b752490cbcfb4d4bb2464a268291f4642f55f3909b8e34542937694b819e33512b29d1058fcde62b1)
(br 153
(k 7 10 0x83afc25e270517e82a642651d7896a24b2f5048fcf60ab7042a4cabcc5075f820d428f9d4a0ced6a44ca8a268941c5b92689a6f3182ac4304e649898c7d1320f375a825e128941ca892ec123a15f539bcc60a26b2f11b4bd4de2bd2722f52f5a905475124743163a8911da99ee9a504832bf1b475f225f2149e0ec9)
(br 137
(br 75
(k 6 9 0x127414bc5acc4429265595352e0a0b2932924b4c90520c4be9a648ec935ed440fa9d6494f29f1b55c829574b2384ac64abc153eed272788aba97396495752cb13249ad360b1f)
(br 85
(k 6 8 0x1843e9052c4c2286d27f07313b691aabc97a3e08b30c7eae0fb51122c10d28ba5adc16c30af491112609a6b2a7)
(k 7 11 0x2de76b12f4499849c89d5890a505f2608752569aa11320813153b315ebc48394d5b8754ed621f2a3c6441e6a276634b5ead441d421424b4c92629c6095f075e93116a41c1d6254420cc3571434b5bc14338915b8496373b53848a9c9f0b730a0e0e25e9f41c4beb233a9c24abda894b8fadd1241cb70d2a72bcf6c9)))
(br 141
(k 7 12 0x4daf53a5053d64a5c3e57a4c87caf47c8a2a8682c920e9fa597e3e5564c45a97e56d9327a99cc838bdb9aa63244ed6ab114e4baf4c212741ce7191257ca0ec9769319ea0c107197c87cc64bf93826aab7c93558d44ed83844aacb11db2113e3ea752e93)
(k 7 11 0x2dc5fa5e334b49c9389923ac98385ead4b48c2a15b847512b7558bf2334b4dc5e9923053f2726e6496ab7a99cc28e6183931a99091f25bd7b19a587cadc30c1ec6474f91f283b24508deb11533391976af64e8305fc65f22a64199ca99ed774b8989f3194156e4860e20a7cadd07b19474143a9120b5a9c65f28f0bf76c1e4e93)))))
(br 102
(br 94
(k 7 10 0x24b0313392a6b0907f23d8283893c1cf94190944c3687cd153b1b4bc647c89d4b84cd2e44c764e1614bcce12fb04fd143acd6325143068b7f12f3d9485153f95a368989d25666978ebc426f2708911253927419a52f3d8487512f59041d464ef94d446d2f3d8c89727e4bcde4ab5)
(k 7 11 0x233274ebe44e86550a5c4dcfb8e97b8c84bbee36818a11425f9ecbd893a7a5e424951d09aa5e42fb13abf79a645f89dcd56a938609134bc8450c6dda42441d3b07337908978dafcb579a7c89903418a6abc4d4c54ba648ec25f64948192627cad4f5032912e5781e52a89535271d12a1268fcce6a25e4a997896ab7))
(br 120
(br 94
(k 7 10 0x97236a2ca49b9336089e9a49e8f264caca28d3334b840b0412c4bd4d933189c144ba568f9072a6c18587f12eb58d84db049799cd49984dccd050de515054dcfcda5145368a9fcad1b23f131420c5093249d4d97b3eccd2f1d)
(k 7 10 0x11d89c7d030a59f4ad82c1c9784165f639591d8d856c151d8983ec16069709e95a2173d40ca58a4f5331319e85acf4ad99c7c0dab5a692956c4e0a44c2be9a54caf9fab63ab70fa8e857c84a6a3f0527a27cbf19d3b2562881899cf63f0523e81c956ac9))
(br 132
(br 94
(br 90
(k 6 10 0x2a7274dc9e93798a244285b2acfa4ac9ecbd3726f1f49cd2972a628f2744933838534ea428ab3e88334cf5334bcd458d3744875043339a52f25)
(k 7 12 0x4f6322635125f3d93c148c897bee4f352329bc9460a0e4f51f4b88fb043ce3a890fa1b92b2da5e0a098d4c9333a7c8fadc7992620c97bcc6e2da5df620c4f63af340c6093e0faf34ba96819512dd644b8e625de681a4e6f4526a1e63a92879cd525508c1156978c88312e9312f448b2a3d2f4bc0c47512609514bbce0a7f07392935142ad92f1d7d85796e53839a9cf229d0a890a2a2542c125e0b33))
(k 7 11 0x27f3d34cdc4eac42d56e41c3e9d4aa96a6955b1483890a66754b9333cd623cd0725d562fcb7057cfe6eab62c742d67a23a893047b0569a606a703d9f60649a5d5611d8f95b4515a9101f53e40e5e754b912b513d9293f8eccd6e4743ead44bab56305))
(br 129
(br 130
(k 6 9 0x9712e2b4f6472245352a768769ec3d91c89a2aa45896e13f5ed149fad26d9893f2c644e7f45162538635bda5122d33d27b3f0753e88534a2d2eb518a768ad5582da6ca89a57ac1)
(k 7 10 0x1372223497e0f648a759209fcf4d2b70974eb244b93d34ac56a32436955465369d23256531514d2b52b25666ec15ec944e89cafcda273373d84e5931b4b8ab6089cb25139486904aa5d921f557410c5246d22bcbf2ae6260cde42ed))
(k 4 5 0xed03eabddaab2b29a9f6bd))))))

set_option maxHeartbeats 0 in
theorem group34 : ClosedState 218 (0x2900100200000000000000000000000, 0x20000000000000000000000802ffeaa000000000000000000000000) :=
(br 102
(br 90
(k 5 8 0x93a171b4b487a3649c449334f64f3727b1b8493f26e87a5e4abd)
(br 80
(k 6 8 0x109ad9358389cca50208560c3c9b89bc3e530776a7ca884abb483cd64212983a563a13787cfe4a9908dcde6a0c22750249a54839072acd63a4cd0343c8484b91309a69439fcde4abd)
(br 95
(k 5 8 0x12e934ea6484925129a491d9d93d4a65a81032ca50a12f3796bb61e9f)
(k 7 12 0x3e52d11e990fa25a8123d36b728227b3141e3a2750b7c9da9f076c75218391d266bd848f909d4f63a2748ecb65281252a484dd2a3996bb48e8692065ab724a42a6416c1e66f25a084796c4f96f371023ca763abd87a5c4e92e0c6499dc972148125a596121f24ba4e3a9d5e90f23c27626974c89684bcb63a476128113684a3d6efb))))
(br 132
(br 94
(br 77
(k 5 7 0x142c120a16f134954257c5bccd6a892320eab52151e4652d266894091d4b53a97)
(k 7 12 0x8f1129f13e51844a160a6f10751887a25074f9e42066e183358da844f93f3c9130dc1ed473b91f3f5183ca243ba543ca3e1e22444d1c21f2da3c1cfeab11e2253583ad44c4b23ee2693897c65278291b16b2f13720b1d87a5e8dddc8dc9e7a1ec40ac72d99a5c4e89ec9d0f4f84acdd5620a559434fd43371564e919a6a9cf644d274d44cd2a42c15820eea129cb713ac5156538a73c90f4ec751273))
(k 7 11 0x4f556694956a13a96aac2ca41d6aab969f58b1127e9e96e0e65bcfc24c889267355c1d8b1d0a7113274790230496a44546624bc8ec3eb67d9b84a93e12f338ed1440897204fa39cdd6e11d9eab45a8c54752a569cc4a85356c732ee89d1cf60ee5bb15124f52e7d55c1412a7b2260a22456a5d36b1))
(br 77
(k 7 12 0x82a24c1378a4bb42d4d22baf4b14b8c909d5fbb42e9130598c0c18329828979282056e8913e5bb0440a5e5a0a7d153a11e4eaf49f5a8b54b60af904bd149d5eb064e4b44b53a49636bd988ed1215b9f24bab4bd06f5ea763b0f)
(br 72
(k 7 11 0x92894cb45b055d944a4b54bd4e5ac982929252a12433b0b7609298392f2d76c3c12f051f30f4c816b5982896d645092d285832976c3d3e3e44c50725dda25e0b0364c9c25e5a10747eb32d56883a85da10740b1496850d2a62cb60eed4f862cb53226f2d0b745096a546d838a14bbb4948a7a272d4852a41c97a2ab444b156f1d)
(k 6 10 0x2f49092913eb2c8413f29839414bcb5da10725d21769e476aa414583bb4ee3b52e9d8e8ab2d44f8c9949020f644aa4b555cb60b0f)))))

set_option maxHeartbeats 0 in
theorem group35 : ClosedState 218 (0x900100200000000000000000000000, 0x20000000000000000000000822ffeaa000000000000000000000000) :=
(br 133
(br 102
(br 94
(k 7 11 0x1091da49c6c1dca73d8a72b84a933374a56e4f498c7446c9d98c94f30f23a28c98c766e24c318f9499dd3afb065aa883a563a0899bc2476b064a55c1fca39bc251b9aa844e80f69d3a85bccc408f27b4acc41ee8e2556f3f8e8c1129838f69920ea12a23082673b83a627794a5416d4e4f9d66af11e224c83cd636b5)
(br 91
(k 7 10 0x11d1f28e9e422a9b1ee84a4e9a15f154cbec40d0f9d89327cea2bd0f1cd333727620495578692644a932758cca49083b8c12d906499d65247c9309120e988af41a56528120e48512999a88c8812652b3b0ad3ad34489354c8751e4834acfe3af1)
(k 6 8 0x45443c939dafc9da2ab5079578850f6af4e90f8d83dabe6e0c6af2fc18e369ba853e04ec55f67713a275f62629ca7632f72668c8bf466622847515e998acdd26ed)))
(br 142
(br 138
(k 7 11 0x25450898a555f470afaba4c4a93a236a13a857eaefb2fd263ec26eaf7d97f552369b8daa14c841d32489523eca1c3d2a5853aaf55bb44e905898829dd364cd573b4509f63eca1998319de1e9d57ac4ab8573b54223c48aacb2ccc4091e244af55d5df62849b0e62668699abe1e24424ca624556ad15248929aba560a15f432535728c5592657ab5e2b7)
(k 7 11 0x2acb10da44adc9e8c92f4e651a873928721099b24bd9ca4331242998fb415120ab5755a62adcb112a4cd1e4eaf42560a5ea267f09055ceeab1433bade7e0414954d9b67eb75687516e43d5e51cfa26cdb3f10f57820e66b720a6d4dcc57af1))
(br 132
(br 94
(k 7 13 0x1562bb067a05747957471468ccdc4cd02b712a42b041e90a7b16a2aeea8998c141ce6e2ad193d8558ab329113cc3c3c93742c144dad6620e455adc879568160c94a98fe4dcab3c5462bca6a7e73093b495e7f4cc2a90a2acf13ea8cf60fe5acc4558fe998ab5a8f5123c4a74dc1756350cff6920a284a778cccbaa8d8335)
(k 7 10 0x5344a96a4547b2b8aea9a95112b59b9f4608a7127478aab40ea2d58a7d2b6222d4144895acf41cd02a687513339a062aad26614771464e6255024dd31122879467b18a89559f60ab711b051479567d2b4559465a92f4cc9b266afa6a762a0ab5a9f48aab60ab1))
(br 137
(k 7 10 0x4a525064c853aed1424d55a7d92b0af76cc60a262265f6ed15eb14e89d2dca116efb04aadcfa122b756c1652414a916e9310727eabadd42285534a4ee7d18a4c448a55da2ae83c653aaf55c5409348ab652252ad0f652e0e146952d4ee7d0ee57a52c90da15e412455ab720e9fa5216e9b2a27d98af60af1)
(br 87
(br 152
(k 7 10 0x174a6c1428f0f3e55622b05242ab3c56e13d3ebc4414fa1b67a9110f559034864a9d64b148c89bce6061259cb2448aae3646c649329d2ae421275f0f71cd32fb1534794b244b2cce6f050a1da5322c499408932653abf1224853a484914aaae2aed143878c946450e4b0f9c8831b51b2861574392c3d824d452d1f3f94387c15e2bd)
(k 6 8 0x1828cbc4948c9908aba42f19ab146497b251296085e8835bb060647c2dd8283ca5e30524a3e4c18d93f30642ed))
(k 6 8 0x4440dab14e844636b18aad478a9a40c5bbc56b0522a478933253a8dbb414e5ba0e062061dcb7b7c961e3041b51f5bc15e2bd))))))
(br 85
(br 87
(br 118
(br 129
(k 6 11 0x9d93b23e42166627d115989152c91bbb8953b8f222d4c23d053e8552a4794ad044b9318aac462896aa5051215492345091a9891a3c54fa26f110ef3b0ae3bd1d3a7b)
(k 7 10 0x29839873abc752a4744187949d7d533ec548e91d306870f28a274c194a4a908951665a2ae5b858d5cef3b131588c120b6f9ad1dfa2dc12a53ab96e7707d1ed2e1223ca556f532529092a41d3b478ac4c8a88a9827d7e92e05d7e9834322a254a7133b8a0b04f90e6256822a260d0eee2549d1fc1e761147ca74498c5255f20c69f7ea5ea71b))
(br 130
(k 7 10 0x1152a6fd40c47dfa81cec9d86124e8f1322b1d04fcdcbb0911e3c87712689c1d12a91159b9091f71595a060a7130775891e971fa8191522b2b8e9511031584cdea620e5bc4d2908ea256f1f9d848c54abbf48a88ac7495a0efd22909152fda6c4c244b297e2a16e7744c0e8e9509325d0212e83bc454d2f0914734902fd4a91f12f03206c12268fa8e1271d24bf4496a24de8e54547bac2512bd)
(k 7 11 0x92c3c227074eb144493a2b644a758afd095206c962854e5a81a744489f03d9865a9d6288f937a3d148e88fa5ea70f4ac257b11041a742765a9511d4eb161e0934ba762a28b694f4112955bd4c0e68113ba8a833524d2a4ed3b1b2d23b849d44779d89d31447d6e95a9c4dfaf9)))
(br 132
(br 130
(k 7 11 0xf6a716f3b16f9b823a4fcdec6a308ed8e6f437d8690895e95a4512a56d3627471fa454ba0d251cc22062b2d1377dc752a5446092f3d04240881cdcd31556a449890344d123d89fc547b2b81fd3f2bc544fe2a18a8e9dd12fb06e23c8acbcbe2a697b15123dc0e6e25e370d73f0911665f312245193b8194d899ed6e23a5f05197e561ae062c6a6dde27531264546b8190316f6389cbd2e7d)
(k 6 12 0x49ab41a58a13d968b1d0e2a695a9f4969422844b90328d0f1fe8e3167b2d308f251d2d5a889113a39ece6bd))
(br 137
(br 72
(k 7 13 0x10f8fd0c938a82851f878b564d0c937ebe4458fa32441a0e2e9a65a22a2a63f1d0f64f85b40d2e7d089538813243dcbd2e4ed6f2d4a858e8e24cfb979fcb1add5b050f930492d9447521b2a8a82cee1e26b073e5fa1f4f90a3abca62a25c7daa7154984b897a995c94a0a7b8182b93e474453047b5b91d27c55cb7534b9f42dcf64ba565aed)
(br 118
(k 7 10 0x7da745ba0e4bcb49892f210ee1641665aa912d3ba760e4b49d4bc3cb78731ee6252c7f2625bd1b9a9dc30a8e50a7e0e6444ed4c9f4bbf43f459a2a6ac113143d2d8e89f949314a42752681887a74c196a5c9aa52b7a983cadc7f0ff0312a4e9de8f15)
(k 7 10 0xf106f1394bc7d8afd444448c554844d1d6a2a464ad61e22498a5f5125e25ea72d22dfa1474bcb228f4b4fc1c8384a95479a39dc4b6a25052d8fa5232494e465e977885aa6a970a2da56e16b632a74d16a5b4b91d12f633bcbc0ef632a8692247dd34453cd1e2b05)))
(k 6 11 0x25c4a95a4e943abac647d05a98f93b47ca745bd8d46fd081b18b75189316d63569da2b4977cc544dced224977e8f98788f89756d8c4abe44b56e0e62fcdd26ed8abec4b449a5e2a6490724ddb1b))))
(br 91
(br 142
(br 120
(k 5 8 0x21ebd11f2b5221331f4d86492c9b2bc25ec6a6ab457af62705)
(br 135
(k 7 9 0x28d430c644894cb5f213694cb4af8ad4c2f59254c83ceca98cd9da068a28e24676a9abc9dcb653132d6a993f425424a54720a94dac948a94cd4d5e102a351c949614cd4e5a2626d226761faaf3349699a9b4257b33)
(k 7 12 0x9690620e83b192d58d461372d2bea618ac91422c7476490620b4d3256340d162641482d6c974c5f619281272989f31916256cf9a2c1666fd0ed25c95be65a2b44a936a325e94c4c94cce0a2bced16b579439b8af446a6810ed49a3c41841abe0a09131d155340857cdd1f630ed9b893a2a524b68e4b4814a41c47547a52eda9ccdf715137455f61471511efb12e258739bcce0b09)))
(br 130
(br 132
(k 7 11 0x910aea19f44bd364a8b6bd2242be3e9f12227d5e3ee6b3712bb1963498b522a911624bd23372ca22b2f2c56a44d160616a5e8f7650c23bac52f07d58cde668f10f898999749f12a5e91556cbd361655650262cb422a5d3dab522f125644d653d92b4f860a7c569ee7673)
(br 137
(k 7 10 0x3f456a445797a891fa9f0c1a590624e2a8794d3250f9d9cc4ec20d2a9b6090f64ca4a08bd4f94d21e9f9d8254ad96927451635ecc65e60c9315a7b141c19262b4f747077a08954f8ad3dced5e13e97d8c0ee9596b2522f1)
(k 7 10 0x24c16d6b0322a879157d91543e6623e07451828aca44be06f12521f7339b89bcce1e4ddfa0b19bd1e067888fc542b4898aa8f2b23e51c94dae1e244892ca44d7cb2d1e2b3317a3e92a5041b52ab12387ea04bd44c0e8a2c54323e9ebf48f860ca61f331525963225a94b053187c0e76af)))
(br 118
(k 7 13 0x8c9f715090a2afb47c0c8a80f288a65298acddf61f68f4a6061070f129878a3a530f2a6fb8accc4847dd34bd47864a465303a290f1064966e649211832987c0e76af02669ba651f157d93725a7ecacfb8c84dc0d3b0af4ed1e4cc8394a541e4e64ed1e9987b343f5924ee1e25c3ecfa1952a5443ec85431503d9f642c121e2652ecd142285f6456324c521648c50f6951cc62a426596a465313)
(k 7 10 0x17b0347ad42532d3ea0713028b53bbc3d7a6281a5f6ad8aabc3ecb623d8a12f2d1459791efb2570f5e92d24c49a061d6a67d2a61a66e899cd6b0914d2066643d8a1fa895e896c3c578af99bf6622b4a6932fd0c57e8fd1fb535ed1487a2b2989895a66fb22a9692d4cc3c4c6a68f049a66fb8a85ea3e324b44b502632f61f4511522a838c92d87ca59af9))))
(br 79
(br 130
(br 137
(k 7 10 0x22b571828ac9c7e8751f5da5e9934710787cec7e82155e4dbf5620f62bd2e60bf41e53715768b11fa8fa2a950ea184913ebb68a8120e4b522114976084a942608c11369796d22ed8aca43e87d488629f56a1232d4a824cfe61284991e4978c998929839f57af1)
(k 7 11 0x1929d860bb6a72703b4eb5351d1d3389dd144090f4551f5393a6ca193743c5ebc67626e4f52efd1830f456a6af18293839b066e3c52e24e8f22b3758c2498a324c63a26c4c5db538a88f11e5195f370e6224c147af612fb))
(br 118
(br 137
(k 7 10 0x1229726a2452f190a2cc652c928223a99968a6cb5421354ca5d92fd16f98982048cb6ce59cfd245271b4bbec60a3a4547db06530f08aca44a6430f508c17d8a287b90bdc838bd3dbf5934720e8d84a52f2d8a8c15143ea744d5325ec6dfb2f)
(k 7 9 0x8392d8ac742a6bf8aa1e9b12d2fc9b9297ba862a146bf83a1ecd21e93893c56627c91560828f158e91525d332d4888a90f4563b3757bec25e5a2331543d5e2452d43d9a15e977e8c112657a5df6142fd3ec7e88aca64e455363e4fd66a4e5f1b))
(br 124
(k 7 10 0x17328e32fd23b151265ab342529113b1d8abec1ed7a3350294843d7ac90f649a44cd4ec4c2f4fd8d8fd8985a93a9322a7ec4d222327ec6c46e331366cbc465fa13acd878c92d4bf1fa2fcb566d0c6688fbf4de5fa4e3616a1ee851ef1b27592fd09d7e94728ac98ec3e273b)
(k 6 10 0x54e5b1301ccf32da19370f03b8f29521e854b9361f76323e9ecdc41d6a51a3cfa28efb0c6b51ece7090a9b155e16b2d0859689d62abdee27441d5e48b14f11456291383bf63ac9))))
(br 73
(br 157
(k 7 10 0x3f44de6244c2425b095089b25b095a82be6f310f157c1e0abd0bd57a624c4ee7b90528f1d83b247b9031dcf79884e9dc24e8f4dc1fa0dfaaf0a17e8c911d93a0d5e0f64715a833ba460eed0ee09d649dd222148910a712370713383a0d5e11b64abc5ad0408564abe372d7b85ac648cc4d9af9)
(br 151
(k 7 13 0x2f44e96a3bb240754ea5dfa20ea120f194162aed0ee284b50b54bc157b0911d4e8f926f0707d95a50ca505939151f675416267704cc6d5a9776a448488485ad8e0b315e8f1225921b48c9192fa743de322625d8297f1576889a372728a8e92776c54f77ca6c5a81ecca9726e4de060ee2fcddef151f222abf818f97da75dacd)
(k 7 11 0x31bf5158ca744ead45fabc4d8fd57822a3cb195f3784c14969137b92d2d444bee120b10b115e06af9bcc5078288313aaf226f70fb8cb35f2bd0fd4d899bf481c447885ecc60705578bd3f47e9e3051f23c60aaf898af314465f283a7457bc63ac9)))
(k 6 7 0x4aa048f14282af40c450af4c94bc4c8988dc4c3f6269d64a444793a2048f5088c91b25b1350bb57acd))))))

set_option maxHeartbeats 0 in
theorem group36 : ClosedState 218 (0x900100000000000000000000000000, 0x20000000000000000000000002ffeaa200000000000000000000000) :=
(br 91
(br 129
(br 102
(br 118
(k 6 10 0x2171509924ca326e42f3028d8aa2a24518e6a59090b8acac4554a14595c851547bec2bd060a54dd14e61e683073468f29b478a507b4487b39a8c3d8c146a6e530f)
(k 7 11 0x17e87c94534bd8492b31495a4e4a8acdc485321d57af110f789594eeaa15ef1629215284a984910938c97e9dcac52e624dc3e4a554264e7191464dafe2b2913220d4a16b2b4481199ea0e9aa508d4895b29538f12243c8ad47d1610c46c7ccf2349bfc42e4226c28e6f0b2169314ac59288917e931512358a49c9652f3))
(br 118
(br 87
(br 85
(k 6 10 0x24c3f5298992d1ee2a2952d506434742c90894d1c94a82a395e2654ca08591945e984f74728e57a2c3c3e8f2c92163c94a0be8f9ec8ac2c9892a1124b9968a265298a95cfa91)
(k 7 11 0x2a6fb1158281ecc345195f6ad1424b890cec348f7297da44a08653d85290c7926e76112fb1cc4b9413ca2c508f29ba2c3c7d8fbb48fb98888a43612c6760a5284d33b398499ec8b27621c9dc86524cc939bbecca7f860a2b0585a0c4b5257e849b16423fc3dca494a0a15c7ba29f522c9))
(k 7 11 0x26c12347559297bc4c9288b1de4251d3b096d04918f9264ac95a4273a3aae2610b9bc94075a694b41558972957f2112b929458fc15fea924a1cc458e73712b39aae424147d1564a60a8d252594739b891123650b2489cd56a59889b28c41c14accac4d89b44896a8ccb0f09b2527d44a56105a09ce8e1ec2ba3522ab8982963e5fa2c82a6c4e4ea16d217988d48aadfec1))
(br 127
(br 126
(k 6 9 0x82a9a3d20a9c9929b0a6b256a8b02babd7a2b446a460a9311622d6a60a9c2b4c98f8b52bd26c513d9f84492e751a5162568b1f5521072b3255eb1)
(br 130
(k 7 10 0x3144887b56a4c0dab19595a788629ed22af12b9e848a35265392b58aa45e94e62b04117132b298c8e66156a6c94979634529a64cc43a88d7995b418f92b3cc95a4c21257cad2611f848fa8d55b144fe462de8b79a9c4d9234586d1d49b20c9395ac67ab5)
(k 6 12 0x48ca5e2af09388ad42ad5e6084db057a22cc52c4282a548d3f5393b4ad633d09ed0523588bd23556325371f05566260ceca0aad1a9e87520c9b24d7a314a514b2ba6c2d6b25)))
(br 130
(br 87
(k 7 11 0x26ca3aac1365187d042454a7b1565a8f715252534bd9889ecae130b192245162944ed16ad14614a839599289112913d891157154949293f306533b091518c94588f425073185b142d5921f522244bd122ad15b893d91fa090904a20cda5acc41574784c56169313d3f61e648318c28f19506b1)
(br 132
(k 7 11 0x11f113a3a8c499122968a2b498a44a57885d2948d5583ac2c44a9424c8985a34e6a911a2f48fa351225479af54e112488ab469cd8ac10b147d0b14e99a173b45858d15364546d16d2615b1f495e22448a9f4629318f85d1d62b2f16f8fa346094a5c55944c2d5651d3b13b1574762a348a87529a89b793178875224a6ab24b9bc2ce6b5)
(br 137
(k 6 9 0x2d4a9a0a767328ac498a0c12a68e7b1525acbe2aab14a29446a44e229d0f291365292221e8b4bc55d1d4e25c9b2452625ca31163da458af1)
(k 7 10 0x1cc2470f22546f10f32670b4692942d7a1064a912bd53b04588499628fa288347d1522b0b5591f2c63263f0b78ad44dc8fd15125893d11ac5156a76082358248b14a7225e2116774f48589ba3a9c3c53717b0b9f87d45a24b15a8918e6c513d94a9c44962a9045c95125154e58ad676a5))))
(br 133
(k 7 10 0x78abc4855f3b2b22d6230926e044a2e6e2247555ad54a21ebd0a697aaf9b852a344d95ebd55ad66208929498a9a8f9b846a9556b51568c82ad12b59baf6132504dc456a13d5ac44578fb295293703aad51eb117e1d4ad5ac461315)
(k 7 11 0x96ad4628bd0ab84b14878b14194a1a5294255b155784f54b155487bcb42633d055cb68e73848b124a1ccab969a55ec513734a4a156831d6622ac55b06a69d4ad84c556b11029d335ac954a136bd494b102365a7388b1612f3))))))
(br 102
(br 121
(k 6 10 0x42c3fc20cd29728df6ed10b99a4c28e6e28d8b091f64d89f94b1d25214a7328e3a92a26160e73b1f72d021df7378e90b39a8d8a23ea5ca40699f9ce765e8a93ee5a83182294e64b47947a6ddb0f)
(br 125
(br 73
(k 6 11 0x8a9f24096c8aa16831f2ad2164088ec2de23c522a303abc5323fcf9568f1518813b49094d84bfd2e17a652162328ace5da7c834902952f63a831f2ad57ccc1579ac549abc61620ddaf7)
(k 7 13 0x3e41e49799bb4449ee810af85bc4859da42ced2d8ed2f52e4b41a48aa052a29a6752c2c8e8812429d88143a96160a3157cb142254a4a9fe21f331851eed578af2328abb5ee8323a204897c88aa3c99bfdda14a32c84f13dd1f22620476844a969a5141abe168b23a7c9153e5124541955f0b4084751f44c2de2a3))
(k 7 11 0x1292728ebc4a697a43d0243d4d94be427694c3ce6ed11551d231268121f297c90f4a5daa30af1d61e464bf0b62be660ea912bd022f48d39c3e5247c9e81cc813acf61ebd0b544abde24550926214d3acf6469dbc43296a2255778abc23448d3b48afe52246b526291cd5e2f74988fa249322a6514a5e91a43ccb2915994a3e49a045e91f62857d9444d5d1f9a84aa4c4a94a898ebc5470b)))
(br 87
(br 133
(br 120
(k 6 9 0x314b50898298b3d22aad08312aa324e0a146c5212939aaf451890a1eaba0c48906ab1221ea8d4a2b43daf5271d)
(br 138
(k 6 10 0x113146c109347812a9382c266e790f756946a12522a68f4a6624a476cc5820ad9ba047d8416aefb99a3e12831269889323caecc66eb5076cc5090fa2ead506294933b522ab)
(k 7 10 0x10520a8317a62cc40a539aae0a1127324b3798ad4485250fb76cc51e94bdc92a3a29b1d7d858a963212abd17ac53c9421464c527378288324c24d7aa5bfc2f505449cd6a47448a3aa521ebd08790f4d9cd7ab524c294b24e47312a6141b155709)))
(br 125
(br 138
(k 7 10 0x4194a9f314b10fd99a4c2c6621f48fd15ee4ac95d4e131112d5594560be43de52272832529f25247956919888927c3e6668f24cab26f6b266949632955753a2bb449824d3353478a12649ca55561499ba63634ce0a41533849e31d)
(k 7 11 0x2647ec144091d7fa6c41612789057ec4c82a8c4760a7e91d78a669308fa664766f05849057eac45e843e5abd88bdc9da5a7b9057e890bfe124ec45e6aff78856d124152efd8eb141533b90899a26974e65222f3122345122194a560ca5ee20c932764e5534d8b1419268f27248889a3a89b189787aadfaed))
(k 7 11 0x24c7b21243df276d4c295f24560a47cf7456a68121e7b915255432908b0c5a59ee0af11267b8a12f4ad7688ac147baf47bab48ad4d02162977f887bb42552d4452e50bde522d445506933dde29b21228e9dc161e244c97e91d51c7ebe62a192fd4a5151fa8ad8d2622a26a84c168e49a0c448897eb244760a1293ec7df30f628488ba44c3c276a9cb525448399534741844a5d920ba9548bf5daab)))
(br 123
(k 7 11 0x2d537310bd5191e17a28e3335455e30916a23dda0a92d62b111da5a8f14895245ced4a127151152a51f1184bec3f51551887887be656a38bd44646a311151a068a2444a94b151454549b23e50bedda28d7ac1948c942de313)
(br 81
(br 120
(k 6 12 0x3140ab5287b2851b1f021d7a7b1428d878a1254bd8ea9c2957ac51229389c145e91220abd4d92913e48c162611f829b424c9ec7e0a8d087cc60a20c9f4666abd848a124c950f649af484a963b0b)
(k 7 11 0x11f2c49b20a20b1f31557130c579889858c508d44c2d570914a8a862c141a52121d2e1dc3ea2556ed25a12d9490f559f5db1589862bcc55c14409570b84b041230520476aadf61434731449af43e6a68123a7c92624e2a20c47df30f6288323f0f21e11f96c3e8a7d0618f9269176aae26fd))
(br 135
(br 90
(k 7 11 0x4ec1ce130b1e24452efb22244c42e13111099b9a5e68b09ea9e4647d111258f9158897a738581dce622e870b9d820f1162bcc82846898c157a8939c2e12414349f28b1e2731f245a9c47df3150e63e8c93e4d2c589aac798bd559e28a855bcc5590578c4d4e588a481dec7314269eab2628abc6169b)
(k 7 10 0x2f6267db1408b25ca11de26ed5582360a04aa263a7752c2de2a90ed528a5454f93b51631489bb4528a72958a44dda8b79848a34bd077768911a444af52f1314e2347d62877768bd4ba955629433af48297a8907d25cab89bb536c1))
(br 75
(k 6 11 0x127131dafb1fe47c1171fa5aae262ac049c163eff99bec9ebce12b5117416128a855c7d8a0732ae57130ab89c55dac11058f9fe31482c7c9b89893315f6f1)
(k 7 11 0x4150691bc48ab0478983130348694191f44686b58488ec7d5b2928311d8fd0de210b8e9fef13f64623efd14a629dac122a456164e4ad1e2c98fad626ab0c542d6af311e2168f0f382bfcfd5a90b1da548c51238fc554afb3cd822d4fb1154d9529d91520ab549c2de333))))))))
(br 121
(br 102
(br 73
(k 6 7 0x9d8589d1fe42e6ea584ccc2766e14a9d9489ba9612296430320616313a8e2e1cca33e4ee1237fca52f1b)
(br 81
(k 6 9 0x1fc2365a1950352932c508d0ef0b8192d29e6f4c92547431c2d7a10796ca50b4fa74858852f49f13f0cf4592a041de4a9d09f25a7bad89fd26964dca61e1dc95c1e06ed)
(k 7 9 0x4ba6425e363b50b87a7c8486b87825cac8388d439ae0643c9b90f03859330cec542e36a511d49475879293f84fc6d8a25c25d42284811cd3e27f250e7212772952c3dda7b10308781ca54a07f4093b0f46d03858528a2c95024e8a194c3c43c0dda9b)))
(k 7 12 0x1570b1627f94d4954ac5052c85feed09d1cc4ea36a7416060975891b52cf5fe28c970ff46d0b21642e2249a764aa512fac85725e4a3fc4da744ec6c4e8ff275368dccd4e4dc9ac6e16bd0978284e9fe8da94932ca9b92ac612b51fe3150584841612c51feed5581573d4a606a709ac6c54c3cee27a46c1606c506590931247290739da632181bb54ac1))
(br 85
(br 129
(k 7 11 0x84c1453bfc3f4c57f854983372c4a782cf4578c17f8f15e8c182ca44266e2bcbd92849552a530460cbca382c2c15e28e1697a960b15092a42732423992b98b054a305fe2ee454c1a1a1c87a2a4c983371299dc1d5eed)
(k 7 14 0x5092376c3d1b28c0a55e94385c3c7f87fa16a54563b1b4e8a50a53bc1546f10a32470f828c57f90f76b0415e1e0e70f438f11dafd263158b9291e251916474f94e81fe59adc7439bf45062ef149b147ec56363b40fb052429fa1e3da3651c754a4144eb258a24c9d10f8ea957af112627482a943fa1ebda18bd51c2616af))
(br 129
(br 127
(k 7 10 0x54cac57b2425d0e3b55e49443cad6ab121695897cad621b499a1646ceab55e85496a64ac60a192a72c5fa2670b14a9c9932176a6c3f55e5a8a521652ad43e9db393a8cd2724392eaf266226164ad4a4ad62b54184ea36cd4152293)
(br 133
(k 7 10 0x933051b12f46cfe1da27a7492a5290a36af49a944c8ed438bd519153b429d934f12264cdd262d4c90b592af43dd235553aed4d8b51ee9ba36af25e326363049d33a6c5ea8d4b3113646c8aa750613651cad7b09115499374550254531051a952b41a1f254853a48ced10e95a1f25053d55069328d7acd)
(k 6 9 0x1051273dd2b4e536ed045a1eb18299219266a2c20495a7264a765e9b76a1c5aa56424832c60a18a82abd9212395a94a31219c992af11541b35da93)))
(br 133
(br 81
(k 7 10 0x4555ecd1822aaaf43d9a13657bdd1d15ecd4ebb44e9050c54ce0aa526de24c4276668da963a1fc3fa049493e9d26214b659a8a58ebc427d271b6689d1264ebc4204ce499b43098a3dd02214cd8d94d789ec4e862bc4d21fc9d40a9612bd)
(br 73
(k 7 8 0x3c4cd26e16abd7883aaf59a7f0b10bd849fd6a66c6c5887b0f6595e853ac4bd8d846d4e83669214550711d64864cd51d5ec6de2af17a768578a590bb48889b76a13154e9152364fa2ab12f56a236a50b64d4eabd22a455021fd334ebb59af7)
(k 7 10 0x76bdc28f335e8589da5ea75ee0ed4287f50a95820a54eaf5e23fc7fa944c4424cf254e9feb110e7ba127f891c9636415e2bd5a84ebb4529ee408438a620d2333c3d3a20c7b8ff33789230f7338daf59a9b)))
(br 125
(k 7 11 0x43c45487bb6a67312e20a76cbd0e3c5097fccc09f60c9ce62f52e5149d19abd7bc8c768f74f884c9c7699333978c13dccd918ed7fa2c31448a2257c543dbb54a18b1d1ed7a222a523abd91896b04bd1277bbb53ea30b112256e3ac57f862bfd6a08eabdda9d1931b7e83aa531d11b9a89d8e8a325ac58baf418aaf8bb25e21d41229d22f1b8abe4bd1fe4cceaed6685199b194447eb2427d4a66bb5ee93)
(k 6 9 0x8e8cd4762b1708ec553a5299a22a9d22a8ea949687d1bd26cd8ba7c4a4f7446464a4f72b6389ee474af629ec9ea523f5091fc849f31d2ca4c2958a7ba7e2ebd)))))))

set_option maxHeartbeats 0 in
theorem group37 : ClosedState 218 (0x2100140200000000000000000000000, 0x2000000000000000000000000affeaa000000000000000000000000) :=
(br 91
(br 90
(k 7 11 0x20e5f34c7c89a4c4dc0c17e263fd237d89f08b27cfa9711685921315fe21c8b94a560e1364fc8d071132f8fa38a5ceb1120e4f84fc8c1092fc4cd2970694b8971ad3f073e84860e3ee4626d943ca0e614a8242657f9a486a169b44af448c8fca5ee5150d4a61e28a652924aa3e4e1348397c2f9e441cbe89069839070f31f5586147a565af9)
(br 125
(k 7 11 0x3e411e8b1de6e3fd2b1d1335e89aa0460ccc6096389d163ef12228e91d4470e11226d2b1d60c3c49e6a5243c55599a563b0920e116997a84251e6f1e247a5c89883a2d3248aacea0f576a44ad328858ff1f3fc8f88f17a76bfd1fb1a2d093052b2107708ea2ede7f09992d274588ba7a3e0e243653e51d0d28e91d3b945a9c4e3e2ac1dd577b27a609124bd4e1f2d)
(br 120
(br 131
(k 6 8 0x12d4aaf41dd3e17c8fab2a1a54d227c4aa665b291322531f484d213f4ac7e1626e1dcbe751fe4b51f2fa553f35)
(k 7 12 0x11d1129343c2f42f63b4387a6c968496528ebfd2625a955e8ef1309786a8a1a4459289bb152d0be18a6989d144cc96525e9332b689cfc9b87189823c774fa44ad32d142293f349314cc963a0974891d27d130d42e6a4b496af44f92334a4a96ca53514530933a99314fe160f2c12873f87c752b1f))
(br 85
(k 7 10 0x13f21e9707787c4c21df225af93b83498341908f93044acfc12b2d7ca3c4a9827787c7c8183fa2d3f2aa694764240e463e488c750311d0f3394a9de1e4a445a7e15a17cad4ac44d3650a1e2e06f9116535139fc765b07)
(k 7 10 0x314f92548f07ccb51e990ff4a891494953b888cdc7d47a7c448f9a18f93044758289a4b454091e4961a9b1ee13e93898ff0ff4fc1d1f3593f47d361170747d1e49c8990d8f9ac2f61a444bd40a6c254fa8f8787d0bd89c3412aed21abd8986918cad04aca64e9f83994129939953e44cbe1553681069476c622e4e49e6e41d0d8fa3e5a97)))))
(br 95
(br 76
(br 146
(k 6 8 0x43c87d9c44a7444a5e7f97321e1f472462164a6066744cdc1fe1a889fe9721642d3a222c542c44a6d3ef7)
(k 7 13 0x3fc789fc3da224744760f2d35b144d87cc3c8dca4b4c451d21e7b9294451d83cb58a444789ef079a886a844f65246e6b57242f52428d885275ef1111b7ba1e4d4c583cb6da5f10743d033f8969ee142858d9025f4d83e61f4725a87222f762d247882f9ff0755896c452118b1d4e9c4445462ae864350f44448531a8c0cfe53c8741c44cc616087a7e5af508987c742070796907c09234b48fb4c458b37))
(br 85
(k 5 9 0x4dd262663061f374950f0b111304f940b142f8fea107520ef93887c92d349433f40cfe91)
(k 7 13 0x3fc909fe9bc0c4da16f7085485424456a0814296a870b58891b48cbe204ed92bdd363d4f741c8fa1e4edef250879fa625196b378591b4c446eae7ad3c51a230722227a98c3d0e4452d08188cc5ee1032d4460e43d0946c40cb49b5b21e2371110a695a88ec3d234921e22276c3c87d9d0e444ed7bc949290f9492d224750399de1e818e9da25a810919f636b588cdd8a9f)))
(br 79
(br 131
(k 7 12 0xa4887a5b294aa5c0fa9594a84255fe9690d253235087fa55e3351514242065210253769295ac9e6e22735445090975466e12a97222b594c9e5a3042563aed1da142c194c9e1e09fa563f35789fc4d4ae8ca40c9d4211193cdd6a26e4acd5e30b22247c28c4488a5289abb2d8791f1353b8954dd03297889abe4a69279aa5a0fc6b34c456ac5)
(br 135
(k 7 11 0x3c9dc971822cddb371499489d8f840b0424294b05db131fe94accff2712a449f22854f222768758ecdc76a232559c2c4384ac7cee1027778859c447abe56ac50c117af72d9113b489bd4102855991325508bd11f110ad92a6188c8c4290e93be56a12b1d05fa48f78992af9292928f74ac4460bb4f29b)
(k 7 10 0x47c9f8c62cc46d0a92c8d36a112542448d2a3ac4d366291385bc489a1a2cd0b26d7a44c4dc35f20925998c21492c523696a469b13762a3e22b52469387bc8d275991310949cb59b9e2b33f82971b88ad494bc58aff)))
(br 123
(k 6 9 0x20e88a864e0ea24c449be9e1f26f8fad53647cff1023688f5a90731c9c1be2644cae4b5f24365e9b4baf47892d3c449536a1479271c52e99)
(br 127
(k 7 12 0xab15699055cfe6e2644467eab83819e0eab38cd441d56c507da7491a0e41cfea15e841caaa14cc9c4fc7910f62a753215a27e78a129538cd49fb1556871e24de120fa26f11839f689cfc3c57ab30fb2d491acd7a4c98c12a5acfc222959096a8b559c66a1f68fa0e9920e18df618d3a3ed6a525072a33759af64e97)
(k 7 11 0x770f9899c4a387d24a8910a4498c15d0a0ee9d4aa044e8ed8991e754d86f18218d3b45226224274c6958fd4d3793af48987d98e4e9913aa4945999da16aa32866a24e6293a7913f9aa4ea14c9293e4ed09fa1c5a8b2a1b1f78d3ce3352527a8f94755b8f8b58890f2229925e8ea04889113d9a65ac55583b90e89cd43b9fc2426344e6a4bcafc7ced93af44fcfe2ac8f10ef19a838a2c4093a6393a652f07))))))

set_option maxHeartbeats 0 in
theorem group38 : ClosedState 218 (0x82100100200000000000000000000000, 0x2000000000000000000000000affeea000000000000000000000000) :=
(br 90
(br 94
(k 7 11 0x1030589b5127316e41c20a0eb34f8631fc8493db79e483a54388fe852a25be424dd0784a254e27a8cc141fd4e56567250ae788b33ed0784cd52e691194b9e27b85ba32977d8a3cd4f18382ae7b2f2c49f12f1f20a9abec51e6a78c1d1e7d20a929052c46921e8da0a6d16e53ccd1213d4fc9c4fbdd663dc9f13eb720a4489f42a9e462152511242a9c3a90a4abec58925484d31f1254bd3534c4d2e9b)
(br 88
(k 6 8 0x26c84913ae9f42feb627f099bcf48892981bd49f85d9e927246103a99d52e9b4ec941f5427a89fa1cbf26e0623c9b1373f7b89e95cbf26e130d)
(br 100
(k 6 8 0x16e2dd2a47aac3e91e9d2328391f3d51e1b50d59a5c88886a460648c62a4f037a87a8f72ed341752244cf4d2a707d4287d889231f50d7a91f7887a9f49d0b72289d2bc36069b)
(k 7 11 0x27af12064e8a2c653540d3f9ec942ddee81c343de1a25cae09b92a5c3ed741cd123ed2f3d2b4d221ea09413a9ec7da0e539a5560b387d7434a5c62c6d3f1122249a061527b2e85f25c81a9cd212f0320f3f21e08a53cdd1f81d056e4342b98b3d1234969a41c9327aa127b1f3ebc4276694dcfa15c5d12e7d9ec253f05))))
(br 94
(br 120
(k 7 10 0x59a6e2054f1914754499aa3231339bc7e621669bc8c29ea29892f1f9ec1416e3214f07908ae242695084bc643ec844854e46c90c7d2e69a989712e690974f4aaa12663fa424da9e5e26c7f0f49ea647b89b1a63e951312f92e47e0e7d4fcd413697136b77d84b96f5b1194d51e59cdc918758c8974da6aa79e95716e3066b3309f2dca7b187d4dd2e2556560d163f1d)
(br 132
(br 77
(k 5 8 0x48cab35414be2cc9d92a8428a4a40d4e1d48510b49255f697)
(k 7 11 0x5094482a248c923359353148ec66b64cc8e9445593350d666ea711efb0851454490afb41d3e0a12f99c83966550892ce0a155f6854783f96f879e44de0a41519bfa7aab0c64d5255b9051d4fe167054d4aaa15383fc1442c64828a741c99bed379a9444dd4e838957d8fb2d99d2e6924e48cbe448954b8c524679464972860e1129e98cc50aa8f0a199adc8c9615ba5df67d))
(br 96
(k 6 10 0x11b13f0f21e49cb710a9b769379ac841429b87c349a825d365bc0e630505387da5d370f99c744f9ee26a8ea5cfa2753719)
(k 7 11 0xc926d0d12f19049eb2a7232f7398f7112a710f9c9192c51f246f714e89c3eb23dcce974da741b5ea428b713697768ada5c4fa27230974d89729cd2b3b7849c55d44f28f24e4796e2dd2efb26cfa0ad2ad1f479f42ba5e9b26e25485b286da69a6061d4851924dd143c8c90c64da5d0a29b19232679289910b192866a6913e47889adc9b4b9f5ef21))))
(br 98
(k 7 12 0x3ec3dd3ebf166125769a54ec9081a1f7d4753227f112072564814f0392b26a29d156265ee4744790eb32ac9f87aa494881ca5da27d0f16f038290f8eb041f63224d030ca4f682b71269f27a7594853c0c34a4cb70d2a68fa9f8289891f9ec144ec9592f10b78195d49892aae22083cfd575527a99a4e3b09)
(br 118
(br 129
(k 7 9 0x2c458c9c4c642b70da56cf6a924a9b10a21c58a5d3628552b324e25ca115305a896e1b44ba4e912759255a9c2a30f105a89b64628aa88b187a764a2844eb2442a664226f454144cc845888759c9552bf)
(br 123
(k 6 11 0xc92fc4f92e2633748c54d242a61e8ca64b15f9928511959827647195fa4c9290d6084ca146904da7cb78997e7d26e24cd218cb764a4642a1)
(k 7 12 0x44cb32ac2a5ea5093a15d0a9f075256426084d8b361476911324faa426522549827d1259c889c8c4fa5e42950f24d93793a75ea15658a742ac3ea7cb77a9412764a4fd2b2113e08ec4dea7d5bb05420d2972842a8974da7429e464b9213491917ea93da644667227552b11363057e465662364bc84c15089b2a5277a8205829b18327182a9a4a7d0b0f)))
(br 122
(k 6 11 0x8685064299272c92c67a1831d4a8a92dd2715264963513e8889567523a0fb414764e990974d89793ac53b0f242549925883046d8fd352a15697132589058fa3c9b2fcfa2642829b4bac53b03)
(br 86
(k 7 10 0xa2a420b73ac85430f0971e4932867b090b7a281b56e75508b70fb43a545b8a9909d526f1075127455b8752144990b4503aa5c85a2cdc42a9e324266b0d10a548ab2dca98198211fa093f8eadde2464b707f42ac61305)
(k 7 8 0x30410b13878b71f4a981d149484dca55d3e8930b7a2c7e3af111d29e6e25d4d475f6a3c242acea21e99324c620675123a2b2481a64aa1d4215255fac487a655211ea1103424ea9712e232a781b25369d)))))))

set_option maxHeartbeats 0 in
theorem group39 : ClosedState 218 (0x2100100200000000000000000000000, 0x2000000000000000000000080affeea000000000000000000000000) :=
(br 122
(br 135
(br 91
(br 71
(k 6 9 0xbd2c44a8fa6121231476a54763165a25cfa912a46292e47e464b453c7c58993518390d4b5f2b50714943e953510f95a8fb2d228a8c1c9fa624bcde921324da2ca9cb5f66d)
(k 7 11 0x8b24e325227f12e4588b4389f23a8b29bec324ed4752221cda142ed609dc98896ad60e1dd53485120fac927e29e462c60e7cad68a73113459134dd4b8388913d4b512b53041a4751d8f92565a91538893588911d44b0476aa4eeab0979097a1ac4894128ef944a9c2b8da9b5a835c1c304a3aa3073bcdc1ae0e47d36712a65188925c6d305361b523142c13bc4cfb0d))
(br 79
(br 118
(k 7 9 0x7d0e625b133e9ec90a724168a2665a912363d88f14f1b5989bcb60e195274ba1421ca73d87f10a3eaa527839274b9e44847550865105a29d5220c21a4cb1b2830d42b040f673839258589cc8cc11ed52304839e44b47d38a5e4e9d)
(br 136
(k 6 9 0x1ccf226d0b5aaf41e42ea161208f46cba850ba795acf417b452a5218fa164de7a7d0ee4a8b558831b15272f8b51e50e21693ad4474f2991d4fa9d)
(k 7 11 0x11d20e4d81c8e29d9393162c7c7c98217e62a76630b0fa22507588a0cb5f3511821f47f26d0a2ccf95a8438bf0b4ed6496ad63e56a0e61ceb30521af9428849e426d12c12d57a0ee4bcfc42cc52fcc4fa24e5f1f439af449cbe42d22f91828598a39863488753ec753a6f1568d93a17e611dc86a6c96a0a4b49d8eaa44767296a8ac58f86090e46d5f53a6c55ace53b14478a74ec9e7b23)))
(br 75
(k 7 11 0x2c4ab0de64c4c59a2605a9a475bbb241f6ee0ee7d89af45a8bda399276ac6a27f0b17683a9fcc924296a641da852d65ab1478b48c61f4e29912d2fac53b2721a478f94743e95c3e8ea2bc342fa3c23c611f28ea24de3aa757a46d0d21b0905738a75629b)
(br 83
(k 7 12 0x1ed2a0e2631ec3e4714da4e6f44ad40aa47d4c83cde4e46c5185a8439834d164e314479126fb7839a2495289e498891a2aea2a5218d86297e21d52794e84da4f532548eb146291d3e64e5fa765a9916a5e88eb0421c554ecc6162658aab12a2a6ed1db451f32d4887912722c39a3cf22a3472a31b44af48da473d434939364f447c9c952268211eb3136f9a9cb56ac9)
(k 7 10 0x5aaacb11322845ea5ab55892d6489d76c9c558ab3892d4766ec5076c75321c49558aa450881c15220ea2ea1d3a26e7b1f2b289ba28c596a459226e7f0851f5528f10d43a6c4951e43a7562514a9cb5210f698cdc2f83f95223d8b2d9dc1c43552908a93c8c59682fb150b4ea1d32bf)))))
(br 132
(k 6 9 0x16aa71425a92e8f07d1753e09162a7e0a2367b25d2358afc3e8754e86291e7b27c4f9f448d56479a57a08f5aa672329aa8c9d6307)
(br 129
(br 95
(k 6 9 0x9b0e29721c13a6d438b12d49d4bc944390b4c992a708725ac591a4224543246c594c1c8593a2750513aed558b2a83454b5214c8850fe8592d0aea762a459241c5a87143a5d6337)
(k 7 11 0x9396b3711f0548c5092e990412661617d8aab12249d6ac90225235092e42d6a8f9b81da52a1087538b1246a74dc342445aa1d4eab0993e505489521b54127ebd2c49f86d96be56a8f8fadc5a9925592d13f2f90d3fa84324b18691f4fe52b513750cfeab5b8b1cfc264b1968b18693a55c7d2e49cb70b79184c9631f0d7234a8539ba8448952ab12d7c851e5a7d58ad51f07))
(k 4 5 0x1052ac5093582af44166e0c582cdd3ebf))))
(br 132
(br 94
(br 77
(k 7 10 0x8f26a8ca4628b2525f190ae5892197cb52e24696a7496c356a44c51897d0e6b2378bdc42a4e7b88122422646b55381bd02c116a895b8630573e9bc8d9e26920a4292a214952d91341485598954946090b2d4ea04a192f25f658693f56d338e9d52f0f)
(k 7 12 0x1132633711f27226077a3c4cfe93a5c2d45abed1e262fb12a8f87adc154b74b86b4f90b246553151ef702568eab0a3d9535559a51d5b85a90d4761f1923ab712fa39fd2e2d4c52c48916e93d24938752c6322d56e2ad8a5f0ea0f2ab62962954783592ef74fc1c2a25391ea12d66e24727246770a144adc51ca3d966227d1d91a9e1e48c2de4a9aa8460a5a91bc5ee73))
(br 88
(k 7 10 0x9b4bbdc4bc1c4dafc23d6f052220eb234d88c92f0d8389b7b90525d6ead0f69e8f72fd3a11323d6e5f9f60a2264da5c43e8a4fe6ebf09b4e88c9f49b47bdc47adc9da469f945555038883586b43c0c9ba2693cfe9b079693f48c20e73448fa2fd075092381d361ab5)
(br 91
(k 6 9 0x20e5695355cb56a16596aac39ad45a9d58b1103aa5d0b4f55a1e444a0eab62c744fc8f11e9fc745aa7e6e26c2849747cdc4fc4e1f05)
(k 7 9 0x41c19522bf62c741753a9688792d83ad498a3634afd8b1111b5a848d6a4b522c59b82ccde26e233d1029512d91847cb53d88b161f0526e4b8772854e2b4a118b2d8288918a85a3c97077a790b43a9e220a3a6e89828890874493b3788b157e0f63493e4d58b111119fc760eab))))
(br 137
(br 123
(br 90
(k 6 9 0x37a5cb10bd21e7524e1ab71e286a7c21ab77c92d64a4486886b248da5a86af52e0cb354353e7d026d629d9283147b649629d969411632d16264a6a4d88f934935bd161a87)
(br 98
(k 5 7 0x24a8712d2068ab70faf10969a54e10228c9578843cbf534ecb50ec9)
(k 7 13 0x1523261625d3625cb112d4badd5b0d12e5b860ade1a3049f11951a42979a84863614d3a9aa1a0ae42a765a9709596bc536bd092a1d325b9451f5234f8b71824b491c84fa595254d494cb5229f508878de1265f5ba4496a424ea1d9224d1109d4acb443d82132499c486ade4246c27cb74c942652049d969f451e1e9b10db284a9a42dd3e9f8552dea6571368196a452eed)))
(br 135
(br 91
(k 7 12 0x4dd2704890ead3b97b3115a50ca48297b2514e485422467c9dd5a1e260a6d7b0d03bbc67e608254fac15e84bbc54556848ab652156c162c74928509de42142a983850c852e28582ed2a626d2143486c8c1dd0e589374fc145597a5698b1d8f8c90e686ac44360aad0d2c5136bda884b9f43ba445160e7312eab768ad314b50b53ed3ea115a48cc14a9de532d)
(br 79
(k 7 12 0x9b0919f5529d0f924a5dac8a924e9b91ad44dd5948ea22d47749c1e25dac90d3c647514daf42466e23b1f23a3060a8fa532d408a2c743ecb646c512e609521523e8c14d9e43ea5c9293790a53494283fa5c9b5e87f26c21a854db043eaa5420f24ba14c512e4ea5412e7f1c4a94284b9c47f4a8b31bd8a9116660a6c3d941153050f226f0554d260e49d194b9f65aed)
(k 7 11 0x69214f10ed3490a792840e3433163e232771a65a1fca12a72d48aac26e1a2744dc85da3b49d0d2b515334b165ac9131788989f244a759222d6abd05a9fe3e2065a2753221a8510249e472d0ad4ea6d6213b2d1370543592464a39fc3c47524681af921274de1a4869057893a6f21a75a88566364ec950da3a6d7a232512324acb45089596a444367e4b64e56e327d0c1459021f52d2b23ed1d454ea6dda97)))
(k 7 11 0xa12f4ab20a4888ea54b52753e2b53218b2d435923053148d7a48c6296a6720a970c92b4bd868c14e63a54c4a98a9b13e9796d5c28abd8686b1dc85a6c918283a9dcbd2b2b2ab63b3f5b85ea7ec527e16e56d255196862cb52215224cfe28d8a9f3ec160ef1)))
(br 142
(br 120
(k 7 9 0x97afc26c5ec350b5383bcfc4fcee871329b14e4aaf49184dd6d2e0ee85a567ead5bc7c26d3e13f3ba1c9b5b89f24a994e8539224d284ab11626e7e4badd5a075ada5c7113a8f8fe2752ea706096c9d13b1f4ba557b0f)
(br 135
(br 77
(k 6 7 0x152750be2dd4ead14e4f8893056ec50c15b92e9509720b0d20a4ba0582bd075255254b83aa4a4aa5d7a9d)
(br 72
(k 7 11 0x12d274ae8a1a329596bb44086918296a057e0d32d3ecdec520e5388ca74a2ab63e232ad12aed96aac23248d5a62d163e1a44d3b5051233490711eb32db165a991f2448a12065225307206baa2827f2d4a8a136c1cc125dda1654a65a90a541a43c9de0e4bd155a13f3c91345102c109f98269204f2304897dcb58ab7)
(k 7 10 0x16c4d4cb145b8f62dc29d6e4db28ab27eb762ab40b73a9e55a4ac84628869e4ab4590b20f3b18a4ac7c1e51e55c467e3144a98a8f12a62aae5aa918a4a96e25ac52b556c114e204b1266863b44b97eb1264c61325593a164dca70bf3b94e75494955485d05d3ba9c305029f25a26a658a9d)))
(k 1 1 0xc5)))
(br 147
(br 72
(k 7 11 0x4bc3d0710f2ea7c8192987addf221ec992ad425b2f64887b264ac504fa33077b89badc9ba5c83b260609f94c1c9493ec10a29f6a26093796a5e1eed05766e7cade062d4a992e2cd5347cb426f2d3243165a795392e991f2b716a4dcfa25cb33e553968c1182a12a72d76a7e1f05)
(k 7 11 0x27c25c409bd7a275930301f2615aa3e3eb711b16319237255e9da8885f0de4ba37255088c85bd1449c6e4abd08f92ac50b143968a289758a764b115abdc5e8ed2d5921f2b51f2795b8a7c8cf94f825ea6314ed1db533ccb417a4fc14eda2b050247c968b51db494f97c769c49896725478829da8b13e2c4b727d6b2d13ec194896a6291b243a9da4956212b2d25f255ea5d3b0f))
(k 7 11 0x192a781b1490bb409d4baf43153ac918abf1324151eb78184d616c521653af44a95a524950aa85a9d7b0578c7c4b49f3c58a0992c60685afddaf712d3e496afc3ea5a78a7cb70a79e84ed965ac96287d4b496a54588f15bab60a09ca052e853041f28948e5a4b451b254e9d1254bc6c13f2382bc57b0f))))))

set_option maxHeartbeats 0 in
theorem group40 : ClosedState 218 (0x2100140800000000000000000000000, 0x2000000000000000000000000affeaa200000000000000000000000) :=
(br 123
(br 77
(br 146
(k 6 11 0x4fa0428652a2bb45486727e7f50a648781fe8e40acc97868895fc5a9ec42a7e8a4f45061e85d6d238daf43b57a436768888ddfd6923694c3e162053ea51111430f133a892303948bd42ca0c0e368d)
(k 7 11 0xa2a6a236b596be44ac2050b2d5e8819ac248192da7848d4b039890316f0f2068797e922950f27b0b41ca494a9e1f430db5070d15b8d829dc414b318dd6c7f252ed8790f16b3d91898d6c5aa0c71968b514f42a920b642cc6b65f14a8316a96a868f9c68b11))
(br 73
(br 133
(k 6 9 0x94cf48dcc44a61b4f1c49589eca6ee4352b0aed9e536d9da0c4ecfe3e5318d93b5353194cdc4e891a789da68b79890d2368693a5b15d51e1a7f21a8d93b55103489699dcdd4b25)
(k 7 11 0x21a8890d0d63dc4666918710ff9aa7b4903d9fe1a78c962f4b040e869aa944e94a9a93739c8e12304f9868f91427b26a1fd1aa588cec84a1a43509929091fc3fe1a8329a5a54d3f91b2521271a18495ff1717b09169504f93fc36a20ffb49377cc345aa6eb293f099acac40cf94451b1b))
(br 61
(k 7 10 0x276b50b59dc2c88aa42d62e84a769688dad622c5086ad50b2349d8e62f9fd424d53ebd0858ff255092554a6442e4a26f254a4fe4249bc3438a1642cd610db2a17373fc957a0ee46bfc428ea216916296c388ea4258a4f9cc4364a7f9d8a91530f0e2b50be7531494929878b39b9fe22a5)
(br 65
(k 7 14 0x11108d88aa435a16bb8e6237117f87316e769f10b2223c6064bbb9fe226761ff354344bc95529921a4345bca48d90d2531bc59cc516464350b9488d0bf0b92ddc94bfe0648c26b377cc6c5b9353b51a27b0b3fca4276162747f468694f82dc250bcb8f125284a356922c967648c3e6461cc40c9f399145fbb9fe2dd2c43529bbc2c94a4a2e65a66e1fc4325a5892da6633b15246c6e22a5)
(k 7 10 0x9725a9291e4ac573f8959254acc67f5083fe2ea59aca18be2128d7fcad1b4baf4314b642c35c6cee17cbd4442f9174ac94c2e4a633fa9442c48adc4445b408ed4450ac510f859638da34be4945b98a35cac62c6dfe9f)))))
(br 133
(br 81
(br 155
(k 7 12 0x1091118ec3c44a1b032071b27214b39224f619d174fcf110947eb63fc3c274b52264b0325ddc09d378fe49994599dc5249488a3a95cfc9a3d446d4b1118252b141946f529fc8910344a4c6e3c43d93a49af487a36f502aeb32552c0c496062346513e9d849318dc44bf4f23a4761210d60ca5258191f3d51d87889083449dc869519abe6373b)
(k 7 14 0x4fd1710f9eddc2128dc5e9e3710f5ba0f3b24294a62a39310bd98a1a9b0f594d3c78bee2e223218392121e4850f54d564d5e23d481cc65226af58dc5d07ad97c4482354b215bd3a4851d4ad5623f1d788a389b8bcf51f8d9c45b8bb9dece1369dadc8ed9e6283a0c4a6064c55b8d91b8f85f1414e5294ea371715694adc408a54eade8dd1e1f25))
(br 129
(br 155
(br 73
(k 6 8 0x264394cc226d25acec99a56294b5add3c53e660beab2dca54896a4f21aa78f2294f94ea12424f9408adc94a8d942ed3e627f)
(k 7 11 0x9d878672dd22a514a870a15e8438ac1b64a948ed4a7f0892a53209d3b9fc86a129887f1313f92eee5f0849fd6f3b1654c4b68752a0cb2a1a12227a0c989312ea1a7fbb89993249533469dc55525599f22b284909b4909a6c9531529fe9e1d49d244304a59996c174ae0e2a5999fd0eab))
(k 7 12 0x52a0c930b6ab2aa5564a4963e295251254f54a832ae1e0f159906a512fb6a4aab3390f24a129369332524b0faa9e27fbba1c49876cc54f07f24cb398d6cbe388812ac2ac9da8ca49889f1b92c5c9492992894cf5314962e09ba0c963eb7))
(br 135
(br 63
(k 7 12 0x99933475bc2b641a963af1147889318e88eaf6aa27e3aadd17272ed11f9cafb3d529317aaac45c41ade7b290bd4a67e4fcf622e20cef7721c8b87c8ecef4f55845d5d52c7476925673709d14a2f5675d9b88ba765325)
(br 51
(k 7 12 0x8da6c4dadc1da8ec7d564e88fc76528714a5e890a76227692f7adb4989652d67a26d7a7aa0c12244ddc960774f4f911438204b6c58f51f48d1e4ee5f27ec9850a7c8ed4cb6875582353a62aac874191d3d494a3a893b4f73709b5089b5e8b7111b398aab988a108127d3b11088c753abd59888b1420cca40a249baaa20cca46a754b25)
(k 6 8 0x8126a7c27a43a9452ade76830794f852a84bd8b8f14a56e9b04e93277a787a97cb74d9111eac13e41de3e88a950eab)))
(k 5 8 0x14745d071561eaa7af49fc466f090611de6e1273750a7641cb2a9f375ebc447e8e0a53dad66f1b))))
(br 98
(br 141
(k 7 11 0x11104f166475827c9dc599f26740a741dc445f26787838d3c1ee2f63126452c65951a347c86716cf25487c8f99183e8f723a7aac4c69e40d1259e465751a648f91f0ff446b667ab84d86f5b12624ec6a38b88791f889cc84a2233d7e6e9f024d63389113da8e2e47d030a20f9afcdeaa4d5e2a323e47eae3e68e51c41e5e6e733b94740c84c4498c7ccea5)
(br 135
(br 85
(k 7 11 0x22e5f4c9231073d47df331282247494c5ea48e8a2128d9ec448193fae878d8c78cfcc12229d9e8f1304349324edb68b290fe2750988860846a94c1b2a633708d4c54b498fc748890317e4640c5493b1159846c44234e31f1095b8ce691471ac7fa488d88a3e7752c9445d438e952475230bf074c82ce4a518fc4fa46399a48896619c3b609dd1b2d)
(br 77
(k 5 7 0x56cc11b44f9035297c438813c44cd1198ca56e831174f91140d4a16d6f25)
(k 7 11 0x11e4386952d3b2765b3ecfea5222252912966735a7c295fe0e62da1c52adc1ccf55bd2cd62941dc349ad4a7f13e13b1d5296e768322e399174454a0ae25a753211a735b8348ee63264b709d88a7c5b86b4f96e9623e8ea94997d89bc7c41852dd58276ca44f89d4ccb4a29118f860cf65241c772649f0ca424e6b78ee248889ea743bb065296db676a3)))
(br 129
(k 7 12 0x8fa46ed1378b9378fbe509055c5ddb2d12b1326b518735585193d14749a59ac5184ea5b7758cfeab078a5b5b2fa6e2e25b49147378fca40e23ba943694a234769b8f869126518529a48da59ac78af62354f51aac276529b8bc94349f21338bcf52546a463e53b4ac32ad21cc92a8c39a9e7f46aae6e2ad312cc5956737099b28ab46c1e5b11)
(k 6 10 0x23a20e8d8896e4950745c4f6233752c241573704985f379aa94b08a528eaba7e1ee668d9bc44b095b0ab339bc7612a3))))
(br 118
(br 135
(br 91
(k 6 10 0x27f1f2ca52937339376086b2ae7f210a588855cfe3e1cc4d93227e7746aae871d28a304ea13460a7e8352ca47a84caae872d1fe28d322351f5284a4d673a5846a9556294891e53725)
(k 7 11 0x608c19ec84ba88560ca43384b95ca3a0c4bccd3b2508d7a8ad95c529fe6e486222664ca743d9573f92846bd51f283111332d0974e853ccf4725ea60c27b7fc96f6a909dcdcff5293e2347f5989927c7fa76a54182348322f2552a753614a4d494990ff338e68308792a6c26cce264ee439c408a4fa1d070e277398a549441a4a3733a34167411671d438611ee8e27f378b9fd5743))
(br 129
(k 7 11 0x9316e3f9264516e41cfe6912624ce65193741cfe2ce97979575319bc84b73b0b6438fe2641fd1aa52e6a9418a8cdcb74990751cac5dd413f8b31217f95194a9483a2ea34688311aa5549ac8b96e4955223c5495ea609d90a63370f560c7e8222f2d23e0ff3717e2f2914b110b37a81fecb3752c841ce4251899cdcff2546aac2750e12d909c45bc963e23496d4c60a4696ca62e9b)
(k 5 7 0x2636354c2347b26b1da5bfc28c9ba66974e8a30afaa4b7bba5e7f11)))
(br 78
(br 153
(k 7 10 0x1117fa5c46a8c4953645d2341d46bd10940e4aaf83d62e734d88babe8d0f58ba6e624748d608a9159979fc4a5ea8d83aac43c4991f4da5c494ca196aa495e27f9788ba6c448e22f6aa3ec7d8ab389dde3438e9174241dcb238c443887725ebf1d0934b8ab3bc951aa5)
(k 7 9 0x16944517236a92827a921516221174cbd65a8e9c457ca98d81fc8d7abe4474ca46a95573706523a8d3c54a14a9b4bc941f2ab2960613252c0ea241c7fc6c7a87f28e4b031250f590a0e07434688197c20e36f524659c9440eaa78a953729))
(k 7 12 0x350b716e71879172dc2b91a7181c9483a2e4c8695b83c60f3521f1d2691b9b89b13252c350392a8c8885bcdd110b760bfc86a23334b946788469173faac9bcb452b06063d50324aff123246977fcd42a3038ba6e363e50d21ac110d96982435e33314316a4cade561f27f1f2b726e92a35561575bcf47149537031361dc88cdc9746c6e3e93))))))

set_option maxHeartbeats 0 in
theorem group41 : ClosedState 218 (0x2100100800000000000000000000000, 0x2000000000000000000000000affeea200000000000000000000000) :=
(br 123
(br 82
(br 146
(br 157
(k 7 11 0xaac2c1fe968d13985bb42247a469e2c50653c4e20fe6585939244ed46a4c469095164678a6c469124290b0d634a352608d81d9440e174b418ff3c4f64241ec2c58c0c574f69ba97112973d2d911214b2c0c818f73709fa0ee74b3c4feb5222869217691b2bb37236b110a8d26c7b3f87b40c81b14ed39aa45153a40d6a5490d8489b4450991884b144266a85a1462c0c4498aa99b909435e2a3)
(k 7 11 0xa911a8fa229d10b4ebb45a81956a54d3d639b826e074d2cb3586881d35e22224f9ac91cac4449358a6c5754da1a72206a324e6f0b4ec2410346a4c5453546c6c88893468b11625b19cba24e8e9b04d9e91a2363e0ba46d6e227b5a85e9622f48d35cad1b04f17d629b4e82a2a6a0d1b030f64dc4552ff))
(br 134
(br 157
(k 7 10 0x59c274a31ae7287ca52111a2754640ca93295313aa37885ad46522870f165a6bc6425cc166ba3067287ca4879e321b6a0c4d9552858243d4b1fd6aa7182296418f6b528e163044e91b60a4c7b036a4d827309181a8d1a42cb5304af96a59582831e24aecaa32567b3f9075355337)
(k 6 9 0x9acac9b26a9340c267174da9c08dabcd6573705aa0c539066b232949524dca9889ee960f68d2a454a329a98c81a0e5626695a0c2d49da190f99a9d36ff))
(k 7 10 0x212a32220a334bc6121269f7fad41ce12103192228cbe48cce4466b223623094e881c6439c25822368fb04444faa99ab149d936548a1a74236061dc8d7f90f9db065216254bfe3213626d3a2332b4dd52ff10f3690b43d8242c8d4e93754cee42ed)))
(br 132
(k 7 12 0x9da7e1a214937f90b16aff62a344f85493a9f62c444b8fa4d92d62824c7b969f44e84ba765a86a6d6ab107f9a89b42816c6b2f8f67d09988da7c34be4354e4344490aff92a6d6a20486907535e25f13f48e7614592c64c526f35ad9774fc9ac8e567326a21a852f88510a815390d92a6d4624ca792dad90d42d4e2050b16285dfd6514787a466192a6d3abd)
(br 127
(k 7 11 0x1372113e0c52851a9b0c53d8e628287a15369f0ea2cd0a9376b044ca4a40d3b1ec42a6c4d6427d76aa4105454d92b0aa48a34a911a58a6e1a24c7d10a2cd2628b2558a6dda1671117b2562a74928a90ea974184bc444b9268d4d93d4348d860d744299d368d0ae9a5664bc453e04689dada8e9748d37255893712eb30466b691a144ba9c719a88dc8ca3a243484b5ce8e9792a6d7ab5)
(k 4 6 0x5145893f1b274f10814c98249492ac53aed))))
(br 120
(br 82
(br 142
(k 7 11 0x7b26d1b30428c155562aeabaaa0450cbbc661e715e8a312e7fbed269d2760fb4bd0d1949ca424cee1de2e14e3bcde362849baa42649ca057a9d87846c931029d5ec5c43d1b3b89d5e9273751c2c7d8c11f69d4fd2e2249714ec10ee4d92526e629d8783ed0bb1a2449b0485a75471f)
(k 7 10 0x1824ed09519f4546361ff1f4b8ae9270b31546bd07d033a8cfb0b9489dcdd298d828e533b12e5198a28e62bd8fc14212975389d9dc9da8d8a126a39482d54e28d8a6da692927c8f833a0ca38184ecef03206679790f4fb153b2529a9289b156771a47b5392f24b1f0b59b84b13a773f883a744eb046093a6d51c2e770d))
(k 7 10 0x11f928eb1d29a2de0ab516a47425c7b99a9ce60e646d4e97275fe4244c54ea3087cf4aa3a87fc850a97109968978ea7536bd20a494a719292c5c5e8ff2f819051254eb24bd8787706ea7092a76626727a64a0a5ec3c112c9928c182c0dfe0b528e7a96a249125a41e6a5652d4eaf612c5))
(br 96
(br 129
(br 82
(k 7 11 0x10653c2c28c39cde333b13785a5f091372171b9e81470b4e9954d98a42f512f4de7a24d1a10ba6cdc1dca742e6f3d1ff29bf90b09155cbc42e6e544bb4d1268d98c1442e6e08335a173b9489dca483a0c4a51a85cdd2626d0b53c341372f9093912648d37211369792b46ca5fe16e4da468790751ca41acef219d8851372f20a69137484d28d11f9bc2e62ed)
(k 7 11 0xaea45fe4c63e9342c08d49c15feb523e85bd44a5463fc7fca536c5049bfe0a11b05424ff6289d415eaab0b78f83898a9b23e8688d5053182859a1642930ee19d0f4851aab7f8484ea1feb34289b42d3a931421524d95d0b4eaadeaed))
(br 141
(k 7 11 0xff27442cf94ebd48e88291a938489d7a8234ee737fb1447d0b828ff5a89b1371f1470b7a8ff08d48a8c47d4e23a9104891a9fcd67b099b9cd8a9f09d0a310a7f7ac2c9c8a97ab162e1fc8f9cc86a3a9d09d5195d22e9bce4a93f89347c0ee0b3739b14ee47486c7c3e5ea8ea752e26c4f9fec527b054351d0ee1eb3d43450c762e7f13a1561a8ea5d4ea5)
(br 135
(br 82
(k 7 10 0x27af51571d20a272818e9fc55a0a1573925e3a25c9ee4c8fd161aa70ab9e89ca049caae3ac523e277298684ba6246c7e3a21632cc4f9475ea9d21a2ac65908429494b835a14712da6c4de425ce527b7f825deb550a4ce63e8d2863a10e4ea0c275063d9fc2760e3ba8e76ed)
(k 7 9 0x21536a70f540c2c4890b7aa7442c5b4088ea6dfec51fe1a43fcf685a1dea1fe8510a5b4dbb43fc877698a24440bd5463148742476a1a40bd5064a4628817ace4974dadc8593a2747507d20a5b50bfdda04dce63b1f2124dcb58a1022049127a744e8ea13a817c842cbe4f76ce48281fc5b3aa1c7d76aa5eaab))
(k 6 10 0x4e9571d16155c5c0d28d9aa0a4ec932573d8ecdd8a296ab2328e8f59fcde16a320a50846b15460ab46b156e13d9b9fc2692f45e7a1ec9b4ba9c8eb1412e938ea754b33))))
(br 90
(br 132
(br 88
(br 141
(k 6 9 0x92a0b3d147206a745e7a27b0517a81c95135b22e33c8c19cf619c9ea1b174dcfc2192f1368cd667a45c46cae8e97)
(br 75
(k 6 9 0x7fc950d1fe4e8ff5ea1a4310d438932dce6435372d111879fe1ff5b3ee5e086a5a06ff4be5627ea6c34ff8bcf417c9b1238798ece1ec9b8b9452970d9f84de5a86ccc7f896c655139d2e5747)
(k 7 12 0x14504b62e95d1d053dcdc09ed2cd717a6c34434f6246bd2a5364ec869ec9fa6cfe28a869ac44a7e91a6c9e9238287dd4486d0d19a39ece70f0da0e7373fe0a41cd607fcae0a434d73315f464ff4bd17529051ad133d0ca4ec2d0613d52a46ff45d3703)))
(br 133
(k 6 10 0xb313692a257a29d1752c6c52c7b3f8a951a062244493aa514ab3146296069306729d4a29cbd259ee9e14ea52074d9d83fc3c52c0d0f37)
(k 7 12 0x81c9438c44accbc4d8a51129b9789b46af4235361fe4ed34b491a2366b0d5289dc349d22f1b11a11b51349254bd11235129b0e61fc73449ed7a2369b2ca731054d8a33dd34206ff0f673ada964bd178da5c1ee2e45c1ec9b8ba5e660c64fa22732761e4bc6b819354bc9a89facda636a59ea9c3488f3fd1a46c25a9e9ae1e4f6371112339c153ec5)))
(br 129
(k 7 11 0x42c9490d85cfd1b14e2173729e4a9d13f4b5f24fc4dcb51a2dc2469b4eccc8d89d4dc7c5b9270b5e84990b53c6c389364693985a754a10c85a748598b1b14a4b8f910a979689dd0d0b4ea36832d22347d7c94a234969c52e9b58bd42f4f22c48c98a5b10e538a52c52e9b4e862cf49194aa72324667a8fa5e36ff)
(br 127
(k 6 8 0x4e94ea523699c8c99a36830f5589ec444bd92a0a414b728ab110699af6461b4834cc9d0f69d89ea6e46a7529cc8c9174d846bd4f60f6a52f52353858813e4b335ea6d3a97)
(k 7 11 0xfe8f0b1cf63e8d9cc5893a13e7353c34479112963626ca527c5b94b0d17a5293d5b9cd4e4445164696add8a4b496a8b4342c2b8ba4b525a394b5127e08fbbc96a262d3b8d8a925e5a830fa1c52547a1a29c7f0f930aba5499c978da6d6224688a340e28d4daf43fa86858974dac412f47d464a4967290a953af5))))
(br 118
(k 7 11 0x274aaa0a5188d3995448e1a07352d4d3726f395164a1ac8ba5eb325c2aec7239089912e59936b1166ab96bd41e43ad068a58d518284ac9b2aa5c4be0a1ad1aa5091aaca5358a54bce452963288f2a0d164a2ccab12e990a22acb346a9642ff)
(k 7 10 0x12329a8fbfc2ae6e859092ad1f7fc141670b828a6cc42ac9b99c24276468fd144ba3f2d58bd425a9b58932c52228ca9a13b311314953b5908fcdea292a134d7a85889bc26174d216a8a360a44497936b124b1f1379dc2e1aa5))))))

set_option maxHeartbeats 0 in
theorem group42 : ClosedState 218 (0x2100100000000000000000000000000, 0x2000000000000000000000000affeaaa00000000000000000000000) :=
(br 102
(br 123
(br 120
(k 7 11 0x224952525ea5a4b4bd898ad25486cee3e6b09f1a44acb60e8f027e8a5a9ae269312940c4c91b2d839434b49389a0c45a162aa6a25d1a5e88b0febd52acc13e8187586c7cb6094c0d1b1f4993d23f0d4b57a9b)
(br 90
(k 7 9 0x6543449457a882947713869ac3e6061c57a1e47188a3c8690d17e262467ccad1e930468eb1183852c95117f8753e495a961a4ac9590b9392d9dc1c86a1e535ff1394a0c40e3e2065f4241c63f112532547842d12bd27e56e2e879d61a9b)
(k 7 11 0xb321227c7c97b7786cac88a4f0705b435171f1455ea6c4a8399acfe48c4c358358982532d93c1d137ca124a42934b3588f24d4b459374588881c95394b40939ccae2e246262573584bfd1b2305b4690296a968587c8b62250716e772d07fd6d6628b3b83c4506515291f24b88d59cb44fc7c1d50d4baf5370f)))
(br 135
(br 133
(k 7 13 0x49d3904aa6f1755cc4ed090aacf138855c85069bcf441939ad8c12252a28c5649da735b529c45ea0c5193628e3e957883b8712567f1f304b355851bec33982adaba2f67e8313bc0ace6f1d13713655a563e29459cdc4fcc19ba0e7b291124254a1566b8f95353c3cd6d36122ab157090c5559e56725)
(br 118
(br 85
(k 7 10 0x3cac63b88d9fc7c598739e8bd14a779f8572ca8d50583210fe19c7929f3f8887709a294ef3f8fc744885b182774693f4aca43989158cce1fd4723e6b9f846aa481a45660e76323f3f17a794bc944a93f8e83986a774688311a6b60889d7d2e0d653d133fa35672d)
(k 7 11 0x11f05b83a34d7291122255244d4a27f133f894c1d460f2529833b2d83fdeb1312d4793b94c1cd61831d4852d7da0c9f8fe4f92e52d3b9487aa4a4f89f32a347da5dfe2a4a0a3a96bed1eb3041b15824b4794a4e62949712f2d1e51e9b))
(br 98
(br 77
(k 6 7 0x46cb43bc941e68af90830b72539c441672d1831f2d91f183333bc7412b1f3b892d3c60a4a1e2c14ac7cb729)
(br 85
(k 6 10 0x11f9fc443e9e26087db6ca426f1f94819d1a61426233d23e26662f511f235115283ca35672506b4a4fe50484a3622182839de3f1d0b392841d2a41d336520e59a362241cb39493f0eec12ce3b2d)
(k 7 9 0x608a509f6096e773708e9fe767ac4c424c18ea5afb03065a89a0e763d494c1cd63c5f6a302da369e2344a64e5ba58469a494a3aa512978a8c3589f3f8c14b6521831d10228d1b2dad96e76111adc7440cb5f6b3)))
(k 5 7 0x3e44fec6af9a41ea8d2d4d73b3ec2550d7c87925446c960619d7a9b))))
(br 143
(br 129
(k 7 12 0x94a6c23d0b4583165a5064a8d42d36f108b478f9252f106f44d04448f962c8d36b503b3043a898a34fea5262f9252f118a235db2d1827cd04ee58c8b14a7c9fd1e3052328291d5c3b4769c692929cc31496bb692126919299d36ab)
(k 7 11 0x4dc4b91286cb421c5152676c4d56fb09986a0e7682f53736a0e895a8a0a16ed55cfc435113b55626e895a935445f733141969678e91d12a62cb62e2464da261a294c18583063aff046cd65b071825051d44c36660e29ba0e2543baad3785a2e7ef108b838ff1f29fa552d4dd6a22d4142c4768a8123c14a4e4894aa2e3aff7d8ff26a96947071214aa7a3045652aa58ec2de327))
(br 133
(k 6 9 0x1030599fe133724e83927a081964e839bad49b8849f25e88b7ac9e9efb03faf5468183faf60e084a7e6f3b2a220e7f3aaf40b33faf4939bc74a793f9bcf64ef1)
(br 118
(k 6 8 0x94c9c93c449491f0712d8884bc5c49c7489d05fe18341059cdd1b1725a236230781aac518934cdfe22e8f0938ebfe4efb)
(br 98
(k 7 12 0x4fc5283fc4c6b46c5d56a314a1075a9a4b0a36223fe3b331179983ee5a8d2524a46996c1d46f10f927d061dc5b4ede24749314ab37d93347413e692966a47c244b5e21ea49a7e531344516222329075aca41a6124b60e2133b52bc5472711e4a5fe24683c4445e52f95a9251fe4da0f29789110b51fe6e0ba7f59c5c62cbe39c1d5703)
(k 6 8 0x5ac4429e8b26d3f131e240d56a782acfe5acb51e226a349d3f17156359061828ecde66938c12d4305568d818b344de2ff)))))))
(br 90
(br 123
(br 77
(k 7 12 0x29f11023e5b2fb1447e0688cb488c964e84a3c12e8caf66a11a6d29481a7a550444dab152d74a6a2617c571225b468755ea5e4aff01d612bd9a93d29412e064267647c52a3f032d9268d92bc44b4d2498589a4932392d02ad05fe47819352f444cd63a912a5788a0871469d488ac4959630907f91ee62c4ff8fc4d2f0d)
(br 65
(k 7 9 0x4ad0712b1e3259da945894a2c60e295e24ec81a949fa9ab186c24878a57884fa8450a4452aa41433f44a4af104997cd645a5e1b1309da2e8622e2612e9304b96e1aa10b12964a504b11228d86c0e56ff)
(k 7 12 0xa701b52e6b869f478c244348935a9402dc1cfa8f848f112f0d89847cadfe932128990d13f3e4a2924349961a434f143c4c17a8989a94d626b0943452a46ff087a961a7f9254e09583c247ca4427b7d92a951e8b)))
(br 132
(br 88
(k 7 11 0x107116a711725685cfcfe4f53e4f52d87a0c53495a7f479693f2928ccb61f4513d41c7aa5a51e9b372e85b24c1f92e2dd4d1a127a6a7af54144dd121274783cb4fa8f1259988292f6912595cfe7aff27e4fc4dc3e8e2669b41e9b0d)
(br 133
(k 6 9 0x4ac449053fcfc415829f29c314892966e8f08d2f4fb9a8accdc48d2e7af1078a6f355ec5ca99f660a7f0f)
(k 7 10 0xbd10f41d7b651fe17e1a15b2d88844aac9b09ac1caa8b1ad7a6920a4950d5288b4de4617b0d4b60e8d20a8b88d938a3a244fc158245c7fc0d0f11e7fc9d4b3d0ff2672326707498a3276f13489693d4b58240cf59fa3460a7e0a24683a342ae464b60e690ab0d27311e41ce7339689b9ea2622c5)))
(br 129
(br 127
(k 7 10 0x10d1f516b11632b0b145c7c4dd2b2668b58855cfd8a8313f588c1628999234f53345ac49f982c595852a4644a2c4a91262b063e9b143399362473d0b1acca42964a9e8a69fe534303fd0d5691c7d16a7)
(br 122
(k 7 10 0x13721a4ac86a6e5a43c9fa470d2568f9eac42c482a365ac51419388b92c2c528ab538a3a872d22e0e25b171170747862c1e7f290be0feab05385a2d4e25aab0e693a2d1e1cd271464990d58d7c4989758871254a34495cc511e8692122c31949b5371f)
(k 6 10 0x7d234b19bca453c3458c1c306164b51f49853be434a54c945829d168bc954a11f2b0a71e2a2944a294178da60a23cf1928b10f930a3c4b8975ec632996c7d3727)))
(br 120
(k 7 11 0x8fa0a47e1b0b10f9481a5123048b2828987882a267f1f8685061a468c59fc7e4b131059985eccd4e24d8a1412360a8b8fbfc85a3229a9eca66a23eff9290728485af42957b1f0ce26d824b91f2f517670bd85cfe0b27)
(br 122
(k 7 12 0x2270d3ec9b2ac318a23244daf4ae4e44acb5f225cd28b136559414e52720f51458ab088c84ce17b2160839a6c1552d39aad135b0734d9175594f45c8e7aa721a4353628b0d8f95b1368fcfc3ec8e7a15222c9b4bc3445a3c54ea222676459367396ac45467a27f23889070ab46d04479570596b14a093d889379395311e20c89558abada964b0b)
(k 7 12 0x22ca29458f9112865273034a2d4e4fc9ba2d630d094a54694588f4954a53c2c66927d53968e7290e292a3d37271421254168a732be53aac349621f28b538892c5370d8f8ab24a696287ca2cab0aecee1a1164fde4b1969a42b61a96a86531321a928a194905136a5117239e892c4486a85624458aff))))))
(br 96
(br 118
(br 135
(k 7 11 0x22e1a8911a3ed2e45bfc4b91d3fd525098a226ff1571d46a1c7a90d5186b1dc3bbfc9ba5af5129a592f1355913142f5419f4194ea1951a4ed295183a91b05458c51428d4188d2b2949d556910ee11a6b86849c9789995165f490a1a4ed03949950647c89c852911f469431d55a9458c5b6282247d7a95e1a1e48d226977f85e9ea2dce50323e89a5d569b)
(k 6 8 0x49c7a882cde4f3f0974da6e14aab416624dc96941538751de6eab7ac7c4b859ca490d055609b46ca446a831f82bfcf7))
(br 98
(k 7 12 0x17e0a830ee83a34ff0f552896a8c4587f3bccd1aab0a541cff07326d270946893a4d1f8284151b2713546c267a2044d90584a365af10a57883fd37198fbdc7ca0a424f54b44ad3785c167e4b44dc1426e0b31156f58f82cc2d8be9b46c15ff0310346826de21eb1f55c14107274d9392ad4b299e82451b29207059684dce42a8a7252b30b69b9689b1e483a2a04ff25a3d69608726e5a8d9caae3b0f)
(br 122
(k 7 8 0x5f37943271424d88eac62448b1eaad4b0f0ab2563a12eab1169b5e8a12ad4e4b425536bd1569308b11683a9556a781c7c083829690ed4337939050ab21a9b82c7e0620c41aa68123e143398eaae1f0b)
(br 94
(k 7 11 0x26e78c9c82912116ab52c3c0d3093f88b1569b8788b284869172868b8eaadff3313649d164982c73182a6e0629444a6e1f1f26e26b3751820aa139cde4e4151f8183aa0c40a9c4591d3a841a8c8bccc47507273fa949b7884c5e226d56a514e4dc161f0b28a5282352b7fc251914a4dbc66af7)
(k 7 10 0x1fe4d83aaac9b1370f8e857523032071f498a126d0943c848934dc0e1622c22d4e85a4440d4e49a6d2b0523e23513226835089da0c9dc2cfe1e2f743c8fa5303539274f47892743cab509fc859e287a06a7828f11e31f24e87956a123e1ccab509d45091f7893d3c64e0ee832ac78956a187a9e3aa5)))))
(br 120
(br 75
(k 5 7 0xff82ab41352a11d3a88b82ab5271f0a58684b6268b1162551a4d4953090d3aa6d7af7)
(br 84
(k 6 9 0x2451d93c2c29c8ea250e48c7c2168943a5447c1b50e48c2e0a2ce3aad0b2c3e3a86a92819ee2270d27e116773a83944c763ea5)
(k 7 13 0x5b0fe81a84859122532322536951238283de46954daf44b52a0f71bd1f96a459220c34c8d7a20f4d0d33527a96ca50506935a0a2174f0bda7c3c1b8a24165a0ee2f1f98a6c7ba0a09b7b9a44c52934a465b1301e49393a2f3125b230a39a523079a90343e0b0946b148f88b5e9051655ea3f1d4341361af73f96f40c5161a1956322e3b1f4490323e929a49aa0a3d103a685b23f0b829b4848e282af58aa5)))
(br 123
(k 6 10 0x48a9476895c650664b148994abd11943c4bd16128114a44d1943d23291221e452a462617a8ca96130d028632ff768ff21289ab420d098ca961aa9)
(k 7 12 0x424daa2ac54b0d07fa3447a95475892729b09858a8bfc58a1647a963f0512d87a562c4415394b69a8d8f82133782d350d85bd44ba0aa290b47845a0a8f12187ced4a23e92a42ab0ab11a5522e422a30b92c3c92a8b05112588a3a0c8f0e6ab46cb5ea15351420d1a2bd966f0f12aa2d042cca59ba3e2ae570d02a8e6aba08ab87c9422e4a23f41a2c15feed))))))

set_option maxHeartbeats 0 in
theorem group43 : ClosedState 218 (0x88100100200000000000000000000000, 0x2000000000000000000000002affeaa000000000000000000000000) :=
(br 94
(br 145
(br 77
(k 7 11 0x29c3493e6f2b69392623e5f0c3134956e2266b46d3ea10a8c947d959198f8206328718c423b4fd117257c8495fa6d588a4c854b0f19a9491b433bc4c34549d3d34a5ca29259e8fd4d4aa2c4f91e32f4b93d4d44bace36b5)
(br 71
(k 7 11 0x1454d52126b4912ec508ca4b3f26b5b5984f93319314fd8f83c4c58cd143898b212d4fd9b92ca29195994d1fa6927cb11425ac2e6f2724a18b192d8a99f319a2a1e514f51f43690a6990892cbd0b16e38bc56b3d)
(k 7 12 0x27c24d2eb710e1a46d0d2fd4b9193f53e13914335a9845a7cc2b7899ac524f966817d0a633486b089214d32f1259a873b3c6d3e4bc97a7c5aa5e9343acc090cf4d319ad9398f84098c46672119a99a49f9e89f9ad6e3621cad0513c9ac34a056e49d3d213254dc3f4d6334369fa5ad64c71f97890cf484c944c8856685acf53534c64516329a9fb1f13e4bc9faccdccea7)))
(br 89
(k 7 12 0x2845b2369721689a375f0a19294e25e5792547cacb62ae87af93f24b1b09314f498d52792caca9c4d2f1925690889a16f59491b9abc49fa9e1cca78a20d28112e85ac98e368985f21c8cd66570f11e42e5e22c8f11e4b21c514b5478c54f90e15e4f90f2f31cad13ac8a110b9abc485a9a43ad52737)
(br 137
(k 7 9 0x3e487a24358fd0e49460d4d114fd5c21ea77c89f60c6c9f9e2252c93c4788cebe32494bc449916b5a595926e1eb7090d4d294e5358d85f2429ca6b9b13528ab226a6927cfa4b1e2931358c9199089ac64464fb2135d4d6e97)
(k 7 11 0x8f4dc53b240b73560bc40958ca6ea13251e0df1b53897087a247c8d2978da9cc7532168c96a78824a417cad4f14da4c5388fca52178825e3e8f21a16a53c634bcae4a9b037c9df225e7a9c95954d4f9fa9e3223230616a13c485ad41a52faca9e6f03))))
(br 100
(br 126
(k 7 12 0x2fc29abf959370f68dafea67323614242d4c86a244352f6917f4d3e6568324210a991ea8709142afe56215218dacca29378f9452caa69f5378c87d4dc44cee4211fa2a7427e7643a16731310e4c93e534a5cf495d163e2741f89939a15421553aa8450542f512e2fcb3af89741a16724dd3b085b2a864323)
(br 122
(k 6 9 0x10b4c40faed8d889ade528689f12a44d1f3eadc76a1b0b9ca4413e896292a94bc493825d6f2b49e1a1f41754f3d5366215f3ea4f4554652b5)
(k 7 11 0x15e28b238fc6511083106892455e1cc5fc8c2facc85a764ca0d0b2113a51522949398c8b7044e7ea15b9d429c59a269babd22c5021a9e0695087b28af2ce16262bf216b331843c59d5d329f62a1642ed0819d52254c57a0c1d69a9fc0caa8b14dd5581c9c29cf93ac2d3a1f51f0915387d25f27106b74bc0d6b0d)))
(br 88
(br 90
(k 7 10 0x3e44dc6c1865223d0f2b04da764a10e4dcfe1b03129049da537254e9fb2304d531a988745bf6be36825e1a6d4dc4c48c98cacfa137255f96e1a47e1422de76fd434ea274f50faa8c36522629fc2c2a4f703092c44f59f89dc9607131fa2dc699d89d436063f56921f317acad0e83)
(br 126
(k 7 10 0x28a44e1ef909f4d8752651f232cc24d668d87ac3c21475b2c6626136a1132afc7c9abd64697049c8d0a10a9310b234c92b07342acc1cd0a4d5eb233aafc10f21f314ecadea27695262f512e85a99412bc9bcec98a82f5938989a47d246959235bcec1bcb75084bcd5317a8f5afa76751267aa1cc283)
(k 6 10 0x2fd1943e7284881c64284ea9ba291943d5b0d21e5f9578c8bf21c21d37454e842c3c91afd52ed0ea2372310e554ea972cd364c44c506a8c3d52f5)))
(br 91
(br 90
(k 7 10 0x4ac81a471f10325c4c506064647a8c59ad2e2640c4b90624a3226335a5c4ceb111035389ac8e3e2069b9583ccd40f24dd2ca34d11617cf72915a5386924d368789850c8c296691bc4c4a54218c8749cad06f9)
(br 145
(k 6 9 0x28ac53f4cd15a20c8989ea7e3e972059b2923e628fd5684f63e9766be42458a3c5ea11f2dbc489a3e9710f4665689a0d9a3d48fa5c2aa85fa99)
(k 7 11 0x18b031119fa9f131f25692b26b1376a844c44a93276a447e99af9206c5958cd4c5731294d59a7ed2c336233f89a0c3344bbb4f99583e5072ba98790ed3c8769855341abc25ddaf524a08316936ed9085064292bb5eaa189c3c0ad336531f8185364acd09366ca626f1)))
(br 118
(br 73
(k 6 9 0x11311e2cc97b4840d249726e8f91a84151959f28f5089b94b29b5389abcb49234ad1390865215fb6541c644d89b86813769929b42749998bf44ea4721858a115791a7632bf)
(br 79
(k 6 9 0x3d6572344c23691a328559a5c918b31670b08a233713aa52465332342afc4a9231750a242415242a4e64d8a91364148dc4ea28b23136853f43f46391b353246c93c8c2ce4260a6e52a1)
(k 7 9 0x1033d444d5f190f947a264f52591889abcf54b8974ec3da1a92bd5070f0f64b8a725d0a18c9b3694528a3ea15fa2173f0319cd4e47c8d9aa10f61ed065993b166a195898c850b81919119a99a4f90f5338f547c2c87a767a9ee46bf)))
(k 6 9 0x910872fd3ac521643d1f2268fb152e1323298c88b157ecd147899238f848a15423141d5269d5fbf45f90d4d898a4a94c6d2b598fd4944d492bf50ac5918276fd42b1626b5))))))

set_option maxHeartbeats 0 in
theorem group44 : ClosedState 218 (0x8100100200000000000000000000000, 0x2000000000000000000000082affeaa000000000000000000000000) :=
(br 118
(br 137
(br 79
(br 145
(k 7 10 0x96b14454fd6487e95347508abbf5023f4489c4c532cdc519927e851bec264fa97389529d091328f505748cb52e21448cb59224233a8537290995e99a284fa146fb0ee3ea5c4285f3eb24e205f32a8c40a5c4889b994ab97d0ac9628a119d3745)
(br 169
(k 6 9 0x60d048d96e2de62598911e582fb07d578797a85f2cd0a2cd7a09142c54b794b241d62a455fa253153056e24552a112a1d495668993e8752644a65a913887519a489950d5b8afc6c88a058a97)
(k 7 14 0x1f5210be9150c25cfa17cca9317a4b8777d8b744487992f51363f53294a84660f52bcfa508cc7a92c628a9579022543aa85221431506150c1c5e89919a5cfa532ae5e98ab31f69b1924d95226ca9259df06143370ee92c3c25652b73dd1c9892115f314e8455fa54cdd424844ea65930b)))
(br 91
(k 7 11 0xa784cd4d5ec909fcb48ac867622b214b6a70f22a908359f55314f2b8ad3da8e12ea1a0c852587c34284a99f2913281f52e7dd4c8a99a285226fa794106492e7d4c9421f63d9f52212e7d122834ad4d5e1f4cd2b457a4441854e2b2d32a548a87b64a861f29)
(k 7 12 0x29d0f153274818797a0ee879ec26d02a34b9bc28450d22c93788c9f69908b4cb249b9f22642159315a19bc50921649ed5f0b0a1bec23b247eced5e930813e43eceeb10f5338f6132589c45e992c5a29192a53b3f2861469b2ae7cbf5022a53a94c3e4625ab11463157a7921e28e6a15e51d158a146811033725a90a75fac99d91527e9d131484ca2643f532679bbee1687)))
(br 145
(br 122
(br 79
(k 7 13 0xf2b0a931513b3916643ac62720be519ce8b079a8256931511190946bf29c29b354895b5268b079398c12d9aa54f2609210c925e0f2948825ac94a9625f26a97282c1428bf5dd0b145484be484a35f92f274e9c41bc8da5cc9488653244ccb50ac50be28c47907bbc3cf211e7d0ea735f87550aa488a1e33850c56522233117e3c943474787927a92a86369b)
(k 7 11 0x37cfd0f0de42d3a0f66f5e992a72421b5373283cc2d3a22a7b265920a139a149d5889b994509627324e28e164da7526bf14d4c8692930b21ebd25a8a952b137817e998aa730b31458aa4f628c7124a8da6ca949a3c2c53a0a738ca442df69d9f8692c5112730b26a859533f22ac94784cb148f2164da761e87))
(br 102
(k 7 10 0x43c96a3c0c74593a168ca74464fd3da16a114e05f4ea1df60d67b06537a3d4226c978f76311137c9d2ebd1f607159cbd2e1194ebec4adfa4ad36a14781b64a1027d2166d8a8caa1031c9d5724a757e930994287d18a6b0c542acd2e43c49cc69d22226d0a995f8bbbf49b1fa4a4c620e633985f0ba42c9537631fa4d9071232931c9d429f)
(k 6 8 0x12f2d06fa2c0c4b50ec925e9314e839524547c93210af9a2a530796a7c23c48a7e362fc48a7e52292fb17e4451b4fd0e8a11efb2fc21c4b9dd3ab1047a757e930855fa7e629b)))
(br 157
(br 95
(k 6 10 0x16919a22a92da4db3743d21087c552157b24276d287ac45a5218580be9db48694c5470b7a90b6692122a4292540892ada9d98c0c85a1a8acad3693)
(k 7 10 0x90c2c45616992dc539ea25a872bd620a9a3c3ac35eb2b5ba0c4ac2be866088f15eb18acde1619b374984acaca390723e572d5ba844e96e4bca19bd4e21cb74784794e1ee8a9111f2d16220d6e5390b47c55ea13112642d3b1541cdc20c1ee2b4385a9c8189a9f5260fd8aa74489fa8541c1d5ec9))
(br 133
(br 122
(k 7 10 0x16992b0427c499d6a3151379395304ccc6a68f1324f8afa186d4c527378abec4c4754891b23c2449f9b91e8511e758ab242c4999b85a66e99369462741329d499b4434c64ca8e4e09936cde4abf047d4e5614641b048dace4b0f)
(k 7 12 0x11527c9913e9126efb22a81883be51557b248688398c45507429074ea4d5ebf0fb024b4323cea934eafd364dcb12dc4a849a54b12888acdd0e0be732cd32fb11523642d7cc6485154cb2421562194634e840a1492a7532bf57cc45f824d429124a4ca9f0f8d8833ecbf24a4cab30f4e83a90e931f650a4ebd0af7d8a750887a757e29c8741a666ecd))
(br 151
(k 7 10 0x40d064a51b4abec8191940df63ec8d8a2c85f617c8514e6f64c0d232729e9b88acdc4f90664cc566314b749ca118ac981890ca51b1538ca6a4289f2dc4da4d2b312069b90f4469224c47add07457dabc8a8fd8c83ebf5432335987859af42bc4da85669f25612e719ba4e36818b326481adc8888f27497098a16bb6d8ca4df6cd)
(k 7 11 0x14614287bd43061e9ba189b31464d8c318af3152ecd12e878c564bd56649c92966cd3d6562322462b27166878b348bd5f619287a9c25d9a26a62d6d5eb305f8a17ec550f6691543deb2b18a98851d53157abeea69f22a1478abd59243531336322a6cd87893a568f12747a848aa1ac98190351c33657530a154e2a60849a5b1543c87d4c3a92a9f48ca5f6b7))))))
(br 124
(br 102
(br 91
(k 6 9 0xf2ad26441d1e951539584d89b43d16461c62644495cb5070f115435222563254e1e20c9b23c2a8ca4aca64643e269712b4190728b130ba833291386854d3f4ad0f231368a89b96c0d1eb5)
(br 94
(k 6 9 0x11942c3f53e49893958938992d20e23c638c937453f646972a22a319a2a5a0de2ba6c254af2d94853984792261a1e47ea251eb5)
(k 7 10 0x9ec2c428ea4aa6ca3852567478d887b16264ad1312a629ac42ace46971664989395839a9e7629e16264514c64458a9d91afc8690b8d8256171b0eb0d2995b52442cbca3cad0b59825eb38dd2495498b30855998c599d53b034a147b4aca44388544442a1cea8f91859a771b43626b5)))
(br 137
(br 90
(k 6 9 0x27c2153e224795bc349d13e15a86ca56e9114d3695a5e94527c3084dd1646b120649923151268cbf53a20d450b7a2c3e1a87)
(k 7 11 0x974f843a9b1942d9286a74244464a148ca56e86ab48aa8a21d3e10e9d64b142de1e04dd153b232864abd0a9add5e2de1e4c417b0d43adc2f42bd3a93a38af12ab7a9c642f51f26d3b234b8a9c644e92323508c528a9d2768510d5e839d150a25645462a7e47454ea1c498eaa28aa08e40d151b42a4592fd))
(br 87
(k 7 11 0x2844ad06b128a56c839db24a992e2333128ea991e85add069510322b1993ab48793e2048727d92c521e516321fb3b9685994795a5d3e10afd12b85821d0649a464e4ae8b151152aa624ae8ac564a744ae8a13e49c6c5ba1e8ccac818a9cad0396c9d2e28a9d2762332ba2a1592bd)
(br 77
(k 7 11 0x86a06b748c5b93e22b4391a844793e9790d5045ed1d035b8fd91c648592662afc40e5a49a1691881a464997c498fd919bc434be28a9392a3d7a24681a3d0d5b929085cec757e885c957b1b10b0d4fad423e5ba5cbf7e84ec758dbf440e8a1271b47dfa0c29d46e5ab110347add6b31)
(k 7 10 0x4c8ea51c49c8e2abf05d255421d4949756a63143a4a9a24e8a18e364f54d5161a5c54d2974929637d1446e6a4651ba2a15fa2748c8a4c6e6afd13a47cb44f91f0d5ab248ca5a25a91c555a21c568bb2908a85c356ab7)))))
(br 100
(br 133
(br 122
(k 7 12 0x78a7c990897eaf44351b48dfa7d045a7cfab522a7e8e61669f22a4d5fabf8da5285036838c6d7f714c67a07d9ac6dfa1f61a174b54347d94a444190f5389abf453cecbd348fd2f4b518a1d5fa8517a3a96f2445f298752f4d26db8a3c454ba16a78cc4fa2d57a95)
(k 7 11 0x6f24d3b1508f2e22377149c5418d839ac1e9226b079dbf44a62a5ac3427dfa8693f1fa9f3ec4c4ee0e4dca4c6e2a3f4368f63f4418f76d2a94b0c693a266f488948fc5f88fb2a642150650d4e6398c553a13a6309106f5fa762b3b62842bf4a1a273526a93acd7aaf))
(br 136
(k 7 9 0x39919276c54ecb416f455ac346296a2f45b8732753ec59680f6975b93eb5869f411396a157a0fa9f4b4890bd21e5e44d3e9d62abc2167a1ec2564e62847a556f533684fc6c9396f0d0a6c8d8a10e514fb235ba3d6af5)
(br 122
(k 7 11 0x2142dc3ea7e274520e9a9135bbc49ecc450d6a0873dd4cda17ec504fbc56b4d9ec5427e0e8984d4be59a7d278d92904aca53f0706b4fc4d0f39827d12c526a44c8fa8d6e957887b2dc692551516f0f47cb416f134ae1e27c4f9966e15349afc244bd2166a9f8d8750e29f1ec911f5712568da2b4526a186b2a09a51efd)
(k 7 10 0xc525a4b58a52d3b152a697883cb483a873b4fbf44e439c857a1411ec9f4eb144a87b2dc53c7c4e9223ea7d8af1968b54b462a743c65a47d3a918a817e8a4545fa9a1c162874093b1f062a7462a168a214d22d4b711fa1a5ac5488439331918b453ea7dfb13))))
(br 136
(br 91
(br 90
(k 6 9 0xcd2fe7da9e9b0a6bd4fa19b0319a9490744c8d7a4c4438fb09153a68fa3c8e2cd3aa3c3d54f41e161b52d0a93ad2c49d29a5926270d)
(k 7 10 0x56c3d0647cbd17af550c8c5ea120fb3cab62a4241e55b15a9a043edea8aca47d9099189762836c845092343cfb3cc257a23f230a93e854d4cdafb7aa3c2b65b0d0a9d14ea4c88f4a84091f230734c92a85a0e1e2932f1326f0bd4a9e422aaf4a8418be794cd4c8a8992f84f68a8ac8d2f36a3df64bd5323c17c9b4095347c8c4a52a2050d36c4d2ecd))
(br 94
(br 90
(k 7 10 0x2172543413792c2d1f0910d899f443813f454e91f239388f09d23d2a8785bd43089f0fa9715e3627c978681d54e7147b345987da153e08f58a267627f0319a84ace5e22638acc3d4da898588590992881a5f5f96a74ada4aa4a3e469b)
(k 7 11 0x3d44ec25134fa2484909275ea66c8c28319918af9787a98d3e3d4cd8583db351924a246957ac2e1e790f50f71991909334669ee1642cf5232cd09344a469b4789b109319e448cc64db353ea10cd8c8f515f1b2127a830d4e2613aaf8db153e09d26eb30db0318afba2abc26e6a6282dcb6070912643e36cd97841e8acd1214fbd4439545159b1913a3ea1223c9d7ab14162674e8b137a6e4697))
(k 6 8 0x8797ef508f1429d7ac2410f57a0cbf1e82a73b4255e9d50c5412a5362a7d479250873dbd53a1ea89d361ab5)))
(br 94
(br 90
(k 6 9 0x2dc90a5291a1c94a6a4a536274f18487b21c7f2f2470f1e221c50e26a73d894bd494b360e1e49b10d4da14434f28759a7cbf8fda4a4a49444a1c2a9f6121b471036a4e06871294a9f5ea8f)
(k 7 11 0xcd13784c944dd4192bd4426427a85791efd11e5a66f099a884b34f50a38490990cd4f2fb14e628899d61a2ca51c8c95c345193f136b9c8cb7297a883a4608184c6440c8ed25b48484a8e6af110f7a891b34f643478c2448e7e87bd4878812fa6d6e07326a617ebd47e9e3091fa41cb68796349c9b91b349293590935435fb134f8928f126e6b0924e9489ac6d2560a0e46c92d1c5591bd51ea1))
(br 88
(br 90
(k 6 10 0x6513b98a822628f4369a9488f2761220e3ba7e267d07d27652454a78935fcc636224899b61a9b09ac54fa1ea7d94853606f50a9bd52afd4787b3f494c540c37d3dbd53a44c4a606a0bd61a87)
(k 7 11 0x8990f5781952657bec2bed2bfa690f3ec28e6aa156c54284bf22a7d4ec340ef3157841abdf618c9d5f8af49441e773550bf42ab3108f5f90748d433521aa8d05fa1314dd1e8792311f4150bf52a12a8f1941cd417ea84bf2830f3e81e97f314945fa4629925b4d0451ca53af5))
(k 6 10 0x2a6fb19af12844555a49d135a8957a84a95a44c9b29d22f112681ad59a0f11e27da462aad041d2b3578b3503290fd7a8a18ca1e29b151157aa3d297d822e2aad0be4a89fca5ea0be919ab35e299)))))))

set_option maxHeartbeats 0 in
theorem group45 : ClosedState 218 (0x8100100000000000000000000000000, 0x2000000000000000000000002affeaa200000000000000000000000) :=
(br 133
(br 102
(br 73
(k 7 10 0x275370e29b90c4dcf65e96e7f09b10aa75e8a75b836a37330f67f52ce44e9197f9e29bcac8d8d22d632236754a4997c89b9ec7f8af4087f14b334ed0dda136b52656e831422f4f24e8bd22c857e848ca68caf48aadc0ea610ea794182bcd4839bbe56a9f232234d68d88d1038da95f23c42ca5f4c92540cd445532f906d1d43a8a6e62643abc6624950232ca56e91)
(k 7 11 0x912a56e0cebd10d54ade562ddf68b08ba255e4dc9d7688315e7b7f8889ea22ceaff12b3fa22a55b8af1dc879fc224cea121e458ada4a633fa757a2f51107b929474def62f636077469e4912368521bfc234fd5e8bd7a88d21623274facc5a819e5703529da43c4ae1a7892b2621d502912dc0c4ca1a1d4b594bd56e0eb4f27499bc52956c44a1e4fa9c788578d9c494a722831b247298791b4fc957a9b))
(br 82
(br 81
(br 146
(k 5 8 0x5562a1226d9ccec8d9594e66f2711a36a1ab713286bb427e4e2767227d0abd)
(br 155
(k 6 8 0xf506d78c342153a1327f7a87f93898a744286d37c0c31a6a0ca6d379fe77151119390d27a1b53d37a6b159dbe4236f19a9397a8c927e4e3d495cd612bd)
(br 65
(k 6 10 0x115182788691fe52f509ca2b553c6770d1278695549e2af91279e86d2528ba4e1b53d27e769d8a87f13f2786836c54f17ab246091e2653a7a84ed4d0d93890ce495c3c1bd0d8ad5676ed)
(k 7 11 0x359db151278a97a9d46c9abc4a39559d8da8d9334ed1b1ea2766d8aca4ae10f76c84869eb391327c87f0d68564c553a13a49e1ac921a9aaf5e22247d09f4e512ed3d4429f21647f13b35a1593151153d5931b09d6497af1ad97c3c44851193af66a3e49eb262a27d3b2569dd4dda3c51b16e64ca5ea71))))
(br 73
(br 72
(k 4 6 0x22b1b4349d12786a2af921a3d636ff)
(br 78
(k 7 12 0x3e49f24299c1c2673921281bd4ed2324790b15588ed22b29143b6c5c12d1e7511e31abc4790a5b2c89596c8a9f2769fd32830fe465211fdda484b4a425b2364c8ea7f8a9c49c92b4e5471331b86898ce5da46c768993fda418d62b58acdc215623b499bfce24c82d8da714a4a38ae6321b172651e16a58c5c90a663616c8f0fe4c9831b3a8b11213896d3f25)
(k 7 12 0x64c341db211da7f4183fbd51564a143887f485091da7cc5506484818f92bb293fc55926d10a3f87f9b847cc51b4343da628dbfc8abe42c4ff474187f8ff8ca153e40d27206ff454456ba4568f371fe3fd0a3fcf64647f47c9656b5043652854f94d3a82722b86a2a6327a757c83891a23c7528ce49b91726e90ced1e7fcaddac1)))
(br 89
(k 7 11 0x24e7f8eb470ff4cc3c2b87f5bc0c17d27086ff41a4af521a434433a888c35f22247fa6e86a4a8526e7aa4e7f5ead40ea8f20cae2b7274f83b64287a1447af420ddaf5318ed40c49612bd12576bd4ce136f542419e9e3d4bd9398cfe9d07f115148e292a3cae1fc830f941c1c36841c653a3f9da8f3194d265293e41fe52c92f487bb4f6af)
(k 7 12 0x21a7f9e249451d193398e66086ff46e461fc8521b1105b588fef5418b746c4362a49c5ba0e4b2b8183fa0c20dda8506b1fe4aa108bc3e660cf4d918ed41bd48d98a4294d4a4ce0cec595c0d820ae671fc869da0db2511bd48688ca82ff76a15520ea478f5112bd3398c889ea3d4ce45e36830379fc48636832669099e724948323c90a666795c0d3a9b))))
(br 122
(br 100
(k 6 8 0x1fa858aa2c10a6b4cacc408fa24494c1d311fb1542a4c3f62e46d320bea106940bc57a4a49ca4efd4682367b293c48d91e9cbf42bc913f48a76c550aa3)
(br 94
(k 6 9 0x4d9ec8d20478c3c9f2bc495669188b26c7d4fad412931927230ea43c3ad1e4ab34d89483feb73992acc94c1c8489b22c930d6a39cc8cbe9d)
(k 7 10 0x409f486a34c1093c34ff46aa43fd0d24e23e972946ad421a998a95e5049f13ea16090f2dc9f548878f31510693042c9d461392fa8cfa9f4ebb40ca991fe8d598fa1f53607d4dd1d0f5783ea4c3ea6c4dc3c428fa8387d1a486a6cf6835a848d3627d265f116338fe4dacd3ab1)))
(br 94
(k 7 8 0x4ac2cc852aa743f8f1958b34fad4879232a84facc499f42426992a6d6aff0fa494f14d8fd0cf254e89abc407b4fcde6a7d51c24318f634886ad4f13e84d5675b84851be423cc63f52584ace1e13ac51da7ea143c60e2cc9393cd592af)
(br 118
(k 6 10 0x27c931267d21a206c521442aa5fe454418ea934ea6c3fd320f69b1314288f60859a1447d553a9341849dfa9088f4de2a85037c84454df27041ade6f8acc5462140a6631549a7592af)
(br 100
(k 6 12 0x2147eb14839fa3f58a28c938aa74ff0de455267f842bf40c699121b28554889193818cbf65989bd46244368a32fcc527154e8245469d4d44551748848a8d3b3d3f58aaf)
(br 88
(k 7 10 0x9d0fd48d2607ea0d6a933ebfc4c424a8f98c6c929faff0445074793c356a4342d6060c667508b549c94508a140cde0299b56a8349c553a9b07d4998a4549b4ea1e1448a91b4db140c68508f959f526b51fa2d5198a91b4da7506af)
(k 7 11 0x12715032d25fa13a935aa34628929fb1b23686c9d6a9b0b34e8a1a2250a6ca594b30892c6c8f93a4d6aff1fe0eac14998a04fcc47d49bfc1f3034584364f2921a7fbe52691276444ea788552227cc9e1a575270819fe245268d1b64b3194a6d6ab7))))))))
(br 127
(br 89
(br 141
(k 7 11 0x3142452650bf45266acd1ea7eb243d5fa1eafd4eac44f90316cea7ca6a3c5039488babd8a16a8d08d94a75ea44449e2294d1423653250914993e88cd59aa509b3885ac94710e3193a897648469f275498214e252a744293634ad426b2546b353ebd)
(br 149
(br 94
(k 6 10 0x10a9722c43d09a4858d652314a752125299a5aa7e4b4326a4d57326a6586919628579035b51c8c91c3f4ca29928c524e7e852c96329d0aeb509d49632cd38a3ca4a4a21e8d4f94ab7)
(k 7 11 0x12620c172d85b478f6a512353452cf60611e631ecc957b145a8a116a54c0c9287b41abd4b0d091499171d42fa6c7c992915095efd1194788320725526860eaa109b8788550a7c1d486a14d29360890c0ca154bb48c850bb53e1065054d92d0c9ea4e8f01b885c8a0c4fc96866b29a26b3d236ca7b5289140d6ecd))
(k 7 10 0x24e972861e56e9992523c58c9c66a66b7ada2cad95248a6c234c9ab96e1425e9cd3e13ea194c5eadd2e06b508997ad6c205427a840a84f5ad9ccf616a54c3d3340c43d7a9713e488a9274bdad9cd3619ab70f524d3ab13248c9432d61e64af51723)))
(br 77
(k 7 11 0x444f91268d5aadc5348d3d50d5a83146c46b153aa516a7ca447697a152a5a09f232a7caf4a51dac14690d58ce42950629aa52c4468634a4755287558ad490a8aaaa46484a5236b53aaf64a0975e94a2dca5a0c961a4a43054192c34478b7a0c85db2b)
(k 7 10 0xc114a9d15e2968da953a143a585a93a8d8da96aa832866687cc6d1a3e494ced6e910d27c8b146c76d0ce2294529070d1625ec9632244b110646d22a5092c651e8dad51a2d56f2b0b17689d19d7a09125d6ab72f6aa12eb508d54bb43aaf45aa1a76ac65607d2353aed3d5928b)))
(br 145
(br 77
(k 7 12 0x9d19b2921e4fc6c23d6a51d0f668b514559c3c8d87366a7d7b1117a17a7127a62d242d52731038d257acd598bd3045ea7448a56b51222de56cd81be45edea09f13ebd8785ec3e22b340c87b04204f6a3a282869227e4ab31313ed3e52b045e885206c152a8e522c4a492b24e6d28e066f0ea41a4d3aed)
(br 81
(k 7 10 0x22b3b4b53ec511b96bf44b5faf904fc457b090274bf5543cada1f175e90f0691cc4e97df69f7689f1ed170ca99272bd2524a48d9e65a26b1b7ea347d87313b7d97d261292fbec969fb1b4f88d97c949ccf68564bd49484fcd5250e287c457a30535062c0e772507d4f677157c84ea6ac525242bd41b67a09f42c9d3b15648830f60e62fa7df6f505ea7df72709d2526b41ceddaa5)
(br 89
(k 7 10 0x4e96af9119769525a8c54564ea51115ec2424e9f45cb55e85f50c49b043daa5da64bd4548234d6735288d08da5d2618a9d236229f13a4f43ad14e681926a57c843e227b0be216c618b4543cfd39a7c1d47e92eeeb1a4dda1123a94ab712e93111338449cd4a7b09d35a3611b4939a7d7acd)
(k 6 10 0x2f466adc768a54643b5eb274e88aa94bd2dd6a3e48c91a5ba448c96e76cad9a930bd8489f335da64841dda64a74275ea2959a1da9d0975293a48b36da7104faf4ed325ea66d2526fb))))
(br 139
(br 125
(k 7 11 0x16af521ecd05893e5f4e84f8bf310b3295393a93e93a98a8cc413aa34fbd652ed13a5a99a19b4995826dea669ee1e48426aaac854b271e249d6a2953a0e7492525f4bbd53ebd08a9c446dfb490af8a94a9d4988dbf4a0abc2775b8aa9446dfa504bd78bd546c9)
(br 129
(k 6 10 0xed4e9529b1310a34dca44ea4dda4ec9b5b8a514aa5936ed9ca0c455265ba442bd8a1adda0c54ea962a12d8dabc264852528da365a4b4578aa8deac9)
(br 141
(k 7 10 0x8aa4aa525a244a549a7c96cc4ad8fda49554354acd056d130f1d59a19a754984ebd47e9254db353ebd05ed255ec91274951552826deb0f15b7aa7d7a11a4550afd3147e87ea74bd37abc456b6a51fa2f4a5378fd4688312e236e34924f5b4fbd592a3)
(k 6 9 0x314af15ea510d4895e52be4869e25792552af45295e3b4bf311e2adc242beb627e9256c7ed2454693297683dbc44d2524d49b49232789c494c957acd))))
(br 124
(k 7 10 0x4da969399b0d24e53d9b15096c364e4351566a7c4c5365288aa4c4694abd66adc2f4a5648bd14a5ec9c5157acd15e4ed2752a8e8e2d49114a48a4c4694aa316a9a98a4db344943e98b1552ced3f1b25a32622244bd4464a2943247f52d0c5554a9b8a8914c4136aaca52295b356f03)
(br 118
(k 7 11 0xfd1fb15465474f82257a8f4a56ecd057c5592326920999d50f66899294c1a29c48a983295b9152a493a9428f278aa0e4b61ef54fbec14b2b3a83892146a9416d4ac122acd09d546aaaf418454feaf64915304a913b60a6c26c94a0d822570d54a9495b356f03)
(k 6 10 0x2949b11b66bec2d64e26d9a295460c5277214e89d937435abd5097da7c5e9467d85eabc40c58c554a9d9d818a9d52a8c4e9eafb4fb245297a949525244cce28f5a854d670f6685aa6ca532606b7)))))))

set_option maxHeartbeats 0 in
theorem group46 : ClosedState 218 (0x100100000000000000000000000000, 0x200000000000000000000000aaffeaa000000000000000000000000) :=
(br 56
(br 127
(br 93
(k 5 8 0x1924746721d56c523a41cc978a1ef5246438f52233383b34195194989d2664210e94a161eed)
(br 102
(k 7 8 0x489cc4eabcb70734eaf48e8998589d5e847532a923b2176a2c3a9330cec58d89d57843922732677713b0987aac8d8af909271571b0995b92f232c123e3bc6d4a973a855a2c8ea3e52a5c47d2e55c6d2293)
(k 7 13 0x3d42cc8eb150552858c156b0910f558af26c3992e2864b95f292961db1636935290f23b217a862a950982899a7290bd494a15dac1046d672915e4bcd58a2829d24c4984f956bba9455c1d3b297a82bd1223e9749a94bd17a19cb310f3995eab2365792e9352a763af1)))
(br 102
(br 118
(k 7 10 0x2ccbb28c5e851a66166f23e1d485aee4e932061ecb716eb387976136a540859c5c5d9170b0ea5da4d3b530a34c94a14b2f3d8a5438599d497aed2622b3340c819670f5bd148e94625b1540e928b84c93499bd44c97afd1235dc0e0e0ee992344691e3f92c3fcec3f91f42d4733a6c5d8fe2968a870cea29361dd3a469ce1eab)
(k 7 11 0x3d61eab1279a89323e49d6e3af1081aae5623f338e90b3161f1110343d0243cc5a2840cea93085ace1e81d4c3288cc9e2b450f623e9111f4b9d5271b528872dd4909151c5c4563e20e995d91f455230328a41d175191547d231b13d2729ec758a1fc6b0bb96d4c52cee2a8593918b498fc3d56f920e1271d5271d14a1d527498f81d526f12ac2961ead9ea24e87d5487a4f5b8ea7616bd))
(br 118
(k 7 10 0x1573f2752716e2c5569cbd43993a077a2a1ca38ebf427e4e1459384e98ca387a7c3e8ea4cd030fe3bc3d3aab7a89728c5189493f5549c9c16f2733a570313e9da2e16f039490b24e9f51826dea671fd570f52b0487a2a9493a24c51552878e84ea8e9f13b2921707021e5b0791c0c54d3e13a571dc8755c3deabb)
(br 94
(k 6 10 0x3d413aab8799243d6b032367a885bd546414545268fc5c93c2d5efd08fabc14687a963a8fa7424d5e21546c58b827cab5293645a7441dea2754aa316649abe16f1)
(br 82
(k 7 10 0x10504ee33157c8c928a8aa460a1570584abc5bad48a881ca41ce368aa06ab8291d47c2363ac51ea25c51b163b0f20b0310f1fd562329d518a2a528cc9d27157cb04368b330444a8e3a10b5989149c7415649a446d8ea8d92f1)
(br 78
(k 6 11 0x3d441d7624d5f1515efd091aec49d771d26c55abe2a2ac20556c12164981471b5164f1543d3e2470755aedeaf9)
(k 7 13 0x11b49a450914645d0b57909588c146bf42adf220678a4c83aed920c949abcf11e2bb4c8b7548bb156a958849a8c49abc57894c2d76b14291af50bb6481e592bb094a36bb64a463a09197d22236fd3c546c92dcb111a0be795d95260aadea07755ac4b78484b926b10f63f436a252645c8bbc48aa2e4760e3790e3dca522c957b144f8f54a61626c4d9eb293c56eb5)))))))
(br 164
(br 38
(br 127
(k 7 11 0xbd0a559b14275ea245214d58af10b721eab03aa94ab8da4d8a2171d7a83ba348b11a42acddac10975b8a94e891122b32dc4851d87aad8a21f1d099628a5265532176b3449e1e7899a49c90c3dda27cc92ac4761e9962a0abb)
(br 93
(k 6 9 0x11d13a8dbd442d1b7aac44e88da4446e2a9d8e848e4e9327cf17ab241324fd1502ed1da3143e62a9d8e843304f904fd1d232670b3ec1dea11d83a644093248be59aab)
(br 102
(k 6 8 0x87aac8e93abd127498931173faac55855a4526b78a8b72361029d2661eab62be441d0e21d079192721d2321f2f18b5340843a0f2b2067515f1d22a2054a2852d23e794cc3d56ed)
(br 142
(k 6 8 0x4563646ca320e3b4c58aabd5624f0b093122a38ab253afd1151033955862c3c6293a52c55f20ab87a95dac1)
(k 7 11 0x4a428dfac90b75abe44142addaa981864c55e2454ed60843e52ed07f24c78a8e16305f31593a9482a2a45d8a455e21f315415223b43159276c561e18af9097a1c9daae1eeda2859b2448864b15668708abc4fd64a4e4eaf0f99c99204fc9e2af922aed6088a95ec91570b7e84892651b245e89324ea364c2de21624b62af915654982ed15676a5e93c2e1ef51352dd6a2bd6f2c443d7af185858c6e0b09)))))
(br 47
(br 93
(br 127
(k 6 10 0x132a955962216ab2c53af51273a9eaed09393b34488cd4c9338890946d26c51ea588a993394c3dda85)
(k 7 10 0x2d41bdea9d216275ea4156ab109f2c47ea6427e36857a9271fa8a92751c7423b1b2064e9962848e4f153f4247278a843c1dfb1d4eb2440d2310b87d4d0226c4552142a64c194851c2c4f9fa3f617070fd476aa23afda2cbc7a8933a84f93323a28f526e53274ebb4999092c4ee43884b14cd97891a0a4ce16152f52bdda7d1ea8e8ed7e8f585a747cb360eab))
(br 118
(k 7 12 0x13a4984da7556c913a23556a90f53a92719c24d4a7527e28e4e9f8a90328c51a7c2951a408fe1688d218814daae1ec10ab23a5164e9d4d8324de49a748baad5efd25e8b95e24e4e1234ea1cb73fc40e56919feab3384d92f4cd269707f49c9c55c0cea1672f3fcb691d7eaae1ecd)
(br 133
(k 6 9 0x23a425ea294b78ab045784eb254a26a49e2ac9628c97a8f52bc7a83e89f428cb279aa8d7af10ea2bd7a2a47aa8c8babd5651c3aa4c15f158eb253afd)
(k 7 12 0x105489930317a7fbc42a52751488bd5fe3d51d94a7420a7f5b8b714a66aac19b1b4d881b356e3364e930b527e4e9d7c8a52bc28d367882ad471d7ea759315028de3175e88dbf50345e0a4548da4ecd40c3d4c14f840d4ac125ecd55c3df2237274148ba4f1d09129546f125e938a32ac9ca4e2eaf6489d09f5ea5c4996e55b3421f29127278eb05fec501ed537cc3d6ab1))))
(br 102
(k 7 11 0x16a49c54c50ea4eaf42447549859927272ac195223fade2a5d86740d2746cb71178a8812648d87aad8af924e2951a25d6e244b32dcab62976ff0fda58b7206ab2470710e59cbcff3387e9953f22b3316e358a532c0cea2ac979fe995d8a32f4b71524e8f91ed32274a14384347d1aab8791d4bc9c893978bb91d142471d49bfe4eed)
(br 82
(k 6 10 0x3144a63af9085c5c17527277c824cea49ccb55285db1511b57caf829fe09393abe170917a26ac57f89d19249abe16f11157c8f1455922dc5d2360a2ac672a4548ab33ce5db03)
(br 87
(k 7 11 0xda24f0b45dfac90b1879151fe990ca4bcfe935d893c0cfd64bb4b5126216ab7c88e8ab33bf41fa879792785aedda24f0322e9389385c544762a45cdafd64a744e824e4f09858c93b48ea1e4c9929d7eaf4ac8ab1022da28bd84a3a48855e668725c5ec9c2452651c5dea25e3e6ae871267fa5c5ec9c40d2651c5c52146c91464eaacee27458a5c5d92764a4c599179ca44cac5)
(br 72
(k 6 8 0x8d2163d53aab062d1e3a314f549e2e788fd216475fa9d0da08e43c9d66c55db248596a28c49966519958ab7)
(k 7 11 0xc10c52c53eb528e838b51da9993aec768ed132c55dbfc2a4de51d3b0de9da8f27498469527ec1c8a8fda38f99dc9d3e25c4fa74a316a60a4e2e2f61218abb305fe7317a3253a207053fc4bd0f81bb5522c46727c3393f095a84a4ff76a143287754b14b510b7684cc9df284893bd4770e649a3c93a16658ea757687)))))))
(br 47
(br 182
(br 93
(k 7 10 0xb5091c9d0b7aa7448e3683a1224c851077ac2dfab11ea24e8ea458a3f493c5456e2b1d4eb243d53e24e48e2b45408819ea859489f1039193f40cfb0710320ef591a172726240eaa3250743d11a2cbd3aed0eda394710248c8c648af76a0a7d8388ea12c53365eab12e2d505ab8cd8882653a8b12759a462c666877a8c53346698a46dea9d162b5498c9059c852987bb50aff)
(br 78
(br 81
(k 6 11 0x17b47088d1cee630571de8eab0a5a3a7c8e8daa3881ced5619303918630c66d48e164f8cd13eed3ec1c9d864c2cde244c9498c9182f93b53f2708d558bd2c8a5488fd4f8a391598bc59317)
(br 73
(k 6 9 0x25c64c0c7c9db271033a9935713325cea45dfa2c4bd848c981cbc93a66578c98183a94c8551cc915f1d3ec1c3d53e8e83a956c1335f31b)
(k 7 11 0xed31c5c2c4ff0b0e6474754bbfc24ef54b92f87860be6369f0fe206872d84661eed428fd588469024cd0f0f1e31d5e8f164a6c40d332073b1228e99323438319ad3e3b431ccdfe13e4399d2f41e168b06705319ce75322e51cceb38795357894bd466be63615e88af43f50f83bb487a3a90bfe6619241dda5d20e3e4c99799e06ab)))
(br 118
(k 6 8 0x792144e556a915e0f245cfaaf55bf42147d49e2a2ae0627c4e63a90a52ab87b041fc739988abd47f956679c897a2a813fc9f828e8f1599aae1ecd)
(br 88
(k 3 3 0x27c57956fd)
(br 98
(k 7 11 0x236cd126c111b60a7c3350278adc45de2bd12745de20a3859bc7b0f18b9052064e9357b2446d03609396695e234a933446a8caf27e8da6681909334afad9f60e206a92bc46a8e2e334bd09951b261eab0ab27c678d8ab12739ace1e304b72f45ea6c3053e8ea4d2eff)
(k 6 10 0x32445d9a3e54aab24e3c62eb7051b25e2294cd558ab156c13ac2c2ae0a0b57aa0a91326063fde23c460ccc8b024c9d3378a8c3f60e93abe1633466cb47cc6c55992af1923ec1c335f264c9e2a93))))))
(br 93
(k 7 10 0x2cd532ac156a324e8e156cd4264707057b14325fa62a763a66a132f12d2523253b2343843b244ea5eed498ed1263b4c942646f54fc9c216424c96a44455a8425eb38798e321335593f0716684a1d5223610eab90bd499c4478a128da4d8a1628524c6493e58bd64eff)
(br 81
(k 7 11 0xab1f282a4446dea84a7c788f17ab244267691a371d192a8a3219aeda381f2c583ced3e2625785c3c4886f8589132526304f15b8275eac10f50fabd85bc53f272521eaed559295e93d528a52f4b23c478a953e252f9489153f4989225287f215eaf16484b59a7e9314d62b631fa3f53b614a464c6c2367f275925ebc63b17)
(br 73
(k 7 10 0xfd18b0919a7ec5c1fd4b8babc789fe3b425d831d3a8b71830548ccc648913260f0318a4f84fb14b14b857c5d07af89741ca7a628ec5cff1b1fe1231d0fd8d90383b255e1037ca94819fe1f5eab713eed6088d9d48196e916688d2dc8d9d49697a458e69f5a87cd1c911e29f20678b244b59a3b58278c753b27)
(k 7 11 0x2d43b47b99cbc4ea362c60e1f264a746f93c8c3b60e48e4e2470718cd69f42c5e866af53a76962ff0b742cfe27cc92f43c52eb71112f52eff6287fb0443dfecd22eaf769620c71742c23abd2c52eff0817a9da3e4bd5a9e29f4eacc1db573aa127a862bfc4cdea5ea75e23152d14a76a8419d668d876c1e66f56089120e3fccc315f31b10e3f88d39c3d9a0fd44c5d534cd5eab)))))
(br 127
(k 7 11 0x46c1424caf62c74142974f96627d624d462abd7b0904eca5ea245214d58a12ebd126a517a52a763af124e8d8ab14a2dd26759c862cd52215e4bacc5b84ca266a2a4ed42cea8b23690859a5cea31522938eb34b08c6998cd398870b78e8b19ca52971e242cb76696b3d59858bd4ed45c3c55aa6919052d4c62c49919263938ed5491b13f27242829218ecbc64957336284c89155b366abb)
(br 102
(k 7 11 0x1154d53d13a8da4c316362441954a8787aac5289318a970a562d150221c5190e4751621c997ec1d170af3d9450e633a950f0f55bb44b855bb451c2e1e1271f14a49e6b0b8eaf49983fa6485a461e11d93c2de221f110ea48c543c845c7ec621e93c2d831d4b502b7)
(br 87
(k 7 10 0x13b2cc7ea1e24e0f5322aa9a06938a54bcab3f88aa4d8af90a943a5e3f50f55bb4878ab1bc93838b324e4f0b0f91fabd156ed8783fc54314bd9aa2af126a21e4efd6488aaad1b0c5558a152b041fd4a5ebc63b17)
(k 7 11 0x87ad45a8c5409e2b70b7499e25db2423f0f558c50a9c55929d5d8fd03fb262a9d0bb64b15231d19254858c6d6a27cb7122ab6080faa385af431522c97883f62e43af4878ab60be53a13a8daa69f13e193278d93b2310e8787321e0eab5dbd42ee363c485a1eb55ec242445ec248ac3d6a2072911f4ee52ed2361fe1eab22a11739c6d037c9da936091d09d8eb248789ca6b2751c2de2a5)))))))

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (startR, startB) :=
(br 117
(br 100
(br 78
group0
(br 138
group1
group2))
(br 94
(br 95
group3
(br 87
group4
group5))
(br 97
(br 98
group6
(br 82
group7
group8))
(br 121
group9
(br 124
(br 85
group10
group11)
(br 127
group12
group13))))))
(br 97
(br 123
(br 100
group14
(br 120
group15
(br 125
group16
(br 95
group17
group18))))
(br 99
(br 118
group19
group20)
(br 119
(br 120
group21
group22)
(br 127
(br 93
group23
group24)
group25))))
(br 99
(br 121
(br 102
group26
group27)
(br 127
(br 85
group28
group29)
(br 125
(br 118
group30
group31)
group32)))
(br 119
(br 93
(br 127
group33
(br 121
group34
group35))
group36)
(br 121
(br 93
(br 102
group37
(br 127
group38
group39))
(br 95
(br 102
group40
group41)
group42))
(br 123
(br 93
(br 127
group43
group44)
group45)
group46))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 :=
  fun r h108 hp hmid e0 e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [104] [105, 103, 107, 101, 106] (by decide)
      OMA.W315FirstRed.red_start OMA.W315FirstRed.blue_start
      OMA.W315FirstRed.closed r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e0
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15

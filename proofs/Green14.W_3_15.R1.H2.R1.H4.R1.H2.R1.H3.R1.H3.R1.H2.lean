import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →     r (Fin.ofNat 217 102) = false →     r (Fin.ofNat 217 104) = false →     r (Fin.ofNat 217 106) = true →     r (Fin.ofNat 217 132) = false →     r (Fin.ofNat 217 120) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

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

def startR : Nat := 0x1080400000000000000000000000000
def startB : Nat := 0x200000000000000000000100007f140000000000000000000000000

lemma red_start : ∀ x : Fin 218, Bit startR x.val → x.val = 115 ∨ x.val ∈ ([106, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blue_start : ∀ x : Fin 218, Bit startB x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104, 132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem group0 : ClosedState 218 (0x20001080400028000000000000000000000, 0x200000000000000000000100007f140000000000000000000000000) :=
(br 118
(k 7 13 0x2a4eb62cb44693325075d1f0634c872367652c35d0d2641cc53dca49489dc9529a589dc752515a9288198b24ae8a12cca462aa68a13e64b165b170b20b65a9651a0ca8d6084393abf50854c8d8acc462c943153f2d1ae809a4a985b28d1a4056ac926e96c65023244092ac554d2410a5a8414684d1f537016489313d80c641ee0264c2d7e2624694b19262a7936c910a3250f40aa58b21)
(br 98
(br 69
(k 7 11 0x2bab50245d4a8f1234ee1e24c812342051b0110e236529dc3cb20c28ca0424c8738aa4858d67956c1ca58a916c2cc04548499654b2dab440c7e43b268a2a4a2a06c9909ec12695838956097128a75d2592129a2ab52d5490704d249d663c2c5724cf23a4791318aa4a96a7a6922a96b044da0e48c5d56d1485a7aa3c6502f3)
(br 146
(k 7 12 0xfa1851ac10fa09f2c859a49f55a10e610ff2dd2430c851ac91e69c8538f3a4a727d2c879d24d2649234ee2a5150f2be632ae184c781cec3dc5cf3ad883cec63c1443cb64e5d6f3a3a044eceb3e87d8c94724e565f83dd1c468a5c8cfa938383ea3ca5568499f53679)
(k 8 12 0xa4a62938c68125a79137670f64853624dd65f0d67590795c3c304b229413a35c8d3987a4cf2164812959222234d2493a4339147a29598a890ced0f9ec648cb04249d63593679145236524f642c9a79f427e5a3e835378214921ecbe6f0516b719be9f64e0569f68b5b8892d304a2a5a812627aba44792152b24c22545d136790861e4a797e166f2624b54d216958f7458c94d649851a0ada2a4e4144ee324ddbd1b0108d1f5364e8c925ab2a054b0b9cc5ca4a564e44992b2d1ac7b126254d63dd149208d2c9ec1bc932b08f235934b2d8c90a93244995d9e420921992b23a728312b4b53940bcdd623421d21a59ac90bac48e0e47cae1ea7)))
(br 83
(k 8 10 0x25254a9224a817791512a42cf4428814a9365a23254cae3a14675880d26970b10f4aa9240c6448e1eef3eb049e8ff1d2811013d9d7434686b1027b77923101429e681102eb2463cd034b8588d4f55b0f340a2ca9cac264de11a51a664627a6b11a519ed03572570f8caf49685aa04a98e85a8c3014a42d90b3bd6b3d3e8279f4a19bc808a957c9f2b121be8bf0b065799468b24a458592534b7790f21e5620345909ed1ac9)
(k 8 13 0xc717a9b14a26ca5648815ed0426e7d272ad4094a6484d946815ec5ca2a068b87d40d179098213d24cac8ba8c2ba4e49d3f215ea642b53210e2b5335713d8395b4b8585ecacad938429213eb2536b50939364662a85a043e88b96c4668e85c851e995f874a04790518c28180a531712974ad485881c1c85a4e5f92735cae027a8409468796490a1e718ca657a9d02551ac12b6167795211d30aca31e7a8b0819c93993a062752719245cf64301090c0647150ad459de15a8b43e7b5d4c84753245a540b2c94cbd4a48c1989ea7d0492c95222d7ead15b1513d4d84fab4bf31e4f01a08ad15a873cca0a469923228aaecf5320e2c95693a0f2516e2a4b24c146ca64a45529494409033bd92ad094a2a8d64ba44f4fa1e67b468c3c84c21f48d6093218c648b245c2c8d40c056a93))))

set_option maxHeartbeats 0 in
theorem group1 : ClosedState 218 (0x20001080400020000000000000000000000, 0x200000000000000000000100007f140008000000000000000000000) :=
(br 69
(br 135
(k 8 14 0x65c9d19242b70a99587d18ea5778aea06b780a24478c108f4969a558c82764347b1c3e8519f69ac17785d1b4952949dab56e54ac45487d8c86b9588f7786b0f58cd1d2b658267397ac9c99c657a29465a76a9ab6432469d828d7e426b14a4ec86295df335ba746589d4cd253890532cf30b53bd7d1a305338c9de1079eac498a321974d41e7a56c54659e683ca5522962ab5c559a56e932523244eadc9494d57e7aa9163a3c66420f5a6a0ea94665627294a746b90e51d23204fac12524a51e304f6c977a9c549924856eed1521073ce8aa92a894c0d2b34a6227b2b12b9cc051907955a77217a89491e7993aa708147b1cfa0a9a0aac11a55ce58f3b3cd4a09ea4ca754c1caebcd0ec5)
(br 119
(k 8 15 0x10e3ec2c44b5cad090cf4a3ca562274a562c0c4e8c958894bd452cae8f1928762947474c953b4c42c85ab6963150b9d9fe24294a2ab10cec5a7890bd4a529e919059c9f433a4c4a55ac50d219cfa3d6963fe2a89a3b1c9e98a9495b35c498b1a2894ac4558f68924cfaad82851d8a2234f94ab42a58a23d62c97ac9c628c524c4a6da3da75ea2c4a1274fa2243e98a15d3b3b2d70b0690c14ea64817a85d0ba5093a813e94b550d21829d2048d7a85fac4fb39418930932dd7e9d0e6418fa5b87d20c6763a263a3fc2253a7faddae3153d2fc8e9254f4fa8910b5acce2a49329c893d87d31c4a9b51ef5648d742c145ae20ebf1ecfa9d1023e86f31d4a2a50ec511e4e9195290e2166709cb1d1e4b15c873eac41c46f16d525aa4d5b33)
(br 95
(k 7 12 0x628a34ec9c49ed6a59030b18c98ac71255bc9eb61214ec9e8e4309d2a8b1224379569d8c84eb5d6e0874ab047aa758b33081225362047b3e84ec844ed2406734a7692f50ce5aa1c12ac560833a04ab4e9f6661f43eb04204fab506982902267497a8ab204fa9d938a399c51ccec50ab19cfa8963c2c93a9242d6a404ad3151940e0e2756e93)
(br 127
(k 7 11 0x2dea34b42630151ce4769875bd6345216588c976835cdc85cecc3d1e032140c3295a16a2148f4eaf41ba92c18587ab255223c8713a58993216989da945493a6b94f0fcd23713a529013493b6b93d6f3322a2dd2615acb34d0b20ab75892b5bc1bc7769d1e02c7)
(br 71
(k 8 14 0x1324753b40a6c6388ca9645e4e316765b409f4314f580a948a94a0fb056288bc9e035b14f7584158b033acce31529454296bf01938316075f20327ad836947012468a8d326e029d0c954a324854945e4eb1117a288bc9cda908ab3cdd6c52469dbb6de5718e4064e3b45693a57698d349c88857939b4c76290124263b154a5146d484314daa485e9329d90c9c5898ac77ad1c1b4a34ad21698f34dd2b75a9c13b49698cb5498a24e697584e955191053b692d31563d992c53e8a934c256768bb154a1a60f705444c9629f4a50a9588c12f53a2228ca0c44692ad3258af5a783dcad0314a2d4a556c06bf3304499da653c893043395a9d9387d1274d94ac913613cd2bd518a54cd275a89ca946713962c9c3258b21033b1672799921eb271025899d5b497595d3d4b1252a3a2ec529a295ea3d5622b46762dbd8f0b)
(k 7 12 0xb51272ba165d1d669a9c7999642ca97aac41b50e3cd8ec50b5858ad0ad35a2a8594ae917af54e8658cf2b0c77aa0c7ab242a90e41d4a2ddeaad5887b04ec14ae8589d9c99c2c4a53396e8321654b24439454d91731d4aad1522a5d663bcd8a6f))))))
(br 105
(br 83
(k 8 13 0x7d2543e92a3beae4916c95bac4044949532192874a84464b5d16f4d15641cb725d2c2ddeb2d449b4908da448be11f013488327dd6264895289f04f09f2165a64fa2026325b0545cef16e65c841be9e4fcac7a86b3d46e3bd8790ce5029d0c541a3a20411b2da488ea534f95b245ba0dea4ad0ea915610e7ad5d96315051292664f4f906f5a788f196aba7ebe13f578b8c577a1448480d25ea32c46a3cef438ef32cfaa3)
(br 118
(k 7 9 0x1494848710e4e87d27642ff02551f2b253034289b21cb4a222b4be2436908b3d9da3d52c50249cc959126d4388f3e899a7c9989fa2c5c8e89b94c0d0a0fb3316f214e93b26c871f44fc5c4cc8c8ee4dcedfe8fc854701)
(br 62
(k 8 14 0x32490a66c29cc7c27333a4a42ff08ca55822949511f37a6c469364a82d975568f3cb1441821a149b37899132c1132792150e06f242ff8087f9e55a993b90524a6f04a9376180c7c43936ef3381be3f015184cb2c8c9d68514565a8d3eb110128c6713d8e15c8aa0677133a4992877f867192877783253679214de2b4c904f22b7d368cc406ae6394640696818ad8a856993493be673b0ce648c98f8ad8ac951e11775858a0a27d34da8528d3e890ad20d02224f6475011fecb3b856a24a52651e224a49564ab2d3e9d)
(k 8 14 0x10b3bd1f23e9f20e44834c1dd628c13b3b3483da74be8f040a74be9f7a8b707b1fd345185b478f73b2ad4a3fca78797fc8423cf5a7cac3da76ef43898a3a8723ea58b8778ef7ac7c52b1452ac427c486731f4a5ea52a764a610f24d89b518294da81064cb53d4aa141a52a52892a0a8bc7d367907b324ad2f84b13396c46cea96290b4b45290ea30a542a7c1231e4d68fd05029b10e20d521a50a9558892a54429a4871529b10b4390b8ba95121d65f484b3cac3caf4529d6b70eb62c5c23c4a5ea7b1d6205eabd2f96f331d62958b254e9bc2429b8f89b1e5fe214a34f44a88751a34ad25611f2b85a3e53431c669dd76026d4484b4bd34880a1caa6f17a4f85ea7b218095aff5886f0aa242597a8f59d8ff32e4a7306f3fe02692953a99))))
(br 78
(br 135
(k 8 14 0x12715262cac2b2ef938a6aa52729ac59592720695d66033d13d7786b8fb3d95c540f7332f5df1d08da19419382567aa75494349d7a0639ea9ced5b87d62c844c8c520a55bbc7799699b4862d05d32524232c8093382cae4e0ab8eaf5de1572515b3d9bc5595b51a9d6e1bca7112a50f21e521a082da3cd216d027d62ce414eb712acb9ea4a29d8a3bc2a656cb266379da53addae40cef0479e526c53eca44868e9589ec552925295a9c2958a7da783ea3b3d51e4a7691d0991f676ef4ae6719)
(br 117
(k 6 10 0xf31277a9dcb70676286795895b15e66f141485eb1f1e61763a05fafcac4cdeb1d3ceba5bc67257278295a8f1ea133a4a2499a4a794a56e32c2f47da4a52f59392b4f4a49965bcce329f)
(br 81
(k 7 11 0x1011019990320333ac90416f3385c748591d4069647d0b938954648ca9277b0666f50b216e90cce021bc992522de963be671d14b5393b526662fe2f017a9a42057e119aca7d1a1ac7b778829fe6b0ef539da7b5bb5c42e763d4771da895ba94259426588aafd5717f334645f8814464b273194b2730b18c7b2fdde7d093c7e82768a5101769013ccde815f9412d57a9b)
(k 8 12 0x37a3c6711e4ad1f183333da0a9f35c528b13787aa550247d33012662056aa1266b70d24e4fa4ac99a7deb250fa405294c880c762e2fdda1de4ca4ced13b528794f5293eb14314ef3eb064a49c2fcfb2904693d1d4cc0492a02ed1672de52405da4063a16f293b41f65276b064b573692522e6f1015fa6424d7eed09c96d261e58a7d9093b13e7b23a690ef41d3e24e5b5f96ed71124eca4c94e21ecab5b8449846f62a9423c676095749c4f24e8899d8a0e6713bc1df393c840ab46744b14628ff77b04b67d9989dc744dca494c944791a4951d779375717b2708d3be661df3311a77d1eae28525939cc479290f671939de4693d6b03))))
(br 96
(br 62
(k 8 11 0xb13150b4043bd6224e027688124c558da8f62c0c4a90b284ab4487fa6441a556211e4650e9562915284939eb2547c42e86ff24a8f49b1c1069562862bd63e3d4c50c57a97c7a98b2547bac8ca02232956297a405191da17526712342ad1ec581829f5994c64478ed559294a8952154ec5958951568f3144391e8911248d0aa777c3c5ea922fe2e4064e40480bfc3cd12bf8590b35c133234a6970f21e92ac4409321af5d454f62470f31a25de15d44a1c44a3d1aa3)
(k 8 16 0x31c23d5277c7c479d643c2ca697a42d1996ac475b148c91a9388d8f8eb859623ad8a0aec7d126d23a950d74989527d8a8d9284285d3fd0ea113e43a548d08ca7dea27b194aac4469394f8794ab145f8afbac7fb1e56203592031d81a4c4787b5f9de45c9ea5aa6cac7790b7598f5d988557a91942cb78ea266661256818f51af231195ea5aff588758d24d1018c8aec7dde1924529a8eb1e166d12a47d0136a35122242fa54269ea4a8ab1551942d126d49a6443926524a69b44ad3d85c7492902ae8d7a4a3512b524a1a5ea4adae3bc409ac7fa2e35c4f5ae27ad721e970f779ec52c77ccdea08f0de66f53490f0b5188ca7d0f21ed716e2571d54a32f525a54cdac575a9c818c94054624b0339880a34a92070f216a343894a4a27e62892849592987b15d6ed))
(br 99
(br 150
(k 7 10 0x42cb117e8f92a06d56a0454a951ec52165052549852ce43adea85b2420a932a9532b0554394aad58852ce4b38a592cac2a50e52bcc3d51e23d4aad629bc32d1f7f87fcee160793bd9d254990b216933ac56bfd6299)
(br 60
(k 8 12 0x117129b2a72c2e1c478873d4aea94c22950b3788fa34a12944db24fa89119495050f5495df5d3e83ec142a9de5bc943ad0e3ad1e2326d4cd155a11f330ba569bc779f42770b3bcfa999e9055749487d829173bcb7a2ab40aa5bab6521de75a668e41501252f599d34174ad232619990f232a13e8779f4ff4ccf6c6b10ce5b92b32e1ec3a4a21ca519620b3dc3ccd253788726c6d1013b89b9ec7532324cb3cc7ad9cae8cb99a84479970f08f8f96d57653253ea4c23c9e93d536c733494c215af510b5494a87052c3e8292a4cde11ead23291cec256330f15a14b21aebd422833a964219c4797c56a330fb1d344a95d948ad236730512a99a0a15b879d899a4c8ca561f3d08db6849aac9b2567a1d7715255a19c4da3ccb2962491e93aec94fac5)
(k 8 11 0x132cb26d1f0852d60221f4d4745bd76529315d3e95a129439126d25277a327da6ac42a465cccde23e2e26cfac51522a42850a61998a148450a14fa28494a02895a887901659e69302d9f6425491939ac5333d1298f88ea643bd42b54985d22e135325ac743bd0b4394aad2920b6ef409f51215b171f58a464b707ace5365b9df1f0be2a48798e325b9deb1094c3cb726eda8c9de930f38790f222619994d2b62e1025f1e70f3eb16c667)))
(k 8 14 0xde2f96eb131464896bb4529366f62c0c418f5314de1dac517cb747a3e18a5096e6f264f2eb075a4d8a18b2b998b14c9414cc90a5298d7475a3477c746292b65cf54e27a90a32c576865a4c95ccc990c590a56ed338c514d62a7a9313dc3ccc993cc3c152a72261e3b48088ec0427ca592938182a59693192897588943c4994944bac1f4eb43d1249d8cceb50fa4c856ad449e3e525278590b659f512112293294aadc4867b0b2771976847d42b545cef1965bac48c91f5ba1eedb18c92dc4f5925be1c568a9575496596e18cef5e8eb2828c952cb26ec6b1046a94c22fcfa893c84755a23440e66b752984469de8a8ef85a648590b30842e2ef5379496597a1bd6eb117a2169527a448859a5ea8d648890eb219a4d75ba9c09b5fa645ba164db24a94a93342d0344bb65aa3))))))

set_option maxHeartbeats 0 in
theorem group2 : ClosedState 218 (0x2005080400020000000000000000000000, 0x200000000000000000002100007f140000000000000000000000000) :=
(br 153
(br 69
(k 8 14 0x8fa4c9d1723a8089e5f99e10f0f5189751c2752a39c3d1f6709e10ea77f99e0739f99e5f33843bfc2a55524c9d9f99e5f1fe10b3f43a9cf643cff47cac33ce65286d45cd251c44cad2a33c21dfebb5395519e5f9febb19e7fcac499625592aada48ff80c1c9590728d0641c8f11b112229594683db52a1531d4a4b0a545dc1c325623252a2c6568f10f27a833266aa35390751d390fd47cacc9a4d3cb389cc651d43863a3c7b23b4d119a3ce494c1e76475fe41c8e91da69459ca8e9eef)
(br 78
(k 8 14 0x1ec83159659de6721e405fe15dde972fc808a3778934aa3c398ff2967623e1e9917610234aa6fa1d6550a3809a5422c22ac6988df61ea712b9e9558ca5256432e6b611df399d8cf2fd4229c28d828f879f44995a2574f17673b390524cbf33d4233c6299e693044ad4367a548b99f19879bc4066a7790f958bb29e77a56cf4a97e23c970a733c3fab86f33e8624cbd47a54bfb382649394d0c95ce60a23c4767f4f2528bd0cae91d4a5332b74874cecbd152214d2a7286b5895679bc21e69aca727d127878bf60956999e97c9c97e4b91e2fcc10e64ba5440976a712a69917609f4bf49)
(br 81
(k 7 11 0x2fc8729c5856d4a8b11f59634d4f3512929ea3492924a5172928bd44f24d517093496094996d0c8094f0cf37a948099e7321ea2405a6232bb4043e90f0f14f1d609552763999653c765b67142808878781869e672328e9e6a248d1943d39608a8c765aef)
(br 75
(k 7 12 0x2aba66a0aabd3f52d5888342a9c2057a498b1254c6610d2558b131a643e8c2284892640fa4c9563a872461563a799e875a9e6f828730a79f8a7a8d3ca8bfdd21d29e8bb3c880a1d83351dec71921e51a6f4a95c0c1499495897c60aa28f9592b5269f27)
(br 84
(k 6 9 0x5dd9477a245887faecef43a644494f12646924959fea797e921625dd3c7321e2c69e5f658629ccc7779bc2a91d758952242aa357620a6917c1bd768ea1da6a7)
(k 8 13 0x284c90a71e94b3f14e938a1438bf2b0ff4494f21cde2b48947949132a4cad1d679e42c54a4fd4210ea532489368ab13f8091977a9421e0277a850a0c51de67438893da940ab013bd0ea10cb43a0a3bcc24fcfa93096ac480a9275c655a8f3c87b0c937cb44653d7799cd3067a2e7b24c8e0be7b23d1a794ab1c44836c650e2254e0aa6119c589e52615cbf16d8c8c48099c1fe879db4caecb42f4d22f68a8c9e5321ec8d073438f72d10e21cc2d314f2f883224996797e671325f8993d926794aaec444fa21e895385f0fb01524ab29d2620c34a1c77a2433a4ca7508bd13d5d97c6490e58a9c4f6ba49cda48d7b013bd3246479176991a65d923339f42fc99428ac97f1926488a24da5954f224ce870872648e24e6f23cc6779cd2ac1))))))
(br 139
(k 8 13 0x113310b1a488f44cb495828d5b270c7568eb31e3b3f98879146991749595122d76732a22b4923ad1689969194b48d0899891a391424a952284952a49d3d874cc52d469a6fa6f0b128b0f9582fe77518e90149c5fb1c8ebac5955d74c3c15f4387a4ea3988b11d6638ad5191c63a3a419cc7e9d65189563a265a81040cee3a31c51c9c59d46315d30f988c70614caec5d0954c576731d66388f3bd468996a949f860c0433eaebb176eb08f25656a1c3ece286538cf59d4315692bb1821de5fa8d3a5793f22caf1faaba765301a584b9b4a374cd4224fa52d1a29ca32fd4b7e9352024d5465f94b28d274ad463a146ad17412efd5886d4755228d5a49ca34a9bc2b68a9912a2bdd251a365224ebf21ee9112329d253a8e622bc52d3f4aa9c9fac42ae53d2d2a47c8f5888f51a265ac9)
(br 83
(br 135
(k 7 12 0x4ac758ef519f48fa5687043cc67e2c6568b051c8dde0a99ea0a8595abc4b86d548eb07d4487b4c52a2aaec979f8bd2971d2a658cad16147231539acad5e48c75c7c9acad3b5d028e47317798352cd1a151f0e93bacb3148e7e26295414b195851b0443a7aa5abc9d2945e9561eca343a2e6b4f)
(k 8 12 0x12311fae851c7e9f3520a23f3d7e91f53e8b2b0a2a54a38f8fd23e57d16578723a9683f66b4f146af918368a99ea1c64a54bb28a25a49438c9264872f639a567aaf95d5c28ebb8fbac28caf808af6491f5dd2c4a9d23262b1d2589cd2e20c40a1c9569843cd46f5d89722c8d15e399a645a0c468b13eb24468e94188d1f59211a8726a8fa557649a288b112d308b4488980a54192734bac5fa176808a52fb4c8b1695dd2c325a617d7645901116c92eece5248b2ee969505ba0e9e2a4894a6d2a2c149aa4694906648b722e3ae9368b734c58a0c83a0a20e874aaedd73f))
(br 76
(k 8 13 0x24e40a1c15f23a5bbc4f4a2c06b69184bbf4eb8f8a69b5453ae321856722c4397e4abf421d124ebae3b3f2329685d97c55e7f671699fa2cda4f5fa2c4589773f10e5db3c80abe8b2b1fe25339bc891aee8a4c464ca41964a9b5771d23a9e83baab1d4f53a3f562a915a679295dd167e1b4a323b0f7792916d17ccb2567e4164e6d3f41634d8ca630f065ba5764a5634595d3c1124ec3c4a8fd808bf27254d6c5fb053a3a49544cfe3a3bc2c52e25c9d2a61e2a5d6a2cfe3e5144e51d4c61eef0fd9e91d4a92d58cfe46474af11daba8a2c5fb3f202404da7eb4c566024f5059c87d2948b1d34d98c3e575d)
(k 8 13 0x95a5c3c47bac5594a27279678cb44b4c3c9921830f19cc9415129709275905878a167abca48526ea874b91d18464cf418cceb14a52abb14b9d9392233f4ad497e919177297585d8f3590f282ce51987a748ca520a19ca1e8323294a544eb2e6a52c44c3dde59d3ba4a8c1849fa249fc063a1624fd3641d5ecf292bd918d31122252aa28b17e89512b1163cfc9f8873a4b11630120c54a56fe2553b47c3e564e443d6f3f27f3113587a7e679195ec8c4e5a61fa95a5888a561e20a89325de29a82a2454a744aa226d09544bf67f1d11d9fa6a23a64cd49adb4be23b3f193354a973222ad326932708920e728e883274a9107a29fa955d8890a95d9634528d5a3f4938ad9fc4444ce5932913f49ed618b6b1b874a0a23b6b4452b3f12a17c9582c9cda2c5fa1d258dfc4aa468f87cae9e8b)))))

set_option maxHeartbeats 0 in
theorem group3 : ClosedState 218 (0x5080400020000000000000000000000, 0x200000000000000000002300007f140000000000000000000000000) :=
(br 153
(br 78
(br 135
(k 7 11 0x566773511f2d84a9825ba58c12f5168f135608695ea8c4e57a7b1ae20c7e4944f97a67cd60e23a8cc5c3ccd5460dea9465172962a67b353daec49453ce60a4947d29e224e507a993d222a9466b2112748f2c5272fda082ae967924ab123233c8e54a566b2b11e4f899498f61d31d494256b3199f8935643e8a9acc447ed06561ecbd33c3d956a7272ac9f66acb)
(br 139
(k 6 11 0x11abb11eeb25c44562b3a52748811bd53512a28383dc660229496c8d32485352ab192823dd24fb3b09ad76029586f75a844784b1ccd749d9e5f90177a2c7e9ae48602254e924f0595921415d65f)
(br 131
(k 7 10 0x13d4b4808f254cd45d83ecd43ea82979d94213567aecad0999ec0517230e995ace508ab33d231565b4d32945c44659de12e99808524d274a04405a677a64349566b8694aaa5162fc69b3d43210cf5d9051e43ccd51a40497778eb3fda725)
(k 8 14 0x9f9df1d0ef908952647d8fcec5d93f8ea7323176288bb2732517e51a2d3228474a2d7aff14928c3e8c2948295ecd42eecf259184f9219f9de5e9211dea34cc8c2ecc622d7a1de92a2d32ff8e8632ac2f64617a6139a3a1ce42690bd5183197aa32c89d98cab3cce45d97a55a3a918909ecaa9f67719296892824e6762fa4a90a663f011553ae4e18a3dcac5ece5257f8255df272565049fd44a94a84fd767badbfe3a152bb0a92f8fa4cd0c4cc963f0511e4f905608a797d6d49449e9e32e7e4948ba4b3e464ac9588322576cf0d2254a217c954959e610b3a0a5f272a1ada4a7d1054193e41576a78f81ce4a3e94ebb1765118a0d35b1f48b69837a3e7b5dc15ff11))))
(br 84
(k 8 12 0x2051131c439bc48d3244465c1e529308b13b839365a324cb7eac48886d0bead82882b2e1e112872223be4e8f11291a5e2e09a81117415023d8d28f107948b11e62e829bc77a1d16c523e2428322cbe6389e91a1448d21e8317eda991fe1a52a2fa2d0e24c222ffa4a1c348f28b1115292d3f516891fe8888332e1e20ccb82a34debb12ba89161cca321d05608ff10f1132dae48d17116b0c4592264348be7b112224449245f36a1c485117fa3e21d0537a357628c1b51247e7aa6c14438bb9e946ff23e47d0f118e8cb11a7b13d8e8cbb0a0e552565d8952eca33db041ee2e2360a43a2e1ea7)
(br 93
(br 70
(k 7 13 0x12d2b496a9414e6914f45439460a783cb4d321e8b4ab24699163fc8fc16563fc919fe950df059f84acb62e4b43fd0e8b90a648788788827d2b0743ece2470743d119e91759c21cb30707dac9331f8286392e4fa56422233d41487a3e1b6232b125838ff88d242b275c1d112b30f3e925404c335486e622209f4acae1e33c9f8bd449ea422660b3f1178289f83cb48e45c4d6b290c7c8fc4451935acc3e3279)
(k 8 13 0x4f9268c8937eac4969a614c7d7e88bad962a518210e3e9926707d64b043390f60c64c60c3190925147d16632b17e87fa0ec969a542e97a28c933e8bd8c8d3444a35686d4b443b144650ed35291d0f6ad276a49925e9018c98c4fb4d2a7905d1f5621bc83a1f674f58215a87d9c87ba63227a82a0c1bd2e4fb2d8a14e4f9f483a22a51117fa1da627ca528c3054643ca54ad2c8f9358790f22e233d09a2e8fa4a4922aac5fa891612962e47d3f91837af61e47d0529e43c1c41e7e25642ff6991f10fa9a7b2b1162469596c5c459a634d4e34c8b4ac85fa99))
(br 105
(k 7 12 0xa1265de8fc9c63905ad90745bfc48527779397fa1c21e226088c99274a5c21d16a520a9f4086f0fd22d1eab2424163e8ca5ca53cb149da4647c8fa060a1e43ea46a188825a2d2b83b3c4051191905296a38f8256c643c044bb260ea713b51a96406324044ac7c43867cd6963267b2583851d2ce919e55cf495a1e22304ad15b1147e0a89)
(br 96
(k 8 11 0xa7162672b29ea5c226da4153d809055887325c19e1eb131c9c8b8c6ac8bd58c645391208b43c04a7a588fc467a26429cfac946562fd232524f222cfa2c4874f50a41512c50bd83901314809434b3c831a9cd7202539cd2a27633c3c174bd3f676971fe3488f3ea2d6217a4a9321ed130106bc3dde7ea32a72764b4ca404695e84d61e633eac547230aa4991120b270958b92b32622fd0957ec656222e4c8b125512fd5389329d8aeb)
(k 8 13 0x69a8a8420d424aceb40a9c778610ca569e4c61e4812b440c04aab108d9e846cf44593d959ae024e53d3a52608d4acad4e214a8c9c553bc4088742bf562c915a0994983aef1219395a5e9546491235a36023f44c90f64a354ecb0ba9088d1f592414c91fa439631925665ba50220c58bbc889d24ad1182b2d122430712b2ae031f2027588995c5c4e60b0f2564d60287c64f2c50ab1767a3e8b156892ba54222f0f0ad809563224ccf4688ba1f5b20a879fe8310e22d4a4087d53563016288fa4cb116262c15d6056c05df2708d1568915a81628950fa9358c3d96c708b46a1e2c64e7e856dfb3b23a87a2d9e2c43f50f589e421ea734a2d7a20b6b20288c8c48c91ac5de2f53b9ac3d96a3))))))
(br 145
(br 93
(k 8 15 0x9cc7d1d23e47e962ae5b0459752a6d9fc0429d252d8da29c459b65a15e67a2c54a9d252533527a53d2594d268b0709fd169e4fe4a2ae9b34c26e972b23269cfd9f11054a54535293eac656162224a94ac1e6afd10753cfa20ebd458a79f48ca2d6220f2920ea754c843e8794a8c1448cf4e852b24a68c19aa25fa2247962827735649134f26a67c951a2bb3b29d530f08d5799e26e8a879291297ecb4a1c3c7e9525e8458fd1a3dd2d2a4b429c6f8f88967d2c1e6030f5193f06f24d5ca30cf27e0f4543c44827d299ac04833e8671129f25d2afd589292bb012928ca5257602b12a6431713951632878a5c046785b5786d9693d24b29a2c1c23f3d52d2a4b562fd0b17ec3e5612aabc0454c3e7e33c5159eb128c8cd84949297ecb62e41c83a0343045a5445d160ed322e8088b9ebf42776580c664299)
(br 81
(k 8 12 0x4ec9935c3c264bd87a9c3262e3bcb1d3c9ca74a788ca43bd258c8a0bbe1e15f172b95749c9ca4b19099579931726a9d9418b8fd11a5b4cc3cd643c65d5c8ba1e21ebd77d2d4f0105ea6eb69da1e132137015ebbc2b57a29c8f64c5e971f23224ed72431d1165294339888135b697a5d8b84db4c9ca82798fd2c8c8af468af4d9a75709a8e457916bd8ba832780865cd4504a0ce4f2175124cbf44c62e92a361ecf)
(br 135
(k 7 11 0x358939086b4ac042a8bd45a9c8b9164ed6e1fb2b22d7ab1116484f2324e91e68a22c9c9e6b6c509ac04c53c93d063539f52a2f4a6b5c264ce17b0723d167d58b043f5324a89929c10b3d649ae0212735a849c9e422dfa99678c91419c9e58aaf09362a3e2651753aa43168215d5b9ad1656c8b1d2a75e9018b862cac33a0e5b0fa1f4a72db2c4ad27658a0e5e0e8b679252ba5e9533d0b26bc85329d)
(k 8 14 0x404a9111a09018b877ced329d0cb3a6324052a3688bc0642112957e8369fb01608fd548b131445e02c123a5694111f1780a764e8b13d1628bc7dfa49517888ab9197eac4a18da29eae29dfa9522f2180888a2ec522e45e22b115b4862f0193a5c7e8fd20f294e9111f4888ad83a2d8a0ab9b44cbf6967928e8f94747d1249cd69506b4cc860248492c1d11039a652b01538258954dc1c338675289b4fc44266422652a132954289e8fd4aa42993cc059ed308b92602a28cf444fd28a7e9ae7a0fd4cc044c8814e94ebd0d64d869936494468a1329b2024ca2dfacf4a89d132a7232404f254b1417d2a8b90745880c5ca722d0220e8b50853c1c4d8b646657014cb3e42af))))
(br 149
(br 135
(br 83
(k 6 10 0x234952643da0a4aa2462858d4486235164145eac4aa972025067a254b18c88b254b12833d7e98ac114240521256324f53227a8764abc9088926b194a8c582a7418a872c6a24463e05f4ed767aa9)
(k 8 15 0x1fa8b0cb56dfb410449d25593c946581e682cb9e8988d74f07933d0474a0abfaae83222458892c479a08588f34149b2eb6c52962349cb160a08b4eb2c3e8de67588c1132cb1826392e8913a6392eb117897274c12bc7b283070c533aaf5b3588b29a2360a5466b2520a3150e3f4c54b93a324c557d0527012b63143198a6fa08c9414404ab414cc7c3e879568b13144f66a7f98c41487a0a4a9327a4950e3ea7d1211220cf2c53f54a0de793f48bc64588c5464f3354e85d12545cc7191625448b44bf52a2a28b26a8c89d4489564c9452e02a8c5d1a2a29ed74256a31754830bf48d2831f152505fb3d4caec8c91a1255095452b148d638e94644448ccd64a8ba84316828b9e48ba655e3151712a9387962d04939274d67a2545fa8c953acf))
(br 139
(k 7 11 0x33c9f0677eac41768b0505dd45faa2abc11ea1d152d58b1c6789aabccf5d8202fd4f99ebb589d3571458fa0a26b511925a66b450c941cc32d58bac1d282d3d8aa890580c9c1ed165383daecfda88c94465229d1e193451fa88bac4452a80b1e3e11a4daec1e53580a22c7678c50eb83d45294055f4b)
(br 143
(k 7 11 0x444fd0eb3fe32699fa830eb88a0b5b20a698c920ed34a911ad9450f29f8ab69b1e021a707484eb37d044058220aada03274b90552c8c8a983a87452324a95d80c845892aa5bf57641dd641c4a895a1c144860a48676516830169a64909297e96b1ccb62a3072c76b187b19219f9ed76444a0c1dd611239c1c55a3da6a7)
(k 8 12 0x31448602315430cb58865c66028b2329098a10e7b53abe7e464a2c0480d0490856cb69d30563259393d0fac503e9169b8ea33016387d07ba884ab2f068b2728e94f8c90190d8c1e511a89218c8896292146854c44484de15b2558c659614e62d1d3d1bc46952c73dcfd76ff0d3678eba094e0d33ae7aa79f862d1c7fc044060aaea647e9a634d061248ba4822cf2c534d97412522fad34c8bb54a9e422bc4b95e4d444697515da344a55129612a9fafaa3835d99e9b13a20cc953832499b5abd762648967b4e4b07))))
(br 117
(k 8 11 0xa7ca643054442bea79f9352834714fb1ca426576a4d0e424a44d5774b4ee4b070895b843c855215229e8f215893520a5366b25132548a99ec85195d919152152cb10554a9e8f2162c3c8c88d2559211b31549254b5353c9314d49a8c253a7ca792d58898d6e0a6f4492d52c22663051621533182d6d8a53ca5a92c9193070c929c2c6a2bb7e9254ec46531709ddae7e24b430bb4ca8321125a1cd61e5049dca450e83211259dcd60e3f55b254ad8df4127e21d9294c949ea7e2a576a78893f4ec92d2c28c60d475ba29219f921192639d894a54a7a5bf49f858d153fad9412b4c9a5c462f1f)
(k 8 13 0x125264908fb0509d3ec44a0a4aff0f21764bcfc79073146be67a7477a7e414f26f9293f24e2ed3f929e40f747a78633be4a9d3e9272c48ecfca0c85330f09d809218285dc045d8bb4064a242bb17651c0533197f89aaee0e48490d042eccf49d4190a648ea4247521a091daea2e1f3b18a2660213b25242c51252652a4b90ebb8c892c448e8cf90a822433b52e4b0118aff93880c9457a7a80c8409924a92bb0cf39c064343838484fb41090d049250a6428d2182c9441482d753241c4fddf1117d2fa991bd3701a089949c1e4a364a6d0706f4cc1444c464a2025d9cd4f4b13929506416b641451c068228cff414406bafd203214c8a59462749990c044e9130592cee3ed3)))))

set_option maxHeartbeats 0 in
theorem group4 : ClosedState 218 (0x1280400020000000000000000000000, 0x200000000000000000002100407f140000000000000000000000000) :=
(br 131
(br 146
(k 8 13 0x5449684cbb6a2bb26a62abc62b04d309f13f2b4481c652a12068a13689232a10f3c0a74d24a42bd0260c64409264fa24579a6c93e88b2d4c109730632a10fac90939491e304d2304d33ea250f3d09312698b159206162b254a29d424c9192324c9ad3b210a1948d34c8595c4ab30440a93310de47a626909d629a67d44c1445862b265a1b44d98a8c8991843f2d04f8f83ea6d194f99d7611a993155e29288a522d0c99691b31232629f582314a7699191194096e694ea54a58a5b4cc18f8c92bc9ea3ec14984a94c4aa643e88d6094b352a29087d2b67b190af3e88d4ca6d762422ed0f3ce7b190553e92152b249eca58a0de95284498638c93665893629f4a49471f4c590a953a79)
(br 140
(k 8 14 0x9faec9aa7e4c481bca9c5389f195766295b330af9a82caec56aa67eed0d62b49726ea49acfa23f3b2ac9d9ac9da2222e6a87998a94d5492926b7693f4d454a6b311fa4d5da3ea0460a926b53cf43694a45ced3295a3e83b5febb9b8650e67d044a4d0e4baed060f4ed26456a2c2b517491db356587d27cf32529ac3d4eb119642e9e194c58b9359988bbf4264a92c4ca629b443d7662a344ca745d9f54f2108fa6a494393e4849ecd5e647d0b4c86b15b0b1769916209ef36285893a4bc7d2909e62cf5767d1358793e79a9e9e47c1f502b131412d40a63634ed3ebb8b88f1bc278decb09d93e3ebb19652ab45888758d8245d290ca39ced764ea7e662b49a87d4fd8b0f25a4b49f8b90f9a8ad25b3126a819faedda95)
(br 152
(k 8 13 0xaf4097a4a4c92250653cac13ecb44cd46495250895bb55a14196c7c95876cec6995341a4869a266b15a582ba933b54329252409299aa242c9029fa6ac921ebf9062ed0f53aa67a8717615a548a75085a964ad44d249988b2bd6b2b8a85a88d2a4c553cae1e0c54d90a811424498a6f8bc14177154c86997a5ba9d42192a962c84264610bb64cf464b164229254a9c448fd564c134cc2998f8416a2bb13e82a24c58b8a73f487c145096e45845cfe9f3d9483265b1f09764c5dda95)
(br 158
(br 62
(k 7 11 0x11140b2ca795ad2891a642cfd34cafcae2a124a113669c54fd8f85ea8643490870c62550f2b88869a5642c9079a34712266a2149d5fc4bb2c23de676a54a7629473b42561ec99d8710e22cb149fa1e8945911287473b54329)
(k 8 13 0x48460a6643d162a5da710791928d4b93a54b2c43d522dc348b2388670f94a9c11e8ba48b516b152b311958b5054d156b158f88b96ab427e922b3150a7152cbacc46562b349087a4c463e06965a2ca7908cb1634f126b512e104879a4d6ed15f87857a368a514820712cd14aa3cc5babf0f2bcd2a794a848f8f2549920e75d28eed948710b78889d9496496b244ce2221e3e21e8b94aa4459e48f85495dda16487aa54e41ac82a4de932534f0ff88ccc458711cc59948879bc7354a9e8a0e26f23e96a52ed08d54879d3d5e0dea4a053aa711195949908a10f353a174f3b6528b34a5494a2a878d34b8f23b4b5338b53b5361062ccacbb0ed9595294c3c4ab24e61ae5594f150b5a4c7c3b4a787ca4aa2dc88b2485ca48a876b265a3b49d94e04d289))
(k 8 14 0x42c85aff2d08bb4c69a2f7f96c7c2f5624ec8422cfa4cd354ec445b9115462e544b75386f2bc3cd4e49d145e9a51619238cec8b3eca45fe5a949290a927d772b88bb41169d17a9913aa990890a745ba4299d64539db452424da167d94847ddb330ac8e71f27caf9590b34e671512e4987d2f54e4ad3b2108b29d7a0aa349bd3a15287769053eca692a10cb8891f45e5a23e95c441dd0e2d4ed9588742cb734e671511545cb692ad20a45c47eb2b0cd4659612262e99858aa54f2b8a89b902a52561e63f590cb2563e2544ad3e2ec99694f4fd1f0c99d9168722e096855384b565163eac443e569fc165228a2eeb2791165d88b29e1ea912a40c3eb2c95aab2642c5)))))
(br 107
(k 8 13 0x2c4fa93c4479c5c9490f658c1a4a84446064560a3b51587ab46595e4467e3b4a714f431265a889a088d53b2e1f3d24e49d1782894a4c4492b5365223490a7eb79ea9c4081befa8124c5a98335448994aaee1f310bb828af0b794a744d91abb8186b2dc9a8ad1e5434d51abb11a5ba9cad95ba9a4e2c22567ac12be9617633d5ccb95a4c2de529d87c9409da7a672745dfa1469d0fab10b199adc2f95e37aee0617683132cb45c499214f5772510e92946a196eed05bcf67e27317a9a5610e55cf44396eeda1a9e1f191310a34f48bc857628d3d60c649d9218c9218889327b1160a845d85121d828ba55fa27acb50c29d9660cc1c76873f1465d95232d3b2113b518553049da1cd61f1f)
(br 101
(k 8 12 0x989593267b3b28e9a8bdad92152427e9e9ebf67628c6993a954f63aff13d4767e4c4a08a953cf453a82c59086914e9513bb0cc425d413e94ec59ac3c8e88d34cfa76887ad49d3484cd9218d3a252a754cf52a3b55f01c4fb3d7eca45a8f2875095b1112782935254a48878884e90e898ecf42849d9da232118b057f92b4fc8b1461124c95a8d12ec55d9e41e7355e5124d44acae5249d329d87c9429c2748b99c9c8e9594fe764a54e4752912b469624e51d40ceddb1f7e9150bb9ec949fa9a43a9c588d24388115b5f21e3e10eb1958a10aa15c87ac8bb34ac44195a21d76819dbb4162ed9f8ed12d76a54b19580aa65ac92a98bb642997f8588e73f14d588b14f67e2dc9ebfe421aca79ad3c90c961f19)
(br 143
(k 8 12 0x13315541a56ed1493ec55291395894990887484a2a52955fc962954512ec914b3930852c84ef170ad16ba4b24a60de2a47990b251e18d3b29c96bb632ff292a59624a52a0f28f1929511f499092d0c2b1037dad7664c8496a534b08f4188fa586158ce62e2b4549214b52ec90c7304524aa975885f1950f39768734e44a90ebb25a9cbcd4f0b13d3c962465294a929324b6ab66fa093926b194a54e484a1cfc0b1226737533a5cc1768c112ec94a64b0f)
(k 8 13 0xa725299c9c578f3478819083ed3c20e9e6f14a93a3d6317055a3e762773d7988f0f39acf4fa11f3b2b32999827aaf3d4864a484938deb18bc0c2548b8979d93745a0c5255b5f47876d0d375789c9e681272799067904ba0e727995ab114e23d07210ab97d7679a569e204ad15b552424c67b399fc2c1db3b07e890ed47cad0612f3b07f575d8812c42a50eed2e32556bfc5882067a7d45ca1bb55b4183fe7a7d45c4a52baba86ed4a8ed27e1f66b3d103219293d2a49e9173cd2a286ed43a04a294a3ea7a76ac54f0f)))))

set_option maxHeartbeats 0 in
theorem group5 : ClosedState 218 (0x1080c00020000000000000000000000, 0x200000000000000000002100427f140000000000000000000000000) :=
(br 93
(br 140
(br 153
(k 8 13 0x2c4475d247ce2202bf44a643b50327b0724251bf53227a9924d524b4ed589948792128dfa7483ca0c678f2931fa1bdda8738912a514a305174c893155627d24a65a2e47cbfa488717c4a526bf1be06494cb87ab417e59768a9918aca0c7d5882a6711f87d26a7167a0c8b5289945c8fd7c1476d9d9322644bcec7e67ded474091d17f290cecf4995904ba18fc7e9032399cde9d060cd4968ad8891f9da6a87ac8a4c7c919bc28d3a60cd67a8d)
(k 8 13 0x26b0f08b4e840c853206d90a650e1633f83a3e87cec47d7e14f8514f51242ed0b1a892176cfdfe1ec469daa74842949d92ba452996b187cac80833dad071eca8a7a3f51d328379ec9ecee6e9910651521a39f69e2053f52537056ced46588bf2c4736d0a928c51db5069b994276427b8b87d23a5152d474da4f4fa992a280a941e57e58a522067aad08667957368a1cf61e0e2a51f64251a7421cb2274ad2667a8d92c0c26479a28a529c40cda9974876cfd572ae33e065667e6d15a3ed1562206cf3fd461feed13d4c9f41aa7a4d49b3ea764323))
(br 84
(k 7 13 0x20e8795443e3f1d0a787a7a43d473122e29e3e2428b13388a46ed8391f00fce63ccae1e08d39906ed22e0f5d039abe0f479e845bfc4867a94917072c2539170f98a5422c81264f25190f0ff47e93071fe0aa499176d87cac4767a83c0d0ead256117338e85ad2467a4288ccd2383843c442669d52c860624695c549ec845794b9fc761ee9)
(br 126
(k 7 10 0x8ba5420298cd51f4aca48089d4a88fa2f019ca043e90721e43e9e3991f96cae6223f2122e8e93350c9ecee430380a642748ec0c23b1fa5851db51d5fcce02053cad81878a72663e55053c3e564ee3e7d9e94323f331052bea9d2c8ecce3e4149587cae6289)
(br 70
(k 8 12 0x116c120a8f90508b3cc1c82c7e92ad1033fe2240d2b4cc99c542652b2383883a0a4a90556d4482a2b3b8fcf4112871174c93394a560e095a289fa256b2b82cc46795e13d7fccc3cc8e2a27e81b3caf8b95108799cec9d93b8ad2d058fc045a8e24a8b5274b215b059c84a9464910e8294669608256bf070872560e81a0aad4c8a3043d7d517fa064ce0f3d043d260f4b414f32512a4fe3e1064d59653a240f3598893594a567a27b230bb292724e5176092944cd6024f4519649cb0421c9556a644a8e216495239e64a14343ccc415124acac82c5c44cd6630f)
(k 8 12 0x149a5a431f04c92b45949458892b5265a1264307074cb6228e82953ae916b01909512232922f673a52192c0c263594389d74856c9474c752a3b492a76430f162748933e81f60e67252c14a87d21e2c44061ea321f3d9193d99b045392eb54480d2bf4ed24929294ab0483a1e43e962029d5fa248e8a55aba4e33522a16b49132958f85aa62890e92b692711164853276a5494aa22773fc1c960e20f3d7f91747474ca45a89590a3b3d13b9a93b9093b4fe3b0109f9f5624f48095b393a50213dbecec19e7a934c87fa764b132931266f3cc9606252ad14690881a7cf48b94315f179dc043c93f58c9425c594e502ed1578181e64aa5809bc1bd12b506728a90abe0e23a7980a66469b)))))
(br 129
(br 103
(k 8 12 0x254809e48c88b1ec9222c829ee1e2031d4f642a11fa2033d3c88d3f52a1349dbf6429908ba4a7a48c4cbf42262e8d808509328d9284c8890baa12648e1ad1b3b1de3cc50cd51a1428d9da2e32a31214c85910727a553d88d23a5923a7145a660223a713bd4220a43cfc4a5274760277a2d12b5252779051df211fa95a569223507045c7512ef9e8779f41a67294a842fa8134a522fd3271928308fa0e2611f4b60faa3484f73b292204b14864b2b17e09e7d4ed468b8ca74a3a56095525172b508a3a2c2d656a1116899e92b0ef3292195a2e32a9)
(br 128
(k 8 11 0x22c2261ec907ea64d6bf24a4ee1e26e4297242748a535852926fd5fabc4c8b6ca44d67719276a696d9ec8e661ee2e234469a44686b278f67d92b047e89b3e8810ee4db25164ed231469ec3d822355d052afe2efd4f512b514b0be4fceeae22c1a4b72527892c3d193d84d9bc90821cee1e8b5b849445cce77192969dc84146a5a0c5d7e9d045ca56e16b3b0de9b22c995f88116a990ee5f93b4db244e92a464fd4cb04d61274ceb6a5a7cf321c91a6526192950d62d916bf23225ca350d92791164ba4d131d)
(k 8 12 0x5691b2b0953c8fa56887ab592af27a5fa962846d0e27d26692a341f6da8ea5656c1296958a5ab53da0aa4449258289f5192a264929fa90a4d7e50452e1e30917255b8890894fa544fa8c4742663b25466d649c418ae4fc667624f2949afc1bcb61c490a32511262fcad9dca516b799a74959292573345c609f69213b2974896a57338c92107d77894bbd2a1f632c11364ee66b79e8ad16ea313b8c87d4d96e9d0ef3eb064ab1)))
(br 149
(br 135
(k 7 10 0x4c449cf55b0ed4ba542bd2658c941c48d92a62a709d3893155eb607da0cf41fb4149cc52a11b152743eac64a29a82a5c5896d570fd9e87ecf6c27b53b043da6a1c48d41d1624f3d27a8c9f43da355e0f7251d292a34949d2929c492c653a55c5aaacaf157ad94e5b12a8b54b3c5591f3a4a733d6a2c4930b12aa9c4994e07d9e8b549235b42a53d5095a4a454c55d24ce335926a7e8ad389f53acb)
(k 8 12 0x9a9431f11750a745893b051967688a89b67c15e683827422b3da4bf57e23433aa45dd4727ded9f079984ea2acf29e32e0a22a6d48450ad59ef393a2c2a60e127212233d7e84e9268d222a94644994e1ce3efd6084863e49c1cfd6487e858b249e4d45493da8d063f071da5396260bfe661fa2749982c7e4e972465052583883c962a10540c553a4154e071a48a3a2f454852a4844cd2e4b0722e90853c853a24ea15ac159eaf))
(br 145
(br 81
(k 7 11 0x8aa66ff0f61ff1519f19ab8acc7c9e86765bbe6645c44c7c455129ebbe9632c9723a23a416084132cb74ea7caf08d8a8b59ea3acf938af2dc2655ecf4dc040f64a6961626765bbe7a09d90cf5d21f49aa245b9dc3b4d23bcfa1a4779f4b629c659df5911a779f4833d8088f9828933ca5982a79885b86b1ed1b4b09d9ab2e4b0f)
(k 8 13 0x33cc1274284993384985553a765b16a2db2d522c4931354994e4749dcf52a5b608930932d47d65d8c49835a3eef3dd2c7305b9e5072260250dd23a56141cad9289499ead9bc779f43da9e7a5b4ec3c10758ccc405625b20e879ae764d90f10f359074947d4a92558ced8223f070e92da4e3251f09d28932ef99c044ce760f2931d24aa36524fce9485330f65a5c09567cc41e467a569725878ed121242515214ad8d3625439cb44cc9696cf83840ad45b077cf61e7927a9d9364ec9b64c844d90760a5602af))
(br 121
(k 7 10 0x89163014144844c96b1f4952e1165164a24b21a5a86932424d676cf57c1c51880a9d5f1726253d178c845b3c92c860a4854111a64c9452cf6132cf4dabc8b99213341112b54959ea327e4655e3f58b2824d91aa3112b567a2e0327)
(k 8 11 0x1014bc7c4b8fa4489782a223f4a909d82ad4a30994860a978fc9c5a874ad444462979f88914e2daa482a5caa202973c89e9254ac744963aef23b210ab398f65a8893ecd53b0f1da21e2a8381753b01938bdbf50720a47e03274b95b24b1520219c877ed2c21e2aff518aca05352829726aa30c94ba649a851cd51223f593fc9ecd53a28d9eb50b735890d649e881aecd59e8b87cec4a53b8c84eca422c9d8ea660212a13b3b909279ea5c8c942243199da8c4648cc852e046cee968946547018f921044c7d53411264a893909c43792113b190ad9e8b8389ea5c58ca43784eca52783028a75173b098d642a63b3d4a85ba22ab4edd2564a958cfc12a58d7d564654b0fa0d69d33d173d9dcd61f33))))))

set_option maxHeartbeats 0 in
theorem group6 : ClosedState 218 (0x1080400028000000000000000000000, 0x200000000000000000002100427f940000000000000000000000000) :=
(br 128
(br 149
(br 90
(k 7 11 0x6306b9ea3b0b274454b28e850afdfa0c931964410d650c767a8506f21d9e6083dba4a764a344586f2950a3244cc2d0e4a4c953843ace996784cafd3a7106b21e5221d8224e85984a721ca5a426b649f42641f54ec94389d5f8593244e66a1ee4e8ec0c3e90b56d14d681)
(br 76
(k 8 13 0x4957b27c1acfa73048e1648da73d24685b3cfb5d04d27a4f9f4378bb43dfe8d4388d275d213b395f96422e8ed6d192d8cf6391541410e173d8791d13e34cd67d24abd93e9cab68a7ea047497e249fa283594c449cde29dfe8787af449e4a4941eabb1d2d91d10b9ec8c8eb3d8e23541494aec161e119a3c955d11a568c716e3b7b176464d69f17631e3a469ce8a13c279cc9f14a4668a8ededfa950958ea8a2628ecf48a9438ed644c51a4744690b319e84ebfc4ec746a55cc92b37b206a199323207392693d14e8d3ed342544d8e93d49cfa3251b45b587d13b51e8a8d14a9d92822c7b3a47fa1cb28d0b29d11a2628d308fd3ca54277299e8a7469f6bb21)
(br 60
(k 7 11 0x952428793683a348598e3161ead05b15ac73f63a18a9d1025dab61f4108cdee8ea088d32483d1e5241c48e0f57207219d84158e90cfc9c8f624e8647c3dfe1f449a34ad0a51f4bf2da764e24c5b0a549b1e3b2511a35856984cf2367210746aeccf4f8d33f482c3c74d5e7627e3a17f3927e4f17)
(k 8 13 0x16d0f11d4e94b250cf4fc5c87a2e1f51922e8c9652a49517464870d30546b0427291a359e31c9d12acf8b87d2949d145486760de8d1f64e31e3acf9283e9ec43cfa4e49c9f68a8eb3d4ea10fa3f5351a4309f54a45d0a3cca2a9c939fe9dc9492926e903ea7d7653a1d1ac917a568bd5f8ad43856c1cd61931d20a2866f749930fa095d07d81c855709d349195286b3ec9c349054849521cfa3a54aff2aeb8919a3a8345232324b663c764a4549cc148aaae7ea1f3b1199c93f2718e7e93f1d119528a5358954153e414bf9cd162e43c2f4ff474d28ca8a6b14a5ea1cabaea798516f721b58249ce924749d8ca554e81))))
(br 145
(br 74
(k 7 11 0x8393ea10813fd273ec64ac89f5089b13b070fa8ec65025909f3e8fd529419388b495fe33d198e9e48ea2e524a176849a764a41d492848e9e6ba690a3929fe9889fc64ad0adae8d63a478ad159909595467f191ff0727a4f5250f55d9da4e4863b612ea15b1daed1cb699)
(k 8 11 0xc293214a527a83a3483af2a1276a188a9da351f6328387113a7d0e6268e23ea3e7a9909d879393256a2645a93a6797a4ca04b613a2d9a452c6452b2467a844c51d67826a04409f4b699909ac5767626b411439dd761e214cf6393527b0f10f8aa7b274769614a4d852b163293c5c3f51d2682daecfa99909e41e43b68e812667a2644e9e4bda053626440ad45a91d4ca1493a624c54e8d045e32815ea74b219e8119e8d23a8cde5421e44e8bd35a055a27414d164f5192d826cdd36cf0b620a32a70bd205364863209281304820d28ca04992d9acfaa3))
(br 133
(k 8 13 0x52cbf0b574cec5160e5685e9857f312b22fe2e4eca1768a34ec53a2f459bc6441c2fd6b5b9f93512a5ade517a1850d5bb28e656d6b3f15d5ad2e621ac568a12366a64a2c5695d9a83e95a7b64ad677290a330851a1cd21167690d474095d22cf231cada6ea32ba4dddaadbd88c851a64ed4dd0ce615a38a6451b2428d36565295f9656b1d27616a76d2e8e2744ea6d1913232499ae8a2b24995acf5de28a50cfc9ea622368b4783898d748ca9c4c992ed2321db3d9887d18a8d3b68b390c22f4c93e91d538a122f3b4c8c94649b769cc55ce9a28c92084cbb68e0e2434da0eb5a1c847e93919e6e27a9cafe069084d5475b13f17e4d5d347ad8674d66f6b5a83f57e5ad6e2f27)
(br 129
(k 8 12 0x51d4b2824a60f250e91ee9641e864d66f21464272bb0f75b9b8a30f721a19250d64313e19e799cb16971727a2fce98b8d317e5a9469b16b07929258c8fd1c411acf3dc64bf1769b2ba2fdda2ba9b52e4a069409f67b6910e4668e11ca39ce86495df4d90cec5653d9da4a2773d495418789d874cf6d6b54964250c748b55fd6e2f2728622c4ddec4fa2e928358c2a32fd6b5b93826d7eb59f84090e4727cfd13d26e87211fa4da8c5689bbc8ed9484d95a6b64ad6771d)
(k 7 12 0x92c9c51643070d62859e127099286734567dad362433111a4a899154799cd1577171258a91d095928ef273374d95b458b9210738bd160f4b18a26c4ca4b1504caee4a4fd2176c65fe4e4ed3242f9de9ba6c518cf90c64768815dab62f3b24a16b21a18a2a42234c952e4a3b50e62465259d8b5aed5b18a9ad2c4ad0c2cebb4fc745da87318b9490cf4da725aa4b2145e4ef3)))))
(br 131
(br 157
(k 8 13 0x22a8ba4a22f03cbb1431606ed25276822a61ae8d68b3b4abc958b471da264b53b67a74845ceda28c97eb167e456970b1fa264871e491a2a8ca041a8c27d14b8ba2a4d9b810d52ad17e3b67b1914ae9418fd21e7e9f44f5524a4fb4109e8bd74d1656466069904cd157f173882069996c8c829fb1726a3ccaed1d358788b10f40e7a999189976ca443cfda7a2e76c652a26b4b29648e57570794c98a2fd3d8cd164abb0a131476c6496d2d0e575310698a8ed8ca044c8879c487a0d426b099314a1458a1464fa799e8466d25b2824ad334543dd222f2d22e48d41949178cd1476a330f11913329ac9239ebf52a28b3d52c4aa6e4acf)
(br 152
(k 8 14 0x9b22e90aec928c990d2c33c3167e8bb592513587c56961754f11613d9a9a69e4fa044943e7b2ae45e8a1454acd61e184a9909c443c87a569e7d5dbcca5a1e3244667abb28e2333d50b3c64b16422b467a6c6798a76d2c4863246529608a75489ec8532bb4ac8c2d62a26448e8aad2824193db6a927d07ec8d3226517a88a0c8d1794a557643d175fc43e828ba558a4a48325245d41132b53890745129a29298ba42117295061e956784d21e7d0999ea52fd21e4f64254454cf443e7b294ac8c64942b553cac7ea423f495a9f87698d3544469e6a9a2c8c8ad949241924953879d4d1650c84fd15a64ad67e51d230c98aad412516175e664c86970b)
(br 127
(k 5 7 0xa2a6a514fd9689917664cfe430b16f3592a90c8c888909237eaec4aa9e7a2172113662c967f2b)
(br 133
(k 7 11 0x2f45ed5451d1a22c9e924fa5f43c94e234a938a2d8a22c99748871cc9924694d744f63290a534f121a79492e929464e7174aaec093578c91796862cfe5229ce925427a95a58bb9fa2e42f313d314e9248cf508a726474d44a1698314e6a72d67f2b08baeea20f362cfd4b45891c652d127292496aad)
(k 8 12 0xed0d6498bd4a68ec528645892c3e96cf15ad32520c2bda2d4e50d9e14f194b5290933cc958af304fb3d36079b3ef68b19e9b9e8bd89f4db3cc59089e8d392b3c54b14eda5c8c526469297e2d4c18a91709ebcca0a4b2991a4c4aa824f64b4762892ca48289956646134b594cf49493d54b154e52494cf44a6922535d9ea545490f5ecf2c5282e925226cd34cc959f2b1354389622f513d92d27a74acf211493cc969622e9ac648b9fb2d27aa3c842568e3b6872926f258188bcb429dd24f52b2112145ec645d51a1ca42836b9fa8ea5c95e65057725234cc5a3c84b5c542fea2316531714794c965613222c94c94993ccf43e83ca2d8b210c5a3aa2232bd1a695a42999e89ec3c5768ea7a2d2594a5646bb)))))
(br 116
(br 133
(k 8 12 0x1ecf31e637484255e70f0a928e3a515e6cf0a53d895515e6bb13b277219e94b4fc5495b0f98a6e29f2143e575d2564dc9497eba22ccfa789d5193112b2b16d255774f8796b40cef095985298ea5642990bd988a2ca42f4ff34820d0abda2c840a19c984f6204a287a853990f2ec4851b4b348be7a2642fa051d34c77a42486870f10f4693121e41d157a8ecfe32a71923166a93864a34bd28cad95a82a9b0f9884ad0c2959e64c3c50d374ea8e3b170c99e85693146b252612938af53ab5)
(k 8 12 0x19f171159f8a0cc54313b2528619f3f45eb67b09353e968b14167cec4a5259f8a3d0e42bb87bcc4d9479d8a0c9d2621e90d3cada77172b61ec9b7fa8a56e772562827e8ba7a4b1914392c3c9b9475a54d9dc85770320611b318791d4e94d2943093d90d141e4a6515213dbfc4963254c3d76067adc3c4860687a2c82a1f1728a2ba8d0ff37a754b256288bc14a0a2e2954592c3d9e16a31463b3e2f0516a2ec8b9344e90245d5271ad90692c3e2b2b))
(br 119
(k 8 13 0x27692b144943ec158b2714e62c5c9291d505254984ecf721121a7a2c45a969dc958b030c99488caf53a27afd24a0d67d2567b0f5390f13b87a9679047ca61e95117b08a59ac8b1ee9e29c649f67b2162c8ca3887d1e7a16b3f43d265081214a54f459e89398c3c98887a9e7b1d4a92125212b3b90924ab82ba1c3c8b02364294cf432a873187a9cab86587c5d8a0fa55d0f5ea9e32094d15168bb141031d5aa4d5b0b)
(k 8 13 0x833b47ea9c9da464ac96c9454bb5fe094cad065dd16062532b878bd2630f3f5e60a2c2d7679a9c85bb6b295092d5ca74a843e16875492340c76853d157687c2c53bcc7994931d0f85a1c2775743e16514fd918952748b496066b408bd20c9511e255e68b28a2b4bb7fa1f253ccf41ac83254a79192b7fa1e45d25818ed21ea74ac22d7a43c8b1f67a2933b76d3e1645ca7052a0676ed5490343c338930b22c29b4f85c5c81c94f32118a5d8c57f8bb4ade6126608f31ad2545d02c51213c939485022532b4caee061fe95c0d3f09245852d2495a55765193d2f49d90d3c1ee7f170bda658e50ca1a65219fbb616bf)))))

set_option maxHeartbeats 0 in
theorem group7 : ClosedState 218 (0x81080400020000000000000000000000, 0x200000000000000000002100427f940008000000000000000000000) :=
(br 93
(br 140
(br 157
(k 8 12 0x4051f40c2553e2026d43cfc8088d1959651465cc47d4f92e5fc844b97e4868e7e832c862a484c754515969034867a1ecc72fd071154f49543b2d1610e7b0f651aaebf27f073ed3c3492a5289929430a2b2d368871154f50f4507b30a955a27c9941c9e9ecfa2fc3d96c52c853a41caba073d18a65c851a2944e9a47d51c943d84a9029912a69658c5163074b96f0f72b5f841d2a3f2b4a312a236562fc34a62cb90a648399651a0483aa50eed)
(k 8 13 0x55d1f0b125c2c4e99b9bcdb3f06fb386fa3a3f210379b439a0f2120f799fa9ca2a722af37a484697b459a89d34cb7c7e4253499112458de4d52aa71577495583a5c3d87b6292112ad35560e2f49965a1e7f4f12d90a9a4c841d3254a1c4b93241ccb43ac410ecba789a9b60e959f8254b19f86fab9b66eed27e1ecbf07b9b97e992161ecbd629f69e10e4cba53792c0c3c88ec942967ea7748a9908929e5461f46090728d02a75e83e96b2da8abd40c59cb6749973f17d2489d2f8a7b2d0745c85332314ea68a75e890cfc37ba5322a2874842350e536430116b059b5985325454792ba453c5295a61b1afcf60e93daa69909fd1dd2549bca7132255da0c246a64de43d21539a40c553c04acd4446bb6c6254b10a8a64b13697a56da5112b28d9fa1d972b))
(br 116
(k 7 14 0x98d144c92e43cf4c54141165acf6b25293726e83ccc4ceb32b96c449889b9ea6a25ca796c8c218815e8999e895264a99686f13d85a64f22f45e8a2a64959889e9c4d252c2c9e90780a6c9eaa51620e52a7a4d9a53b2112d9aa464fc9e97c8b117359990f0f68b2744b8309479ea64de53d3d53cfe171d01a4da892944ed4a1bcd29d628474a72b48d3725)
(br 131
(k 8 12 0x2631547c8f93f27e4b3b08792892cf6c227b1549562087152b145c54a893b3ec7c69c96924ed150b134912564f254cf66b330691f52e53899a7d4d0d23caf66b231514f65a08753cb63e888b515116b3d4dc967e08b43a0b1104ad853d2d30562a6b2599cac3145e93295a38992d425516971164aa9e7e18b3d18b0120229e162630b9ecfe562fb3f34c9a9a72506980901b889914ea94aa2e6627c4a88b34a5e4721)
(k 8 12 0xa0a4a0df33b594cafa7642d2b4380a74edae67494ae0a34c9d1e6427b1323794e1bca73485bcde790be4fa7420a3dced3ed33e8b7ac6551e50e4f4991621627d4f98a82cec26aa8c3d1a414648f30f62cae4acb13e47c9ec85a62fc9ecfc9e93f9bc7490a731f859351578a9358ed6c314d38a86f8e8d390cdc0895390e8d3d89d26a8d51c7e661e4d31a65b216699043c9322654aad12a588699ea240de7951a6e4624208d4aa2c4b9e61e0ae8b11aa71bc9fb594c275322e8c5829622646f27cf24743ca3b3f43b2c4a97e27e8b1e49d908ad13a5d9e8614f66a5a461628994144594aa709e47ec69f860d7e1e87469ee5701))))
(br 149
(br 99
(k 8 12 0x3b485963769ec2663e4f5124652558856a54254b111a878ca65dacb0aa26552e91193ea6610665c65da10f451f4a592b144a9622429b22d4a254f627e7b2944d921529469a284499c44ab14498f69b828a11431d162175433d112ad0f2525130b0ad295db1909e9ccd6304c9768830f2ad449c445a7e9b0a539996c54388b50c92b2c4f5127b1212a85576c645f87d588f22c4950f2a50f2692389097f1d0edacd1422c9390d342c67ea8cf4ab0b10e42c552b86d4487d1b52671079498c922d3f44a6d3301)
(br 75
(k 7 11 0xb114ec93055128490d1c12ac990a4b3f266465622c592e92ba83a4e14e58d761e10e8398446a566610f5909cccd2593c1483a7d8242c8ea4b4324a496873f27a58c9c4cc486c30b2351e14e359bca0a14b1a1c3d930124a539273a487a6679809064f84aabe6315246d344052558ced924fc1be8b253b5360c9a897f879bc87bb441e8b25438c12249fb248ca7a2671f43e0a20cc9909e4fac5)
(k 8 12 0x439194fb1441435c76664764b012a414e0260ad465921809213a501a083d91f019981e983010d2e95a8555d23143eb2e425ad1c23dd33392a741c54e859d2658872f4cb3a4aa314e95484b3a43e8de5385392d1ec514f3b89553b2d3a264693a45387e3a51ec509923cfa53b2c2c4589f602c12a4b70f0c12a260c958a20a5e9bc5ea64a910b4ead5d30324e23476c659617a41582370d25a93c4195b3f83887a6654ac42f53a5ac2dd20da90af492865c94da5653d49643274cc24ca765c3c82907b4919a29454964e42c2fd0593c766621c7b23e1ec12164d88d42e662642fd32295d29d23a899390514ae90f68787ad6028b)))
(br 133
(br 128
(k 8 13 0x76a7a90a329d13a3a49ea3e9d5ac9c2f3439195b50e3a9095b87a4e0b79ec845bc747493f9ed0c2747190c1e66970a1a1c959f897608bf21d6a23a90bbc9ed0e662c45fd44b3a8a4f5622fea2550875f92ac103dcf666589e532c713b5891d4a83ba76424dd0e21c142792764307998588a2c651d43cfc5890ec718e5351d1433d3cc8532d31d24c9355e8c107d609b436b4cc743e320bf4f5df33063cf52a29d0ea6836a75d33f8e8b526737938c7276d3162538c25bcfc16abf9985fccd8eef17a6994d99c1e428b0c12668628f39bd8991199dbb49ba1c9daf648d1f4de7226e6ba29f5a61db2347459e7721ab82a33d91d9cae9da8cd0e1e13ab59383c93b212af1d087bed0c9ea4e8ecde66a3)
(k 8 13 0x2d4485da4cb4cc712125a90bb5a6c505acf51213b3d112c713aa31334fe624cd3f9ea2cb20e69d22c254ca44a5c508a52648744a8d061133112ec509912a224d23eccd2e1328963cf59212d368f28722a20699cf63a96a5c9693aa312d2e3338a82d67e99cf63a8b56bbcaa93f569212433f6485ecfc9fab5162f42764355132c9098c54faad69c1c538877682fe06699b4c709da794ea32c8629cc5ea2c45933030c53e921242cb4c92176b4c2fe06266aea34189734c515034b8629f5a651d3c9ca7eed568830e6953b44ba9c908a353b2e1f190a713f45ab50f8c899083a9d2f3f21e49a2c295069d90829d2f3f0a99f9264d53f44a2c256669084ad3d271065ba5c8b9fa763ae9))
(br 101
(k 8 12 0x878cb4c58cde0fa6fb784cb4d5156d8f1f0878089d5a880c7495a090127f3d11f0592c9c23b3113b259f851c644f53b259ac3c639a62a4274d63f45880a354634d5349ca323a87a036121e809dd3214ea314e8b5e8d326a790d380c8453a8c53af4638588f2571ada629d1f51a64fb2324a1dcda23e9d5a99213a771ae1e0a95b90c0da5aa76032709d80c3d1651c2b5164ca9a48422e8ab192c542430110eb14c93d095a2ac64a51c909a48776c643992747889214909fa9d4fc7da61db19112a12a41f4875891976a648cc3c4c91547d0ead6387731c568d380a3e871258a8c98f88cb4cc976844a3c699de02690d38a88d115a3b4e02274224834f91ed38f9f5473b)
(br 105
(k 8 12 0x1054549d1334590513eabc6676b108715b0520b5b3d9059d88299291a6c2c4c992827e927d82cee3e1ec2fab49da0c918b1554ad9dbb42c676aa860963474f95b258cb14226662469b568c526d930723223f4549cfa4751927a82d6cf647476c7c82c95360d6a3484bd0f61a5162c43ba8d214da66463248310743863a1e7a41e422b4993149d2260a4f505ad9ec2e88acdd5bb088f5691208f2de426921e0e8b99826c4d9f6924ce9a92c54b0ace1f4998288a8b64dd1533588bd1126926d471f05152b674f64a4fddb191921364a9e58a1db450a1459325511f769a4519f56224b194f49b4ec867701)
(k 8 14 0xe926480af4d2971254654631eb61dea31d280b1c1d23cbbd8f5b4c9ec16ce9878ef41c839492665acd67a132551326958a43014b8c56386091f0ee691f4c6267255bc05473b0d62d53f4b874c743c8794cc058e405469b0998ea2a21e5ea9c2763b3374a0e0999a5d251dec74d6c7489d9089b519444b8d62c5821ac83ccd6f3b136608a363a640b783cccd641d1953af6028b2b66386b26c609ec5689b0c75fd6c608fe9a17f559dc958a27b1d17f21119a395b11956cee7ab11219993b92b15de43cad22291a5a077dae7a998c92d2744ecf64ab10f61a4c243c4da5c9d92b15d303))))))

set_option maxHeartbeats 0 in
theorem group8 : ClosedState 218 (0x1080400020000000000000000000000, 0x200000000000000000002108427f940008000000000000000000000) :=
(br 82
(br 147
(k 8 15 0x13b156674e99f0321e43d522b58e698515214593b56c958ba660811b53abf4864b0317e9593e12a8b45de6fd2430f8cb1464a1e2764ee8eb11338ca4a1ad3ecf1169992192b1606ef04595248479c953ac5818b133c33c8da68cf8eaa4b52329588bd6cf305f67cae4a9d8791547411a8b678cf23a872668f698992b643c7b154753a5acac2b77d2b62b3185ba445dfa4cd418e852c428e6bf2ac76a20f717504929b445d417e8cf8e9ce7e47426c7251535476563dc5c11fa5d463b330fd9a87d2b4c98ed04a8c94f24ad1708f959cc7e9154955b0f45899c2c67963368a891cb73099c3e885c3c5fcee2e23b512c49aa266633c5b28703a08f3929e40ad3f62f5b878cf46a2d461c51d324e91563f47ea3acf22d46749034757e895a8909e410299cae4ae90a255adc8ba161498bcd48c9331d093bb8e72581afd3b01)
(br 157
(br 128
(br 81
(k 7 11 0x42d6f1379a937818478ba7c3389b2351650411c8d26cd640c5cf2cf1174dc40ade060a6937878b9e48ea428ba7616bf0e98b879a1c3c4d96e0b58594b4d96e67a889b11276add3a42c43a3443a969b2dcf31f)
(k 8 13 0x27eb71d23c892c856e205350c26d4cc2669b215fc0c909d2103413b56f0f04fd0e8905543912cf09920485a253abf8192110e45912c987ad4185920866d16a814c8c92269623233d3747e966722d2a1f429a244d6166914d2b4ed9f8514593b19588b516a7727ccf2570f7492b2048cdc5494d44749a62873226329ad8c8f883cce323b4b5a899c3b4e61cc3d184b614c613b4993696b3f1d24d8ee1368152499cd5121dd1741a757e232713144cd7c8fa6c87a2c8e895a05db3f1329d908950bf8bcd49284dafd2b8bd14a691d50e8217f3f19ca993e67d5e2e0ee9b315432364a6d04a19ea646ccc2653a475032112121e8620e87998c5a0c3cf2bb))
(br 131
(k 7 11 0x96a330311676c3c7492d0f32c59e99c6476a67258191987a74929925f9d2b51121169598937045b3e56e926e4d50731099b3cb57495b498a89519245d7ec52b65a55c999da748814d467d257e7108b3b4ee40c2c667491163ecd59e8308d5b68a22dfa26b3317e55d9f17969494fdda958c845a5a870f29f09564935a4d2c678679b632b10c9628c9455491e53613acf266618cafe4abb)
(k 8 15 0x266a303dbb6de4cc38bb44a3b686bb055588cf5183c9c49b15a555d84ca8d33155309c43b8c2359f53b030be23da64851631cd32ee2e15ac727e47b4c5faedda26a9cd266613b4d14d90a2c2b49f5897e90c5cb3ab73306998f67ad8bb276672581823e068b3b5330bb9089f58c5dfa2a5218783b58f3f51445eba76c8425539638a2a328711933a5576fd0bb274fa464a976c3e3ec514969a3246496a3a4ea9b331922263ac7858316932147448667251352a4c7678ad5888d11e4f88b33b3d3b19818c547c242a962cc42c6662c58f1987bbc6785863acf266bf5188c86d95a42bb4c93f45d33131798a2cfe571512b3beba3be9b2122a28d122dd3b1d4582257ebb4856a3148ba668b26422d8a2fcc54ec842fd1999c960612b4e98b4d05859f17a6c6456e62116b195c54679768a91722f194ec761ee9)))
(br 142
(k 8 14 0x79a56fd28a998ed4cd8e4cd470b0ad5d8bb448fd45c1f4bf334ec0c13351c644cc3e4623292b3e063248cc0c4aa428b1194393319d9e0cebf44b1c8c93a25a21cbf99c6499cc512a385bbc242775f8509922d2bf44c0d6a06b40c6408e9530877498871169567a644389a92b5122cd6c912a16b69216775fa243990e1cc93226fe48ca5c94ee095acd059e796385fc6445921a68958b84aa3f2b06195a870343b2443840d2b439b419ce3212559e9903ba7481ad57e890b6909253b8a1d059e795d96352c4dc7d031de33c96264cf3991f33d372316a7689ad448b8bc2c1cd638b88f9cd3243ccd4701019e9fa6e46bb0ef91a8e0233c99a7417ccf4c89d53879b3c3cc7997ccf36cfd16bb22e95812e9ea729ecf8a9194eb4c4c89d5751604367a2e2ea3858bb0cf548792a5768919e85a663bc77929338ca761ee9)
(br 135
(k 6 12 0x99c041134142e0277d2c25701314fb210e61b4ce40516950fd80a1632642235d2b519e4494129b1722d8aa919e798e91174495b0185a8c748e92192125456ba67e3a4f312b43c1d16bb)
(k 8 13 0x4644d52313595a4679aec48cf333a8e3e0314ab2b5fb1c90829b57a8cad335faec33916a38bc049996a29c54b144a92b41b3da64d467d0c47e822fd1f8bccc4f8ee23e993092115d9f2b22e22b4b2fce9a292d22e42f3117484e94f9454ccfd2ca80c84e967c8d770712d909fa1d32b32666404c95a8ed4cc9b92a2b63ec53bc22e44a1c95a888bddc3f4e6951da44a1e7e45c058e264809748c9192331f33e0e2052122602870be0c2678f8a899c44a2d0167a5417c4ad45322d5124b48732443a64da10e1c4f6990928930afc8aa9a2a73356ba57648433e5a9512131cfd4ac7ca29fa1925dd3c33d065d992739081173367aed0f0715a23445ab62a5754d90ba5a629ebb4cc456a267912e93bc8f82d63e8bd44ce45c05470b)))))
(br 77
(br 142
(br 128
(k 8 15 0x2fccf15a508894cc7c679123e9da224734c82fccf9fdb52b45c2c14255b18851b6a21f4993cc0c3c89523e794c8574f29967c8c064b1e971f3582547991a643ca859ed3091bbc76a0b1f358a144a5c23274a057a2055a1540df433cd2336b3d3212a48d9e991164ca0a37a3ead3caec174ef33d424c8ef2244cb3d0a2b4891de9936835afcef07348d32cf3c84c8da670a12e91552e46d30de5694248d32798fa8c1cc89102206ae36881a468151c94205d225691d6c952b3033c89540d134137844adc379de5fa05162fc8117e8976a74498b2214499253b9466d4c83ecd43ec85922fca30bf28eba591473517e829b512b5)
(k 6 10 0x31cbb95bf42ecc79fc2c858812549d5dc0c67867c664624e0613ab528a9096a8b1322256ac714f9ec0c4ca06aba8e16ef077c9d178289712aa313f5d8ef51a644844bcae4e2754513b219fa2e16e9))
(br 152
(br 133
(k 8 13 0x628f3316427e8ad938c949d6a8b1011d290b258a18ae922f0193a5c2fe32325de52c368e6a5d4439ad68b8958bfa5a4d6b3f0d65f836afeda4fe568b80b1c7786726e8b8085463f01a58224ce2fccf45c064ea3099133013a59e48494c045a932e95f8992a2b58f97d4ec17b1f809195f9d3510bf8ca0f2d1076797e8bb784ba04a89bc254ad2346da298e27b4f90a2c56873638da4489531d927d27a8393d48439d160274a6414c95d160274ad67ebb)
(k 8 13 0x12a45b169e48ddb1915249c8a9a717749df050c93152e192c533da62d43e932514ed22e76a565612a6708933d2cb6d5e469f102242734c843a2d52cf0fa368b50ce45a5656bf5dc1c4ec992d57690899224971213f53226429a256abb1414c84c942933256a4d5dac78f8cf2fc54ea35717e3b6723a6aec705f9ad6b278b89294390890cfe3e117218baec49e3e45a8de622ee91d36324283813277a5a8e3e671d23be422ee0e8b91895a4292c1c9f88528d9e3a467c867633c67ba657171d233cef90835bbc4851642b3e0f230fd19c6fa5a0a284c9266424e494a82a9a474b19f3b51c7da701))
(k 8 14 0x40c81867bf5e622c79a54fa56c79a562e17e9eab703928491e6416fa950974847d82d05258fb1434cf38288b93d12e4ad3b5b92b145aca60617ca494690e54992d490a8a8b9325acae16e915a9da461652981bbc2c3159189c83990e7b0b48d8e2329caf45f88f9ad9f2106791bbd460ef2cc54a29462b5321a74531c9d9e6a33ec7e821ac3d95795846d1686cf08f1bd6223c469bc3cac4816287eac592970448d6bf7e88f56b1c45912a19de5f88a9a425d14479f59ea312117ea33494b28d1522b9527290a2a165fa9a954de3ea762e2b695b149ea42c911781b1c9d8cf79a8c4edde33cde9a8b7c5c25ca39dc7d92d31d245cd21b5211e6908da519a5161e4fa9d92891aa245a8445a469905563a4c209429d0ce2fd812a8c93ea256b01)))
(br 128
(k 8 13 0x156890de499da64a2c4c8e624cc9224509ce7e4fcc945c0c9a92a368d60d6bf04993cbf85cfd1613b27d9c42d123f455498ab93f5f35cac2d49f4381b044cd3e4d57f2062332b85bb43b4cb85a4e7e13b50e4ecb77865a4cfd0c2b528665ccc2a2cb506b3278fa5c4c94340c4cc2dde32c3b53213d430b31844ad444ab442d1221693a329313f85bb596991968590b32ebe23ecb2d4890695fa3e6b33e56a12ab1c50c22d2abf26e0c35795a7e2e1124edfb670898c95f7ecac2d5199fd0e0613222d2abf33c5692a5aced4c8434ed133f8594512a4ee2a13250d6b2ba2d8c6396b3f4cc858c9265fb4b8faecb0a323048ca7c3cb3c8e42c9f33c85935338ad3cc7cc62670b77a8c5397a30495b252a4fc7332c1aca63ba56c90d63bc538c8ee8113f85a06ed4c903216a19dc33e8b192165393e174ed67cad42d3)
(k 8 13 0x40c9312676844cdc9585b1c33c67a24409f5325687322c769b52abb053ea29928535266132ed6382b6a299286b33f858296672173f5d88588933a858e4d546631270cf3511242cfd49cfd2e27e311fa5a99d767110b113054b8892b5195d89921649a858e558fb2c0cf9fc9d1782831e873f19e5dbce1e1e45d8e253830d3d2a43eea8b0e64592e2a41b56b37a643cd16955dcfc4594e5d93233d42d385ba499844cce0a2869316a893f64e698ab33e0626450a8cb506f1165d5754f2d6b288aa4999524cca92325ae7a99638ad5aa4c4fd16a72665493d5a8bf16b3d6390f51a2616ef))))

set_option maxHeartbeats 0 in
theorem group9 : ClosedState 218 (0x1080420001000000000000000000000, 0x200000000000000000000100007f140020000000000000000000000) :=
(br 122
(br 83
(k 8 14 0x2671b0eb94c4c8c91394c8c266c58ca5222c51c6e63530a9bdcd351e1642c5daf43f48b299195f0d79ba634d1764faf63646c9317aa317b238788da1f4d1fa41c51bf48b2913e87af6673523621e9ec6d339889f47451d3f1b43dd61fa5d93e4f61ec58384cd3e1fd764d61ebd1473f91e6bca647210415fe7348d76227471fe97cf4a38979ceae4bc9e4bde63657cafd7489d3dd62b44f44189875a2c279d60ac56991357c4c6174f998c511d1b491a6a3c859217fcc5ee4cd451ef3512a8293515a46d35ef310829891223cd709d2b94d459cef22bf4d446673d87cac589117b834e167fa1e43c8e9513387bde6213e8b43c3f4e61fc4597e4643dd6b1222f76292911b7f9238893d87a5488a1e96ac5ae48c34d33af9333ac443989d46d235d9220eabd1a6b78ec2c1bc9ea22739990b2173d91c3dd33f)
(br 76
(k 7 12 0x22ceb4f474a3a90a0e87921415079eaec4792ef71de2ee7e4b91f0b1ee20cad4e875947235888c92387a166f5dd3c4b56213abb9e91d48487cc5ee13b1d2c32d0f73acc6175d15a2544e9c438a44419a4fe2453e2eca3095399af3d3784eaf475ac51e0debb082d4c37cf57654d3d58a0c58a3c24c9e3cab4bf33)
(br 69
(k 8 13 0x95224225552c91f472228e921838b9c1c255fa898d8892229edce1e12b3191aec908909e60e4860a1028327a3aa0a932432387896a433d89b148e92182a22089398bf7387a26f71ae5e9d67e8573a42b85747ca44eace47d1d621e42232344ede431d62f8d248d2e576291d41d0f1d24a931314d21e4b127ae92fc8d764450f113137bd3c3791e21e889e4e96b8e94ecbd093388f62f6421767b4aca44a9d45eac5221bc3797a970f68f3990507b5d93c989ae62a0c9518a256eb58a3cd208340af42890223cbb3d9054993c1bc7b629767909dbac88a1f2347ac4bf33)
(k 7 11 0x38a4428d0b2b9cc17c28cb31b1471d85853e7e77c7495cc61e476274d1ee59d217e89f898b1254156daa2ab62244c44c792f9aead2ed1a51ca4298be27ce21630f41d064f4b147af447875a4cb11d6bb314d214620d1f8f0b14a912573988d8f69f18a9711258a3c87a4277a4cbf05))))
(br 107
(br 69
(k 8 14 0x1e60931e58b154664e31418b21256673f09d317069dbbc256628cb3e36fd08daed124ee2aff18a3169e11d8de0c51cec933b83b8bb1d146fd4495a25288888ba6d7330796295a9395895a9c51d3c4d65e74cce3204a65e88d754195a4c9d9462575d49dcc6289598d4e678792b495bad27630cf198892644493562b3d269dcce7b0f1633ad26a989fc55e617d35998bb3154b2673d0cf62cacf209395a6b290e641891a0a671b0939592933e67114a9332844e8934cd7695266409410671fd9f3349b16430713a10787ca4954994e5a82ea4e9ec3d8a24ca7274b529a4a49f83b164313)
(k 8 11 0xc53cbac535febb0fd9e9d24a95b1b2561de892ec978d8ad3cc3c4b51b119629e4957e8b727c978396711e4a4cf49cac4694d9ebbe1f3319e5690f22ab12edd2222e90ff0ee33c3e6222b311031d77a8c55c4d12b51764a8bb2b65a46d199fa4228c4648ca7a5f9f93147d3d90aedfe4744a5458ccac3a63a3fc938ccfc4e8e92567b2187a641d32325aa307492a633f87f2873f3992151c6dfe23f833cc8da5459e36a37e9671678d98c9e919131b3cf6364ec8427962a88730e6638d8734ecac3192e254b113a2de3ae91791fb5da1cf4e649cfe1ea7))
(br 117
(k 8 13 0xad5a9322569528d4eff09598867a9d8a5691b2d4398c1c6d2651a9e7b0f0f28d849c6d4e1471b5abf42a853a67552231f0a78fcf52a1651f5682f6522de435512b8a8a79485bca482a43151aa234901562aad45894a0a935a82aa7d4f3d5085a8ad45c5453c8422e1e90c14122a75b9769598890a6c69a5d3325212637ca56221f2b828bb43c9190a9c24e5212729415358d89121f2b0b248cd62a16349c3c9190a2d8b0721e9ea5e5898e27463cc42c51653cf52a22c23cc749ad45a851a348113e8b5ea9d422564eccc22d4224f2f1fe631547d5a4cc2782762a9ec3e56a714e4f48f10f9e9be5629a3267b0f90a2d8b130c52a8d2ad8b12429ab14ae6788abfc5d8cf47e7f6b4c90f21f4f22658cac87a46144997f9e72107fa3b3146cad4a8fd58cfd4e27a908f39ac1c4f495ac67e90bf66719)
(br 127
(br 83
(k 7 11 0x22c2dec693f8eba646bb12b89bdc4c51648d765082762a98d758a2ed131774f8c9a44a8234c6f78f8c51ef2b8988ec8c5d9b48974a4443e620dd071d2512f66a44c89c545dc1c52d538dcc64258c4ac6d0f0c598bde5618a50a5458c6458e9e8d898c3c9ec7686e99f9cc15b1f237198a874d2d1b2448c9a6465245ecd436c8662a3)
(k 8 12 0x41d1520e8a8e98ea248a8c5488e98e9d42edd223c98a6c3de26916287928c9156d344a9121767bcad370507ba263a44e2a2567b41c1d4fead23a4da267a20e8a9fc8f8f69323af727e49922ad0ef519137ba26624fc5dcc44494d0f65ecf6569b245d2b511f2ecf683842e3a9b18ebb9891508ab1c778be7f8fcf49fa564acc47ba455a4fc3acc449cc73de5648c9093d95cc5761d63a9b245d2274ad1464793eb123e4fd2b98aec3a4955884dba44a947315dd3e3299091568951478ac651e27ab53dd420aa07f23b7791a6e7abb11d44bddd228c56a4c9da0a891a62563226c48d373d74aec87a3a89bde628b))
(br 72
(k 8 12 0xfd11f4ac1c3a6367b8f75a9330b0cf46c62c55162628b878a11e6ad2663e0ef1522b4d2232d74c9c9495a4550f12b0b98929224519124acc444512256f78aab63e143a79df0f2565bc2c28a16050ade7ea74ce22892da26f3f5391652c8b1265da64cb1574c747487f5688b6286f25b2b4488ea52339170f0c73389969a5b0b91894ab45155594a844452d9586d2f642c583821e97ab52621ead53ca49591d5092a7525e25e93568b563a243de5a9994e2b4bd45b166231c5ea62a107f5b896ac6563dd8ee90f7a090f539530aa8b5eb146290f4990f4c54e136c73fab62b13)
(k 8 14 0x1052563cd9efd5044560a3a6169922a12679a8449879c54fead8f8f374ad44591b4a94628a8b2d45ac841d4f33258a252a7568a70fe995da560e3cc22d6a1a93d3a95b2b484938639772ba589929da71f82896a36951235eba4a325a9f84a9d35d8da9c2ed278294649c4fcfebb74ad6162647517436c2c968ea56a0b1f7bcc49888a99f2b82898ad6160b53be7a0a19ead4bb0513d8aa22f71322ed4e950a19a9dea38f851c2e320da9931d1111f5d9de63c144ad3f5d9354fc1de7ebd53c2dd31d11649de64f88b24e41e367fa98a724d070678dca44994e83cf50b0de2d51ef795893c2c13f298dc1c6291d8aa62f7909230da9310b339317bad58f13))))))

set_option maxHeartbeats 0 in
theorem group10 : ClosedState 218 (0x1080428000000000000000000000000, 0x200000000000000000000100007f140021000000000000000000000) :=
(br 137
(br 68
(k 8 13 0x1011318fadc8fa4ac51253c90145c9c5aaea15af524a7d3c93d0fa48ab5167bce450531131a5b0eff459317bc541227f5691f1be4a122b10be3f9eead45856cc5332d01f58a27da73d0f5408ab2d07d2c89f0aa9336d356207d29a7c9387bd3d2f6989162a2d5a1b50b4bd6a34c6d17442d7e87a4d1155cac534da3d462a1d5a0dab110ead3786295448cb4535626d0f52f837add22ad4591516d1fead8ad2c1ef2556cc4fa58c8b22a53662f75ad24758919684f916c51464fb4d0b36858d3ec542c9ea4a13e6d8ab4cfa1429b0a34cc2d7e42c3f87d69a7c4684f9f5a6a312227cfa53cbe2458a8b5687bd0c3dcff0b5a818d5a1365729c941414cca6914f9bcb189b7bad44a9363153e2229156a2d6e2fd0f16ab71265ba5a2dda715136a1a1634c9b5bcc5575d)
(br 117
(k 6 8 0x8f82a856a9309b5b8f556b1416e69a5421e8a3eab44592a4987d47b160a11937ccc7d16e4b64e8ca2deab1)
(k 8 13 0x558914faf44dad41ee8098b3918a3fca522ad17a438de27cbf3e894bde4a136f75a8939fcc517ef745a844b61649d2d3f8b5136ad7ba645a8b513e4da32ad408c54883ac2c24d565955af72166988b3dea642cd3aec05326d16a143014591d42c809fc931d222d2ab124a458fead17a5895a2b64a15b0117d16c5488a309162a7cb507f3153e51ab49e84f97e4294a4ab13e85ac2c5bd164c9218ea7b014dc8c5a8628ea8718a7b9493a49b90e415d29f699f56224c90a928b16a45a6c21c9b7b87fc947d6983fe76a9bdc7f4cd474597d4221662bdc379172d08b8085ea2d8a22e9269131495ef2918a1170f29ef75bba522164712843894269101588fe27d017f85fddd268724448cfe1b5269b1228581d4654fac5a67d08736922285314587b9166d1a75d3fab53315)))
(br 117
(k 7 10 0x8884397997a2443a662aff18a5dc1488bd44954226576043cf64a2548776bfd5a24676bf40d33b256a1a1c9976bfd63191621a63c8794dbb55a10e935a89b4648ad75214c84993eed08acf5122c41d67a9350ad5fb1f)
(br 122
(k 7 11 0x13b2670f2dc44aac4744f9470f0a387d04fa262ff43d162169721eab27e66bd1111ef0f2630b12e499c91142e5218b191ee8c9ec26cbe42cb28ccc50231543222858f73f08caecc587a16973c8f73fd190f79fc4450c7b2ad220ef29ccca33ec3d0b44ab47f8aeab445bf622535334ec2b69a6f24a7d87a16b1)
(br 127
(br 76
(k 8 13 0x2b4a18ad3ecf4476461a6accf62b1f20a3dcbb8eba443e7a8e88ea269a43d2110b24cd350d0f1d9fa2a4854d12f51c5451c74748bd348b1214a31e4fb3d91c0449aa60a3939a7159d90fa191512a51c74569d2910bb9f8b1699f6472509f5e8a1a469b1d2508379d45944a4d6a454a19a70124626da71f5693b48c9dd7c9d89b91d457621c7ba24a113618d0ead0f75fa8e173117e1a455589211318ad4d2b137235d850a86554764a2ec8a895348aab12b5db19)
(k 8 12 0x811d2911da2453eb722a244794f89f3dc409230110274d7516bd2025d8e948ad44961e85843a5632122494693ed25198a9650929f5461452b3b13e5a916bd91ac45891114691c55221362f88748cc4489632324658887c951f489667222c4c502878c8c51234323250e4a3dcfc80a4a8cc8cf2ad0b145845c8d6a4c43a69b2392a8449526262e9918ed27d6e11592afd42091458fa75119b1848a8dda454fb3b2324ee2a875893b0c6b70d3a594312522ca2d37b9ec458d34f91d42c6d455467d0c62ed0651a1d5a10ead10e14c7e99d2653516a11351b42ee6a36cfd0e749437ba6d6a89))
(br 77
(k 8 14 0x95c551904cc563f0505aa4e562833f14169c563e1331591c048089ec053218b2d27aa88f30176c2c34ce995877cac76c65fa0b52f66b2b0439da4b16a768ce266a269d4e56132a391c7e02454f70a11d2813e96a2ec1b656934cc7e0a2b40daab4991f565035d10e0fa36a4d7e7bad495a6e49e02154558ab4ccb63eed85cc4224265564556a9395850ad4093a1a1e4e50d4701142256934cc163e4949fc7c8fa0b3b1a624cd382824d336334e032b7b80a145932bd748bd51c06462b50112ea117e7ba2456bb480ab228ed61b49ed0d262631f7689591a66171d)
(k 8 13 0x4a499494f222b2b495170f090cc5db0b2c68596a10b9f9e5564a4b522c9fc557a42c8fc949fc555a4d531129a5cfc4c535aca430b76c045a95a0bb37927051ee1fc3fcfd027687725d270115a2b6d62b5db0b4c90b1d2999a7152028584c853949556a1fd5a9750836ab45083ea84ce7bad45a8e6a18814d5e67f11156839afd424a47692b49da480a7b0b4456a5544899c444488b938f71ef2527e92ba56e58474a25df0f0ad698895b8f3978f715644869aad26ef9584fda74f13350ef24526644a629fd8c15a5577a1e3e133213a469a8e4615a749461557f6311f9fa1c559e653e472193c0456851afc5fa8495226622c2ad12a5f947318f8ad14255ac32128c5a821cfd32bf80c2d231d))))))

set_option maxHeartbeats 0 in
theorem group11 : ClosedState 218 (0x1080420000000000000000000000000, 0x200000000000000000000100007f148021000000000000000000000) :=
(br 94
(br 117
(k 8 13 0x11b26a4e56a4ac4e947494e54e12b1d263214cbfc628c59595a1e529243399ec3c5084154315266b18d869dfe3e314588b750ccc315e6a709d4a89ec851f08b69c55434934850cf425c6f9989145b14284b1458fb493c8ad1a7314c834e9e99a5469898bf4d3a38a75ba84698bb07f5564297a4666c594c1c0f349568d350843ab422cfe9b1a69f58845a853a284a31429d5387f1bc4a50f48adca762c4c9994ea48cf13d51a9e7241d132273904ec860e276272948846e0b4920a46e0e2748b89ca56231444e7241d13949f427e0e27e2687d041ac83a267d4fcccf246d0726627e531313167c3d32f5)
(br 122
(br 76
(k 7 10 0x1130be831cc17ca6418cf39aec83b4c53885b3d46812368793350d2e25ccf518bb699bc484735d9216990b1170117e624c52183bfc4f94e27cfe13f194589f698791ace94b845c049721ecf5181cd3c4ae168c8dc8ca16ff13e378fe9b2862c6163a5218c97d7723)
(br 69
(k 7 12 0x1074741319fc65fe83890aba276c68328e1f3b107466a64fc4e8fd4d6e70f4190769cac314d23c88328e92748e998c6c4760a12efd8d83cd04748b18ccfc8092f8ccd61e524909e48dca60f3309d878971d29d0698099ea3408a31a483ca52220e87b3cad28cf22ed1b0f274c3c4d8bf1958c8c43c3e922a303fa460262b4e4618a6934e0f13)
(k 8 12 0x41e2624a4479122bb0811e6469707387a26a3034ca2cd6469f5d8ab20485a1e794b8f720a878ef85a5c48d3907531c9e16cf5188121e7912383a1ebb10f9190f3c8cf7ba8c244b23cb4e827d0ad2867485d43a75762b52e12b6754cac93140a46ef5182ca4648d63290d6794f89f15a1e53ebb0795693e9710fa2894abb0b43d9e1850136a8cfa176232794bab41a7670f32144d229f09f3bd2e43d9ea337ccc3a93e52d3f8789d5d9622667f3dd0f24667a8c4d616518524d2748e98c92c7599851c047591a5d02a7)))
(br 137
(k 8 13 0x21c1fe875086948d02a7087bfe0274a641d4d22670743879c853605f34a84c548a2c274f74e52907f4ad1e4da6602237150f621bdc4c53d349320d33d0c727a487b97ea67f09b4c5231ee4e8b50921252a2c8c4d9333174ad4274439368b80845933012032320307133314888b07d8aa648c83e9fd33014f848d043c9220b27f1e53e7d1423a8774895a4cc7f4fa2e9223c4c6669f95b4c99a1634e0247485853a2e029b2029129a8e9f45360242c8ec05364890b404fa6d9184ca921f43ea65a70113648891a4a842843ea3e35a4452cfa79a4ab450c662aa3)
(br 127
(k 8 15 0x1ef5348d5d1163fa86454e621e6991a9c399431cc8348e0248dd2992028c8a78a8a7c641d281539514c8bf311194cc5453e320bea79884cc662a73a9815b31456a68b042d632fa1e0e4648cc2e2a99418748f29f0fa9889b74aba8b09507f4d8dee940a9c7487f859611d29ba88a713d74a6e329991aec0e6a1a465f5093148c98a2a454e64c68691a66020e72114353933310a72c4a19a8bb4044dc2e432374ad41b536479391e53e05362b3b48cd301247195751640490c741f6421f4fe07d9dc8487152624549fc8531808b11772f4854f8c9b448c8b24562116875dc1d32d31d2488bb1f469c053229cb11218ea6429c7716e021e66a3be3a6924447e3a22e027d1d24643b9363eba6161d2568f63e26c7d24490c743e87d5892335809b64614ead15aef0a79f49110c3ed24d248ca9ced33010d24c8a153c662aa3)
(br 142
(k 8 12 0xbb1d29891f7e8bb02f9ddd2a78588b27e91a9d191ee3e9214fd4e2629fbcc1f94f2345ba6028114648c9aa46cf1d35d45825d467f5aa848291f1772b8088ac1501b5847d76858a380cc50228c51c2e469913346d012025396b355084c60a47c95bde0212f1f40495bded699146404f74ba84de1d30b1a7010bb34cbf310a1465fa1a6298091f3bc5f4d6169740a1c16a4cc2e621ef0f4555a252a143c5f933265470b778610f31372350a2c5aa664ac7bcccde1471f3de8e266f75bca45f8d63bd4622cde2b5021aca391a660291)
(k 8 14 0x74c7e02838a71d2b585a5c8faaea321612d10cda3a4aaa71f48ca2d021470112b074890541c17ed70b20a6f217234caec79923808696290527d76d30d24c899a096a504b57e8e91d25a9335d85c6c4b867c05464148ac068216f0becf80c8c74d051628d32272799dea125282ba498a46246751fd424552358933015a81cd8a98c3c2d42856b218592b2b61e565498ac7c0b3390bfb6ca56a45899ca4979ee5922c28c6b162599ca527d9a8f71f428d1669246998ac052327))))))
(br 119
(br 90
(br 81
(k 7 10 0x142692644d6368910198a3a9b22a07f4da664621c9c95a809f419e72692371d0ce45885c76373144bfc4093a23f0107d12ed70f9991533e3612558d34cf13a9991843e66276461fb118d9f447dfa455d243c87c9c99a2e7a6908fa05359ec7443d333391643cff8dcc512d7)
(k 8 13 0x2748735c14b4ea868f13aab3187f9b4cf48c48ccd262249fc04cf11224d366704cc760247d4d448934ce2a67a74e72703f63e85a2442dd258c8d363a527272748e944bfc90a7b1d4989d0e985a6c748e944aac85a4e21c368b26f7f8a127a898ea4ce60649aeb191a6c47686ab09c9929b989392b5fe2863a933fc6c18cab24d3a8e8449321cd3a8f0898f91fa1aadaf0f2427493619e7307526603236b844a4c44a6c74873828a9ccc530662ec8e02d73686494244a4c3ea447e92121e0282b5d02971152b99e224cf2022864f1d0872c67eff23a455ff1b4988924d1d1d258a6c93a2a46d3b26562ff918fd43c32602405231d22a224e98790f80b5e668b))
(br 81
(k 8 13 0x1150ee9d116fd1fa1332380a6c8f9428083ea7e368589ea6646ff22a274a8a36539289d232929b532222cf22a2261f330cf8a9fe29f4d3a5250a244cf61f231324962a87c6cfad710a2e8917e8fd21480a1e793e94307d35e23232670b67bd499848ccd1611b8e90524b1193b3c92c54fa091939257f88b8ea244db3d424047a9370b22aff4cafc4d9012c69a1fe7d13ad72881f5ea859e52e03ebfc3eb5cf26d01e9f5fe1f5ae50843846d24faff24699b5cf252522598a82ac53929169135c44562476021665248c9194e3e43d33858ff35c3fe92591626d8a9f512ad)
(br 105
(k 7 11 0x224378c53c87f24d3382826f153f9e4931113c93382bd4fa414930fa9d10114bb8c54f53c91f4a9fd364a44465e7925522ad0fa4e91648a0a284918893f4839127f9e9018a9f4247413e9321332337c7c47e0a9e92747c506e31b8a89923f3b91a7ca1a0a404894ca4dfeb1)
(k 8 13 0x2ac1cdff1b1236b9eb0f111558d727e1e24c73048cceb10fead7fc6c9395a55c3e4a7d286498e63fc73496361ea2dac44f8933fab61e9913b5b90f0ad2c6bb1b4192724eb112748a1ead1fe7a8ff92c6d263fc2e9d24aa449b092a7b3b265fe33c87a0c8da1e517aac4122ff3d5624aab6468b04cc560224cad8788b0c2b706d4990b43d22ad8e891a7c931162049493f554185f4983ea7c264be8f9188311e0fa8383a0a8b67ac5ea1270f036a4e1e0a28945adc49ab5af330a09e5ae9284aa8442e3a8da6c9292346d16f55b84a880a167d05745b15ea8312221ea1b5e0a23e6d43a4c978d74ac8c1b50542c4aa463a06f82b141b4de7d7a8956bccd5a97))))
(br 79
(br 154
(k 8 12 0x34c29ced4a9d2912fc748f5328e91ea75ca4ed3e89887d43e4aeb27af546899a47071293ec3d2abb0ff405a65fa84769ea55888bd4ab69855de707122f501f5d26d44889236e948bfd76c50a224642244875d8ff0e2f55f843bfc75c1c6bc05da43d011e687246ff0bf1c912f5116d70d6253233cd76eb538c92ac27b070f325758891e5fe2368790fb39e5eabb23a495fe46c3f667077aafcfa9d0fd0fa9d3b60247d361f50128dae34caea2c6993b252564548b49676877f91b246999fc41c87b3cb28b08d98d261128b3a6460defd1135599849636930a73312b3190f679d3233eaec2e8fa67a8dea13b071076485510e649f5133d25688849d4d338387d87bd44594e0830776c65d6b1)
(br 144
(br 98
(k 7 11 0x13329e429fe6bc8c8d87d2461f1308b6b818cfea722d22b72ac769ea55a5c9183eb248aa449313a3a45148a77237f80ff232c9d2917aaec488917a91924ac97f8f52467ac4d4e2855648c8ac4c89a2c91a4562d3)
(k 8 12 0x1163f49151afc4892a29ced0eb1ed22d30ed75a5d42095106b23a63ad712a1660229c8b74a44245163a54ef54eadc76a627489b1fe759f51a3b52a25441d2a9112aeb09574c7422cb248ec2f51923a4ff3d5a67d4e89b23e26e0a2448a90147cda9b1014f67646e4a7d7fb4c28cd37f81b49d38bac4ebd4be07a9b5a6ff48d37194caec0aa991a6913681dcda6b954929fa914e8ed23e552445d8ab1932875bb43ada74524a914a82ac54a28aaeb509192329e974245162ed2afd1199987f1d667c65164c92a9d7a85dbac1d6797abf42fc48c7975bd53a35d2327aeb51c9c809fe092d1676ff04cd15ff138a81fe27019191375b4cfab1))
(k 8 14 0x4d9297ebd43d6662b5da156633e89115a559f4265622acb14896e1e21f132fc6b88dc646bc9cda21c8cbd4d7998f587ab4439fa3a64eb1458d747c35e27190c67e84ad6444d1199bd632b175a7447d0e4a89323444b160a105448876294cf355a5c369ea0da4a69f23456262847aa25561243c9b42494529d3336c149b03ea5e0a48e26f504eccd1582bad5a4148b222911da33a2a9191582c4c2373d465fa82bad62d311547e02232957ea0a34c7ea449b8e86d2ba48a6711162fd09b49c1c83939888b17ec8c20323a7a770f7a848d6c3f6373120e62919314ea102c582a4c465d22653b5889fa6c914ac8dfe0c75f0b149a469b0f5588592c52afd11f58c65d6bb)))
(br 74
(br 149
(k 8 14 0x227494a47ea5a4d84d8a71b53843a9ccf45ac4ad0d748c4da1e1fa5945c1c18cce26d16cf5887bbb42c9ae8b568d72451d18b2524a3d8bf43e0e679f47bbb556324891ff070ad318cf999239fa2c42e7ef718a56c3d4e3fc7b0d28110e10eed4d95d1fb0547ac431a1ead75a743260e41d2389894c1d05759135584bcdf13045a9c9e41d0537bad621bc37a455ad323241c39b5d921da3cb5d56123310a748c7c415e6d756a5c3d6220b258bd61612e989d7051ae27c1e5e23a58a1c7d26421e3a6b88735ceb27a9e3e0ad9881cd4e9b44c757e41d050fb0b08b3186d22d36b16785392e7d12219eb13ecec730ee4b92353bac918589dd26d787876a4c20c27a4e0e98afc24c4698b638388caa242ec6830da939f92508d8cbb5d68723e62a7e09798cdb313aea618c9991a9dfebb)
(k 8 14 0x2047d35c20e91bfd133e9136992ec91073ad0e20ec93a5029103e9e4976baac3d59e3fc99c4e0e122cf51afc0f691a0eff21eeb4e891a0f131d6936b88b192974d87f29c41d1375b143d9330f729919137588b14e8f98e0e9d48adc7e9923f5ea20f2da48f53f47a8a1948d7a49a47592583b243b4b234867c3deb194e889c8ca3a166488748a27070c55253d83a32eb69ac4408eb22ced3c81d71930a044090e9153818ce691bfc75a8c7f8978584f662a783a6d924dc9b11f8293d8787983b5c8c8f613f929171b42e0e91bfc8790f838a78f9598cbac3d99e3f5352dc7b4887b3cbd53a2930720e67c944a64675835a2d9ef512583a463b5d63ad2350deb19589253d41a5fe7ac6426e464b5d667a8c7f90b3d885bb49f9ee62216ff43e463d4ff838839ff2d75a9d32bb))
(br 88
(k 8 12 0x5545b8a6a446aaac4c91847c55232aa9ac1d3a76bfc899fe3fc9ba29348a89d6784653b0705d8aa6e2627492a2634e0e9197dfe0edaca8b1975a8424e9b20eeb20e41cda9169b141e7498a89b8091504dcee2a91c044d9fa69c1dfe0f2d3315d621e808948cf1550c9c404fe7fb4cc5899f40fa7f21e8f4e8630d32924e992ecbe1f48287f1a6524ca760e43c47a0ca3047ca53a628fa9175880a3c7e8fd4653a593159ef5)
(br 80
(k 7 11 0x9108748bac2790ed71d24c887b5c3dbfc43dae1edfe5326d079a89b0fe32a4c499ec4d9ae9710f6bb3e4e27443a9c34cc42cc05077ead433d3617c7b7f8464679a6568ea74b217c83a047b33cce4746790e9d3f522bf)
(k 8 13 0x3243acd7409929d13a6793144c759ad1a3ad262265943a447e9920c70733d0208167a744da6546bf0871d2c94889b12f4dba46989ccd4d3809d221c749a632ff0994192699b5c3a49a99f7135d22247194cbd53abb08d26d2211a6b9d64da458a11348c1c4d93b29f2948bd41559213d22c51ea34a32252f5405227103b9ed2229a6d25c7e2469126cc6e94eadc8a9492749127ac99288ea6c3e8d7a49071024991aa726d225907e9ecfa2927d408539f451b5c919469b2cb241ee89cc5074d867a468f0c99e9db3119ed793a660226c4e9f4510ff9e89b8a9a43fd1a4b88d4d85b8f6694e9c44d894a2b4d4f64e9904dc551a0ee7b035d364f154ea45d2b5)))))))

set_option maxHeartbeats 0 in
theorem group12 : ClosedState 218 (0x1080c00200000000000000000000000, 0x200000000000000000000100007f160020000000000000000000000) :=
(br 129
(br 146
(br 74
(k 6 13 0x2a21e46945882b149accc4febe9acf4fb4915d28cad1649b2c6224f66a2c460a2d6e2dc9acf41f6db6791ca4a2871a7a564dba45291a2c48d1fe91a6ea22968699)
(br 76
(k 6 8 0x22d4490c649b1d232977388cf28c4994b433e82957e61568bf3fc6f4d9b41c6861648ea466f8c91d2b5014f53681)
(br 64
(k 7 11 0x27ab111aa51d238afc28cc6294e24151a7d0bf52b1417f174158a2fce222e82b16720679bd7e710bf8bb14679f6321c4b774a744893d0c86f3148d1d6599c8411642d91648cdf493c8b1163331464ecf632ad13a8290725c4586f3ca96025ec2b4c74f27e75ce6a22c49d26aa089d9dc1c4ebae7a2bc8b9be469b)
(k 8 12 0x909d2a520e3a6329d0a58cac42453a82b143a54a20ac51d3194e87f589f41c50e20d3a518a50e29d0cab149afc9486f3c852c64b758ab42c6a20fa792a241a02b13f80fab12466b3f10ea55f8a548c4ea44909e4de9b13a0c247469378fa9d17ea5608919054996e9d16ead0e921936202e9484dea53c84dad4404f274a944e51b4fe52ad29e4e61e16ee99fa752225aa50c14fcda1653b0112e5454ae906d0f2972a92252ab4274938c936304aecfd1b9a9f562770754e887a74a56084bab490a94f241c9b29434a72949d29d07b82ab5228b))))
(br 128
(k 8 12 0x1fb590b24aadd5509d9dcf44d69e2dc591b4814a4b6a7b3599c643591640858abe5fce6669489da52911125894353d47759ac5c99845d3d339a848cd467a043f502a58b89929a9727a3f6b29ab3c265357e93315f4fa6a9677210c52253a3a4a33e851b3cb61bc3d90f519f4379332429ad3cfa4c9b69a50444ad45a8b567932812567b230694e92a4650226c2dcee9d0e2953c89d0cebf11695126a34492119e519b448cde4da044da55331d)
(br 140
(k 8 12 0x28c7b09d0ee462af3b9b8b127506810714b947470e9a8a8e13a830f7379ea2c38912102bf1124b53756ac6a228d3513a51c8e531708127844b3cbf2af4f378aca74a2ab4a54589d22d1714a4ebf4fa1d72d4f49fa2e91d166e13a52afc5293ab10e95293a44840a955a19e9d2957e6f14a28d3a589027d0b0cfd075694a252e94ea2edb3328e749295f9213a48ea7a810ff329d2a91d23fc91ba5523f53d40dfd0607b37d1c7f8a991cf491ccc52c5e6e99)
(k 8 14 0x992c47f96d8791a9d1169b11656e3aa9026cf51a4a440cf5363ac37a767954ab42433753d164452199b143190e2b5260af274b349105a49e5293e899a43111528edac44833ae8870ced631c6c569ed1623b612f644a473d4ca549a9524e8594d5fa4d5293e92d4d49ac5d112be4cd297ec851644417e8ba4cb55a22f2927694d6488a52bf12b2162827512a78894082c49d2cd25291e52a7d0f254894a558a26d5a19efd2530f445128b1111294e9525f44ad444891ca5214aa667b0715a2a67a4cc9f89b45ad6521bc489528b968535554f56f29878a0d0ca8a6c544834d9533d1472d16b358d816b43a6a5c51e8aa7c1c4ea66a590894ab487a434d253354b4a7902534b52429954cf646e9))))
(br 84
(br 139
(k 7 10 0x4a52ac515a2871d4aa5e90cc4484a35393341c6446c739589792b2b628a38cbf498863568c5ad899cbd213884848927877234cb19418252eda187f9198c4aeba58e36989cc1fa3698a0d2b072862970f28c8d9988328c5192141ccd4a21c99c3cde2c47ec86220fe9911b1143e46f5)
(br 149
(k 8 13 0x116ffa4ba44f532f515b87a6620e8710f499dc379fe9b7692f2bd070c138c3d16c511622d1a22c94bb526116810da22c992fa4dd226c8b3c81327697e0e20f337f8a9a865f4f61e6324d0ead11b7ea1e3fd0f21e528e2879989b073236fda4a6e875a82f9e424c31cccbe9bba5168915e18caf7e91146dfe04ed0642931717f99f3383883ccc7307717eba0bf3383a4e1e1214989b24e470712949c3c1ce364685f1cd239ebfd320ba398cf4fe2233c9391c1c568411a4fd9ec3dda950c54092a11f7e9fe54c9891260d0e1e6321e3fd0f978fd3fd0f8d9cd0ea7)
(br 144
(k 7 11 0x13229ca1a0d5e29c9313ba1a0d3b0f41c4ea2214af50b745cc5fe13a5908313a9ed25169583ccc7f84cdea8cd94b55299e4f533143aec3c9ea66ff9884a9cc0e69599a2cb583c6c4c4f50c576c643b4a78ccf5fe14ef515f31878830cf96a7a952d60f23)
(k 8 14 0x7341a64a78c88ed0e630f2528c96a2b5194a5db0711d11d74c7c47e3af51d23a54f190cf74cc45ba5f3d879150899ec75fe1d3114f49edb45891174a7a4727a74cc48f93d2c28b88a560f3323e12a41a971d988ed8c9514c44c507197f8ed50c46a7b338388ca8699129a9a9c8891247cb139ccdeb1b27a4f5d2465fe29ae921e997ac8c4ed531da21d4f43879432d60e28c97946a71468cbd47abfc5a8634fc306a75f53c7c4a93f5a887112e913d88a551707998e92327a96744ccc839d23d6c64c6a62ac7ed8d53a0817512e908919e7383a56668b07f4a9024688da68a39489b464576a699bd4536a69fa250ea726662a32ed0c618c77519314767a74ad636464e94ec50e7a989eb0f12a5ac1e4735))))
(br 139
(br 74
(k 8 12 0x5ad0f129a1c1c4fd0f448b144652f528687cc415efd839057a90598873a987e84db06f52bb3d0f1322665a3d5821ecf27f51bac7e8eb889da5151b43e861fa8144426a88d8e931f0fda1a2329262ed39cac11295d25fa4d4a543c58a43117a8a53042063a2366a898083fa86ad2ac2360259445a26928303b6927f589492fccf559ce0e107b09432cd9d2198ccc09d4db3c4b5628f9fc544eda49215a5322871b94abe0e15192a629909abd513690569fcc54d64a98ca61e131aebb4a19629f899a5c949987b0f65b94cd60323)
(k 8 13 0x17f4929c7a8f54c5071b05fbf65a2d70592a62444ed111a89da7395d4c107224d7010f3199782ea741e5da995f89a98a912029990ccc4693620e993890f0a387a0a89988a34cd231d651a66414a3a8a342c60e9b24a98a0e82d0d5a1d60a544cadfb4912192a6282814f638fbadfb396284ca6c4c93a4dc8441d36b111a3f936a325e51962c289d22c871fe0e13941a9462a74a35fcce0209a41bf44842a2a293e3ea37ed8ca289b7ed4c3aea287cac2bd354fe03230c522ca48b1c18cab6a0d4a09e41eda62a0d3a2d31d1fb2153901182fd51cce3281))
(br 74
(br 149
(k 8 12 0x1d28b2265f0f182164e92e89926aa744c6c23f0f9a889408a79f460a9e2246c7976d0c117114d60e2b4b12e90fa7887cd453bfc4594f1144ccc4a5822060a162c10fa3054f1f88844683631622fc88c7d57338388729cb17f894b14b1878ab2929d136b17684d962ff20e87bb5327313f3e899829513149fcbc7b7f9253b4609253b7225d0c15f8fd1c4be4447e97d5e730fd4c88b88a260e2525d1cc389fa3a4ba17471264e62648b44c1c2b87ee448e3a4ba2b09d9a9fa469ee1e93132253252ae94bb4468af4da660e286f588892a3e769299a9c47694e4c9254d6528d15794b161f23)
(k 7 12 0x264929da5d18a9ad942e8ed1db6326b53b298c4ca8c768ed369353f59e077a0d0e0e28699989cc24b531334387943494a1a660eeb2629fa220e6fd8d89918a5bcfc4ccc5fe2fd2d1269d1e44e8f37b0e996a7b3f13d9f8c67d264628835ba2e0f3320e4056e62880cec9aca4fa4a54e7693d404aec1d3323))
(k 6 9 0x4648cbb53d1da62c3c49c1c51e925387fcc4cf09b5a93263a9825d0740a748c9daa50f57ea65071b0cf7e8295eafd2ddfe1269d0934eafc528994ea0c80b160f33)))))

set_option maxHeartbeats 0 in
theorem group13 : ClosedState 218 (0x1080c00000000000000000000000000, 0x200000000000000000000100007f160220000000000000000000000) :=
(br 129
(br 103
(br 81
(k 7 11 0x11b44d241f4b12368ead5133d0fa5a90f45c2d61e3f48d8bd2cd622ec13d82543960bf45aa367645d1d090da67632912b51358ba4ebf45c04a4a722347db088b264586ba4e9f67a0a4cf5027d0fe77a856a236a10fe779f56210224c814c9fd7f250898e86523d4a102f313d238c6592eaaccd4fa06b8b8832864b3b24b1b04ea048e20dd68d9f5620d63fa0440a2c92c6d7f19)
(k 8 13 0x2757e12f195895f3b038a0ea1243010a19a83ecf503255a9ec5a820d6297058c5d06af8c89387b4bad409d9ea04f6af92bac16e56758919293d0a5a7a7925656255074654b3327a80a329912a52c95822949d5fa4c2367a485024ad07488a7cac90c641751794c1cf24ac83a424ce7a959e495a5552495190f683c3c4abf48090e4aa941131d9e94b43883cf4a54752aa96090520a7d10e0999e9ad1f0113d2e87f25d0e3be0aa120a895a8491229d04cc05fa28480964899aad57e8b))
(br 98
(br 69
(k 8 13 0x20a227334eab42950790aa41e4958b93d4155a9b11752a0e20f17a29298794f26cac89394c1d2a41c94d352d0eb96d741e55a8394b94c962629f470eb898ad92ca60a4b50f46c8cd3ca687b9bc967a2449ea9a97126478913dbaca522e2451794c1e42af27a535371129d1d72d898fd1fb29416362949d1d683a46423244edd6529e49d14ac107982a022b652919284a921256529d99adc48917408b7102267135ba242dc9394c1d3a126fd4cd82bf)
(k 8 11 0x22e8c982a513a54a7c49636af056a7b254155e7b22e9293d20b171239ec94f613a09d2edbc4e9fcf7255bbac25cd6222c15f85293abf3e814abf3ea744f879274959cd7ec1162971d61229f204f64d5111bd511233ccf44f8c14aca656af92a4c2be222748341e7a242af808a91f448a542fea31909d49c8d57c062e2b456880a44fa2c464a43072427b4f9072423ebad2aaf16e204aa41c2dd2b234894a07b40abc3cab4fa9d036c155a095358fe6f58a5e4a9b))
(br 128
(br 96
(k 8 11 0x13e57d3e322fe3b3b15e7b13e24a4c89f2be96393584aa97253da4c2b74f5beba4b88fa391d234ef2fe4f97e87cecb62552944c7ec747e9234a5df4b23a8c8991c8952247d3190f2329f46cecd6494b511d2c92a99027677a6cd4d657919779f4f6a322628e35cee322bc4eadc9aa268ba8cd224c1ae6a49a8cfa0f236a6b194954a08e5b8e29d16e8914a285262d4a3448519b444d7706390ae5a5273588f2dca3a393c4b879254a3a39ee3a8b)
(k 8 14 0x9ac1c1176d2366ae928e2e22c9d908a34863a9b1461255767e7d26a20e339f46f92a7536b10e91ad261951628c7b4ec8b4189711a48503070939f48d4f903234dabc5291216aa33d8a304895d414e9bc919072765790a3ab54d83a9363a4954ec1c2349d28a949493d89a32274b58ea2516b70895182054aa32d857a4c1b4a8bf54aa33584e9445aa240fe9d4092aa513f1129d5a9b5361327e8fd132409fc9d9ad6a24b3f126a9ccc41ced3b0716a2dc49a8cd244d222d4a38ea2516bf))
(br 88
(k 7 12 0x96ccc5b8eb1054e89326e5a6f252649827d4a8b70979492d99a4ca356d2416f2d99820cfea322e5aa6c26cb536afc28e665aade52e9099a384ecd44f8c15f96f2d99c645f89aafcb725cc14983bcfac1518a58bf306569312e1f582a30fa5b8b512a9d8385aadcda2552e9b94c942d536838b544933112b57589d2d4895f820a0c8925424d5e1194098c496961ae36ef519f5833d)
(k 8 12 0x2267d125264fa46ba405987ba55e22d4b51ab43ac7594e4a1dea9254bba96ad45adc2b49557afcae88b141579f44ae66a1a4889a2c548a34752b419e92b8c8519f43e91a4593ea10fa2de3a9592b0426dd23a55e2ae932bc1beae5aa6ca356845a24b512577a32a3608b508b508a34fcd441cfe4db2428d8224b2b83a4d7e0775092aa324c07f4ac94f615c4ad05366f226414e6284895186d4dad41ed077495a3bc37c4d1205524626ad0f64493b83ba56a12a29a9156c4c44ba68213f48926710d241ece9505948ab64a8b5b851ab4929124a820cf4892771951b04519130815091273758e92543a4aa4a522ad2322d48c9452989a2516b713d0b72b15a399ad262326b5188e8b789a328927a89a4a8cb049d919496a64ee7b0745afe669d)))))
(br 117
(br 84
(br 137
(k 6 7 0x52c2ad8b458b845adc4588b23d56c590c1c7694e6488b2aca1a9d8a1268b073aba364f48b60a9e570f)
(k 8 14 0x62c7c1e68b29d8b2b053b04b59e84f54ec1958a30a353b04b7988a77a9214aced1025050ea762c6c4c94e9589bb3c55a6f33256ed12943a9d8a4851b5bc64284f5465823cca70af979e69b23e8caac4392a5fc962acee8362c5c22ea16084994ec19591729cb78c810f330ea3f50f3d53b0453addeb11058ca4e6129a09da23d4ec5498ad129a5a42c58f823ac153c7dea1c43b58a832423b5624d546a78c9411831f16f153144498a4ab3ca582de7e95a4d2a2de4230546a79884989395d6c4ad8a67a9e4fd2b76a54465da60a0c41923b3916a985ba4cb107a45a1e7e13a46d16b790847a4c4e9ce56a79ec3c5692a21cb12bd821db111db1916329089588934acd5215b917163294d4499170f36d5597c4851611597a428b252ed559c422c558e649bb5179488b90a558b07))
(br 79
(k 7 12 0x12795c144f4fa82ac45787d58849a2e8d117163515796a9b27a7a84dd4d5e5acd60e7eb2492a22af858c164e24c8da22a77e9138c8839ea6d2748d19e3d56327095a488fa8deafd08fced0688a2653563198b93d1294a8a344bf425526448930c28358c1e6ac104a91958d4c4acce0e28c4aa751b48c3992699c1c2c5224ec4e42b7)
(k 8 14 0x89b1456d8a13ac5358f54659e831193f47b1fa8360832ce44ec6489a0a7b62a9c2bd922b43f4fea714e9d11a1231f9ac7f1e6249bea6af62a6c4955a7a88cbf5823d5191ea8c9197eb0492ad59ea320a5181353f8837ebd43f6a71951b3c89a0aa7608ad11376abc76a8d921da419e6af282ab13637867957312637341c1482c4d8a07aa32714eadc769074891b12f67d8d0624b2f41d260f29b29482a756e10651d594ea855651d170b3051262dea70f5393d27b4115351d5f0789b16428b088ac53611b8288f46e1ec518a23f1b445fac15386792549b04838f344d1648d26c557905324948f2237293261e1647982853e52af83b1462a4a99949227295390f76ade422bc7f26c20d9e0ca3d5313db3c889fb1f51844a6a7f1333991f51bf54ec1146c91355589b4a54e1fa9b20f2957b162e95)))
(br 121
(br 84
(k 6 9 0x9719e19f2d4c8c58babc33c44c558245c9544d8a8b08ea3ea114e26aa7448a310e51a862b31257196081e51697a322bc9f29e372b11545a3e8cc5d8afd)
(k 8 11 0x15ebf24e33d1ac114e29d8257b14504a5c8d2557c1c8f8bf0a7608a557b1636fd12e1259fb155e24c9b13d60c9c224c14592957b160a29c53a2c8292a932fc3051657b15fa14674c5428d832324e0d6c1999471f095237292258233ca35fbf4949d23a6962d51f4967e2d4bf99c1e6a9f2324a9010baa10a78092750a2d6a19e9d1faa309ac1ca55784cbf546955f84bd37012bc9564c843151610c454c59f9fd5e0b54d9572718a17e7b08d28a6d0223a9b4aabc4d6961fe6652c9b255921ed82a314e4fd362355e09546abd8a15ca718a9ad74225473160a2e0228c80a5426caf45b24a59065190246429ca3aec05164052ac111622d82232812fc9557b15fb17))
(br 85
(k 8 13 0xf59aa766626a9d67afc57b1441ccf5f84e9c56e19e5653aa162c8426d07588fd20c7e91949d35389cca35f8829629708358abd8a9f09a9f497319433f45d20caf112a35f8a75b84cc79acc1c830cf9ea0e1ce5641d623cabc448f213598a24c69762a5428d1211f51ad487a74a75b8891cd0f0ae35abc3c87ed05129762bbc4c8a35a89d1deb527a20e32ed5b93310e419146790f3f44c5fa87d04e63f50612b594bd212221a66b3d99a2c8ca565b48ca961e0aa9cd2b595b60eed62aa43889341d5241c98a0f654a8892bc539154e839a2a2767ab522a94a768b44c3dde49c4653a13a9f12616e9d99a2e032123293c5d7e27c2c67aef20f170ae589073cc84838f63c84f9de87a668b44a7446d3345844a4ca5242ed87aa58b13)
(br 81
(br 137
(k 7 11 0x589da74a020657fa1e8b539424ed2313b76a952ab712a8c8abced2746602bf0c117e60c9d1980c5c5388b46483748539ed422752a0c64510f53d345a9ac7b0b52969a4f44ce1f152293a8b4481a5194ea849e93a9524a246812567a8c877465fe7d23247c43c550f29b05989531a4504d70f9ea2582ef)
(k 8 14 0x1126097eff2627abf4305122256a1926098c4ce5e0cac17f89187d348fa1f29539da3044ac3d9ea90b114ef52843b662955b97e2d4255fabf67c844168609b40c164a112cf988b113a21e7f53b04bf17f297ac5c508a12d56229a94c8c50c544a5427b5384d11f7e88b8a8b59e90f456e27513d3f62a4556a1163d8b531cf54f4d08326c7b539172944925267190a71e96a4a53b3d1424f5194e81332f4acf41f65f19539114a5191694a4d22c711205353ecf416f3da0a6b3144bf43ea62495314392d49532262a12327d262898aa66ff0fd0ea43c454e21d3522e21cb29aa74b19992f4449292f53a1c1ac7b7fa663ef56087d08b9ea5498931a5840a22750fa34a2e7a890292233d44ad59eef))
(k 0 0 0x0))))))

set_option maxHeartbeats 0 in
theorem group14 : ClosedState 218 (0x1880400000000000000000000000000, 0x200000000000000000000100007f960020000000000000000000000) :=
(br 105
(br 83
(k 8 12 0x7e92320f4b11580894c8c549ce0f2b123a5a361faa112983a2e4995cc55e1fa6b242a109129f3935924a790e829a42450e8881b4eb2b82aa5ea06645c54359293694af5246204e6153473a88f14a8b5687312b94c8d230789b144388727dfa101a5c7c53cd69c93e22e032329e9e9194a84b1252d91f369ce0a4450f2b0953989abf51143c6dea2227d0813e9d49594a3ea0c4f6224f5030511b4e88b368a923e6d205064cca6a46438fb3d152114819cc7ceaf589b048b84b4d636b149b2525467aaf08ba355f0198894a7a874043a82bd0e1ccad4ad2e4a25287256370727a20f3d43c45ea3f501202ad8e8752821d6521d6672d04a9cc923acf451c63579210c7334e877255232512a2055e41cc154896b152229489305161ac4b58249252889d45ae968b36bd626c9)
(br 98
(br 87
(k 7 10 0x35c8c3fdf489a4641e365f091649d44167b3b2422448356c48907473d8a3c8495c5464c8cd74f083d1d223254a9888d2c45289f1651ac915a1fd1a7911a56a44a641c529052b5073dd1c3a56241cf246d0764cf4748f3153ec943d923454fa4ed06244fd05694cf7832b9272433112a3ed1448e02913590144ca58fb45192b0cc4ff17)
(k 8 12 0x22c4cd52414913d55a2b54a4ccb11f526226b11ea3d626ad45b1c2f5525895a2c4910f66f4948d8f67d7f882ab44151145aa5ea3a445d52912927488b45d532b2b4a690e40e768bb254a9710e589055e9254ecfd52858c94449f49296c549ec22456b264a224c93ec6dfe21c54c15ea3d4928fa7ac6c14c679d87fc943f9f6364b0439226199a2e244ad9296c17d17548f55e8a51f55a7b09ca9af599882ac4fe8b89a7c41cba41e222733d4545686d30497590fe4fd1c4f513113e90744451d412b85d504ff132261e447d278891189a268244e9e7d7a88b3a4929e54aab))
(br 86
(k 7 12 0x3ec4c1f627053fc26ca15188ba664912a993fc04518a3898378faa32267f4d90720e4bc1522b1099898997f882a64e947d150e98e8e93ec8c48caf26e3a7a88b1edfe7f808ff1ff011ff1544845bfc458ab22e4e89a444ed16a558b1c4963e808369e4b125ef50b12753f133e91f528409d3015783a60683ca44949d7fc7c2471d7488eba5258fc0536c9)
(br 77
(k 8 11 0x21d4628d559e87d053b5cae0b270fa4c82467b8087b8aa655e20b1f454cf54b1c2742053a2da7b4cc055e1fa8b85d12a9d929bc7e9139ea028b20e1fa892963e225079e9f562c91623d49254895276a5c0420f194a931809be2e09151923143191a4d63fc041b6024893e28d0750b3c1b539808d28cac4fa091918db7d0a0a7b2351c54204f6368bea8e4608ea8e47018a9fc455fe22a7d2027f91ac480907405024c4f512307162544bc9fd470191b3d32bd)
(k 8 14 0x7b2a441e02c90cf2648f90367a02ab638418ff80a8c4653e13506a56081eac12d8913d4f67f15d3fcfa1d522a32ac8e87b7a88e880c9cf6f551b3c2453e0f29f309198ba757a07f8b93301202c75790741448cc75793548d217fc0433c839febda284c98eaf29eff7ec647f8a39b4609d264d74fa33d3b2520e89891c4cfa31d5f3d58a540bf012a422dfa14fad9ad2b2268b3eac48094f458a54c83ea3b0192aad8e27247c3d9f48780a8c405fa33c8fc044d602ab3e822d0e4e4faa34ebd422c9f20d9ea51078a841a8d3b1360880a4435bfc3490eb3a5ef50ca405137aa8c3d5069f19e47519808ff8a84ac0480a8c3da7e667d23a89c5c1ac51a0ecf7a86b7fa657aa1)))))
(br 81
(br 133
(br 86
(k 6 10 0x29e468aabc116791fe89a6889a441227b24cb240abe2a4cd4abf123588ff44d121f489ac422d4d89a2666c7)
(br 68
(k 7 12 0x254bf11b5f91b5b98e9b0914588313a9b2969a2944da2d8e2371929a5292315037539332d5fbfc9691f4c420b494c62a8ccce8e14d3484599d574d922b72622623a9f49199afc22ca11d53299b1e731313d8085d4e4ab609336393153c9b1428fa9d6ef518e14a4da2c5093aa714a1d536b55b836ad69940d1b0f6576624c43a8cf133e9223fd1352ccd7f1d)
(br 77
(k 7 10 0x1d55ebd2fcb2a0252d039b8b3a62b7918a5ade9e8b0912c56e55c80d2c2c6728ec6d7aa70913d51d22aaf5e83d66f4b09cd4e631b5fc5c07f91b3d7a44d312634f1639899f395f8165fe7b33d8e9926211598a863a26602b5)
(br 95
(k 8 11 0x132989ec94a722328ed3e66cf1319cb041d42c943394c83aa641b54f4c9ee621d50160bfc50889ce45ecc5324762a12b3d4b582af1324e89933c2c8ff4cb044c9824ce2a3051598d1cea14399d1c5d13260ce506126264ea2869a7b1d31533e3a7d28e07d8c9d279095a8906998e84ce3290a749ba671d80a9447602749294ccb18b4cce9f1d67899d8ce98a894a731d29453e3a4e4da2ba753ea642859e3aaf66291)
(k 8 12 0x33c1b83060237348c10a93d88b609a5ea1ea6d488b507d5888fce582f567880a3323087cc5027b2523d67a408f5405324f4f5132515394c4b29ac64fac157a9c29d224e94a07554ccc5595e996384cabc53d19579f491091989ec3c92297099274797ab3d7a131579193e9d44d5294c55f0f099399fe529194a55f0160a544cdfe2453989853adcbd8e85ed84ee53413ab73d9831306560abc13a53a44af5b8b567c769e0c73ec4cff14f29c9cc4d82af8c89d16ebd25c2533309ad14fb01588671633387d3c92c1ea1d7acf26a8c8a69f49d87853932bd113ae9f41f6c69d9cb05eaa1)))))
(br 141
(k 8 12 0x4542b62a45440a9cf6af23e8a9ea0b558d2987a9d5ec114a499334e84a61e127298e894bd51d1ec943495eb55082c51d35a2c47c9ec7512b54d8495131d26c1433120e72284898e91f45522ff1823f50f98839b048fa267a152732452594bd54eb7286ab9820591869aff448fd1822725bdbe62ff04fb047ac75fa1a4a5305fe9d998fd226893047ecc65208948cc4a0c742e27d4f9318e849916464f67d2855aff8aafc17e919889b1324d49b44afe3a24a9124a9ec7606cf)
(k 8 14 0x24b01528bf09d13b215fb3c2c582af0cf4a8ab5f95aa516280a6e4e1164dac5fe2dcbf2b65b88994a740f6af29e9b9192e17e792654a142bf2dd1301091ad8a555b3e3b0314e1228b2549b31c8f8ad274a78794646102a7087a549b4e89d53adc164a120b3153afcf647cb152852d7e7d2843d8c745ab44c8b77485fa2c9b24e4ea3a7b5088b16a458f6a156c142dd4e22c5e9ed4214ac756c3e2a1fe87a84b123e9496e284459567d5fa748293347dea296ffa39061021ee4694abe1ea76091503c9f55a304d64d8c14b5560c13e94a7a8f5a6a7ab115a4894a0b6677fc5516c703d916ff03e98d169d99856d169315688848a2d27059489b1167d136a5bfe2abf05f9ecab3088ea6d6a1a49b5393d13a7aca482a1f154588e9a41149d45a44a599add1313)))
(br 85
(br 137
(br 99
(k 6 10 0x8598a6d2ae1ccba5b8a2968a1122ad45c545080c4fa8d22d8ac11154998aa52228e849a9a529f4f23d47d6088adacb70a15898af52965756f0b45852a6485a2e5a89)
(k 8 13 0x25307092c1e530322b272f43e889b485d444793687990893444a53f8a717441d16932961ec50e620e911230f53889087a17072ca4516b70955b83da0e43c891edea52a2d8aa91d21223a53614f1b449cc4491548a2d6eb50a7454c5a0a522ae3fcf44454f1f7a87f1454589f3fbd64e3160624a7f22c5287f3e88f10e570ba529fd16c50964387da088b5648794a9e1ec102fafcb783926294c118357107305313ad2e165945d2f4c15889b131494fabf1475f96ea18a8c129498a0e234a9609d4454c141cba2a4c188a7c1f53e3a87d60853d064f9f62ab1147444fa43c3da2e8220f118ba145b888925a3a7c9285f94c3ca394139cae0e4b58208d3e974938a9658aaf))
(br 129
(k 8 13 0x74c851924a41b3c2572145a4ac50a2c664a27643010a522cb553e1624a94a8f07589294652517f2180852c8443d2195a9e8b18e29643256289092ba7b140e962c844d602a3cae9e406827d136b50b72960225d624f5111172962c968aaf13d588a5305194860224abf202a5678889f4a4a7325090c04fa92a958b2716e12ec7116b74994f2d6161265bd3422d6e5acfc2864869a796397ea5808bf1255096a5fa959f1d)
(k 8 13 0x2dc930c52dec6a516a5b94a2f4b78ea5c53c8998931a197a0914bcd422d5250c934bb14b7117a182fa2d06c17a8b522cc112639874a0c9345b154b0f16e4988ea62a54c85bcc4ad5ab1c499062945fa4d32264a18164c11e58a49398b1d0c9aaf4294f2c509287b05067da7847d8c608353e8c5468c52fcc3430c541a962e0e649a6d6aaf13507f83cf5623f50762848cd4731218ba0e1617e912b4485178590f62a0d4a3045fa442a58b0f095106bf8590b2870f21f3522e8562abc33c939588312d456c6918592b15f637ea6e624553d26c39a7c50a464e1638a99f312530f15a2f5d226cbf988b59ec2e3a2529ed54a508ba0e16af2161cd4eb726a53af48590b5f95358d4ec12164bd0649831d0c21f0b579293fa0e2e08b4193a6953b15eb1b)))
(br 77
(br 129
(k 7 11 0xe995912bf09f2b51e2d4af74adc4756e44d624c83eabc57ac6822dcc716f1d07b3e9134c85d107649f5622453aaf92ca40b1a2ab4e92256e4f491abd3232457afe9e1ff1115e50c842267b1d5ac2c4591d5a8b514222d3a5ac756e16b210fa4f5322256b1d63819321749f4994fc3e831c856a9716e0ff259dc1c8e8fa1e49e97a93ac51e50c8d5f01)
(br 137
(k 8 11 0x22a7d2852708945636b50375386b4588aa3e6741d6ab70594c8ad1ec409d57a20e7d20f5524331648c916b2b2832110714f4bbcc8d620f693c8c53c145e9216487f274a724e37079494b2524f6420e6a72665b0729e19379a5c8c22f4520eb53a894a4453b2697318593123aa10e95aadc56898d9c8c9d4fabd8aabc448b5294898f8752242b6729e93d1d493226ba990da52912b58590b0899e9d31d1321f440a2cb52de993fab62ac7)
(k 8 13 0xa902e93174ad56e7307aa3a9d29a8eba56f23047646e90da2457aa98bd91ad56e9711d5e83fc5ca724d7e2469d29d6e484b12fd6b1b192262175636341898a52c99184c4e9418e691af435a62235d2c953858a0c9308524506398952c646bd1229a923458511ecb24049ec750220f6324d2390b24fa0f6930b191af423729838e61ed261e646c94c91520a74859a99cc9314d2664258c8d6aaf16e1e43ea6295918529cc1136398a4c8e92b230f61983327b1d4a8a6a7b6327b1d49dad3247c416a67314a369129348d6ac7)))
(br 129
(br 69
(k 8 15 0x52c80a161f452c05fa951d2858e980b2446dfa41ca548c83ca61e1eca525307488914f452ad72b90885ca4529232992983c868a485054a6264ac75041a96433b13d908ea82dac4b6770720a9085d2b90b2f9ee9e23c529ac9312a0f2649f4694693b529294894c4ee530707b3cab64ac513a7f95e1454a27458abc22676a513a92a02914a874a4c40529749134e96211f1311f1d44a44a55689ea0e56a4a48d211222b92725a2abc60a4a2433b52847a75231362adc1229d8e93f03ec845f49cac404ff3b0b5285624cc508fa48ca53a2bd8b1383816f4d99bfc5ba4423b3342dfe42d22b5448872bc13a87509a4589393f4b54e9427d60afc5a9621429d5f848942b58e8c111d5a982a113e4452193b154acf)
(k 7 10 0xb520aad0f7130e985a4a42d6aff0a18e923112a124ac57f8948b1a6cae262654ac723a4ae0e5284ca958e083cad3b3323b010898ec2d6abf18a5a84ead57e46c5fcad4a2fc4491b50ad63acf02cba4bf5696280889a0ac50a2c1d7e57c949f58b2b07b476522424894d8b1b92889b24bf4c885ab56aaf))
(k 8 11 0x39a269112e2551622e9a4cca28d34d398a77a8e914f29489d41cc970e689a2d23050f544e6644d1b5a8aec6c83ccc8a8871f4da1a512b545afc28e95c4d62115899feb118a46aa4ac962a59987b294b112d4754abf4c81332144d0595c7422686bf5ab1c1ecfa0fac52c57e2952a3a4a917e91568ad31c1f6624854a24227f3d2cce4f6bf15a6389fc1d1b29415a9e966727b5fd753256c3ad14a50ea829ec4853252afc74a425894a164993db254e4045fba44bab56aaf))))))

set_option maxHeartbeats 0 in
theorem group15 : ClosedState 218 (0x1080400800000000000000000000000, 0x200000000000000000000100087f960020000000000000000000000) :=
(br 129
(br 137
(br 98
(k 6 9 0x31c1f53b0710263a942be0e112c752820cda7d60aac4e860aacfa14b2d2bc3e94a9d0fac1928368aa40b05da930ad3f92209394a453a4cc252695b9334fa45124cd828b)
(k 8 14 0xed40476d0c80c64809262372949494933014dad42b55616d2c91e8b5b892bb4244fa508a18dca450a422d67b014d929404568fb338ca745588b12a93156404a149a1c888c9929f64e5b83e916b114699a744a64a20666938cb044e8a107d286722832726d33257b848533250a13cd25da1373b2dc8c95631d36a180a942d463c66561f41cd6eb58d8ad9577badd192325b0933e9ef1b518c131c7f12a4058ea512949cb730a444e8529227f939338c9f5561a51929a9e8815092b1475b1feaa13b338c9f4968c9a687bab5011ee8091c3dd014ea3d6e914592b116498b73253b2913a4594d4755550c040fb254b6822d6222de3a27517258b79d8812554a1644991eaaa86809b69af70fe1b56a15da1a546d03ed6d3a8151bb53689))
(br 140
(k 8 14 0x18e24d3f5da245db3c2869e286bbab8991028927c1acfaab28656c1111448358bb17d021ac8150932898ea6c53e162a3252657601fc949ea64ce27a998daeeb653cc50389aea23eaed82ff15a748c55e8809acbb1d25e9fe765249512b49b1c4761680a8d82af0c74d8c15d8bb6786d2b420d764d93526d4681858ad4041f5464188eaeca344a04950ae35a1628d9e4749dc84955dd3d320db4d1375b049d264d9332b8e8af27435a8e770108151b3c0fcc1acacf13a4d45362c067625aa6d45fe2566b095a8d0e3abb9288ec2c858c73595aab2020fa814ea6c60c1cd6cd66786d50c13739406768ea04ad85a8c2af438e87d3144f9626395b9a9ae76bb8b8ab45c3597d4d53a28d5a31c5689f713ce5b3b0aa9a9354f8fd368bb25b1740951404894ac7666a5)
(br 131
(k 6 8 0x4f535314489413b5764b52956c4431448c04fe2028bad8256525d5dc5ca092b5b53662c949689126b298d8c91425a9233508148b164a18b2d2f22de823b4cfa4c954b3b)
(br 116
(k 7 11 0x16a9b16e5a9265193d4b440a753f19285d35364f457e6b110814e89d8dc954d7fa244d62e516223149d05acae16808fa4053e4ec85cac5db150136d364226628c77205ee7d20249951405465d9b44c89b46c7baba50e9b219d8a31029b93a764aa5)
(k 8 12 0x813164a11e9d9ac5c629da11e62d353b21076a062e90876c84959d91760abc26a8933d2229546294a319e33cd74f5584d6b6890814ea9536136fd15e7e992c55a47e95695b3e422b335272ed0ed22cd73d0fd3b4508d33d4fd129b13544853d16a367a44285fa3f64255424cf2c59ca9617271022c850ad4bb142499934d4484c912b5678bb05591d1250db41adfa4784a9ccab0d633a2d432b60897964a110a5aa2c95a555e1648595b2556e42c932ded28909912f45ad6b249a6acf488ed102891569921655a841b4814d4fe0bb97a674f14f3bcadfa4ac79cecc18582249947ab6932aaa3939ad4a2b65347e408a5a2c9fd74812c89dd6cd62654d478aeca4574b228d036950a24408994785a932c750a95371d)))))
(br 137
(br 99
(k 8 12 0x1210da2858252d7452dac475423aa3c112b52dd0c0fac57b83def6c59592b28e1e54222460a856b0b49bcc0fa93225160fa8b24e324544a55b310c150877454c145a4c368a16083dcfa51eb71530472751224ed4a08b4991c575264098cfa8985a8c42cc5a3849a64da55c489326d1424c8a11ee993e8af2664c5330b48d1c4ca4e2a1e422d268526422c4d9e81d6175d8ea8412b456bb0b499f5820fa509274664a930ad308a12b532185153e9fc509251f49524cf2c552822e16910e6308ad4ca9452851d76167d44aac858ff7b8813f8bd628810b549a64da474a6c04326ca26602930fac55287d2d4ff1423143e8bea1acca492c643f9212946d49a6449526c98a8a325a8e93426267205466d19213e8150a2c3dc7bbfcdab5117b195d2469693a2a22dfe19c408d423e9240cf4a37b9f5129b)
(br 94
(k 7 12 0x2e922ab11945a6c1371b45c1c132f720e22c7f8aa848dcc536b50910a3c2d1940a64f61228b2528c8489f62a989755618a4a6a64b5012da85cac83102759ec1c3fa0207f485033d539190d29162cc49494f8c89d9f533154dabcac8509fcde244a15b89907d2b5170b13256c041228b858af809ee620f248ab4a10a3d26168c9f62aa3)
(br 139
(k 8 11 0x56c809ec951225285b1532da061614262844c2cc5bea04262818598aa53dbdc7b87f1da3d62333458f72543b51183a2d3a4442a8a126662ed20e52a555eab047c2d16534a54e8a51314fad5ee06a44697070ed0d51183a54215da49cf654d4b0e6a72967f83a055e9b0a53d8569ed024cc09944a7cfaf70a55689d809fe4e3d43055e52c0632224648ed326623dd4a950f796901142f7989010923ebdd4a814d8470f66f1362b4faed18222662c924e488a1bdc7b9ec9392289989821fca1ced4a9525a3e8569fc892733b528f526719608ed1d55314a48ccc4b6732713996a3af798a0616a3)
(k 8 12 0x3dc49e6649c3eb153aab04a68a76db5ee9b0ab4d98a129315371b8388ebdc315eef360893bdc314e7070264b69379b04125263dcc555a955e951da8e879264931328c98476da5461571b24a7aa5a0359e9ccfa50ca74953aaf8387f2dc7b98c7b992404ed52d4c265ee54ddaaf9888d929265ee9b062bdd0755a74244a55b83ca9632a34f8b50fa76aac488fa15e3e9230b50a8c26d325360215632464fa49c24692266c30b103195087d0c9a6a758b1509b8d8a126d6a4b4859f55f07142648648ea997689509b36a4e3289b4aa644c853c74ed3da85463b485ce4769a47b8fe9382ca4c49a8616995acc51721))))
(br 121
(br 87
(k 8 12 0x4d6b63fcc4122a71fcc59894353e330b0fa2ecba1f45dab4c5a2c1c06162d155a233952463b0111545dfa56885a6485ab6624bc49cac24d6b0b8e84762e7b1318b81ed22c595c55d211d95c050b8cb1c569fa45c266c31d6084cc754a4b52146c4cbf44ae0247453a2f2d85a94132939592d8bb063228b2525a568ad4fd2d98c5c9e90b4f4fa98c860e9508f8e8998a88aa728122e690f645cfe9998853a049912b8088ba7e81859edd203da9c9946e173110ba7c56321d321455191328ccec206166293f132406af173f89953cc60ebd)
(k 8 13 0x7d0db2d2367b92d8ba54488918b93b103174ca7c7b9174a91b5ea8c24b2d1eead24a7d5d90b405461f66a25b17232808494962ebb1fa80a8d2a28c1f4894666a4662ebb4f88ba16ad3f44ce1719638928315194ec94b58092524acf83a7cc79da9412a22503175d897a56fd117265125ac2d8e1fc5dbf4255762f5175185d2d48963c2d221e4ada563f44e92b0b8ba2428cfd4a844c2d8e99528a705b4fad429ef78ba8c4c93e28e2ebb4d824616a3050c066a9f146bd26ac774860c5c26e2ea310114a95202818baec85895a670122f0b52b1e331d))
(br 133
(br 81
(k 8 12 0x4dc54cf4c5190244db3133e9f010f6678ed2654a1eccf06d1772d76a96329516e2466a2023e9332711691232408910f6409f66af56787d8a880a6c22dea3d4fa1ed5e10649e028b4da04409017f857c064299093a2d9e19e8b80a4662bd0954de66264ad2429513b52cce324dc93a4226eaf1318fa6eba99072272a50ea9b8f89b2951f93bb53380b1c31ec6988a7b3d31938a79131d26255531adc9d220bda7a4f31065ad98e4ab055e113312545eea29ca054a49c266625e86493a9140a6c206624dc818aabc9a8918ea95d231d31053cc6c658d82af12d31c9bb1a66a58c89aaf446d7a8111640a64c904aa66d69a839106614050214335a69ec404912548c976d612a5ea466a25a98a450140b3c5098e40899254815791d3eb043588f8fa246623713264ced2a4644059f4940a95eb17)
(br 99
(k 7 12 0x8a9129b00f6ad52c64f55583246af5465361ea2ee329b31d0c3d47a9fe8b2992b052ce64e7aa567b149529eb4355ccc26c911fec11214c8ed4851dbfa9426caf2956a47ca88eb2776843a96668f12916b2b0997e92776dcd5e529ee0250c52c742ed33314ce321422728752ccdea93)
(br 94
(k 6 8 0x8380a4499bd4a7883a2e4553fa7a0e6aaf16a41d5e3dc959212d63aafa184e6c68d90716383c6d1610b3d3eabd069b)
(k 8 12 0x41ea60fa912375341abc5789fc65074d891119a1a6ca65f44cd658ccd48c8c1a9abd1d1365295e2038748cc506bb080bd4913b47aaee662a64ea6c2659e838ab608a78bb6b4d4814ebd423c913089a8c2b1246d20f5588c948da6e641ea6af41848bfc349333107fa9e660b57fc1d314989927506e904eaedfe41c4ad2641d8d5f1920e1fe83aecaf41893a44ff16a536e683abd260b598a0eff1fe132b58ea46670190a2c939827b8a514ac51073388b2667e7ba6c339438c87bcc536267077f98c4da3a7fa4d7620f430a1c669e831458ca0e93578cf41c4cdfe2651d11941ced4a4cc632ac648614ca9662bb0ed8c94a145295329310650cc75d83abe423b429506af041c1d5e9b0f2538913d93b26cfe2966641c4c5365793b325eb433190146483abc226331d05d324b23ebd41fd4a54d5f3141aee2e95))))
(br 93
(br 149
(k 8 12 0x3dc9514d3b6021860e73095398ed49864a444fa64955389118c935a8184934f8c54852b070ed6294d4dc044498e47ca0a6b1b4abf54b312028c9191226154c3e9fb21459174644c5262525d318a48c194d153139c1d2aaf1314d5ee053a56c6fd33e3e50d35748fd0a54cdfb1f8cc748c88d919b19cc3d8671330731ccc465058d844bf444b160e934f85aa6c29537011125694ac50833b6c719638609f4a48c6a723e4d98b01090b258a4191149818d92c599c1c24e3618a498c6c1b1c652aff)
(k 8 13 0x67a4d111faa51197a880c7428e0288bd66a9f11d528ad1b531295eac70326cf257a81cdfa4a66a2529d132fd315164a44cbf4c54fbd643072324659e1ac9526a20d8a81808cf406622b68c8fd16739a771924547018e87e98a910c6870919f8f21ad3a7d06d4894ac7053b59354460e8b0c6465359d8838ed430c68343864b04a54c51f1fb070eab1d0ce6957ac5c2253e4454a27a95045a652af5064a7ca59693ac590883a2c3154ac723e9c8f24f5129f9abfc41cfd26e628e919146998a33b21dfe29c5190e83c943e9263fd934448eafccdea4c47fba4265317e98af51ff190f5093b8cd536132f57e8ab628ff8ca7c4fc265ff317a93550c3893662bfd3183898bfe329590839906a507350d37310e6a9841dfa73998fd26c39ccca34f8c11339a9f42a27338864974fe0baa54dd0d314abd62f1b))
(k 7 10 0x49d1d04ecfa33a7c99a768b83bd47a8464799abd53ec11ea7b893908a393149c1d2a0f6730554fe5d83a0d7aaf07d2062a5291522af72428b2f5363f43f663211fe3daf45389b7bc5dea3fc7fc847faf632a3))))))

set_option maxHeartbeats 0 in
theorem group16 : ClosedState 218 (0x20001080404000000000000000000000000, 0x200000000000000000000100087f960820000000000000000000000) :=
(br 99
(br 77
(k 7 12 0x10b36ab66211e97939b5ab5d68144454e03230a91e4be50a94509122bcad4881b523392b4a53cc9404b7bab4da3ac809555e4541d2518a9d6af0f7408af19d1aad4889f448eb2ac48dd6ad2020db2556a94f27d2622062a23247a05d624411e97d3e2a75a857a1ac652442337f2985b4651e0927abac6d97a043d50b40a46795686d3ac368651992a911e43dd3e27cba895b84092f3cab54a8b)
(br 69
(k 8 13 0x36c545093e57b042f54212a7525e9157bac4097a1f5620b13ea7cab3683f87f79abd822c47f0a6af15ef575a0c2f44889f3eac46d798829eab175a3c245d67993e0a175d3c3ad2a4fc64f55889113e758793290b8cbcd5e43d4f115a3a23193d5565f0888a61fa44da3e8eb5b85acba8897d568914f1b4469f48a91291798af1029175838d3c489b4891ea57bad060f71e4da1e5127d0da44a44448893eb4c5890216d12204f2eb478f32bc559d63dde74f1d62aed628b41495e7531d64f8eb5795b3de9f171e62ac599c9d212379a465253ceb2ad1221e69c8cf35d2fab4a9a76438eb8b8a7c652514944aba2769f1be9f154b5e61ef4f29e87aac8ca4a29ef79695d53e2af32f9170ad4b632292ad44bcd1ea5)
(k 8 11 0xfa2dab4a91023ea7c4952b2dabc2c479a94a9478a90873cab4a083fa362e102634164aaf41bac25475a4443a94d60c6eb4188b8ce5b04bb5a0d3e081296baad0915694a2a452ab6826f14b2515e18c9296d5a16d4a7d47b4c529e628eaf7592d07975aa41ad5f251d7413783c90f49582b106b1832b20aeb92abcfa9323e3f90617c6095941975114392f43c4695a5f528a10f28d255310f244919224ad2fa9424c955789343844c3d4a539289cbad1123e3f81e689229fcd6a58b86d2941d50f4991ac121e3ccfe4fa24468da75892ac48d60a0cac8c11e68e2253e4a80c50e4a9e4895297cfaab)))
(br 87
(br 69
(br 144
(k 7 13 0xbdb591e204915ba6c23d361ee4f9924ed229b9885323e2a5f13e649224794e7b0ed276195198bd360655a944690b29d0258929959233b438ca61e0b7a7c3d2b2c9370630cb0b47d3d0622a85af43ca34ed48817d273d40d0b64842a06530ea5e99458abacbbd68eeb282809295ed0b95858c64792164a61e29e8ea93a8454e9a5a6e7f24d474f94d1593c9d28d1523caf52307)
(br 94
(k 7 11 0x48c96c1c1e6931512d46e0e2932341de77b102469e68183496c54bce2a2b42990383a7c939eef32f89f40c478be858e2f33dd1429c43839032fc3c154694da621e65f3d8792a6a911b29838a928b490d29b8aa444192229d3da492d505493c9310912b6a642cad9ec55520b1a39d48d91a831363789b46a46523cc4929cb11e4235064d88dd4d7f35a4672eb)
(k 8 13 0x20e9b0eb43cb11073ad375d9e90b27a85d165a2467ba4421c1c1228f29de67b27a91915a7bad5aa91599ea5a3cd8211946d1448cb54a28a8d2b291cf52d75a549883510d4b838f7558812928ca94409c4c92167b8dc2b907858ad7b96de641c9b08f41e96f33f9232522365a444e9a5c1c468f64952d27d4a52e0ef3488f33248cab4610818ca344165e799293251b2d03da354f54e173975c5c4891e0c992a333b1459685164a96b26775b048d264a96a334d52838cf54d60911464549c4498ad624e2370791755a5768e2537f4f9fc9295d94c3c96846a7e5291838a4c951908e56e9f2d0c9b2945574bb29035c167a22e978939bd7652a3ce5d703)))
(br 139
(k 8 14 0x2dbdc608b70b24e48d7a5488f235250b6938a72951b45409ec1ae4642d4a10e0c6a746c2e0e244244d641a049f24ea93db4c8890120e9f768a952aac5e952be91a27dda1523b502204bd55cd327192245028d102469ee62192a7262ed262908d49492d486aaa0856ca68b112de10e160628153a360e3dc889928cbd4235ef251ef2d192ed2728c927589394a522bd0f32b47bb7a7c516321fd621a529488f29524e4b4812b622a991a6c5e881538ad325da2f4791fc28a96d6cde76a046a558a2a54c94e4c210ba2a05293245ece51aeb)
(br 94
(k 7 10 0x242ab2429b1372321e2529b48c540929b4092925259489ec26d3da4a52eb22a48e5213681749233c890a56d315348bac4092754d227485f1d5529b37d044acf627aa988acf553a290120e42630855492120e4940cad36075379063dcadd6a7)
(k 8 13 0x122559ac4ed228790f37d043590f0fa52ba481418155026f1f44694d324fa914dc94253454b536494a712529d3651838f36080f3450df5d46c943ca332d5288c89d94a9ca389348e532575a544d88675a1e26c350e23aab443c755687596d4d110eb3d0ea7b53aa4759671d5362754e18c6993626d2323294a393d87badda26c359012d6abcad3626d3b2fc8c69956a5085a1c549d5296983aa9d414d93d49557071298794724616eb4a8a51ec7f10758911929daab24a1ac5255d48d047ba7a93c94fa123548b7489edda9b4fc8425e90c1d3627d5627b05758529d72b0759829394c3c3253a529822772983a7c4d92f75a064a25f1129264c9454922106a94f9932d1525284a9533d75c84559822454775856974f60bf2728f073053e2f6eb4aca5db03))))
(br 105
(br 79
(k 8 12 0x24e9bab626f5f458b5a2d253fe76f722e4c6431f0f65ac9d24455aaa50aa6428bccc29452cacfa2073b0fe1fd2b2d9176b29852c944297a7d206ed8d854a1c5e9f44e952a53da0c49d521ee559b45296c2f4b691958ab22c5b246062ac27516295daa990a3c294b645494bd505a7816d1e8d93c3195757af8f755e2e0b72b11e8b2ad1b90a9c50867589125388929cbd429671d48b131535ef17236a70da90bb5520858b9b47bbb43b4b6a68ed91ac417d1a91a9c9895d4c646bd4887694d92c0ca0923296928ac847b9195697f2592388c5cfe9b)
(k 8 12 0xc19bc2447f8ba047ba5e81a2e3fa549792f3791140d213fa2c444a53f89d13725a227f4090713b52a2c3d8f716cde6d81ab42063de56ed4781d52976c0c979ef2b1ee8fc5cdea912f9587bcad523e8284967f12948927589526f8b85ac6b979bc369228f1fd16bd0ed36a5e294568ad40e5e8b1368f8babd3f82548b3a89522e03210fa4287d4dc0c0fb4729511368a94d85b10e3e9b50b2b47aacb58489a4c910b5f479059795703f69081afa3ca2cbd524043ea749110e52d1b31a56a914d4a4aea9b018391e41c7f14a8fafa2e4228b012b539085a2a722a4df4f47d2f0fe9792a4c5391074c5224654b2d409848392f9590748d3626d5215b074bd17110fe9787f4a88fc8ce9123a2b24529d73940a362ea7))
(k 8 12 0x11aa726c42e5a76a544a864bac4891e9b45a7448845a45d6bd12d9289b255da0c2eb0f649937254e847bad822528f0ad48875923254da742333b52b05170301f61f070be87bad2a21d170eb50a9d7a21ef50eb5390f15a79bac2cbd4bea1052a0c41c5cfe894583ea253e1e69cbac3f91f3305d08b99c4444bb50e44444bb4f58ba7c1f48507d2ba2d1e4fc0d824151107f418a6a507f4187a94a4850f0f2669f2f8eb25aa547a2c2950314b47419218791720e9b4f83dd369f1ee4d94a8f95bb552ab))))

set_option maxHeartbeats 0 in
theorem group17 : ClosedState 218 (0x1080404000800000000000000000000, 0x200000000000000000002100087f960820000000000000000000000) :=
(br 117
(k 8 12 0x4150f0b25087348c1c3590e19f2350885a0d2b26b0f58c648792282894bd434a46769234d4c223d9f19588f50d390867ac5fb391fa3f48d275768789ab4d5333d631940c5c2852d4f5170bb39cae520bb2fe9112b8da6cb3491223ce2e0e70743e57298f8510e649c3c3f496ac5e71715130745919fe1ce1f2b8ca549486b163291a5ea143290ac9ccd243a74a4a72bb8faf422da616329082a05a7171a721a78f3244369d49aa5690aece621f3520f292c445e6294c14828d31ce0e4f61f217a85da04699d4930bb3d887b3d26952429e8879cd9eb1085c1c7b399e605349c3d9e878f87ea04878ea931311da7ec6d262ecf69527a0c6ca2b32b239333fc87cd45dcfd2b39a1c85a1e3f65679ac632a9)
(br 127
(k 8 13 0xeaa909592a203235e9244fd7a3de56909d55e9b0c9399538d883ba441e5a4c67ac99990791898d4c18c8764ccca6c8c3a69b354f88311f3991f41c6c46dd25860e41c953a66a90ccc4b4ed1b50790a9b235489509d41aa42431fa9883858550c4a79ce664c483a3345121b384065e8d98ea69fd643a51997a3683cd646815e83de9a1ed0ec9464a4a32bd069a485320e8d98c44499cf60e73649232bec18ca541537ba7f1b2332f36839a66876084fe668783887274324e6953daa656bb)
(br 122
(k 8 11 0x1168315e232af40af4418e62c646a924c5e8a528458a5cc18daac999ee828949d2919091f12241e6a73182324e72b13d64ccc45dee4a53574c8d3e5e8730f68321e4c63e47ce61ec8741c6c60860d4ce621c39c1437992f741cac839d20a65f0f673828b59bc83b241ce0f1143ccc4dc3f1edee1224d9d5d32354aec27b2b889ee1334a522e98384ad1f1f1ee74c8c439d24a4877ea0b1b4f91b1d4870be43ccc3a94d9a9117b93f0db2b43c2c15a811d5d246d11193354841b4e72b43c1c56e36245338f836cb483a7642304608d238a74ad0ea6d95c1552d3)
(br 152
(br 77
(k 8 11 0x464eb213f43a57a1fe2ef31d20eb3f46d9e97080a16bd7484390b74af4aa48d0b26a85d7cf30a2ce5ef1724aec95836ba43f59e49909013dc43d5c76c862ed31e6255a627c124d34ad5c919a721839450974a9172185b2447e028387e8d241d929595883c8c83a0ad30d64ac2e4223679abc828c94aaec3a6424860e82b4c1a6721028d34dd2f78ba44a1a4621da610ed3798f37e88fb4cf3828e923ec395ebb15f4b09557c6c748a5abc8b0dabba783a992953a4e73f85890c7deea9)
(k 8 12 0x2461f51979aecd3192325ee1a6c91fa87c652b2b0a6ba427ca2c95d88cbf47499245c2c649170769c842543dcd33904aa434f21d031911617d79a54961c50ec95d88c9d24652a45c2c2048b74c1da71712a1cd235490f41c1ce0f3515221f439a883a54e61d22a6431941c2c4597a4a8958394342cfd8ccac7b883a3321458f7245521ad7a253354ac8d76232bb11990a8b0b4ac748bb217018b9290d301466569520e26840c155aa969808b91c1c7ec652b2b10f4588b7b8831eca920e87a2dd21168d4b52b171524a88b9fd0f74af5e6af))
(k 8 11 0x2a6430708ba049580854a532383cac12394cac4fc33e472b9695aa983895c0490c64a92527e88d80a562ed3136948d326e4227a1270fa1c85d215b3f0cf2a68721123b1a7e0f691a0576bd14390c5e324a45dcd49aa46bd29652da7172022352222c549d57721839232523f55273121459294ac0496ab21534d2f6431995c2c26a91c657a2048d50c58c644a65e34d63078b89508b2c64639c1c3f52a2a49569c6656f3)))))

set_option maxHeartbeats 0 in
theorem group18 : ClosedState 218 (0x1080404000000000000000000000000, 0x200000000000000000002100087f960820800000000000000000000) :=
(br 77
(br 146
(br 129
(k 7 12 0x2434d1d2959214a91740a5c9b8f723243070f24fa7e48490c652e27b19919371fc94992918389d13aab0b18cb4c22cfe3dce9409121211f97c978ed1f9fcf2bb31d4b3b2424f5218c89f0da6f13ea688b2552eaf10537addd32727a908af242bb3782055a5dcf4fa31caf29ebb24629656579bc4fc97579114f431d3d767d74bfc165351e68115e6b1e6959ea4225c48adc2f8febb090b25024aabe0eeb)
(k 8 13 0x2ac3b4977faec514914b89167929839d6af1fe0fa29bfe36103192a707415d640480aacbb294912c4c96991b0b783bacd345c844ad051ee3ebcd5e1fc3e907a2abc79cc4eb5d8d312e4eaac0fc3c9fd4abb2362630141da62ee4641dd679abd2a10779abc254f79187bcc5e6bb0c956895c9d62d345c5c508589234d20e5b7981b51a48cf352a049891b4adfe891077fa363de461ef3579a457611a3a88937931458c93e92419eb13e9125515622d626d0e95787d1493a4db273fd629169a7c7f825eada1a5719415d61e4508f2af1223fcf2ad69895bfc69c0646c7))
(br 118
(k 8 12 0x2362ee4721081254a5698bb4ddd71715614aa95dcac2b52b638ad6992b24695b1c91a6e3ad1b95a0491a6e54e56a95dbfc1bc3c86f54bfd7645c5da8721579214e58f0b055a552e256a53accf548548ad7fbac0ea934392a244ad0ad75ce4f30b6382a6428cbfc3ae2e2247955bf5a71f1235d9234f894956eb04aabc7f5dd0c2452b238b8ab1fe4faee562eceb1621e52f2f82867a6b12d64ac43ae52799b9374aabe07070ff0ada583f90c8d760a590aec8babc2be964889abfcf2c7858ff1631f2760a155b3e4e98c5da611b17484909231172157cec2c61648ca590c9e0701)
(br 139
(br 105
(k 7 10 0x4aa772b0832b57d82cc42942b5634524f29818162a5a8cec58a6e95badfb191294a83f8fb37255d6414a2a43370c9a893594a5663070951f5fa0de95a969524637891678eefd75858cc94852b07416631f07d67921468cf2342059e7d9d864c5490b3c67cac67a0b43938951d2ad1d29f1eea12722b5d2813266301)
(k 8 13 0x3ac970fe4b9f41068b2861eab141a5e16273231fa4adea8ca0dd6cf029d0e160a94085d82a0d237590150c809f606c70fa1f437a343e9073790764d4c408b62451a53cde45a0e1620e8120ec92328375a4629b270ad47a871928a26a915151a48c9fd0e4f0126a759374868b07818919d69510b98ba455c7bd151a5144ea8a8aa4458bf5434ae4f011533fc1de6af0a1a5d1a486324443ca328d8384de468d12191c65072028193e3f87f27cfa2067f27ca6a59d86307d97bcc1ddfa9183bbf49579c7c196424ad2b19758f7107530633783caa4a7432427bc8dea5152d42c3253955c48bce032f1224059241d532108141a8705102348f54491f54bde62bb))
(br 69
(k 8 12 0x2ed052470b13191c04858f78a90b484af9d857c2e624150b7a8cf2635f2468acfe032b039abea679875d4c80bcc4ddd6d38a84ad4d038d8578b775d4ca99d70307d9bb4e424c521089978bb2fa026b242484be809e4948cf9d8a998a5647071ea8081eed38ac066e15f53242486a6d33cc27d76262a95e8f39a8f590c8e0f412064150b243039390b9891115f0b4c52a0bb919155252b79bf46989f2bd770303cc6eafa282556eaf9091533cb775c2e3240cbb24669935445238192948eda5f21612990aee4679890cc5a60d6af07957aee073721617c91a06af5d8a2c6481c8de69583883b4c29b495e8af49e32f315e16e33de7275e828aafb19cc8390c2c8c89da9a83abe4303023e1735455222324652934af5037e98e2f55d45498bf452a634d90c8e034f)
(k 8 12 0x80c7d1116e5497b2311f5d91557bcc83890c1d52eb2021e690a7ea9152bd838a4977211e63ae7e2547fd2642a91ea48552bd8f8f50758fc1423f314ac1d1195b4c11f939e5565d95e294e913d7fc1e4220ef30da488f359e6a24642bb101958b3cd49ec863ed34f8af2042473b80a0e910bb40ba57a2020f2d382c7d8e34c3caac7faec445d22b6fd8cabc23e79558ff5d8206569720eeb57c8433de63fc83c8cf35d9153f50523e7fcd42463f2169a7c758758f320b2b24abd024551f2168fce4579772948af490835cf4588d75b8c9273ad56464759bc7fa7d7627721088a42954bba490c1c4ecaa3c93d2749a9fa2567a4940c655f031058f8af3f45ebfc4f6073b8c89a9fed340c3cc8c47da681a477d2062bd227580b1e9e7d)))))
(br 117
(br 131
(k 8 14 0x7f1ada6af03f86b43cbde6bb058bcd563cd5e122b7035cdd2549abcab90a2c4ce424844ea5ea595a649e64a0fa9d26e24c9792cbc43c5f4ec857624c8f0ea9da2e6b13d486325945892e50976528b5792907b3cc848bdb41dc3b8ba52d123b3cc95570313aa791626e2dcdf331e648a2cf222c7d0be972744ada6b115e07140d16af23a445596ea194af424475a09161c62e53d1708f49bb40fe7ea7a5d388f347859162910b2ad2fa2d5e1da5d27f5b0930f4be8185fce32976c3c22ce2f3558489dc1dd0eed5daa42573319317589175489124c28f0348a2d6e17c20a9d2f8d347bcc4a57b0f5592146420697a79f44b6321e55610f3b8be7d4ec941e552ed03baa4ff175d890d644c60a90aa455cff5d91779c642c88ba792b92a2e13c9176ca55e95)
(br 143
(k 7 11 0x43ddaa931c56876aa59e22e76aa5a697049aa68292a2ebb12a8b89524d437683abb5fa50cbd0a9a1c861eab0ed45d2a42d175487ec5d7a12a48c5c284f2bd24d9e10e4ebf48b91752a548a9221e53abd10e112919de2ea95d8bd0773f490c3ddaa955855bb42a52e12c6150c5c569528cbfd8e830ed5484aac4a967879890c3ddaa9558ed1392a507170ad76c2d8e8f)
(k 8 12 0x81b1c22d5242d039cabc4ea2e45e1612a7b819030f6a97faec908ed15b0b63895293331352567a4d643258191742c1ed5f03037aa58ef322e1f4b181ab66e8f19e494a92b58e40c9292b0f5d8cf1fe0697fbb55256b1c1e5354a92f56881a95594e8769dd52bb1623599e33cfa4864a8babd0624a1daad926b12a5fac713358b3c2b30325e7dad90f8b92192abd1f2b09095567abcbb8b88babe1646c5ae9317828c7099b1e161fa832c691abe2f374791b15f171338bc1456d062fe2f6828ba0d9e1c43c952835dc3e56f5)))
(br 87
(br 131
(br 69
(k 8 12 0xa9aac2427ac6d1a4ac9097ec629a10d7b211224b8614f4f26b91aec2333580a4a1d35b23c8ca2246646499ae6e4444be5317494e2404a124a7125648a543fa3c4953e80953558a91e5762f4bb4897c7497a252bd489ae420f3014941e6021fe4aa119e9507f4a9593c9d27116724a87d6cfe8f09112987cf4f24a8aeaec7f7497c3ca322c6527488d9e4e919f29489ae77030958793551d2248d0127f41207253f87f42d1e27ebd1d24a8f249477032f851e965312523e969fda421c959ac3e6222e7112a2f4f3732e695a3c929358091e1fc67a1d2a2daa9129c4a54968e9a7a2f353894e8af3)
(k 8 13 0x12ebb494ed06b5dcec42d45122a29ada65dc5c40c8b9c44ad2613a2fc864624274d16067d5d9250e2630d703558489f43a66a711177497de69f06b698b11e55625c9f2463ca45760adca4f2d30a7aad293c8f3749f68208d9aaacadc642ee47298baf40be71698678e9ad9c45f23e2e2b48f76aa4859e650d0b1fb0322e074d4e427d818610949c4921e4b67d79d1487a564052b8585496d0f79cc55648495a423ed042574594c94858a64a4d62165f2026b98c5da646448d7a4960627a4f4c6427d3b42434b13b92911a7cd4fa7683cc662e6b22e958ed45ec64ad3553c4f6532545ce25154f495179094d7695))
(br 71
(k 7 11 0x1da8b94c2f4c73d9a643d574f17a63ab48bbd4858c714d9ea43039287fb4dda0f6f38bc6424e748e91d2915691729efd8ca2e0607b81b1c8c9033da167d0c78cbb5a7370c73d875699563ce82096c654a6091991a5445481c65e6454a569b1e4a20c7b9563a4f6f38b848473858ae14a579292124301575fa295230321616240ba5ee18e48ba4f622af71d30b52bcd172b)
(k 8 14 0x14a4652a2368b3b552233235e88d464f58baec9da36859012623f67685c662ed3242a795a295d20f7451213dd3c529fe5368b258cc0c9b99e4854a22aada290f42e6259c19f15b3bce0229423aadea565213d481dac3dd7681cbc8a90b8cbcc1c902648aec84872551a4559e43d0b7a8951e4639fab11a625487a1d76515e6818c9f69e4445dc3c88852aee1ee921f01a09392523dc40c167264cc4568c267879bdc9546d14ad99e5d867acf4558a5f190cf6987bab76798ba4a7976f58b834eae48a43014148c8a590c0c798f70f62b5024abce02117408c1295234aaee1e1d3194860745021d4a955dbfe4b2b)))
(br 122
(k 8 13 0x10f1f666c70c72970f4cc7ba0c4198ea58b833e1e831068f2670745827d064842fcce0e8b0c627d0627e0f178daac23d8e17a834f8bd08f4baa495a7c5ed04de10b47ab48faac41d56bd036c16565e9569f3e842d8e8f142339063dca7c2d1f2b12e5e880aae430745b4c43c4e90f809f69e0bda1c3e8218d238b833c041e4915e9370f3013ed04a1a47178f8f7484548a921cdf3f0a5908444daad6389d5e9052368b0e6439bd530f17a44552ff1174882fa46bd4e917529213a5054f48da2d1754cdc3c9220e999ab58e12188c14829ee1d44543c5d531f4189e9129f09348c44993334f9f4549234fc5c4ce525e8e926691af45e87f3c90ea99a90f12335a7e5648e2e12974a4421ce2a907317d522ad4a7990a2e0ebb)
(br 127
(k 7 11 0x40c47e16c7076aa4bd8f8a92f60e1ec8310693638107259dc6419c9296e760fb3b3d9253b490a0e371f4fb4c2433349501052c0e4a76c64548274a9a9ccd7a11a54ccd8f1f0de40cfa244c72f55a10e95528e950499cf4ed54cad064ac35a569d09d99af48c8959aaa41f4534ad2613a7d2425f919350d64945390b24a999a7e0ebb)
(br 82
(br 157
(k 8 14 0x60c0d5612b0369c6431de613f19698818fd8cb4cb72065865e40c80cd4febb41cdc638ed33c4048b3b61e24b1967c0d56125b4c0c749019789a9e4c9464e91fc3c80a2e2430392a7d7622e45ec2bb0ee4388b3b47e2a4179dd570f1473f6329f12542da6206d34f956cf41881a2c495e6c71061d33581aac8a88b494255db0b3f632d347cac2c47ea5485aa42c5fa9f1fa85a3da631c2174921e41c65daa95589f31d2150480c9491c5c06722a1c25602255fa3f1fa7f8ba0d771f2061122d5b8549cca5880d64e99ac0d561dc22d2548c4accd3f3515224a951f839c8d3f2b1194a84687e7f9792fa1c5c12b19495e6464e99ac0d7707)
(k 8 12 0x13e20e8b5488b0958ca3d8ef318247d8e4644ac1c25b0b4192d79c5d52ab095a0e3e47dfa25c95a3c47ba441c7e161d290a2c55a54a992d67aa60ed30a9439018b91722e6f06687a1c45ec639aa24049793c6f458406827311919301a1d3e1e77958f350479c9448a471715640490c2e2e838f824af34fcd421e9527ce621e4f9ad0f2b13e2346199a4a2a517211a614d9234cf39794334e431783aec465257990143d56054bb61679aae3e0cf45c0c54822d5995c658ef322285a06d31823cd1f54aad1f27))
(k 6 7 0x6b2029f04bac443d16ad80b1c4956e15a4ad16c7798ad15b0169a3c79880a0a9f0962b4a93da5c31d5a5ea3da71f)))))))

set_option maxHeartbeats 0 in
theorem group19 : ClosedState 218 (0x1180400000000000000000000000000, 0x200000000000000000000100087f964820000000000000000000000) :=
(br 77
(br 99
(k 8 12 0x10526482ad48abdc16a8949bfc0bda7a4a53d164cc760214f459331d13d4ca4b197fc8c2a4ad958838e8475432522e2215256c7e0a23e8b9331d0cfa1a5653cfaaf0998f83ab2498a062e1fe46ad80b4c45c90bfdee48c9ecad762464962f2780c0c2d6524a4948ea5f7b83dd02ad132b51274587f4c836ab5055a97e02252132a9256b522ead3abdc2f4a58feada6c064607d7ac7c445525abdd014495d16a931279591d98a5f011164ca4624d23296b79492b116205331d9dbde2b13)
(br 90
(k 8 11 0x11b1eeacc4c42d034b90b4862a12949963134f8949f4809fe990f327f013d879c2c7fa6b01839c57aaf27a80a0e2355d28b4d899454f885a27012857a14b2141c49a02286a5a4292d35ef1381adc47e6a1c52b2a62a5347d909012370392856e3e83852a7e4b1b0bd9aa4a27b0790c8c4f64b0313d444e254c90cf60227b0327e4b2b7f95348c7fa0e46c7324e5609eca54d9ac1e469f27a828711b495ab62aa920e94821cd60222d05549234caf662bb)
(br 94
(br 93
(k 8 12 0x10329f5320a26616f50ef1d099a8a0a3fc7f8589927e45a060211f80bcca78a9a86a72667f0b2fcc445853903a7bfc8fa360bf3f85a571d1fe80a160bb0136cc5029723e46e0a2043ce9e8b26616cf0ba29e8dcc4a79f499a192109fdae43317994581c1c4fcfe41d3e3788fc2d010513f8be0fe514fc1c90a5a7a9218ede54e4750326a515217ac1e8212a9094536a2c4fe324d6427d0a2cd52183a021172151617311219e8a7256164fd2180c769f23)
(k 8 12 0x9704ec0d0211f42e46a35386d226404ad23e168145adc44e0209ed0e429fa9e16031c2d4e8110b40ac52e5342664301132899fc1fce29d2168da26a73d890a9c539632922644e430114e126ae46c8b1e73f3f89fa6b194a68a14e833ce430b83abc27f1d045cae3a476370541de614f799068b121a28958bf197a8149323ed3d1793880abca9086a398a04549462bca30835790151c5cfa25ca32bd4e14701093a8e9ef320d1735051c0451c75164c91b3d51d53c8e16cf))
(br 93
(br 129
(k 6 8 0x11913b211ef2515a3e85d2b4992427d2333b83abc88a424c93da095128b3d92885c8511051c8e433d17f3892b192221469da889d9ec969eff)
(br 144
(k 7 12 0x11527c3fd299684bc063a950539f5250a63ca9a8e8fa8b8a83ea2ca7c7602a52464f5fe27c42d014a8f63a4748aa0e9f3e9294048b202839fe9f36a6448dfe1b41ea0c8ea55320eb074749e93d456564f60e5d45907474952163fdee8a9b54ea920e4b90723b235387aa9d5212a80c74f53fc42e3a48dff4f0cf7ac1d169d)
(k 8 11 0x8093f83bcc4c4679931d8094d7f87d83c8c3fe3e83c6c4163e2443f923074591f48c8aa46ad1231a99e6d19e9ec753247c3fe628ec6c23a6d98c2c2663b2353841cba8b05f4555136a9e6aa922a091459746d053928da7d588404da7d0da8b0b619c5346cdb2552875067965227d2a6405a641e466d4c9053fc3a9071b838d3d228b25a22b231fe71ad906995492d10e7f91d67857ac5224b491ab43ac768a8b09d8e85299eb119f0119249ca6ba7d0ce549292b52d2af5323b692d8ad1fe3523acf36a652b2b)))
(k 8 13 0xa7244f30d34fcd45789d092af25d2a2655207da296c2e8fa49d3a9124e6d45cac839020a3858b67d9a9015285368653656d342e4e26b0b7ac5c4052a81889c049d55c404dea32627f8b845e0281c9c95a071358813b2128e9e234e701035b4d0ba7c5449603032022c52e42d218aa2c3f846c95261747d58a7d5ec900de53a8caf4a8a5101939ee9d45c4c29423a7f91e7512e3fa7a75170b90857c4c13a89404f78982aa027bc4e828b1ee7f946578535ef273794d14af789c9606b7)))))
(br 83
(br 94
(k 8 14 0x11b0cf9ac2c21f315d8a19cc40a0c4c53567a8e1608b5360f2113585c644d59f1d08ea42bb97a168ba3687cc5e6af13343c91a759e57a3646d561c441d1c54cd420e8e37a6aaec6c5484ba38de153079accc8fa9e1533583a1f235dbd457a361162fcc49741c9f88347d2e83c6ca794f3088b17e622652e46c16c971898c46e6a8b83ccc07a514a8735488cc8441cfd3223b0b27f190974b69f3540c8d76ff20e234f620439add4610f072d55713)
(k 8 14 0xe6475e62944c46d52d352991aec918bb8db4c8f841ab42bd5b3d98848d0e3a27aff2a6f513da1c76361bc1bef73d44488a44968a79be3aff0889d6c28f87b37bd66653cff1322e74fa6bd646262bb296415234661629b1941499c45235dbd42f8da45850cde873a84a97c915bc75a6085bd5a6b71e621c4d8e96a22444a1c18c99a1d12ff13e17d0e47d1ba8bd4dabb9aaa47996a133404f514b87a451655c4c518a9a6855a552252c2c41d16558859b63a20f4b7a8ab52b4d6e1dcb523a7aa74268faa511934e36475e64d5191354669e6b91a7c948f5368ff96838bd53a4cd0b48c9a9e73727e14a7348cef438ea5453cee8a84110f79a36859dd0e1349d23699a1c917f95e27e4d60f1b13583ccc4885f4cc8deaa95dc845a879a2c96844d16a55688395b0b57b4d9317))
(br 93
(br 86
(k 7 12 0xf521caf15eff0af8591948dfebd31c5055e465ff031112f86f43a5e0c30b10f112321bd530f7a94a5055e21e9923a1bc7bb5ccc87c65fe1bca7a4487a9ea0bd485a94ef2b13221cf51222d44ca0d0f2b548990994b9f420dea26662875e89921c41bfc489193ebd58f1f2664194b3cd165a88da468b266798ee47d073f5e8991454ca66950be57b4c106ff4388b57aa6562c48da324a4a7c6511a2abe0707)
(k 8 13 0xa921c8ea942169ac742f4d38597e7e42d9ef511d5299eaf23a4748edccca23b0b7a888c0d128cbfc63a5e679112628c9530f17721cc669b3dea4754a1ed1918ca97f842ca9aea2c8c9a7255790b13a54a4491a0a22e1642c92d461ef510b4063aa53bcac4392b4149599e91c45ea25d33147312562657b237f87d48433e3b2b5285893af516eff18f25232294a618c519fcd37a9f42a5fe4754a994184754a530a19470b34d251a7417a87f529f4ef1f1064b8d3438bd589fe2a23d5632d069cac4a5a7217aa74a29337f8918ab99cd5eabd458a51fe57af4309ea4855f2d4c90515e15ebd85a3269d1494858a53455e929aecd4fb07))
(br 105
(k 8 11 0x13eaf13b41d5e95096c4d3e57945049c453ef511d4a88acad134591540c3dd1541c5d3ea51158b92b44d3eaf56b245794a2966607b899019aa7c2966e3de270392842d1e91106a541c27522528912952a40525296071345adc588f55095a15a913d4af15a7a88bc5450b3d5f2b419051420d70156c7467a0af58f84caa44ae024064e7aab48aabd1e15b290910af408ab4897d5b010fa14256d3603231524ad230faf7508a694fa4855a76f7ae9f55b1512a5b85b5482dd16911ea8a9f55a22a5d2dd1155a2626c7)
(br 85
(k 7 10 0x13a957a84bbd4af5e857a068363cac16e5ec2dea52c7c17b3313b1b7a88089e9f562bd13e5ba8445e164042ec2d7a5ba555f070b52951622d2a22422d23072960616e2be033113a2d4fe13b592dd162dc8f57c1d7a15b1502fa9a794b6864563217cf55ba258f13)
(k 8 12 0x2dc4792e4a501839921fe912bc1fa9457a0c8c9212764aac55f0713a0ee9156880a669183847a0e27494ab69a9144880cec7ba025152c4d6e51441d5e4ddfe13b25252b522e26b70837f82d8d74d89b1d270314a5e856c5422e568f07f2023fa455a20c41a1d531d1524f889132a92d5262630116a10f4f56c551945c4d8e2f4a52843f8f649ab42f52a10b5ea54bf07058caccf6386791785af467b1d2a3243fb1d5a8308ca2e2a2c43da4e560b195a2c89b1d920f69d44c52e024e885a2d63075ea3d5ef30ff8198e14b0322f0b5783d4af5ec2d9e0a948a06c70bd85b3d1e22e22ef55eb3cc78f8bd15a3dca395ab1276459b64615a8b2bd192a62a46445a3246ab4a944b1c40cf644891bd4912bca54aade26a3))))))

set_option maxHeartbeats 0 in
theorem group20 : ClosedState 218 (0x1080400000000000000000000000000, 0x200000000000000000000100097f964820000000000000000000000) :=
(br 122
(br 83
(br 94
(k 8 13 0x399061f53191abc41c9e8fb2357c4c1d52e2729a96344c965b9a4163338d9612c6271960aac48cd68fa325652a4ac91a668288dd4d3343cc4829ee11b3343c7d5220c255ff0b106a9c6c3f4de41d1b7fccc233213590b7b87b1fc3098c734ac8d32bb2165ba564852b12b484734719e8110f9ea43351fa27d636341854a567327d1b4149a93555c1c9f99ea7c2e661432946c9c9294a9630b0994a9630f91885a52af050aa67a2a652b789bac45c8bc7d822a44c51f348fac19191f475414d5294149eab68fc3dd613567ccc1cc839ac5c418fa52d1d35c8c4d62e91d6c94a320d723a48af8b83ed266b371329c9234d49ac5d831f858829fd0f10fae936b70f64e582af16e1d49aded5f3707b26662608c15bc7e3620485a52eb232c124643dd660ade26a3)
(br 84
(br 93
(k 8 14 0x3ac51a6f1b20a4d63687ccc4d61e8290527a8788cacb089969a1e7f90f23844a9f0b41d0e7b837cce0a2bb1b089aed347eca66a12a2553323246f729637ccc8793583cf6421337fa1c41a1687bdd051192a699c6dfe828918791e564cd0f1467bb253548e2f311318da0e1129f1ec8d20eb593e0a2431b26ab5cac87c8dee12d47522468d24db4c2760e1a75d4ce36631cc12b9191ce67b4a8c9131306375323683883914e63fd1741507334397108a46a1d29484609d63066625a752531191c5d471f)
(k 7 13 0x475234d52b9ebac4151151d0623f054f885a7b312851f8e8a6a0c9f9a8a8a7a98a3e472848290e83088a7a47899112744ecf60a9f20a8891d508958f9d656d321628c4f4f795a3d1f11e8fc4443c1c15b294f51f1369b241d5059f92909bd36bb1b0ea91c854641c94c2c50a522860e7b885cc51f82cfca582fddd138dc85a64a494cc4c193169c14b12533503f66228d42759e9132274f94c85d6b7))
(br 139
(k 7 11 0x57896a05470b2164d4465174d3e88912a9127dfaeb045ac439a559e1cc1d102eb12a408814cabd4626a8916289c6411336a26229f55b045894628d02c9252609123dd922a72b48c88c14465234cc853e294eb29f231234c89b64de427e66324e659e46519f4a8a16246990f71ce16c9b09234d8a348e6b3110ba9946466661fa9926a7eca51991885b0451d2cf764c7d2abb)
(k 8 12 0xab3ac465d640489073ba8a09ccea9969b04358da44d160fb712969ad7c1d4db1f60b2442d4b998879ee462bda60c14cbf4d3192326633526cd6232649327307b305924c98c4d4be57b4cfa0894e9354c6a6630f6529196087b96c30a9532731073987b94c8c48ca5266c9838891ce36d38faec649112228caac247014a91d7b85090c47a162611e43911b49b49982b4d8214546b24369fe991fe648aea64d73d13647da6f70d34cc146986d245360c669a2441e46993263e955d823a4eb06ce952c43916b46d298f962292c11824aaee7a1a64a646bb7ba24398738d830d64afcf6661ee4aca64621cf769b266a9f12d3f5d62ac91a8c349022ad4a2949f50b4c9e8b113ea194bad6e1d6254d29d0c227b1b1fb337f94b0da9b9186b1d66f11b8cbfc3f9a627633234fa657721))))
(br 77
(br 139
(k 8 12 0x1192873512b9193a232814d61620f1324f238089748deeaf0549d4b227cfa163490fa8120e7385a02c92c6445521192ae02a5152898994b1168f2bcf708faa502649d43de8623a80a96267f14a244a5205528985b1c3e9d6295560ba52a6a2452a5249fc65030b0fd5552227e3e2750595bad622525091958cd44ca328107ed8d228ea3e95bad7acf0fe679214dc7bcad6720e41c67a0e567d20a7b84ac1ce651cc482a427b86f4ace619e37bad471fb193f146eb0759cd3e5796b67cac4c6d66494a95c7ea62973531c528e644aa4544a61327f3c93a57a54948a598bdc5784d5634552d9f2b2425e8156d290cfcfe12a9757c6e860ce7d0cfa59323ec1c9592d18d650fda0a932983d9c80a33310f24c97a4444c97acf579019fd0c51ace7b8992f496a52a9a5c7e46bb)
(br 146
(k 7 11 0x12eb12469957891515fe48c55ecf0767aec5b91914c46d2b7fa64a99a68b5dc840b189b24cf579a62c441e37212be48c82a0e59b388d9ee9334c488db7920f673ecad769f07d54dfe22d057585294c7fabc2571d287117bab5a61123ec7c52bde26c7)
(br 160
(k 8 12 0x3fc4f60f2120f112862f4de1b4cf27cbd4cc7c88895a3e9f2f60eeb1eea1880bdca1bfe3a2ee220995dc860e0674faecc70de20e809bd32bd8fb4c131838ff2bccf3e8af4c92920e8b2664295059588de23e6741cfa12b1d41d214ca7d764fc488fa50ca34c8a31f44a9469969c7c485321ad2912a9969c1d7b230b13dd16162af64880891c0523390916992957858abcfa5920248dee69a657a3dc449f58f13)
(br 76
(k 8 11 0xaf95b2450d3185a3e2622d9367a3f4911017b9b48f9ee1967aa90fd989573f67a5653d9690b19f19a2a56561fe91abccf0ff41e7a4ac829be3ea92464f65648e0e8b0d37f8406633741e469f90aec217239592b80848e26759bd6254d2b3dda60bf3141c17e62759bc2029e9453e47cfd0db0137c8d7648c8fc0448da70742d9ebd0af648989b51d1629e891d6c91cdc36c053e54d3d24683a16cf4acac1666e48d014f86d1951620a9320eff1014f60f234ac8576246f727b011fe1fcb191c2c9e8569b4509166b80b4c17e628391b1d71f37890947014f646bb13f5664634e3e34e0e0bf2385b3d7b5d)
(k 7 11 0x203231762ee0b1b095518af28e360d254af6470b21642d92638f7698af2362eea599e46ff23685a233f5d9054442991f0b67cac6790b5b92134c2a489113314a9793cc8d770709ea3d52405a6404f72f56e4b4a52258f13)))))
(br 86
(br 93
(k 8 13 0x1fe8291c2c616465237faf4c706f1fd621bd1182c5c579312c52a1e44c8f3052c57a23519639110f737d0c829177bcc552216889434450b37d3c8592317a7da7a8292cfc46939859520da4aa24439e4a926953162254f254d0ea30f3bcac4c92921c8ca962e0a5a8a5b3315199cc4eb14328cfa770fa5666675a0d8e45c34d33313ac2449980c8c25c7da0a2e7704751987a66b22660a835e86f1534c8f78ba0d531f2664c5164c841c2c48cc62c51f41a562e0ff48d333122e8d8839f87f17e67295e843cac4385f2c90521e628b45d5307)
(k 8 12 0x75aa451c5c4983794a952bc47e02226269f95b4cb71061d5d65b81e52e7d129465628b5588b26244e667f12e123249ac44e66a1948818c84acfc6b4cc048fa0a13e1bd2f2b8e93317e52f769af42942be2f4347d4610195a22f72570b15b3593f3d93f0f61ee969d9864a1d49fc0480a24fb1f698aea732f52c47e22b114347c2dd627c27cfa8b03ba04faa313e14cbe0be8b2967da396eab10b7f81bd1e5f2327d6995d2dd574d11a5750b08947ceda60f301079298fa17d168955a9454a2e11749d3347a2e1612745c4445d2f99c652d58bae26c7))
(br 99
(k 7 11 0x671471f19e4cc52e8717809268f0c14450b9b899c2e5613980af4286bd2ae020bd2ae8701999f4296b73587d44557258fb4c45c7ea0e6e2c5179587d4942049f91b1141c5e3eeb16e54892dacae9531d558a9093559f48da692522c22d7b2b08b809ee85a8c4462e0ba894588c92cfaab12a2e8fa9360822c877b912d3099a431d80912ab5287d45c93047cceba4762f0b10b45929464fa5eac5d713)
(k 8 13 0x2752aab12b4788cc5d2141bac22c9f9a82bc8ca7dd6cf0973093e54b4c7e952ab9593128c478a375b3c2762633c67a329d9585d4f89d44552ab8bb047b91990adc49c8f22e8310b41bad9e28c21d833326b171530834ecce0e2321e68e7f2c6268b55880c1c4fd2b34a0c19f5341a8c41a7c8c80bf2b4b9ae022ac8fa5dee23e9728d0b41d9e25701106a30feab27e667d13e4050b958ab838eb41c4fcae268b07d23e9724627e667f8089f25dee06b3ec8c91c2d0767a65a6bd)))))
(br 128
(br 83
(br 137
(k 7 9 0x4cd5723d92d311919223cfad360a545349b262a5c2cd36484e9a6951464d91541d2252a2d6f210ad14a48d0740abd924648ea54ab1da22cfad360c5c22cd24d8464fac155840a2e106567b098a06164f6328b0633d88b8c87b2aea5b0616a317b9093145a5622c7b4554617c82a2a8146a6d5ebd)
(br 127
(k 7 13 0x274a6a0e8b146bd14b182a35eabc0a29f266422329514653e5e83935166929c89528e32812a228e32995e84e916585079fa54133234a946bd8580b764a553a14d3741d1721083decd247e726088fd4490c2d32bd9991926a8ca7c4ccd641d0e26b2f2470740982bd071234a604da66472f24707319534f4306c24896cc939a5656bb)
(br 142
(k 8 13 0x13e0af4acad1760897a2e26e861169595abd7af3067a8c2bd9321458b709357a2ec14a8408a8a0532af5ec2c51a32a192f2f460a8e3e28c8b27e6091657a542333f40a6abd15e4585f27aafa1c86162f444916369194aa945a5128ca047ba333509eabe8721798136959faf42869b5e9921949b4cc86463dd3350c1366990a2c8fa469f1234c87126c9ea651940af41ec7e8c6359893f45d1f998732bc52b06862f6469595aec274ad648c916e64c85162dc64a6c52d378b8c132656874f8c90c9858c991c841bd823049b64c5c40932132776083bb049b64cad2ad3)
(k 8 11 0x52a0f43091a1867a45361f5470b22a1f483d0d76f311564b4cb18a325683c86160fa5694b83a571779a2c42dfa28cfd256f360825da61034379c5c1cd4b2b5da5425556799213dc79a428b1129f1da22dfa955d869a16c907bb251a244f356aec4d50b6490b1eef38ba2c3f5e63cc915da54a780e68121cac3592b235d8a3051d8ca3d2d02692569979af55e2468faec254f79188fa46bb95a7c5a891a7d321945ba54ed0995d95e7d64c8440889529212464aa34a34c8895a8f315e2bda7211a6a364c5c1b5235d90b51851abcb210ca321679a46af4caf53731))))
(br 99
(br 77
(k 7 12 0x20c8b9179b8488f27b1b63e27f1f2967bc5e8623a75156409ae56d311793864a5c938f795a5ea58ec0c1db3da18a6cf60645c57cdc76c7d470b0bb1d54626464933311da4cc7d2a4a49ea65ee42c4aa64750774cc75273cc8c5a8da2974d476460da998a84932422d931503c8fd16a5358991165a9325f1274c9b445cf222b534ca94ff13)
(k 8 12 0x29e4c64e8b09fc2e3abb07152aacd31a64395e05e9f5fe57c6457b4e5683057a870b5187b4aca1a17312864ae3222d434de171d28611c3c95411c551fa2e57277985f25727216a1a56af69a3c7695616e858775290b43c74ff5d90b2927b2524c90b1edfe4ad492253116f3f93a45a71f14b0892851e18cff99c2d4648d1507fa25464f91e7d0a3858d6916983f8ba890ba87115224d634cbe911ee1ac7f5351d3ca95561449128442d46145274e5a67d2331511e26f1522f1942c456bad33ea2495ad68b95651864c5c7fccc999e729139249323fd135d8596e2246b17f479fe9169cc48ca165ba951713))
(br 94
(k 7 12 0x3fd1f11f4b8a14f6469b1a650a7b1311323f1d4885d9a74f2dc69a7b234d87d0de6b5781a6579ae26828f760c2398e3a911cca4519760fe45d46d38990e0dabb15369a8c8b45d3657c6420e7f0fe7b7988191740e4e6b4d842cd69114d11ea98a6819ad22247071ec6d3fa6c4a824cac7f20a9135abda648c247574dcc44195e2ae9b9ec7443a7a9885e6469b47ea643d3395bfd7699)
(k 8 13 0x1bc8fa5c85a3e7f8773fd22287250793bc754a22c792c2994d87912383a655ebb0ab9ac3693657b4d929f04ade628b4989a2c20de644ca317d3681025481379ac25d471f1fd3614653d2335a055ed3648812644952a1dd0222b3321f432988907f8fa05464544aa6662a510e4a897a6f6928d0620491232a53b84ca548ca05371d2464c4529ad2a20c9b40abd771707d09b35a2ca28fa48e3a811134d95ed36489b465670da3de8a7d0f2979ef43087294d62952a1366b1f50225481a2abc2bcc29e9434bcee0afa79f497a7b434dc7576284b0a3c2c66e838475128f89a445091ea509f2054247a6d6f03))))
(br 93
(br 152
(k 7 9 0x9edac3fd0f4f1368b1fe3fd2a44a9c27a5f49ad4458a72c843a2d52252912a4206ca2569e999faf44a4b22bd324a6463fd12133235e92310e48d5e8b246a7049c168a97ad5532b13634e3e264ed1db2957943256d322a52a86f39784da060b17)
(k 8 13 0x24a496922c633170358fab18cc0c45e321230350c8e0c67f22c488914a8f29b2c88cc0c48e528caf4fa45d2b40cd61752325a8a94334d239494f4fe32bd141496524644d9e43b65291a667a24a991da5c4f33cd241e4bb2997c0c8c8813e83cd2d2f29cb248cd7171da1a92b2f8289748ca5647aa92329ced22317a1aa68aaf222968ed11181a24446568faa67a085a24a78bcb43f8859f57a54c548b92f8191f54c46922a3170899e84dd465f039293326d1f03ecf6224f4b19dc0c528f31f65e2548158c5e32eb25a46435915464fa53d257a26d0b14996af427aa78faa656ff))
(k 8 13 0xf32263e91398a6d03089a4c81bb5369f25a13687c4e5224c75d0caa4a44994f2bac87f98aa41e4fe292eb4b8515498ca2a48e52455e675a9c595233f8752467f54845c549ea2a8b9fca7a486b3cc22e9babc4e3294c2d5ebd08ca4d4b7581ad16eb09b1d67f45c2ca75e8953b43b54b3b07b23d265292511e558a149ca5222bc934dc4c2f83cd7c448c928b493cc95da46562eb81adc232a775858c4e06294eb13675913262af3ae56a912e4d8af8989598c5d03648524f24cbacaf08b9ad329b0fa08bc4cfb194a457a64ff0b099758eb5583f9d74d03fcfb154a4ff374dac57ad3))))

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (startR, startB) :=
(br 89
(br 137
(br 87
group0
group1)
(br 122
(br 133
group2
group3)
(br 117
group4
(br 107
group5
(br 87
group6
(br 127
group7
group8))))))
(br 101
(br 84
group9
(br 99
group10
group11))
(br 107
(br 93
group12
group13)
(br 119
group14
(br 95
group15
(br 98
(br 137
group16
(br 83
group17
group18))
(br 116
group19
group20)))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 :=
  fun r h108 hp hmid e0 e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 120] [102, 104, 132] (by decide)
      OMA.W315FirstRed.red_start OMA.W315FirstRed.blue_start
      OMA.W315FirstRed.closed r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e0
        · exact e1
        · exact e3) h3 h15

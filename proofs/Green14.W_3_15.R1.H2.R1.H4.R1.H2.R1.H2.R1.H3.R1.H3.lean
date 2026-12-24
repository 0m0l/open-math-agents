import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H3 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →     r (Fin.ofNat 217 103) = false →     r (Fin.ofNat 217 101) = false →     r (Fin.ofNat 217 107) = true →     r (Fin.ofNat 217 97) = false →     r (Fin.ofNat 217 115) = false →     r (Fin.ofNat 217 106) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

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

def startR : Nat := 0x40c00000000000000000000000000
def startB : Nat := 0x20000000000000000000000000bf0a2000000000000000000000000

lemma red_start : ∀ x : Fin 218, Bit startR x.val → x.val = 114 ∨ x.val ∈ ([107, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blue_start : ∀ x : Fin 218, Bit startB x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 101, 97, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem group0 : ClosedState 218 (0x2000040c00002000000000000000000000, 0x20000000000000000000000000bf0a2000000000000000000000000) :=
(br 104
(br 87
(br 145
(k 7 12 0xa13ea6c2952f2e8591a4a935a0a1de868ba7558a3c958633586b5494a58a4c1d6998f4809deb541a741d51e0e6b911ebb3d86b3ea6441a0a20c9e24292bbced2e8ef1deb935a442ecc7809291531187888c064e3b5114a65a2e44f1cd2720295aee4209e32c047591e5bbbe7251c4ec4c4ec061295)
(k 7 14 0x90a5705226848a3c4e73370379da6d4c9232d1193a8bb0ef4a9d4264f6b14cc2aaba77d0cc6253371f44a9dc5c9227b0ea8b8989d0aa3a962b913abb41877a0c2a57274c6526eb1d24ed2712624e939592fa1c860a0fa9d0a9274ba3589d74cce320b11acda992441dc83239492e8e69596c1c58835a4d525093a20ab948c54419130ef1acfa9363841a756aa5))
(br 135
(k 7 11 0xb30892ecd444a94b70a52e4b74582a6d2a53ac4ec56861731920aaec05667716e2ccc790843accc78ca847d87390873454c727aa922aa78ccb42baa52b56654c4a8b32e9133b11a4a89544d0d8e1d4a72c430a4e39a256a0ef44ad44dcb176acd5311)
(br 99
(br 119
(k 7 10 0x1cc918e69d92350d2c44646a5c6c3c8a50f6961ec539264751144d0ce72d1119188228489cb5375349bbac444f7238e83dd2444a844be46933ece44888b2452f898a50a189962892468644d2b13a488db2f50d2715)
(k 7 12 0x932444890d48d2d24f3d24b4b1c8912a9e42aa1c3b90e1e4969cd121a52d49ac41c8aec1e5a08f2320f2d39a543b8de5247515a4ac9537466122930713a1e54224d32b31119b85596a25fa0e49194a4f091378a59be9293446032f))
(br 93
(k 7 13 0x9d286ab891d5e4e932464591311132225fb2d01b5f757498eb88d3c49e0e758418c695236462de76117418fd459a41235a93d1a3ad234a9de5a22c75a3491a56222e48a86d3f512759bc25431ace95d546591856ba63228efd9687d0c2b9293098297d272f107b793348c5bd727717299a4611a5d48d0669968eb07996ccc22cd28305f1f90723889270ec255d6254da7720e908b67e88d36cad268f)
(br 117
(k 7 10 0x33cdd2d4583a4794ec669e6f12d448ea5493b2f23229493a547996831a3d2f3bc3be5a3ca4d220ed919dc778ef8ca4d52b908cbbc0df4b48cea44d24ee3bc839de892c65a24a77c8c44d1258cb622b5)
(k 7 9 0x7eacefe4b60e41e9e6f152508b509d41ace5e0915c94f25a895abbce71b0a52cc24d725f979111a4a1478b54042973b446032f0a54184865b435c8a92256aef8d8a54547eacc5f12d24d72227075a91141c97bf5666f23e4e8b))))))
(br 80
(br 99
(br 140
(k 6 10 0x6f45cef21c2b5f21f60221e5341df643d2f8b9e47d9550ef139a87d9de460f2899defb45d2537a7414a44c824e59a853790f3bc599f32f39a9c4bd0f9990f51c97bbe4a93)
(k 7 12 0x92bdcef10f7d8894e51706f49c152313a48ceaaf89891bdc8726e0df079195b2f246af92be4aaa1e0e75553a661bc7b8cd919e448cad9795ef992c4497a1e3b93643c4461e6721f434bdf25293310fa1a5e0cf0f4991b4bcdf3d24a7726e4649d0f247431df1b22f2f4492f24eaf4160f01))
(br 102
(k 7 11 0x2ae939190b196c1dd649492c45ee4550724eeb1d61d68593ac476853a225eeaf1975ace9e6f1f68090193848e67018d91512392c45ee48491c451975cbc8aa423b6221cd4f2461f49124cce594e6167593a4c73d808b33ad4f22a3b566738cc3c4542c51392c45ee0deb1809234951148431b124cca545523a3c65daaf)
(br 92
(k 7 11 0x9086f0de5b13df2f71179ea4a7487529c31a4e42eb0c65e830be5017e901769cc8e892bac9392d879cc92bddf20e70f1daeb8caa43ac829d3073e4de266f95281ccd43ea954e0fa39ccc21cca4c9bc75bbc37873a1905978a70f49839c04438f31976a2c134de91890a6b174b490c75620de4d1f44b646f90fb0122653e0b193a83e8fc91c043ac65daaf)
(br 94
(k 7 11 0x3a45ba46f9a28b734cbc495ee495d6ef0eb2349326723749457c873456330f12392843926b724b237c90f8c92588aa406717e5e87a4c3dd27a4a43237c83a8c3250f27d8890f21e939ce029125e1d2511ee4bdd2399a8e93429ac3d262662249f2f23c9ac3e228b)
(k 7 10 0x10649a462663148cb70f29224df274bac768b2732021cc3bce7198d81be5e5251d77ba41cf1f19758f90ae99a3ae92aa1ccf31987a743be4a10f43d65da3ad0f7c91b21e759e63210e378f29d0f27506f45ddf0f74aa49187d399110d30120b193a841a55daaf)))))
(br 88
(br 87
(k 7 10 0x1114a45a80fd0647bde5a590b2499222d50933536212bd47c0423d0a1328f5dba4768654f5d683890a02993b480c264624c398733bc8c80c1d8e950de39839c15264064640507998a392ef74064a25b0723c4b523358b853cca48cef010caeb848264913287b36c05dab9)
(br 136
(k 7 11 0x434576026f0ad89c248092a7788f5d99aed0a3bdcc73284bab4f32511e23c479ed12b5044ba4ad7b8ad3b44bc059a25454a3d76254893dd014bc1e5da5abbd8f37083c343c9532521a5664b2f1768f7b9db2d19aaa83dc8c4792e792564a25c89215d224aa2b36030f)
(br 128
(k 7 9 0x48d2706f91a132f112ef1d259d0a1a42fc24eebb11b1da49c3d2e1f69724c498730f66849cbd773b048cf444d543a272890e6911c90726693bec93cdc0e69b0f9a8fb10944c3d2620c48a242ee665f3bc25e9aae894a256b0f125a597687a3e46bd)
(br 116
(k 6 8 0x831cc86a14474a74250a12a7729ea8a16929720a4cd0a41447a148496a77a4a76bb10a2e842cde6a42442c3d2615144ad477c949791e8785f75c2646bd)
(k 7 12 0x14f434868c72460aa74941cc87a5d725dbec7d90d176638eefb9687d9dc47a1a7dcb4ba14f0d43cef12e5dbed275925a5ca93351492e64a14fa49be0a3ecef86c8c4b6c21dc9308f75cb4b22f4133257bcb4264916397749569554bc393bc4c9dabb4a94f25b07037bac214de6d488a74952ef707710aa74bbbd7321092a5d723ad0a4957a1da4bd8e9512b4b976769d6b90f275ab69309)))))
(br 128
(br 68
(k 7 12 0x84cbc48c9c46c5f3bc8da0b0f45876c6c7d9db0f4bcec7792f9385d44451e665f0c68f4591948c244b513591bec7ec265f271df1b4b9332d52909194a32934449190f3587af4111a19118dd3cde2227da12770bd7d8bd8497ca48b5889bc5296a2967648d7a4ce224f978889267ca351ebb12349e92888bd4461e26f2948c91ce487a6f1b7787524c2785a93e92bd44517126464934d41066b235ec265ec7)
(br 92
(k 7 11 0x11984cbc53dd2bb14e41d232705f3bc5ac3d1614b2f5d85dd0c7694eb325e83a4d2f3b039c3c8f4586d4b88791e8b0d649a5d0a4a4359449e94f94c1522bd087d55054c9221ac05e6b9ecdc24e9f0510a4cc65f250ca1a4d2e465058385ac9c9b93d97a0f7b097a64d61952a7709ed0e1e53ceda5bbe46af)
(k 7 10 0xef0f066c4452cee1eb713a4cd4a4456abb06f428749f42fa548f49846a3c18e4682a555e29c2f92a0f27d7787524d0997d24415361952aaf63a6424c39c9c42a231b052d3e230f246574c24289393abd6e107545261ec839ad5e7d08b57a229510a46dde9b6390f226af26c8f09784829a4c469263bcaf35c8e521ac35a3453d27057c9f57a91)))
(br 136
(br 84
(k 7 10 0x24a7516e23d761d47bb34cb0d19a8d8a2af489c1e661ef2509b92a933391832a328323e6e334a1ac28ca0c5ea3e1ee929e97a1e1ee76c955e42475a0e1bd09919d487bb56e12b83cb40e9759de13235da5430a3205f4596a84cbc869bc458ee37a3d7689)
(k 7 10 0x7b88b495094baf42b68acd2662546f11e7d91a6ebb0ea1d683a3d76b512f56896c648cab5761f5090fb195e87321e2f91e8b2368490f30a5c84899d14f29b9338c9095aaedd2890449cc91d255a2f64a1d7250b73b65689ab6124cd2315b0f335d291))
(br 72
(br 116
(k 6 9 0x3288bcf60a1f45d5792527a2fbac97129328f30f21e8aa130549ae4998ea1deeb0bacf5d67cc3d261293ea4d5eb7)
(br 132
(k 6 8 0x7d8fb227495eab445a0a55caf415219589791eeb2be26b9172a489b524f95786b1d72144c930f2b92b57b25)
(br 124
(k 6 10 0x9331c9505f4998e24d7aad13387a428387da67235e841e5b5112a82d24196a355428fb41495a66293277dcbc484fd95c3d2612da8cac9691782c1d5eb90a7b02af9b8a724caf5b98e17256c8d7b25)
(k 7 10 0x2d53312554646bd105a485f0fd95c3c660eb2d196a2930ba23e461bcb71dea8c8cea4ac7e99526af22a48d2e51c4bd07579bd23308eb2a2855394b334852f45a90d82abcea0fd57c1c5f1fa82a5c2f8de494ef5ba5e83bad2721))))
(br 144
(br 92
(br 48
(k 7 10 0x126eb126730f796ad448e9e9d95746505498ad23c8ba4b2f96aec5e93b1de938c88316f3b2f43e4eba7a4e0a3dd5b2cc4299aeb24a82be447c1e5a8b14e177432ce7629d7a21452ad47b9f325968a1c7414e5e9924b0749a5c24665213050d645c6526465054b4972324590799a12934292319486c152d4a889c1d351f2839bc75a0e9319a86c8d32af)
(k 7 11 0x2544c91eb509519a993aabc10a4a8e68e10a993789506f42a664617c4c9bd4abb24a25a1e4c74310931c8d760da59a154e972665a8bd0b34ba154e25ca4d3c2147231cbc1f5324aabc8f5d82ccd2972ec32a0a8cabca707d4b86b4292b39a642b57657ccc466a22ab2b94c252631))
(k 6 11 0x2769d1094961e930a51069d2b6324cd0953e46bb04ec8e5e24e1e2dd1ebd22644d5a929350ed2b576eb8c883a54113b9c8d254a95abb1253e95ac77c8214af0ad30a4e321bc4a8c29391aedd299))
(br 92
(k 7 13 0x7e9bc9190932d5466c644a61e4a64624a94a870f1d27b99b23aa85d92e871d6cd8c89987b23466ca93086ca6aa5a8971165d92e87336333b1fa1fb7d328f9aaaf44545d92f0743875cbd9a554ab8ee55d5b0d1f7199495727b072aa8c837aa4979ec3c4a9ee8f22e465f72f7ccb424d237b886bad15748eb84937135aaa5b2b7c92d3a60e11e3ebb44c8937cb3632af)
(k 6 9 0xa531cbd06b2ed4b190cd4aa32232932be1299112848898caa4335262742dd5e8d4191e4252a119838937584aa4e46bb4c84aa4c4990991af512e9)))))))))

set_option maxHeartbeats 0 in
theorem group1 : ClosedState 218 (0x2000040c00020100000000000000000000, 0x20000000000000000000000000bf0a2002000000000000000000000) :=
(br 135
(br 140
(k 7 14 0x52a0c539da991da0b576994499a42d5da639847a4f49ec048910880c844066b3d07b593b4c6688d131c3b69681ad54a871266896ee914e768ed1ec931e899a4c4222492a670129e49985468733dbb4c6236ed1da8910f4f52b3422cde21c7b2245e9d62219a7f529434bc92a5cef4994f23a56aa499a756e79)
(br 116
(k 7 11 0x3445ca4d232dc48d1b9991baec044dd7a66c4468903334b922c9ba9e9a2e67b1527a1ff3da796a68c84998b751511045a7913599b8998eeff9ec743c8564ff370b721d0c8194c3fe8677a784bbfe5617a631e67a2b22ac0da325)
(br 128
(k 6 9 0x26634d6499ae43996a99246ae9daf92be1d4391327b3c8ed4945c8f3332648621c797c94c41a421dab121e6a44525c28872375d1323cc945896e66bb67a770b19a88dd74ed12f9393b8dcce7a89)
(k 7 9 0x1e497ab3551da58a6a8fb442ab5923a953355212658d54f32513276a3e2b453e6b55778d11e43cae41ccaba5dfe76a664b2110514f333b67a12ebdaa821ce6a712eed5c8aac8449d4eb694f3b57252cf63ef9))))
(br 140
(br 118
(k 6 9 0x132d1133a3933209473bc415cc4c5a8d14583fab5d6116b98d92e8714a11b4f097758ef99d7cc61fc758fe6323631a947792e931ee761fceb236631164cc893fa950ecd)
(br 63
(br 153
(k 6 9 0xbd28e778f93bca520c4c18ea5318b70f49d3a9655e9e43192653c9d5b9235957ae91deaf9650d15291e6e3bc7d14a45a34ad37a1c48cc610723a950e29e919852618c53e0e29f0730a1cdecd)
(k 7 11 0x13980b3431ba483849c96de24c87abb1c3454a2950e10519ed73750cde53d2653d6eeb0778ef9dd650e40429676ef908bd748d147d4f82c6c334c24dc4990eb926e3caf51619b4f0bd749232b59b5507baf9232f5de2f69e799287b0f6bd5a8e9159a4a4a5666e87415a303))
(br 87
(k 5 7 0xde7d1063ea948286f66a34668ef416967b125206d13da742d437bac7790626206b53ae0a75)
(br 99
(k 6 9 0x66a0b3741c44ca77c89eb36026892329c9d92cbc8296a68c7c568a522e664e87d2948d538cd55c1e6be92cbd26ef)
(br 117
(k 6 9 0x111224978d129c89888a752a1c3c93a53adc16f3b11641ccdde55c4e99a671729797899344a78fa4c3894e498b5474a53e88b4693310e82a9c82a4d9a0f2754153a6f)
(k 7 11 0xaa404bf2f0b97ca026f043b365eef13316b1f8084eaf4a2a42cd77897c042485bd3c99908875abbce60a59dbbd171b0cd53cde2ddde334a7a2c8f8459e4a577a24278bd3c9a29d24843c7c3e9a26f5ac0c48d253ca365547798d6a97))))))
(br 130
(k 7 13 0x49d2d1b043ad63f03123a28c748e9629c97d74458aeb054f712bb599384f64ea74ae2a29e5af90a746d1516f1d7586f24ea723693b44fe46d275aba429c57d742beb2b593c041e513a38669fc9d3791d44d26304b11de932035d4c82bcde5bc9cfd1deeb1f280b1d4e07f5c85b9fd4ee9a78e907b3ec056b392565a9592dcad1fa3ad63490b9aca465bd569e2dda321)
(br 145
(br 144
(k 6 10 0x7327b330d11a339588f6511de8096a689db4d06309d379e6665a9da3b4e9689d41fe660c67f5aaf439893638689d55e1e52e99)
(k 7 11 0x1013e53a670ce334894d9cc41abc4e849af4991012f53b1b3382c5373339866ccc80a755e4907393911404f227501445d2b526692915689de49426e675f27a7512a998084c9e5f2c711349481d7cbd888ed27a7518e93a0699d7c66a26bd808bd2be9518e93c4df220244501afb34234bd66984af8ea5ea3614d3d26e672507b5ead5d27f))
(br 150
(br 124
(k 6 9 0x4f452ce72520e29ced8f86398c7690730d564a8703f92f6b24e306bf1f9e8fd486561da5792e304fe470ed5c9ce0e9513d18e754c92b9984d2f44ecbd9e9fc304c7238c7399d64a79)
(br 144
(k 7 11 0x929de57d2ccd099b34fe52c85335162655e3ac7f18dec4c93d999da215a36507f8d899578ed15e61a5ad457cca132b97e86f1d4a777925162c727a2c6de66ccdfe52499769cc21d6a3bc4c8b11d636ff929da97)
(k 6 12 0x4548a91d818557e8af768264aafd9cb44998ed0792256a2254ec728abdaa8b144c3dabc20e0f2f6884b8d13fdeca39ccb504b95a871d6f63996a2f4588eb7b0ea732d6d279081b34fe5aaa64b11)))
(br 155
(br 136
(k 6 10 0x7b1d455d6a29e7f2d64b031163e4b55692f270efaca5e7499a53cb59d94f5ec6c3a8b13183f672b543b1c6388ba788b7f91510e5c474d7cdf4746cad3f95f33)
(br 156
(k 7 12 0x183333449996a1f4cd63c04809a2fd1a274c743acc77c84592e63a260220299226f97ea9c3d90157ca21ed7a9d1a24cc44b1e02b10659e9a24f5f257c8da243350e5ea6e021f22950a5ca1c89af45298d1b4962a2bb137e8379fee93463a7f)
(k 7 11 0x1f41be968da4f1d07f2bcff89c543f903299a240c6699481b46b25ec58666ef3ae3a0fe75172a4a4a45bbe2ae9226818e9939333a47912b7487f4389d1fcf2c891c2dc3c9bdd640d6910f593a4ff4f928af16eeb13d15b27899d27f13d104de43b1e2af905ac9536494112f93795f2746e7b01)))
(k 5 8 0x2067eb44e91d21d4f24bd1f43c041ec875384f60277d1d593a9db21)))))))

set_option maxHeartbeats 0 in
theorem group2 : ClosedState 218 (0x2000040c00020000000000000000000000, 0x20000000000000000000000000bf0a2002100000000000000000000) :=
(br 90
(br 104
(br 67
(k 6 9 0x8ca5b5726e4054ac71372965e1bc84cde3eeb25a4b454cdc7e26cd333069978eb2fa8089b29dd66f2963f4b07f3d82347f575486f55c3f9ed4b0308d2668ea2d5207f3dc0d4b0f)
(k 7 12 0x3a4389031ccea075819e4fe0ff0344a6c3b8e91855e1e41d612e981a7420c3f49e7f9dc104ee9d222a7978ad0ee9d04142622a789884c444a4a49d4de4249d3fc0dd20df1f29e0a8d08922cde404c64752118e9a0832b8c631cf64f116af0c67f9d90d4f48fa1e2247f74c0e52a5))
(br 128
(k 7 13 0x9b274bd13a4d9e45e92e234791fd36c103d9dc3b87f81a1d4a4bae48287b4e87fa1d2e5289b10e970e94d887a1d2e3f8888da4621e963b61ea53b83a9e4e912e2ed4a87818828875392e7d0973fd0f9ac257a8910e0d76d4257a20e6f2345c8e90c26b2c8e27b57903081c8cf62955b4152393a0eaf0ed2946fa5a0b1f12e579052964f10f576397b2f3fc5b49aa4355b993b4be321fab99ec3cee99)
(k 7 11 0x7783bbb65e29c1dddb2f54c641ff1f43a0b091493b95e465055eba44bd290ee77a52875c8af2f5d26111f4d6323b55a0f24c83992f0f7faf5d22949715e3fd76995cc842948494a4495a879784495a6f13756a1e260711e48952c343dab426d125147984af5d31117a10f1120a1ce32bd4487927a40e32894d8872328d17a2f60a17a6310f81ca44a607194450e894b857ae48693d4365210f038ca2532c1)))
(br 75
(br 88
(br 150
(k 5 8 0x4a52111b7fa9c5c9322658e1e4b92a2991531138a0725222ed)
(k 7 11 0x52c4a526612521d529389bc484de0bbabd7cc6ed29a9497a1d4bda3c244950151c5c9dcda42501638ad203572f642991d290a023a490cf474bfd015383b913017685157ae908617a511e4ef018497d29694863be99555077809e43ba07270b9328ad8fa06336227192c3c5adde48c90a1e932388fa066f05537a3e87a4e960858f9bc2e4e9428eb23e47ea74b44a4d4e47c43d2f5eba61305))
(br 76
(br 144
(k 7 11 0x25b2f0ca42cd4428f984c8c5dbb42f57610a96aedda870e95790982a4696821dda854b58e1f58210a3eaec4d50aa75c9bc5ea764341e4eb49212bd918b996bfc2131931ce25c83cc8c438bd3cc645ca1238c14fa494bd56919176e910eb90f22ed0d439c4ca93)
(k 7 11 0xf911997ae431e3244876c64fd25f0f5ca1c08dabc0cda494b987849bae32e90bb232931da4989f4b43a0a09343632bb7486f1268717296887a12938ccbc2527d5cc16c27118e25afd17286c16521fa3eae5f22b240d270f8cb042f5d24391a3c8e927a799186389eaf61f5d8283c90f2516d3c90f093b63301))
(br 96
(k 6 9 0x24c80c142e5268785ea1c38a4e321267f4849ec3c40d0e5ad0349c64fb4f0c617244cb444c143ea031949a9c1f294c65261d4875492a12a7f126c720294a3257c3d1b25)
(br 92
(k 7 11 0x112631d212987cbc76a12465f2cd1295392b84c144659a74d44e2212891e602414414e2a70ca8c90595c2424a5d87894c26461a50940429a0e71829f6429312f87a0642515428854b43b4a997c3c96892cbe1e71a89250bd8cc26022326121e7d12b250fe49a0a8cc264287)
(k 7 9 0x15a8c8ada89c45ec44424cd4e88b19a4650f095ec04232714e8af444870e256a4d9a4252508ec3d1643e13111264654e21f1140612895eba43492d1d7190ef3acf98cd852649c7f3ac8c8ed92c3e22a9)))))
(br 130
(br 104
(k 7 13 0x21458a6c1fd7256836a14c758a4c6390d909d256490a5a0eb6f63a9621637497e9434b474c8e1e15b37526069910a25ebb40d263f50f4ca0c5884dc9e2f873470ee8f8be87c8c0fa8540d763a9bd3231c48576639bc589fd26790379a4fd31c96c3d321fd5a8d)
(br 76
(k 7 11 0x15f01232809014690f41b0446582808808658cb047221a13e5e77d2c2158f370f6393cd1c87887a0d824bd760f6851dc60a358e3050157c8c2068799d825d94b2ed0f18eef3ca4c1d64280849c8501458eb3a50907eae51947e132128a90c057642484c84b114e4a8ee525265749ea736b57c058e27a7eae446c650112a3291a1131d36c35826f)
(k 7 11 0x20e6f3892ab9089808349459ca244489394c342be4e8dc05821d25c9c440c43656934ab069e8b0949f2956097258858a149344849b044990ab92c43057a428eb49a250646a9c24d723a6a20e2932564212ba4c0c41ba56309)))
(br 135
(br 60
(k 7 13 0x499f284849c656ea914ab91254e89d5e973210126611bd2acd7491942449c9474919419192072599add53112324666692849c952ac11de888772e456a429d92a12b108b40d115293310484a252a4252531cb74ec044e96224d212c50163919405829910e4951a1d46f1599d9ed3a404809bc90bfc80c8d32d1)
(br 70
(k 7 11 0x129b0c25110cd8893260c944e866c455221d3211644aa49960c642b20ad9a7f1cd1301133496022bb25888ae9c5014457a0e69d13a84a2c88aa56ee912d88876a07578c9198089aa12a99291920725a583b90ec710e2966f053bb63280a1eca21d292ea2e5e40d2909d81c95d2d1)
(br 104
(k 6 8 0x44a9c9da524051243a944588c9a47754876c650a990ee97890a32992bc9e925a1c0cde1378199c38abcf69d)
(k 7 11 0x94d547c9d24844c95251aaa5b3d1524c854a4c99133255c84eac4998089942525749dc1261cd2aa92664a4b41bc85294241ff09aa835c0e53255c82ea4c4cc39c2686b0a549974994335f2848f99e9d23343b5294259a5180a24222bd4488915eb914f9490a44b0526224b95285ea253a0936690f4f1cc24cc166a25520634297a216b249b053319))))
(br 70
(br 140
(br 104
(k 6 10 0x1bd164bc5b65f015d94f47e066d081cdc41d1b74d3cde8f8ed1bcbb0ed4c94a4f97bac978de8483590f2f76b1c23a1296a0610b3725b5f8990710d9bc0dd27f)
(k 7 11 0x1033ac81a259aa910e990928fd525bba4308f2515094c84265e990979ad164ccbd57ba6a271092b35d226675cbce91333ae5e89aec494cacd54c441cc7f66897ccd095d8af23e10a5e95f332be6d97aed330119a092cd3e83fb343bd5f590de89548aca1c3e95f3bcaf9989392b35364bc751f481a2532c1))
(k 7 12 0x176952a456be459d4f49ce63fba4639254349299b5f4a55274c444b5f219a9b05d95f5f1adf2950af7c9c64a86b046684dccdde2130349c305122dd3733398cd12f99a24775d899c1c4aa655e3045293a893fc042744e9cc898eebb3698ed1))
(br 76
(k 6 10 0xbd1bc5e8429bce60c1429ace917a5745c6ca284997a24cbe661bc8f957b98fc76c6e42bb0be2f4ae3793d3c849438ef74c0c3a6a221a3f90876a2d724bc97d95a20de8521a3ea4d82eb)
(k 7 13 0x610d62e954185093455f5c8668d733345828506097a75a4d0a27a77b043be663be36bd44a9c1de3f9d516124af1fc83bac579ac1c59aef49aa44582e50738a4c5d99a8908928a2c7d998895380ff0166a25da24c2de7694a2c2526b49abda2a512125e71748449ec54a4d9a2257a4a457071579ec1d43fb9857ced2935a4da29d)))))))

set_option maxHeartbeats 0 in
theorem group3 : ClosedState 218 (0x2000040c00000002000000000000000000, 0x20000000000000000000000000bf0a2022000000000000000000000) :=
(br 80
(br 99
(k 7 11 0x133392733d3441f5332343d191ee265394aa9c416721130f14992c8e224853908987a1ccd8090747c929fe4f53320f253cc8c478a78fc150f7c8cd07d7cc947c9df338caf420e7348e66928a70f3258889941452933265130f8081fc7af71de1cca5af93323415a2b1)
(br 91
(k 7 10 0xee48c539a30539c9c11d3929a321d2bd9187fbe477c643a57b239991507d8aa4482b05a30318229e0a0e95ec96464ed2f3041e67643aa632eb20a10ef999829ba5198e8870a61f506999e5222f49a90687232eb54882c0d2b1255e8fa87255830f)
(br 83
(k 7 12 0x7315225e911f2a9398f718c7c94a870eb77a1f054585503ec150f90cac532022651d909943ad9b194bae42261e75919454f93ad523fc21e6b0f458fb28705169808e9889f30f24a1f31f8288fcf52b53c4cc961f210cd87c652ebd1fa24e957c9d6225f64ac39a3d4f24e7bcbc4bc7e0a25ceb8c86322c80a4a5304ba664288cac336028909766c661ec1)
(k 6 9 0x994441cd13010f9818f948dee758759fc913e9327daf418d4a29481c650e2a47f2071f6689924abd272fb7ba0ac1))))
(br 130
(br 104
(k 7 12 0x24606b71035b8f720d4ec113606d8a890c8d326f2355a4bc2e65e474de292b9474b75710d41d7280c848aa0e7f07f418a1a9297c54de26d272be7f47e3a6d58aec4888f21a268da8ea126f58b1c454995689920e95638978f723097a5721a6a9296c1c95c55721746d2642e4d68506d4c97295608b741c36a3a8496eb1107a9a06b92764a45da1919bdaa681b0506af)
(br 96
(k 7 11 0x21a37a542561a2546331e024755e41c975ca64036a2495abc352924f0158bec7b9d64655e2db2b085449733d13d31c0463c64434ce2bceb4d9123ae33531124f5ee57d0cde1725346487a24948fb47d724a6028cd0d2ea7)
(br 88
(k 7 12 0x4db3419a89318b9406d6bb10f808594ab1c809e46692320f6b5da0c4495a5ca4210620ebabb74a02970809b59a4a501638f72bceb41844aae1bed729252a6c044a5275eba431894da5155e894ab50166d0d2ea71ee4b9762472780bec759555c8569f72f0b781cae9215a3baec2247797a0c568a75e92b5da5dd309)
(br 92
(k 7 12 0xb71d6398f70de733ad22458ef27b0f1f31f0b5a46523be42a585f1be1f434ba9c48a024f443cca489194a4e3614b8568ca809847c88ad0e4271256a1906811f220d028092f48dad4e24683a872110740bf4195325398c22d23979ac3acca54e0e54d4e830eb35901669014a871245166fa78973ac334de8b12b4652e8123225e57211150c6975692932a4612af)
(k 7 11 0x2545e8af4cc64224e2235022f4a79f6b748ab412eaf8c846a043785d984714ba64253555256e9156c244194322d1238875abc4192ea710922d5e2729ea869753dc50213a7115e4589d22ee28112956a456e1069908325f7184a0576e911231ccd7c8995d84093ae920e87a456e11653a045ea444a9764ba655f01)))))
(br 140
(br 96
(k 7 10 0xfa7f23d76878a725e66aecdefb0fe2057617aaf2ec5d89ea610e97aec3e5013587d0e30166abcc612566abd1f13657d3e06831521f54a2bc1acc6a59783eabe262243e445d1d5e7d66a3463952132b905ebe4ba669f55e1f43e974b187187b344c97a2e88966c04132cd87bed4e97)
(br 92
(k 7 11 0x3f94e1cc8b1f2b787957194cd0de478fe529e576fb0fe538308eb68902a95d8bd0f9668d6630cd11e6b3197a850d135aa40c66140cba8157a0c9790e14e76a2acd21e75cbc438bb2bceb66d44e22bc7921d0229caf8092312b7c8fc52e46b1cbc5e9f34328b070af7ca032517a75c264297)
(br 94
(k 6 10 0x7c99abb43c66820751669c48174a34494a7224991f24464644aa4e22a441dd2bb1d2af40a0c132714e9153e440a22bb549e42a62221c66a2602077a0ee93eabc74a9d0297)
(k 7 13 0x7ca0ce225e22a90a73bce2990b99c49ca0441a5dd226d714ec83ba420506876888740438ba54a4ec8744481344e956881444839d6a3b443462a20ed13c91541a1c849a227502e95483e9e46513ab989d40a0c20dd24246686d74d44e2409432b4839088780a5d32bb040a35d23448d5686b33422329479e43ae761d711346528d0389a2ef2062a3a60e21df28354adc344974e95ec7))))
(br 125
(br 93
(k 7 13 0x1093e449d4f8aaa21724cd261255cb92aead1724392b517c9c455cabd35f2810b92569217b6925b3394ac49588aa1acd4952d234c60db2d4c8b904da34b992a55f224abd16f2e4f22551b2b94b048ea46475821ee6325632a5a878a913096d5c839fcf31d034aa49d10e31ac4f315a491513391a2b49848a7c5652d125e25e7fd26664e426673231369cc96ae1325ebe4318bd3bc8e4f01)
(k 7 11 0x1011eebd0589bc7f9384951f2b7bb042260209756c24f908945858932652252f015e83e65a7320c0f6aa4bc56ca65a9707ccb4e61337ccbc7b45897a44fd43d2e655c92b26c4ba1f2d60a9c6891a3c9de3052313a56cccfe45492a7a80b04948795e8791b48343be61eb7))
(br 135
(br 128
(k 6 9 0x5b95e1ed545395e651825897231cb929e44af4589723daa8bd2bc5c98e18d290c694d354eb132a5c668cd578749ecc15ba345896e79)
(k 7 11 0xb71e47ca2414f1148490cf57a46ab45e9d64c8974a456af4b7425520cd38994639e46395a975892b4849e8537bca583251035565240c778f85ec242ab255ec840f7539587b8fa4b290f68187b485de207299292d2aa32ca4a7a4b2142656af4b884ac4f2b905ec867a4951a2e4ad20c4a4cd27a97af52e65256253115ea355e1943e9093b88ebad527911f9484e9b47b92a356ee9))
(br 145
(br 75
(k 7 9 0x17a6514a588e9838cabb1d218299528cd3043be02bd579f45e86d4c9013b423c258e54a245493266830a42991094b6924a50d92ac576ad24aa69252131f0ef4f949551632d194814c9070bd95884c855b551db2d0eb84a0233509909955eb9)
(k 7 10 0x5eab492ba4568cd2561209d38922b774d444957663856ba42b4895daa6522bca92b44dba57b110fa4a61a12a3346f4da0eaf2a64ac1047d8239c0c9d5b89d295763049557c041094a9d22a4ea3a653035b8ad1d42760206e9584d34899ef295d98ed1))
(k 6 9 0x1523e656a70b131cc153c34588a786a241f2715789928aa75e87ca6576ad10d1dea7948af14f1f41c95a0e610ba1754e32a4492b05f250c7c9fe3fea6a1c9642b9)))))))

set_option maxHeartbeats 0 in
theorem group4 : ClosedState 218 (0x2000040c00200000000000000000000000, 0x20000000000000000000000000bf0a2022002000000000000000000) :=
(br 90
(br 128
(k 7 9 0x892f45891140a0c88d0ca49254669f0309da2622112e9818fb3b87ea25192528c889464df0329e13e5e77b4a94479258f96d1f57a2764c9e441a6689a1e3227a812de0b071294488320a5e95d81a3d3a106b123eb916219a252e2f479344378c6b11053fcc637a25363a423eda84af53323)
(br 104
(k 7 11 0x1365398c4163e9689ba5a9b819bc9d8a4bf489c263e1c53b9688f81a1c1092691b1f5391f10981cdd3a7b04591e41adc9994b89906875491f4ec1c40ca4a13134384ea1e5e23e9695546a9c81a749ba5a9b378ad1dd110ea4de4b0347baca6a0a23652103a6a528f548425194a4e30320d3a3dcb120a589294156e6d0de23f0546a253723)
(br 116
(k 7 11 0x9d84c7cbd1078f9055e9848f9233f87144d1212e4d9c440eb21b54b0d13a48d7b0909d37c150648c751093daf47592b82925164308f78191c0d1eb11062dd355e8a525c8f883227451f57b07a58f712e1f5364caf647211d64ce0e0bd4bda66e4a4ad12e4daf64711)
(k 7 11 0x2045ec8410eeb8c8969db0723eeb1d7093dea23dceb23a26d4b0d1d63ae27191d62be8783ab4a4a320df1326ef726e8786a2622a9246136694460e4a481c252e474a5043a9553110718e94b298684bc295291d08726a96230d44ac481a0e75a1220e94cb51f14a9192d30bdea229c3fe0e91a648fa5a7b92d7fa94464779d8ff4965a1fe838fa5e42b9))))
(br 75
(br 129
(k 7 11 0x6f1d26087b5c87943563250ad74832ad27f3ac288f34558c24568749626d95906991293e5320af9e5631192cb410258ba447d736b4c92b47e130514f07fa7d650e0b940c260a045516259bd3c5e95a4ec244ec95d319)
(br 145
(k 7 11 0x17a1b48d93d6737a6c529624d8ff47cf72b13631c3b1dc2d8b1639543dc479dcb650d2b908992c58e71378af9ff253b50904795e8f9c64a84d0cf6432322391959c9e3ba0c6084abb54a3a55a1850d3ec80abe57cf2ed07f2be9e3ae3e254ad97c25620ed40abca50ed2169296a3e3b55eb15c8852c40caa1ac50a10a5f57ae423a24388bd5883f97cb990ab53263)
(br 65
(k 6 11 0x4bc212af2131f40c1412f60a42b9529323eced58cb45798215e815e9321d35f1739ca1b2f52c64304998692a1ff253b572424265098fa060a4dc8f2131f8c9ec4bece3fc466427ec7ea687)
(k 7 10 0x5691f44be43fe1a92b04b11f2539da92ae44dc6096290cad5e5acf98fc14fb0fe3a55e4ad1ba794f4b63f190adaf892973470ba88d7d1e3a52d28f058f90520a851f2304f982c7c94c44609f6928854ccb4de1122f502a72d62beb29916b8fc2424b6f97bec4bcb14a95a3e5114492914a60be492c85732d14a204c12654e1d6af295723a4889e55a19a5ea9c38a22ad44c64c743))))
(br 125
(br 94
(k 5 7 0x92b042255b0911256be454897aa5020a799cbc8f60c644c9f226c996086311a7ca1d1301)
(br 150
(k 7 8 0x1124a972f9097aa63215acd292957c9c44a8ff12aa9468854c8539072f52b045b8a9428872dcd22dc568854c96e7fb7832aaea92b65ed111220d2a4556f4bc41ede97d25a21a4328ef6f0c132cbe52b1)
(k 7 11 0x21c80a94a913a49d3548d1554b444782765f054189b274a53cac49189d8a9150b1319330d27a20e1b05609f210e3bce52707f26c31c9c4da967323809130c68a8b79c9e43184cb0672cd08631a1e3221c7cd841e4c624ef913b234cc044660e2de462a49d8ab447b95f2e89b3c8b74ab04688890f6d2436aa8288f3c8254c75d16f0541ac69285)))
(br 130
(br 65
(k 7 11 0x212812dc5e84aabc57c5d829b01d7091cba502425129d0b7202ac8de896084e972af20274af502a72422de022e497ba612b12b22f50224280a740bebd3188537ac6469908560836ac53608f91ac420f1d408e95babd2a1a437a1532d1)
(br 55
(k 7 10 0x103234428f94687c9831f21512a710348da27c88960855da284cdd0158a6c14e29d6e4da05d21d309589432048fc05129d2be89890be42e4e76b48e3e2741fcf7a19494bc36c7ce6a74283ab4431a9c91ab4304eb5395a650e6406469b121759f55e1e48495e5f2b41b48f2b47668d260699)
(k 7 11 0x26e22d03849a27b068c0e6eb710748da2952020fa8723e129d055e02b7478f942460b463e9b14b1d7370e68e206ad4089b055af8ae8f91a6415156a05f2465822bc1cd6f17112a70af91a660229c9187f3dab5a28d)))
(br 70
(br 140
(k 7 10 0x12d53c554b74dc7c2da717ca028f0406665316e7347cbc8091f14a5546d0653c5688939a067f28e56a3eb21324495a732361560e75a0e5e870a714f473891b14b45808207477c9c53223e1c55e9b60b344c9a2848ac88e2b4e65151333060c968f157c8a72948390997dcc2bd3a45d4a8180842602992a43f9d696b45db13)
(k 7 10 0x579529509556be444889ab484a5484a2553111321f29515f2b41c0e2f72555e9b92a1ac12aa928a50de9b60899c2499a951209798d2aaf4cc040a9888cc4a9ee734781be26a90829d41909404953dd36d1))
(br 76
(k 5 7 0xa91f23a5d69d121529a418e5e0c72f2f8e918cfe25e20ba4cd37a142030740a46bd)
(k 7 12 0xaf17a8f1823e57a890815ea6cac83d8e9178683a49b1d434ed3a840a3ce95b8f926d0e40cf95eaa423e890919c55ed13d8809a26f3b51b4385ecbc1ddd26f2768b891abce27b1073e63e2068954a1d029d0713047b2de52334e9318cd3a47b116571166f14e76a1caa40c53a5243c04ed8d86f0a77498c4cca73b4c73b14e76a1c439218f8de57c5d02a5)))))))

set_option maxHeartbeats 0 in
theorem group5 : ClosedState 218 (0x2000040c00000000000000000000000000, 0x20000000000000000000000000bf0a2222002000000000000000000) :=
(br 77
(br 90
(br 129
(br 128
(k 7 10 0x7952c9e887a5ad2971165ba945649dd1d0e2251914abe8f228f631e6333d14a58d323c89743d2cd64357512252cf49ed649da4b4b58b042529d2b2a495994c344d6ea4d4f6bd5889726a7b0f6b7748b7037588eb5f15f93ca45b8f6bd2667b23)
(br 96
(k 5 8 0x4444948f57ca44688b0f6a14789964ca122cde464833bd0e89052e773911238ca61a1c64ab1)
(br 104
(k 7 10 0x47cacc9495c14494fe58cb496a729492584cdc3a96e588ff1cc23d624a53a4f20a7b88358abcf723092ca4f6438e911e579ecab8f6873a8969bc4dcea8f21d62eb02d9c46d5893a1ed1721cfea50f61b4458ea7112d88a3aef479171d4a4c149121a4767288891c16932d3788ebfd1104f95a3e8ed1c47cb50e89)
(k 6 8 0x48e32a107b41423cf72374ac4588a2c8dd3111d6495291edd2247251d7195081edd2911d288a84ea247250af14b1f94c3492a528288f4152991ba562b7))))
(br 145
(br 87
(k 6 9 0xc13444a44cce6030514b68bdc49c97808916087b9eda22dd4220327284754cc84509214a61a49c3d96e773be0242477a0da2b1)
(br 94
(k 6 10 0x1054a43de2290a84445ee58c95191ee9381fe0a92e054218c8f9ed622dc939ee22264939c642e909e4b8c72cb272529731877c6d6e31c9398e7f47cf701)
(k 7 12 0x404910eba79deb70ea1d2712a652588de4e5ded110d94a421ef5f112ef68cb43bdd634427d2d0563c7c1cc80b0562152aeb44c7127575a35f3a874c045764af794c440f6892c4c652cf711168ac4232d14eba4ea4c8939cc58a5c74a721d203078294d163050f64b9d460a6642a1)))
(br 75
(k 6 8 0xf69128444919508911053190e898088d86e94a0c6374af4435253881c9c6322c4d21bc7b91a5898c41a1d12c1)
(br 57
(k 7 11 0x2442bc4f828f2d13a4415424cd277483dc058f0701eda34b3ca0a0f65b8de9d20a24aa1a59d5d2eb0889427b3c8d124e6f8287fa22a3af5d28905b9ae7a1328c9fc48a9e422dca70f62e899379fc3d92d47cde8982b04579222e8eb3a91f1018babc473d8a12bcde0f6b7202a49226f8282f4f7277d883a22a14947f96f0d3465ab1)
(br 65
(k 7 9 0x1167bbfc8f9bc459ee6091975bbc3ada260abc2c55e3a47f1a31b529d62c5833920e16335445d615e7b1eea515e21cb1225deeb688b110e448bea5b0d58bac94a96f76093c3a6364460e758eb09a25a4d388f734a95a2a9)
(br 153
(k 7 11 0x3057a0e23ad1d423d0ff3b438a9aa51deeb29707438de4f20e758eb1dea568aa44053752982116ff2bc60bbe9627a58cdc41df614ad19bd7457942295a21fe893ed7b4b278ef41ceb077a1dd61a54ad15490c749353fda21a337758a11fe2851ed1528b111623d5e1747a7dc9d8263)
(k 6 8 0x445012bc58bac589632bc58bac9f3913775aa41be0b2711663858bae7252d210def70deeb2786f548f73ac588c73ac9f3914a75aa4c743)))))))
(br 80
(br 88
(k 5 8 0x1211d682a5a91abc45cfb4eaf4ac9335667a1fd1220caf4ce7212576887379e6224052326642cd)
(br 91
(k 6 8 0x8d415d2579d41e4f60871515f0710e82bae321d71924a2f6672374874a0aaf11e57bac8b88799c0df29d)
(br 94
(k 7 10 0x20a4d123010734c8673acc78bc7c80a7a3e5ee74bfc19d17266b620274cccaeef0c73ac8f2464ddfe47c94a63fd1652447c643fd0ef97da747ca32445524b9111257fbe5ee48dd275101818574cc7cc0dee405116687bbe466c4492c865a3e50310e7cc844cdf2e91074c8f6cd8c8992064b1d640d16155328182899ba44c9ee467f)
(k 6 8 0x2642ab214e8fe7b081294ae4550e1f25721d3a1045757b1c1c8de3d9521e4cd19b331ee37a0c2799b2352912c1))))
(br 96
(br 140
(k 6 11 0x11b27aa52bc4b86f4195e1e4cd21d527f1f623e2648709939b35df1b102af19a8290eeb41882a052ea710e2650125cfb21c75c154e89)
(k 7 11 0x1de632267a86a9c1e52a38c940deb19292919ab72251b2307f3c9ee25c7f5893331c4a562699682a441a9cb786ce4f924f014292519a58c057afb25a2c606578a77c8b72be5207b42a9d294489196f2925a8194e5b8992555f398691b24637c9c19a895e90aa72dc9d89929ea1c85239c863c8e4eaf808832dc9493241abda305))
(br 88
(k 7 8 0x9ca131f202af1db2d03d9961296af46689742449d2f015ebec1d2af0af31c8d06202fb12b74c252e58490c34948af9cc059a404732128090337a743ba06911a284881ba4d11a2274419b5d30937abd6f05)
(br 94
(k 7 10 0x3e484a05010917c844b3455e73058093341c40c144253b2374a347d818ce243aa632246020af1fe0e2bc5155e717cc6438884a7503057490122c80b34444818caa512830634654e2223360263448e910f190e93a91311548ad18d2297)
(k 7 12 0xad82a0486aa4568e246a6447e0a4c9210973d8ff46a4447d1a817c9234143ace68d68909232f957b1c274fb8b90e1032355e9d8287524a2670380a741554953a711174ea051b190819bc71206794ec15d21f6a52bda212574ca4750d293bec2371f2bc7c8a6d5613034ec1522b7))))))
(br 117
(br 91
(br 57
(k 7 9 0x81ba53a11ea912581a761e790714e95a8d15a4658244453c65525883a93d58c0cbd14f1174ad41d51e3e50e9091113b2177a0e11da1c1492a3b0f1051d51e53cff23748a5a3c47c1c08e66ef23b0f20b4f20a43cbe32a1)
(k 7 11 0x7915a43dd28d07747ad44791d87a844253a4dc8f11f0909d8ca4b0f3c8ad1d49d469190474ec95421d2a1212245d29d0e92867ab15ac0c2b51a2f43c9d275508af8484f28474c9c40e6eaf24b0f5ac8c569528287d2b51a0f274aa56a4449b8e92b486b59982ec3c56c144a95275232468e95aa76068b))
(br 87
(br 65
(k 7 10 0x751da23cd6424eab913540883a34c22148ca34fe23242a34eac12f44161a3a67a3b4b532a0e142b568ac448a2e319094e50210384a75621aca11c448942b15c92543458cf42364a55e1a6541c40b4446c65826f040a75d2272a11945a94f19608750a18ba12b10a189962ed5c8495eea1122b90b1528b11d54221a614888ba6f034ead5a27b)
(k 7 11 0xea2fd0c21e4b9d56a8f41c2734340d6a57172818286333317313978d12e45cc6505839bc245235c83e8c6e9109818ed31ae52e0f9569d2bd3051a2643e8ca8cb04b112282a26b90b1478849d52221230c4c58c0d3ad10b181892d2d3989ba56a292f73a4b1046a3b19829257b8308ead10fe3ac6452a473d89b048388b9e8fa10a7f7e91976ae5427b))
(br 83
(br 65
(k 7 11 0x434a108b25aef8888b94a6f50ad43d89ea3f0f1217cc6437c150a0a68cc5c7b50ae48f9de9b92d27294d2d6a4961e21a852860a24a9cc84a58f7130892d942870f6438a14cb342648b66be41bd43058cb04588b543e6a2130f40892c3e22bd)
(br 57
(k 7 9 0xb910d609732d17a31cb921ebda18c737a5c23cef969438f877a2443c7c5890f112692511144ba57ab5226206321198ece450d332dc793344e4e4946096b1921e43ea6458d177d0c93a3e51d112e4bd77c4cf627a8cdcc77c4c77ccc96c7d0ea1)
(k 6 9 0x4648f25b0f0fe4650f4bd4c5ab1c2361e2e4c182bbc3bd0e10f8c8b574d7c4695e868b08d2d4bd0ce485193fa849b8ce5ac7e2e19a60c144667214a88b065aa17789ba845ea1c3da3c50bbd1713)))
(k 7 10 0x2468d21c50ad450ac422323568b18292d11256c456a7b16a42447e129956884ab49558876844be5324151984ab484942b51238fac4e697046c650556838a26891823b91988a3c88bbd6a0309e66e7f232890533fa1c5a9bd428b))))
(br 69
(br 129
(k 7 12 0xbd20ac1294508cd12ac13785c0918a9f3054097a608c15a841582b52ba3c1a252ad43a59aa13f88d25cea7b048ba55a41487ab4a98a8a921e82ab5f23a43788180c3c1f51a2056a41c654a4a50912b82a543bd0687982a93a83a4f93ba448d20214a9174ad53ab7)
(br 91
(k 6 10 0x3e452952790b92a4ad968ad5e8c1344ab8fea92b45292a6912a8515abd21ccc14a54cf4d6404a93c8a94a8a90d15295234cb4288ea8523254af66683)
(k 7 10 0xe2488834287c9942966687c6542b90ff295421ed0ac11f24489a98cbe25e3dcd480889a0a6384a051e10f0929a8acd61e10a87be4408cd44c25febd0692154a0cd8092e895e8912722f632c108f3fd7b0125a3b93ad15a83465a772f55a414475159cb44304859e913010893c844a94bd6690f190ad224f2274bd43be542c7)))
(k 7 9 0x12e44a3243d421ec8ba2487c650ab913d22562528449bc8ca954240496a7a650de80a241ee1f1942b048c9fe4a4f92024a67a891159a9031987af430468aa44aa664714e529749ea96086ef9999c5294225b29ad9fe1eb7))))

set_option maxHeartbeats 0 in
theorem group6 : ClosedState 218 (0x2000000040c00002000000000000000000000, 0x20000000000000000000020000bf0a2000000000000000000000000) :=
(br 123
(br 92
(k 7 11 0x2a2a096e0ef920e283079ec844860e82cc4899f2416625053325eb58094190882cc499c856220ef928299c05214298c948894dc7d9da87a0e91a88f95088e92992a570f41e8213387a0ef91422826f2d69a9bc7662a922a1da43ea291132b15065221f1d1125ac166228d2941436c545a941556e6771295ea244ecafa096b3d808adcf49ec544bad642ef)
(br 128
(br 77
(k 7 10 0x912745793a6f10527d22fb1225095e57c44533af9bc50bed62cd0ea275424cd120eaa10d67d0df3329a8289f3be36fb2527cc9522bd0bd48879508a1225f614244a7c50abcfa20eaf0afa69b532c715e2444b91127a257ab5)
(k 7 13 0x20ebd022b494a512bd48bec5897e225075eccc99037a9294a257ab51322f542574bb12250af60e10a5ea857e2625d97e5ad245aaf51335047a25761224ea845aa257a4d44d49d87841ae69d4de6661135448a148bed7e8d0af3e89d0b5264da52dccee0af4c9eca59e842a2b4944512244a118e4553520b3d48887a0aaccf5355aa257aef))
(br 116
(k 7 11 0x264a1a0a6707095c94fa4b487ca5254c888ccd255e82862a88c957e08941bc4bd5aa345a89f2fd064a9214c44a59a4bc96222fc63cfe2a9b02d4ef2f2be6f1115aa4a8f5d837cccb51264d87947c957aa912d5a8589ee829296728e262862a137252d62207d2864b0f054a6e4a112975ac457aef)
(br 80
(k 7 11 0x131113455f33d1e258c1c839079a8fb4c52578a228d0f92253e2755e9b1257892588bbc999da0f6a8cdc4de6292a6c48a43278890720e6f0c24c53a4d546ed2961858e4fd079a9154dc95f2bf09b2a4ad9294941d3311a48953258893390af40a937ccced9883ca6ca9928939145894b63275e2cd)
(k 7 9 0x132f90cd488932ec66abd32f109b638f948846aec58e4af14c8bf0fb48a6c95a4aef5893144478a0e88aed529509b639073b44dc94f1488f14c93124a24c92c459a9b24a4884c9ec7763bbd62ad13182876cc5f20fb98a345aaa43bd5a26c5abbe7a44d0f98b1de23b4469dead17e2fdda5acc62289)))))
(br 128
(br 119
(br 99
(br 73
(k 6 8 0xe916644ac479069588a7c3dd2595114a9113cd0c13327a79111d6825564a24f55485a32f08e4a8894b89d484eea3)
(k 7 11 0x286af1420de99244a13a8832369b4e8b110a7944d24112b586c4451873138891f8688823a9de5e0fa448bebd0f6af2184aabc3a47b4c92226c73428b11e513492bd6c4a94249e861424452a753982bd327d1a2953d89094622a6427546953b83ca742b8ee754d8772848caf4768edbdc451347))
(br 81
(k 6 9 0x1112bc2853a1114ab44d627e5f49adc769323b43b4ee995088522a1db4da39d48a89ed6e1e5f69610b1552eca6b0732fa4d5eb9)
(k 7 10 0x11f5b24c9d17221f051ad7a21eb70d693a1ebd4e91b1a3110e91ad12bd5a9cc2d8bd3983e96abd2188dae416b2f938b526e918daf425f270913ac6d7b5b35844922bd242245219fa1eb949a5c4e86b3e9052544aa84254fad15b90522e4e56ab15e81cd472b8733a926950ea1d46d3d89942ac41ee4e2462a2dc9096b2752e720db2152c4c96f0fa69ad72af)))
(br 135
(k 7 11 0x12ad112e4792ab117a4a8b52f4fa9107d3c8c77ca8468a645f89ea4d11639335ea24988d64986b24eca2fe7617e42562935ecd425d115999a0a39d95e3a50a84d44344894e93350cd57e22444ccc66a4d7a8d1112bca19f8a33b8af27a506ca9dddc85ad841cb3aec4666172851a31113d4a8951dd72af3587499d3f22e839ec509dd3a41c215353ebe433acd26b7)
(br 131
(br 147
(k 7 11 0xaa9222f58e631269b14a4a86327d22255721ac95448a52bb49504f2554911762bd26c711ab5c796c2d67a6697a24ebe25d3e31d7eb318e99837afcaf4d85f27caf17a9987348afd1a2456e9d12214355668246cb4f4ce7a10cbb4cd092d57b21)
(k 7 10 0xaf1375d06b27d5e4852e6386b1dd170bd84a5c90b1d3623caf15e1223a56a97a4c251b4b051e3297232c74f86731d7f1b0bf286923391717e635d8b9d2444a5e46e9f1926d8e13e1acc71922eb718e50511398a12650a2c59a9b17e66a355f33))
(br 137
(k 6 8 0x1471324998f2715e2748951884a24995d8c710aa9a8d273f25e4555e8c82854622aa38ca4e7e484b5ab6c71ac9096b63a4e4e6306b5a849a96bf5183b57ea12655e344344999fa8c1de5e47ad5768d)
(k 7 11 0x2754948a8449d22bd16a17ea106db6af536274b58c8bd2d4246925a844a3437a6d7a9d939cc5c86b237052e44dac57a26e97a7e2349b8daf52222446d12bd5aa5c24c114853185fa751a6d09eb5a492f27e5ac14b15eaec2dc5ba145fa863626e2dece4fd244fcee664eca113b19142275265a9768d9fa8c9997a2247711549cbf44af449eb699a84c60ea5e88950a7c266895e88950afd36c7)))))
(br 93
(br 131
(br 144
(k 4 6 0x274b92649992e4a85f0faaf4c98cb7)
(br 104
(k 5 8 0x8399877a88bf2f0a5cad268f031a4d722352a4eafc8c8a0a55525144ad5de2af)
(k 7 12 0x12d44a3246572f90f957c242fe664ccb596ba4274ed8c8992e5f22672f2fc8f748b91db0912a5cbe4978b74797ee930d043ee7a9985ec24b5748635342d9857212d4aa7a25666f91338496ae954cc44cd1223c47a24579123b4e947aa4b71121274884d344269a63938ed11ee954ac452d3317e5e26444a34b706b1e512a94795724a8c9f55ef1)))
(br 125
(k 7 11 0x264a91638c92696ae4434848ee955497212aa90eb42ae4c34115a5e88d4e9370f99792a9d5482fcc649a5a615ccc453c4acfc8ccbd12152779682dca922a3c44cbc8991376cfd26f110a17b09448ad2e45c8892f97e63938478772fa549ba2552b111a2c45e2284fd2f2faa53a153494a45fa5f5117cb712f5b9de5a2be5f957a78a99f8466ae9398c3791ea9c79149391a5bd34254be51a7526d1)
(br 137
(k 6 10 0xb9265093e41b572889a212709788b91e284a249f95e9923c648887d264212779791947a25e20ef2f2fda28d0758ed9fe4c1465f9fa5e3ad5e7513f75c961224a9e912f1445f2a9)
(k 7 10 0x1211192433141c5c54913111062c4b95a890c65330509fa6e5f0e954ae44696e951474dcbe4fd722dd2a23b992f4fc8ca1416e4b1105f44af454a321f4b9254c6afa18328ee435124dd0d275a2a9132449a28d1213469257c650709))))
(br 88
(br 119
(k 7 10 0x4949dcf428c28de2c78981e5a2b91125e942c78abec5a8eb94825d12b57491d2d4a12543b9f6ad6384a5f697132a32bd7225d272420af3fa4c745187963ab425493639b5a3050937589dd6c97a4d2e10a93518851b55e25494a643d8ef5b22228cee2cc4490cf7472a2928894965e51a4d8f0d)
(br 84
(k 4 6 0x1472d4fb09ea5e0ee9334839f63b566d1)
(br 77
(k 5 8 0x7325c849e2af04f5b68e99a4e08f9fd1d2efb2122d44f95a74c24fb5e99aeb)
(br 147
(k 7 10 0xd633527134149ebc49e8b9093214af84d35db071132858e4b86b4cc868b568929988669a4a450873ad97c39c4c3992f490e64bae48a0d69731e6efb0989a3054262616b3d098a9309a6bb60e12f311a21cd72569139e8a12e4ad4f6c645262569424a473262975cd344cd8e2526b4bcddf655)
(k 6 10 0x788344ad89a4dd7090ee1ccbd2b5222f4b5122c7126a322a974488aae50a1e2a350bec8d8c743c2135b4fc6dda08963bc66707)))))
(br 118
(br 92
(k 7 13 0x3442560ef926220e89141344b6955486b4b898be475c25467700798396e1e75d05521e52e12e54bed0768819b5f17cc7270baa93bd229309183851d8d078c88ca8ca97ca8443c98c4df222663122a98484a96c99a3225552750bf31a4e0eaf)
(k 7 10 0x222ad0ad28c9578a24838ad7c92184a44425222b444a8c95789194364299091092bc55e993e89b24441d5e9921e41d5ea94a88c93b0721eb350b348884ccc6a31338cc1c87887d6d5e11343e6a8d46546f950afc4f5f62349583907598a126aa331c0891e51a8ca4d8e57c1d7ed1))
(br 78
(br 153
(k 6 8 0x3a5150c7a49311e9192b683092764c5f30f1a22f493849414c4f13445199a4957ea18cbec638c78487915e95262cd7c8732770f788bf43c849368cb1dd307)
(k 7 11 0x4c449a44fb27e244c793874a329375893cc521899313a61ef90a92266217a9192c242b44f61e955bbc45793b24df62fcaf84b443c484abd220bf1652691568913c5122a5210c749a44f17483bdd28ca2f0510fad8eb43d26f91465f9e231c28d8e7d126cd8cbed421425fbeda315))
(br 138
(br 68
(k 6 9 0x3e4fb50a8c3e542123519ea32bd17e17afb226f91f284d4522b90e9425221229c949c0be542888e90faa3232a50fb77a26ad78b1c25d661272a526fb22612f4982bbd72146fb0ef51a958ed1)
(k 7 10 0x66a1a524f14255a2b4bf31dd2910b786887addd2a91d63ec43cf2efa08ef25eeb4cca0a32829de619090520b13105a7bac9f8c2fb1218296ba09f6ef48ae418f2f23305758e94145bbc61e1470577866bac536caa37da84788b9758a32dc55d3f51afdf6146b918e5cc15ded1))
(k 7 10 0x57bc484863abde3271211849124e8ca660a44c5bc34a7c9612eb29a49d3f759524b8eb0a9152d15ccfd46fb172899272de0a44c335722e4ad48cc4e97c9272949eb34b778c3c2e490b460a2e61a06f5cc14485730d7585c98f050915cc364e2641646f5cc345bbc61eef))))))))

set_option maxHeartbeats 0 in
theorem group7 : ClosedState 218 (0x20000040c00002000000000000000000000, 0x20000000000000000020020000bf0a2000000000000000000000000) :=
(br 84
(br 136
(k 6 10 0x1e2b119aed1375ebdc4fc7ca6e9fccc42a3dd24b49ba0da24ac76c1c16e0f2d4dd2a0ef3f21294a6617a86cce7e5f1f245a3c789f23e51e3e47c9ef31af9bd12bb)
(br 104
(k 7 13 0x3ecef1e2b30f194a743bcee23aef49887c1cf159c54448eb59ac44b62e2f84d692774b4175474d53b3b935968f14652d4997e5e24d2d25a25a8949cbcde1d70928f071068ca5afd57aec5a52da48839d63208c9dcbf3f14783abd760bf3f11b9dc3d66ed)
(br 93
(k 7 13 0x2d5173ec17a426e6652266e212fd8c85f1bc47a2df74722e22cf9848bd7dcd43e5f65a874ad54a0ee2fa248fa3844a94de4107720c7c97e7e4653b112bd978f9232eb578af4b51e61112455f67489517a8984ac48e9092949ebe44e8b7074a8a39dc4785d37a4d12f1)
(k 7 11 0x3e47cbdca10ed50accb1232488969d49128413662898a816a615285144cc42be8e2d4c248ca4999339bbe5ee3ad093e43a89f8ca85dab9047ac5d24b4913dd720def91f315093759f2f75087ccc4174c248ca4245f24c5f684c543a612b1266949337cbdd12bd))))
(br 119
(br 104
(k 6 9 0x1db2d10e9325a1ddda53852c9ceb49a2c414eb49a44af0b19ead441449a9e7a3ed05948949d5054be2ac7)
(br 92
(k 7 11 0x4490a28a2c8bc84415d690a447585794717989f64167ab112149946578a721a1d50f75a4d232926249850c142b60a915387591628547477dc543ed464596b17afb48822d4b3b09da2662fb2fb2d8ebdc8a9152bca38c83ba243b89dcb429a4cc21ec9550a2c58942a312aaf1f696a4662ed)
(k 7 12 0x111166869058a8eb088a373b96a25eee90894f54e4152f8a8a50a316e8e96a768913152ca49fc45eef114e32832a0c77748fb3dd3d0fb3dc3b294a91d5087da1d5a43c475eef113b94bed12b103ad3f88bddd243c63bec112b50ddd63a58e57c1562bd)))
(br 140
(br 93
(br 68
(k 6 9 0x109097a76fd30ae40aafb45e7a99be44ee8e2927720f2d52909234459f6a526526f12765f83faf90745dfa0ef3b26abd24d1b0114a5a835c062e4052d1fa4f25e8b1fab510e7cab445af66711)
(k 7 11 0xb53c49793947a341d72f4690922c3ae5e8d5687ecec7eabc0bf3141ceb308f2934eb4422c8f07775a4cfa0ee4722c935289da2ef922e30cc4669fb0142ae44fd4a3f507968809bd0a3ac2acfc3e9fb2f23d263ac6b2728f039c1cb234501369f55e99))
(br 118
(k 7 12 0x11b0f22c51ce60f7210ae51ce6a157b3415e2ccc4a5688f14043c52688884bc546ad0ae42a75121473113b98ccc56893a2ca398a4c2ca3993a44ccd162145907b4291a735788e8ee8911a428eb31455474750afc7e8a31ad473b85fa1e8b28d261cc1f4e64cca715caf9f53e8b0e6a35083dc049ba6499847a3a855eb9)
(br 128
(k 7 11 0x3c91a2b33b22a93126af4e81653a46db43489330cf54ad11162728b28d0a116855e83a91e855782bc8ef92cca99668529526b911621449a2efd5c8af29ca3a4d8e991462f46f0de9a86f4d4d3394e8fd2f49c8e6cd0cd428fac753863dcc63a234718e93c1526a1022e2efd9d85ca2c8aa1299a769d5f837853cfd6a7309aae4929c893c1d1545e128b5e9110fda4c249fa135351c0d6475ec5d8e89)
(br 138
(k 6 10 0xa50fba390a9d12f52b1de2891f690ae424d5a1f69352875a4d074a53ad1056a4b5951e0e4cc63a9c499549993a2f526ad7c9473444ed2f63a9e0aa1)
(k 7 12 0x2e51134431d12688b34c95af11f67e87ed65274e5a22fde217e5ea84478e8508bd46c1c50bf62e2848d0e6cd142bd7c8f93c4d11e268a36529d08ea85f622c4e96ad1030a1d16b97e825a8997b1de209d97b1cbd17a5690e66ae5f23acfb3e425a892658ef1948215f2b9085265f32115a4cbc4d110510af95c97a4e99a43c39cfc13342cedf32f63a867aa7)))))
(br 126
(br 104
(k 7 9 0x4d4b324caf12d5c9115a8aca2431e0a9308963a867aa712726f399789588c044e899a8e8b26a27a8d1226444a75664d4126bf4595f490894ee5b315cbb4848579ccb5348955c897a4c9aabd3221c498b9968a3c2622bf126889114b58e4b66a24c3937cbd12bb)
(br 92
(k 7 10 0x131284b50f9309129125e908829843e88932a45f33d09696a28a266213b3093b9993b53cc5f2f70774492f20c45a4d2d4ecc211e613e4a3c5e42bb1428487ba541ccee8912a24c9dcb5165a9843789f2fc5fa8caf32a840de655092657a4662ed1074c5539389babe8e15f319d853a8445af44fe6eaf8b84d46f45af44297a579ac21516a721e225f69314e4d5311caee5f01)
(k 7 12 0xa4aed0d26e8b8a541d77011015fa4417b317ca2224e22cc704f7daee5f494ec3eeb25244cee635d666a9c89b8d231e7f398baf416ac7262bb9bc460289089999da26a908f754e62ed7c890911a49e4446623ed1124eeda4a244ce5e4ce2f3980898a74123117cbdc348979a51648c057a24c52cdd0f0a798a22f713788853a8e898bc058ea1)))
(br 70
(br 104
(k 6 8 0x2224e893afd272910f45911146935f9115ac048791643c3ca2ca35fbb44ee6a0ee891f6809b4eb0ee1f6eb9a93e5e404ed2757ebb)
(br 128
(k 7 10 0xaf12949a22bd26644884a2eaf0ca50a2d22bf1322133f2fc889f28f44aec4bd762f4276895aaeec22bc24516bd16abb83d0c5e8895a9614445a977539b8bf17ea11425ea253a16a7317e8b59c9c4bd0f3990f4e942488a3097c3d33308accce72a10f95554232a457e4bc5aa3c4eafc57a657735)
(k 7 12 0x9356a44519274d5333dd8e4cc93295355d8498bf7bab52243c51a4c51927151314d5da92bdc3dd26bd1ee8ab1d42f90935e8f94a441cf963c56863e4f79aba43dc63a25d23dced488ed15f17a8796876afe6ef750c443dd425992f4a45365f150da56a520a12dcbe2b436388acbc56a3c9904f9793147a24479322628f44d7d76f1)))
(br 147
(br 42
(k 7 13 0x26424c78abd327d1da478eb2ed624c85fc447baf49348ab42d54a4b5054281dd7657a3c3ca4c84a15623e64220a24ddb31484f948ae41724cbb51648b447c8af19a2ba1493588fb5395326e6697b117ba847da0a20b315c850beda2214938483dd16bf1098b887a4e52c778856a942eeaea48f7a9a4df20ee49a2cbf2d5da31c78a0a5b1ee22cbbafcde2289)
(br 68
(k 7 10 0x424a12b4f702688ebf4989ab465ab90f93094288882c3e02bd1053790a4a65a4cc97bed091a57a910f987a5a5ad2d14229cb6ad12652d35e225af10fa43d375ec06a6405114b62ec7098ae4d1969090de4be6b015e876a9d333de22b5)
(br 72
(k 6 10 0x20284ae484d4c98c149e933588f18a8a724c9aa63630d13694a5b80cbc4057284c5c5c915578b94997a348d152ca49fa52a48bd2da422a73f9bc442a737415721f4ad638f724d7af9)
(k 7 11 0x935fa54ad2420fb0163a645792a3b4a7458c70692957eaf49b4484a5a29e0a5a8952888294e76a2da2908bd0b582abe02b907ccbc1e58e43cb5afd17014983d8fa8b5395312154d7e5ec45ee26aa9926bf22e9aae5daa10eb498599d6a99e58e5a87524c3da645ca555e2026525463899ce59aa111e57ae50ab1))))
(k 7 11 0x87ac422cd18aba4ed0b976c24569154a572848ed455a2fb00827d50b1d4e2e45fa85da146bf12f53a2ac744be44c67e0fe6613b2857263cfdf6115978d6c714653cfe6e0e65aabc174895fcec8489194af61f010e917a5a9f5223a47d335324444fcec58afc7492980af5121498ea7a851f27d0898e8fb53044a8c8b3288b444fa2250abf083c451648af488b3542f7)))))))

set_option maxHeartbeats 0 in
theorem group8 : ClosedState 218 (0x40c00002000000000000000000000, 0x20000000000000000020220000bf0a2000000000000000000000000) :=
(br 125
(br 73
(br 135
(k 7 11 0x1094a9e2a90fa21d5a910957c919758f94554f51a845292a12af1405121cc809158c9f2a30ee43aa697a2d424a52540522bf1f2106f94884662af95089e97e9112e45a9a43a2602bd2ae4a6763e52f252bd1173bc78b7266a94390912d76a2af90f25557916e879d85bcce5b294891d0618abe453c7343c65424bc45e3c3ddde5bcee02b929a244bf3343369b273184b946b977952b1)
(br 153
(k 7 10 0x2465ef13e49785f2fd1617e8b4e92f55e4b091a275c745f88a8e89b2dc5c922589a2a94383987955d76d1136b1a6c34a092755e3a16f65948a916e51afe762fc8f2dc5fa62a314e5cc768f1514e808509f2cd2fc8a11f4f4bc518a9224595d8b9344a145d5c11d76224b92f5533f438ad2f43e9425f0b2405496893150afd3b19)
(br 147
(k 7 12 0x14709b2f12e45897af4e6911de3461a33632eb1015e8f741572fd07e90d2e2f4b7458809b4fd5d8949f268c545c9a30d0a1828a166c65d7832a22f5fa1bcef458809b4fd5d83f5732f39d0c7885d9b4eb5886d115424d25c9e49720a3c97e8b6886f10d9797c45afd224241e294c5509c6a45453f6874d20ea1868aecb197856aecbd37817da2bb109489194550768a2c4be86735f9de9d)
(k 7 11 0x139434b129e262b977c542129da3931464af9195fc754fabaeca19191b5762e44c62aa11da94a1a8ab44949deb151cfc518519527ec74435fb295c8bf78bdc8e92595831afc8ca3a4768f43ab9d613b8ebf4f17b81b57648c5525177199fc1c1d6bd55e12172404b1519773f0fd5cbde1a13aabaec1fb315357278bdc68bae3a13a3e4419722e5fb31abaec518a32da989b5773f27a2e4d194bae332f))))
(br 80
(br 123
(k 5 7 0x4151d22a2a63b47294779faed20e4d49b4757e4558ef1037c560b01)
(br 153
(k 7 9 0x101a3c6c9dc3c2dde22e663150a3a78cd152875c81f9cc45a1c9da757f1917a5b8c721eb718e5bcf50e4a8b92dd46f91fa272bf2dda2455e251c43a9c2de629d8cc744651b80901a68bf233471fa27aaf352dd3b2f)
(br 81
(k 6 9 0x2368cc042e5de2e4ea234ae15e2f1504e135495fa0217e77c553a56cef58cd48d91b2723bc553ab724a8d91b0be9f8cf1705f15b0f9d8b78bdbc861cc892028c9968e45c9695a4b6b70f46caeed)
(k 7 11 0x3ad1b0898dc04b1092c3d1b0b78d8cd87dbdda43c9c9131b8090ca717e809da2f54e0cd7690dd629266963154058e3b4334b176a8eeb0b12b8b14768ec729d0c31e022ddda2deb622cc72b88911663c654e830cda19195e8f151d6223687d8c9a89aa9e2e20b273acc7a3d0e2a4bca18863f6e619a633f54e6f2369389b6391b13b2782a5f4714363a4e87cd60226c4396266ae43f64e87afdda73))))
(br 94
(br 128
(k 7 11 0x41a749a9de939ac3e4ea26737359f4429229a883778489cc974dac416e8aa2c1ccda973e88b0359b4c69742915135aa8b729d3c99afd22b90c24b9168c8f7414a6cbe3646c19505989bd350dea391b9884c5fa6f9790f9ad4ce62ec7b46c8ca1e0de3beb3290df2f8dd4d062ed2712f0f23697a2e87ac409d399b64e8dc16864ec8cd1c87cd4f91fa536b2a39279acbe6689)
(k 7 10 0x9d03bd13318caa4488bb2626110f2ec5ddae62489bd12f90829bd2233412e613e90b41082a24c3315394121e8aa45eeb920a399154b90520b3106392548d0c92cce2aad1de8291543d2eb9948549952f414ad12e93ae612b1))
(br 66
(k 7 13 0x1318ea541799dcf63a5fa2486897c345888e944b15da56930908aa2f3d2ed123b4bb4abe43c478a95123c437aed32262bb54c648c88953d378d9479389d4343f576112fd5f96f1b0bf44933199788a922b726646546bf9dc043dc5f977431ee832322edf210e44cc52f3e6a23e4418c7574ee833330853c544560af74891510531c9c4551da194951bbc25e6393c256249d151556692f7ec6602b9)
(br 59
(br 157
(k 5 10 0x3ac53116639ee831f217e63c64a92dde227415c6b87bb5a22d4b7808a4a02892a562a3)
(k 7 12 0x953444c68608978962bb95a4f5f16e5d97e2ed622531b0d12c57f43399013c49ab44b11522a5e258cad47470549e22dd512e73568aecf723242637010bab15182764f012c449e9a49468c747ec653abba1cbc152bb7c85dab48ea2e9789aa8d7e63a25e205fc5d4617f47a1bb43c95a25e87548c74aaeda2089256867328c4d636418a951c5c24f4da1cbd632d))
(k 7 10 0x51ae40ef20ea9a3c766278bdc7c8a90419bcc2b99884654a89788828bf8ed1c82d4c5b84aafec6a9c5c8da2e9a8df2f68aec2584ae8f439384aafd3634552b11355c85197ef908b998bf2dd46f14e851eef3117ef17b9174d4a191231d064b0f63bd065d58825d72fd28622d070f1ee2dd3545ccc26afd465721124ecd57e13b0f5ba8e033b))))))
(br 117
(br 140
(br 153
(k 7 11 0x4eca99fa5efd0b93ca4213a6397679335f3270899b8a15397252d21176557e97384c5c41841ba5323b420d5e9d10e8ba5ebb6881e5768f13f4bd175d99a83548478bebb448c716e6390e66d244e8cd93c95424857307)
(k 7 11 0x57857cbd3b8aa749d946668a341d5e4288dbf466c1d42ed18e1a234cecaf15268c553a287111f33b7695c9692f9d9da334285da94ae61e344ef29ea09a2b924a21eb35ca77150b72e4f22e59aed93a4c42a2222b055089dbe4cd17250c164e16ef94261e444829daa1172b1a0e2ea72762e73b499211a34925e2a32f2da42b9a197305cca60b531053c876ae59b439394b23c47931415076327657d4e2ebb))
(br 136
(br 135
(k 5 9 0xb312a76d4c44a0e08d4d57b09949ef311da849ef25112538cd495db43)
(br 130
(k 5 6 0x31e2a5dba44993150d4e18f3141deea120e45d9a435299388baf5deb1)
(k 7 11 0xa9438d13cc1c7c90d99a9c83bb413347ba5520f211e8754c1da2bb1de4889286143ba55226283a4ac725e83a4abd50bdc45dd23a5ee20c9b3be1a49c48a6c749a259aa60eb122e9995a9289b3bc9316abb14e335ee9174874c1c939faa70f266bb44cd8e137255ebdd420f226dd3075883cbf43b51b076887e8bb7bcc47bc344cc5dd6cbe418bb4ac1c7bbbd132d)))
(br 104
(k 6 10 0xed8d90d8bbf409db9cde2e87c2415297ccd62125475264751757d04a1a672d5d8e92c45cc9c1e52f2c682a98a85ca932d1724387958d05db07)
(br 88
(k 7 10 0x49a4e8bae41734198a6e4c61e4742a61e4b49393ca61af70de17b478b85ac9b49ca4a38a749cc64e1424a57a6f13b8784bae64e9377c14415333b64e26c5eaa5d22e4998ad2669eae6832726e43070b98395a9ba1e41c4c512bd549172b48bba53709)
(br 80
(k 6 9 0x29c7ea0af71faed0ef8294e0ea6f20e932947ec15ef210bd8ea2a4748ba1f158383bd8e29d6f1582ba417aa949e2a1314eccc2de6e92c5428d72ed8b829d6f154c61ef9)
(br 92
(br 144
(k 6 9 0x4ccef3f4999de750734cd221f57a185150834f1fa8a9de650fd7ccf50aa71079a90745dfabb1fa4164e082c3652b73be1e49cb73f47ec160e93)
(br 152
(k 7 9 0x1d422f2d76a549d97a3b65a891767491741d9a25abb3b52a24cf914149cbc7ebb5ee1265babca9a870720e0a6120a20a8553897a14af15e5d22b477b91522eaf76886c9c7ba5a82c1c4593b1472977c3d2691)
(k 7 10 0x93876abcbd8bcdc24e5225293749293bdef0f0f7869f2255d32d1075d8cd11e750ee797687549c43652ef7b92946d17087ca60aef49424cea1272977c344be130730d04539ee45c8bc95f228315849434cc8b90f7babcbd10d93854d4c86a2c14e1aef87a4e5291)))
(k 7 11 0x24e425d895504a588997cc5522bc9331c20b3144af5230910f45d5a5490f45d1209193c545bc5e4af91368ea2a43509416362dc48c54286bba0c742462b058381de54d05217b8224c2ef94af41269194892a4ca78aade1e2520b79bbe457c26669d10a267315ea9e2ee9)))))))
(br 141
(br 119
(br 123
(k 6 9 0xa6a2450abaa0c544448598cec4e50a4047d8aa8c80a2353101a68a0d4ce6bd101a084ba6276d4ce61431d3b452cbd46b9)
(k 7 10 0x12910a172a7948a931c8c95263b443b942b976bf4215724bc51ae5625052d45e2a16e85445db0d035a8c859785b8b74188559a2c26572979d8731daa3132b9282c750839d3c488832ccde5bd0439c5c4652e48ca57a18e5ab4463a842f45ecc61e2f66e890a75e898d052f63887a256ab1043d3e5220ca39b879a0a462301))
(br 123
(k 7 10 0x1211765fbc44545ec755214f159aba4398296831d20e52a5f314a55212e52c844a6764bd4a76cc5fab90451ce4e29499a242e6765eca5fb01146225522a55b86839c9c4490f2feb6fd808a7b1cb7a7cbf21e3a45daa6832f2825fd4e6311)
(br 131
(k 7 9 0xc708b5fbc47890520a8bba62a9d27645d3b1d2855faec4d9520a19ac5de2b117e2dd422874b16f415e9472dc506a627e772782c048788ca033b42852e82d113ef128f199688c89b58b3421e8739adc246824ce6222c758cae542ed)
(k 7 12 0x2329da522332f10668a333d1732953bf44a898a333b999622851153bc488a1278a4a868888cd2dcfd50d4c689422da8378cee32ed2225097a2d4bd04ee673f5f8a1ced115997b19468ada2e262aa933aca24449be5ebd1424886f12ec7215131109121d7a1ad3750ca18ad733b7e8518855fd6c53aa69dd0c0d65fa6e8350e7624622a5078ced164eacd6f01))))
(br 149
(br 89
(k 7 10 0x1338a9334e866a34b753be47ca662a498ae652fd25219b5f8882a527abd6e76f10b7498498ad50be6ca2aaf9968972a543152b788853927570b97ccb43e466aa6865bc46be25c469523122468bf4f19dbb449cc74bcde0d176b1c76a668b5f8b117e3e50987bb52a19ab13e45fa1eed9294b24e4565e6f13b76c3d7307)
(br 123
(k 5 7 0x3e43c4b18acd45c9537cc9c48572fd052ca42d5733186876a8e2aa9)
(br 153
(k 4 6 0xa0cfc42876d04f188d1c3e55f17)
(k 7 10 0xd159478cfc789b4c71724352768bf43456f211da2fda24fced1123eb469243484a242fdfad12f8b712168bf4505a2889f3511faed4a92728a68aa49887d68a42fd5cdcc4c5124455a2d50922a88a42ad15a3eba41e475478af3e88926b469216e44c7476c452127a76a9a9098c8b9494b63a1a2fd9095148622734a84b66a630f996a82a91096891d98bf44f5477ec857343))))
(k 7 12 0x4fcaf0f1928a0b44f18a841a74878ccec458af10a96cfce7470892bd259dbe4506122830125a49a02f18a89da2af19281a49968972fd0ad68ade424353f27e8f16e4994a15e634cc841867e870fa5683f1ad069d13a43a26332f26a8ca5a478830fd689415cd944192a535215ccb55f1715a20c23e7eb774817c7974ab495689620be790e69505f4a91e875482f91f791068ba1d1311)))))

set_option maxHeartbeats 0 in
theorem group9 : ClosedState 218 (0x2000000040c00280000000000000000000000, 0x20000000000000000000020000bf0a2002000000000000000000000) :=
(br 104
(br 74
(k 6 9 0x26c2a5e25f109569628f2bc9e91a1948d1e494d6e0b1f11a2a4af78c1c3c93d126ad06936a6de21012d8da9b2a51aff11780929828ff2075f4163a0792f8a34940e12fb)
(k 7 12 0xfb1f6a908bbed0a1bd6a25a9ec5d292e8f13fcfb078d35297496207d2dcdc1286f3097e0b0356a3c214790832fbed620797fa0ef10712fbed520e232bc55a930f25686f0c6791067f8ff7dac420c8f8191f7fad4da1f67f9e5829b0404f3056095a4bd5240d468d))
(br 74
(k 7 12 0x3e63e814d91d41bc40eb0754a34848a9495f2306020638f9fc8324c494ee4955a4ce7b031f27494584c1de215b098298447e06435013c9d27d0a920b390a947ca5820c196c5c60c15f240c8ed7d1722f297888d4349291f0308ea8f5f5488358d2612414aba4c4d8fb4940e02fb)
(br 86
(k 7 11 0x22efb414494b222efb1bdf20c7258486b8c84e91140d1e612066f3cbc44246f788889098286f78a3cf2e913a494f116a788f33d1f6a68fb5ecbc3796ae9478e949aa410347926611bde223d2d24df6b1)
(br 62
(k 5 8 0x40c26ca3819fe26d2f28e028d11e9e94a51bec2029b06920ebd4d9c56ae9)
(br 77
(k 7 9 0x60b343fdf6b109b9257da358248445582cd38c647d91f20a8d378848de1e51eb558c345282362ea57c8a55887fbec1c505469bd8223c2d8fb99a424514a6f2d4f3011624e903379032c480a227920e294797fa0d6ae9)
(k 7 9 0x4043ee32a910d404c15288ca8d528d05511984ba5524242fbed6293105589192070113d41c5a9de02b103c8df03788bd0bf035aba53a4bc8bac47da7a52c3ed7a653cc64849118b9033ee530d25a0f2b5a68b55eba5528f))))))

set_option maxHeartbeats 0 in
theorem group10 : ClosedState 218 (0x2000000040c00200000000080000000000000, 0x20000000000000000000020000bf0a2082000000000000000000000) :=
(br 84
(br 123
(k 5 8 0x449e24bdf693112455f69b24a7d93a46a0c3451aeb08fa5b130c3031a244c4506b5)
(br 129
(k 6 9 0x1275a8ff1b1e2a78bd1ba4e8f2be5a9e2791e255cb568847ad61a0e2c12ce4ab10bdaf85ed063e10692a369b162991115ea3d6a29aad2669d0ff2d132968b392cf5e2e9)
(k 7 12 0x5151e2d696f111f4a447d13114682655b254c5454f5e2f911f74a2e23d6a434d12251a3b49d08bc4d1944a35f2eb1f26084796da21125b22e4cc7c749452ba98d5da229512568893b67a937888326d2d1d2bd5abfc22757af87f0b141d5d0a21a7544c99a26344899e9e4948714cac526264a7ca65a1623e529898f99ea2489a12ad1570f3339794589c657afb)))
(br 76
(br 128
(k 7 10 0x4eba53d2663f8b3369331fc449b6066911218d034b8634188c91b1340d66850f7198852746d155621a28c9f4f2930e20e28f0e2895882085f2aa0c2aa3d6a4f44be271959af4485ee899720da90c4d66af1663699599a422be7bd5d430aa5a8da1ac935116235966204db25bd8a51fc6d485f29b)
(br 140
(k 6 9 0xe98f887092a3051a2212af78c4c1c438a75261c49d5ebec344f22aed1828a52b5d2504c115ef16687b46c8d9e48d9830524aa7ba56620c8d4e89d2f48f9e24948da8b34e303)
(br 104
(k 6 9 0x27a89bec1371d4991d8fbfc24e937dc349b9062151a484e993c148289b907054743dcdb250493acce4dd2536d45363a49bc364f03)
(k 7 11 0xc13e481bc47887144df20b538c7c58d261290ab48496a1b48524df649e0ab91820923fabc4995ead7884b5e2af09b78c0cae15b03a084995e33606f111378be48f9622c481b36a30938c947d8b1818b13064e24eb11265790a66d461290c3417ab584951829ee2243893d9093d5996a24de3351068f9265ea6dfe17ab54843fbc6263c45696a4956253de33549c1f4e2938fe1b5097890982d4606e9))))
(br 77
(br 128
(k 7 10 0x930e91074b33905ab85298d0549bfc2ae8da0cee26e0f244deeae6746cc6f714d45ef64793729b4f8d83f0c74d11b66ca6af030f72cd821c5621b502195051eeb50fbaf903a7c9c4687ba75f65a9c512bd)
(br 116
(k 6 8 0x7898d4a790eab101fa053a2f44bbdc5f88f0358c948191f57dee29a2053b55485fe8329a9482aa5d623dc3abfc928f13a92724b4594c0d3a18c81a1aa55a87fad57a71)
(br 104
(k 6 8 0x6d81afc8195f2b622f70710ea794e95a930818fd3a56a044489d2265253c7ba4a6746cc62248e9e43c96b093aac4569622b419d12b1268ad0b68d0f213512b19b819cdab13050705)
(k 7 10 0x1c4ad0e2294bd988a588a241b55a1c519294599024654aad3c9031eeb50cd8ca9512f11054347b9f47b9c41b6367facd1a0fb19b0338c643ca2e3ee530d528ff44b04949e216b090299b8bf41c1662166319e4711fe78a0b495686711f0920a9ba241d6922bce32722245c5a9d6136d8690d2223dcfb948b3849c64ab1))))
(br 78
(br 56
(k 7 12 0x12729253251419288b97b3144be423e899887992bc44769251652525032871f1d678abe12d11038a8f62128910384a8651a68b547caf8b8106f7ab8f7352832711268d0e522c49888d4c59a895ec04758bf17e837b90310981afc81ad64ee91da45df24d555808e92528bbe5d621493202bd7d8f916ad10bd44b34afa525eba60719)
(k 6 9 0x78a4c4a526d10a541a24165022da4189b3123e45e32f10bf4163e2528b92e062cc7b9cd7b014491f40c8f9cda28d))
(br 82
(k 7 11 0x22afb40d011d278c44789f6b117217274d04e21dcf21d2589c4669e4c74d1ee0e23f8186750df62b5e2172793a633290862b4c63a47fa02b9a68711f47dae6529715a18c838b9190fa20719569e5e21034057e711f5828d2063c62a40e32107033de220f7bea34cd4f6020b5598c67f1017da0ca23a41f71398bc43f97b99c069a09bafe073321ab51e295bee5206b8098c588fe42a0e2e89)
(br 75
(br 92
(k 6 11 0xf72cc40909759ee63090ab4b52cce23f8b3288cd1e4811ee3dcfba1ac4c74d0b1848b1405ee7dca43acfb93a3305)
(k 7 10 0x74af44151a5ebfc60abc414fa74882a041c87134a35a217c71094bdd05469755ec0512b50b374819a3cb3808258be891374045f44c9cc6224fe40cb31675f2125aa3a3dd03af98c50e121ef43749d449e1b2938ac420a694696250c819f7271f7193c83ed2726cdc5f448b118c689151e5e21626384d347d91f7bca4e2ad))
(k 6 10 0x1f27917b191a24484496df28d07117e8d6090517e3460a855c8a1a06225e24c5297d98cbd1f62070917247bee4f0558859a3489aaa18d728907f5f9f6789c55a93)))))))

set_option maxHeartbeats 0 in
theorem group11 : ClosedState 218 (0x2000000040c00200000000000000000000000, 0x20000000000000000000020000bf0a2082000000080000000000000) :=
(br 73
(br 104
(br 70
(k 7 10 0x435112230920286a134d1117b87bc1e624bd138490344c5f1f21a19612206a33de523aa3c2060ca8d8244d011f612e07194253abf20e8991376a022a61a24b7b18c7584bfc2fd129d84ac7d825991f23c4ba8d5b05)
(br 84
(k 6 10 0x10720f310637f832d451e0ff2655fabc752d262832fbec949122beff2bc4a97cea27416cd2954182527497eae5b067749072252b3328cca3fc4ca3cf2f1)
(br 77
(k 5 7 0x57cfc81c7cff20c608b1398752cd3a1f65713a8f36afc318ee3383aa751e79)
(br 56
(k 7 10 0x41c18c3b2ce0e89afc94a12568a8a3d62fb1fe7483ec55077b8f7252b17d87ba75e22e42160e94ac494a757f35090a74ed5f8af15f577888f95ef189831abc9710731a524ad5e4eafdee23c4eafdf7430572cd3220e47e069d748b920e41cea94a757f19)
(k 6 9 0x28d0ab905f3e95e59a643c883ced295fa743a4a33eab4162972f95e20eaf25eb15f8f108917d0a9715e8310760883a1562bf9a8af07d0be8551ae45195e9911f51ab63263)))))
(br 76
(br 75
(k 7 10 0xb9204831fe2fa028915e242cd2c4be1d65f2ac9c1f60e569fc4185547d1247caf32897a3ee933490a8cbf191d226ae98185063ae983a1a28eb13a61203e91dd307436421ff0704383d7cf78092f0c783a06e93363271)
(k 7 10 0xff1625f0952c5d636a3c2395e1d343388731669099c6d4d8a35491328e32f10fa2c4e2254e9828a90fa26ce3252424860ee97888f1fd2711e3fa6e020fa7f0a94ea3e327918238833682809c4aa17d024d49b1077693b0113644a0ee90e9548ff3d78a0a2743f91e790712763e31d133ae5ee914a4eb363283))
(br 125
(br 88
(k 6 9 0x154ad2295c9597f2f10983d7c23e02bd098bad1e3188f4d85b202453fc14194418cb5126725478229fd4729)
(k 7 10 0x146a50839c53a2b60a2b438cc452c0512f913a18d5a295073c8978637fa9418e0ead44bc41c59a43501a68bf948595dd46c114d408fe8c880d3428d7f295284b9fc450bf31a044269a949c55ab913d28dfe3f8be0bf2f0a898eaeff23246444cf5e23fc3297c7f98d7cea08f8c9e57a254a308a389fc4fde23886132a3e52a9))
(br 132
(k 7 12 0x8c9d5054e90756851a74f2f102fe0e3ca6c25cf13a9c53a07fadafd5ae91465e82f6670756a2428c758eb31d35294b890c1c388c74d07181ca57e1852182ae43b43fab60e3ac3bc1e9a173033ae5249c569fd7a1ff3150d270eb1ba6e0ab111f7480dcb659c44599851a4cc7f0757492a4489d4184aa251a3715a8cbb5e2a9)
(br 118
(k 7 11 0x8989b107a0a32714e8bf56cec7c88d26d194e883a333118d5a11a4da329d1074052aa53cbc44067222af70f1106590e279a4c1cc6b11ee4d5fe5147f83907266a6c9c7f1fe4c626839c57e44d0720283cd632b920e0b311468f722683a54ad465e2a9)
(br 62
(k 7 12 0x28e4af70af92a1a4b9391464bca57e2fca38cc0c90bfc90818d83038c88cd0471232c13de5282ae410303136ff0ad27676465111d667075f8bd4a52e82ba466883d743c95489468bd4ba0b011072a2ff9da524051f15a5191f030eb07998599464e4794a52ac1107389369d2b64af1)
(k 7 10 0x2024f5e2166cd3a6320fc8f5fc0c9a97e167014351aff1525c831afc3fbfc3a52ac79d97b070b141d7e41de215b111f278c4e862c4ad2766a54856bc420e194a8e20e2bf41d66c1166a94684ec4c5fc1c6684e95b355fc0e3325)))))))
(br 61
(br 76
(br 87
(k 5 7 0x8c8c6404cd20e80bdd2138a5c928f1898cd388abc4e028d)
(br 143
(k 6 9 0x972f48092e1f43ec0de2103748b51a5ee9738cd4838bd448972d4f1569fc8498278885688971fe028d212102a59d3097582fd7ca2cf4b5c149b95141ba60719)
(k 7 12 0x83cb48515abd04751e6e11a8924aadadc0c04141c0cbd8c841c0d2e49c8196a71080a0d0a4057a215d62cceb2d4a381c64be2350316a428ad5ec4cff3f20a56880ad43c5015ac645a9c44b8588c56a7f13a424628d81846ab438c94588e240d073fba4838c11c6071910920e555ac057a8f0b50e9a8cb66a27b3524a9e92e3f93509595c251b518187f2350aff)))
(br 70
(k 7 11 0x28d3b092127ba06419094e95f4a51752ad4404c2274951fead0ad8895f177691331c9d13a30c2512f91da3e55a40cf94264a20f0980857c4e3208f92ab4f2274529f428d3b09077899017b90182ad512f108f95f2b2fc5fa2481c64fac112e20cb33b888a06ad2751e1da26f117ba8d7e20a4156a4ea5c898d64b9131f49717913278f75fa8e3e2b484a75fed1)
(br 90
(k 7 12 0xff4243fcfb010818697f192027890d7fa067f232938711e34d15f819ee7f98c4056288c5c9a405192ccfaa50ee1dd069d01d5d2bf5884063e5fc65a247c7f0feff5c8749ef3f15f749ef1f07e4a4e97bafc3a66aff38a5c5c8818c888ba494c655a2e40f2e9889113c606ad3f8b91f44057a2c50981a74e28f)
(br 75
(k 7 11 0x17303a3c649d881d1e527105c9fc71588af4e83cbc55a4a4afc64fb2512a4d5191e5e228e7fd254d1e56241c25b3b9abfd72ed1e22750249c4aa8e7f5888549c8fa067f0c682c65721f494861afac440e0e8c8eb40cee9d045a6a52ad38c248f8f14060e2c457a74ad7b8af2e4304b99da143a5213ad017b89d1635f838ad47dfe719a882946b91433c8e2ad0e938a7632d1)
(k 7 11 0xbf1f3048b912a511247c8f101485a2af38a74184274c309344f3052323f91920c228f27f52840d17448ca40cf27f478831071f07d3455e1f4ed226d1ab88f368771a2af909c53a1da7f4abc4368fe424d1215460617ca02895287f49d2abf)))))
(br 127
(br 49
(br 77
(k 7 11 0x1033eb04828ce4d636d11d290898bc4e90eda88ed9dc04d20fac12a43eba6823eced7ca94528a563868a15032b83e5daa54ba0413140512b5338fb06d80ad52ebd0e94f49ec0de21e5826883ca8c852f6022d6424850120242c5d8e99)
(br 84
(k 5 7 0x10717a893443c4d14c97c2fa8c4c8652b45691359518f19e84cbc5d27f)
(k 7 10 0x112a32f43e67a25e0e2d512a510617a895aa64848fa929822243dd12f930662212976882d512a5264529fc9c90a84a5e0221260a54990f1405124cad4405f260912a51f2608954c90d06b8fc0512a3a8a348f91b9d8b52b51a10144ad4ad5e8b92144057e89101449828d5188d17217eb95aa5c78a0223474ad4fe3ecb541a254a204851f284a0289121569fc9590145cca44a8c7ca0d3335)))
(br 43
(br 129
(k 6 9 0x86a344c89d46874a0440ad468a35528f11a43478cf44c886d154a0c0c295329511967a7f0b116a9992a1a1f43e506990e2b57484699c36a3da29b)
(k 7 11 0x3451a54a0c3e95a152834c9fc18e837891a3a4c13e87ca0d32688d123698a7274c95215aa6c3aa0a18276d354a20a834c9013451a11aa30a946a0e76850ad22ea94788316ca94a84abb4b50ea5b4d854a544350642a6d4a13330b051a23c26b330ce63d460e9ea0ca88e92e60e9e95a7f15a3c64a07a8374a6c485064da15332d))
(br 84
(k 5 8 0x3c4b508946936a317c206d1468818b85ac0d321e48d2d57a8f09916de217c895a889a251a7f)
(k 7 11 0x44cb5629725ab504bacd8256d1f13a8197b094490949451c3451967014c88f68a345e874a0281ad5320a34489956a5c4b881448ad4b5134cad4fe18238c94ad08f4e8f74c88fafd47013451b35080ad51205b3ca2e7d608676888f16c7f4089d9d468a1216a689d468a06a3055887d8fa972340d271748891127f58ad57a0b5218469a546671fd329b))))
(br 87
(k 5 7 0x4699d4315a5884dafcb1bc52a4c87f3350520a968bf999cd1b07)
(k 7 10 0x2c6068c96a4b4a2c0d1146a6c2c60683052c1d364192b0f25a8cd4151a9b0f99ea0a833388285e9b08aa33bc7c2c48523546234418cd16a9dcf60289529031078fdb541106f91065ccb53227b031f640e124c5f24162278db47d952589822c51f52d052a7f07f5884a8f940513071193e60e835287c8398f24f58c1d36101a685c9ac1749e9b9bc0d46bf)))))

set_option maxHeartbeats 0 in
theorem group12 : ClosedState 218 (0x80040c00200000000000000000000000, 0x20000000000000000020020000bf0a2002000000000000000000000) :=
(br 125
(br 73
(k 7 10 0x5050f091832d0739984c94d98b050186817e674984c94318b13056e344650c6895492d25b6f958548a98685497cc63043cb451757052d52b998cb6671d0a30b14d89ebc66a15a5cd649acf5533f081344715687954a2e671513f9a8ad345521948d14d1713)
(k 7 12 0x182f905256f7145d2af10b91828d2c6a25b86321d1754cc445cf94188712ab75187c89578d8c4752a449f298cccc65b04aea3098e939898b9227318a85b8a354db454cd63626b1326a80c6c23496294a32a4c71599860ce480c6c9e94a305360c7334185c98d471515313ab8a92a6899134ce62c12629ea2af996a1411b15415121133184898ab444e62897c84dac49aa644cca8cc51a44d179aa2602bd))
(br 120
(br 129
(br 146
(k 7 12 0xa318226c60a1d665ba54424e94bad42dd023087cade7aad0f916636a4cf23e502468ad15a815b91f293332f636d44e29d0569b4c15b8ad2d46f4dac42cd629e8752751a1fcb1a36a23a44e9f66a9911a20c8d9bd322a24710695438f71d49d4f5f223582a9)
(k 6 9 0x8b1f496899cb55226ca9958a2dd5054b63ead11f8491312a44c9554cae3ad113f998a8a6ca995a361132d89882d6e3ee904a932cd7ca262dd2d4d636264a90a959a549a8954d89554a263b3d))
(br 137
(k 7 10 0x23f4923f151618f949225273111f7c93213a7523e87a4c944cab22b4c1226932d2627c8d19d9172587cd4cde25b3352458c9622133afcb445ef64b12546e0c2b8893450f3b2d89888ba488757e7a95344d20fe8b0894bd0745ccced15a4c8569bef641c8f2b47693295afc9434a624c62a8eb4526a9)
(br 153
(br 73
(k 7 12 0xcd0f2bf2425250916eaf9e62a31cb32663f010274e7073689d2a5662564c9c54ae908d1669b4e8833048ea0eb354b444c89b4e8e9529f4908d1264b2c1d098f95d12d83ba4839365fc962247c60967254f474953318ea5425436c942c4df6d4d96e1bc37acd52ad12f1bd1a549019a90729b010fb3d28f318a8ad03ecd60e95ba6220a9ad9a31f23f3d0de54cc63a89)
(br 136
(k 6 8 0x97c7c3ed7490a560de3fa4ab4292870b3af8fd5a1d454d44b14ac942c52a2a49b0a941a560e2a4612c56614e4a9164d2c54a12f838a99bd152d27608ea53190743cd512e9)
(br 143
(k 7 11 0x20445d4a2a53a4d9bc4a952254475d2895298c254c68badc9da5e8d1498aa0e555655b51d9893d5242a66b07312b2cc4ba41c54cc65a20c790e24bd4a8927aa97ca1c20ea53f939296894c4d18b8af98e5618c3fced665b08920d4a2cc7d0fe892028d518874e843c04d113b211133d1128394ae94d84391d370e23993d599bc969f2834c88757c2587143a6c2f90ea917b318d18badd2a69)
(k 6 9 0x3462b0716e9095b8b93d0b7495662b011368b8b790959344898acc4af9079a895335623e53725054532b17493144823ae94ca6c41c6ea926222e8383add2a3a48ea2e951318ea24b72d))))
(br 141
(k 6 12 0x1211a34b09a1630124295344d2830c62de0a2d6764ed2b8885acec07d51a5c839d90c3f9472d29629443a5506b70a34a9a2a934db4598d19d9311ee54c942d4d19d9214cc7d2d34a2335)
(k 7 10 0x11748463a4245d462a43dacc58e2ea32dcb4425215a89aad49a12a53d8ce61bc4b84d43c1c7b59843a6c29e62a4a342daa5471f2929ca4227e8d2a68e5742c61254c9496ba6a31114a0da9d388d144488c951a5cd4b12b5123c48707074d88fd1484a8d5293)))))
(br 130
(br 129
(k 6 8 0x10d10d58c445ca9a26cb795c244ad1f4d82063e7b5bba4136b73f45052a2cd335116e7e899256a33d8f846eda9b0b3a4bf49eade56d1)
(k 7 11 0x47c749a224d53a58b324d3d9f91134488a3f09b6a6c60839ad44ca7ab36886093b98a8c21c998facc59a4d72fd0e9b9ac624e96126d19eadc27a8fac481749a254cb3808a31a2835b84ca228384cace3ed12124ac51d492fa771f90ae5fb1b13180931688102b598ae429288a254e4cb45fb13))
(br 90
(br 129
(k 6 8 0xb6917135fb370f78f9fa25e3b41044c352554895a4b410adaf9fb3768c448f858c368247e6f0910e9a91147cae92f259b91f2368fc251112e3dc96822a4b711fa0c944cd6612e479375f9fc465ae9)
(br 137
(k 6 10 0x101089295d211f215c85697b21405322233f1732d3f8449330146cd44ec5186952cc57228f1152c9d68bf44b525748bd52c0d256a1d732d989394ec9c9bc1fb334492c25856a1e767bcb622a9)
(br 153
(k 7 13 0x5c90753463cc69612156890ab663530b92a95a242ad9898e6e41c54972a5172b3a089da1254c5ca0cac3a54a4498c46accb642484a4298d2c84a6248414d5b31a9898a4274decc73734c7c4385293d4cae6420b70d74cb426f1f4943c933217491720e45d134b80af41e5a225ed12b5520aeced4b0d74886a4b2f2c4ac8bd59a0e0ea44aa4b798ba65a2355f3f4bd08b23ca7749445994a53c866f11)
(k 7 10 0x10938831a8d7228d53a5884936831f10e52859a1d522e6420b70d74cb4425d2bd02a67eb328e8e2a5253a6a31105ccd45cbf63e3f6222632112b849317ec7c40506bda5901256a9c25352aa26c468216254a6ae908fcd53134ae65b1b))))
(br 95
(br 70
(k 7 9 0x1170a524cc221ca537ccc56a4a57e268189d226819bc2b6aa81c2512f91fa1f69e436825146d9288b2036f0df570c695998712547d5286522a22f0d496227d51b0447d1b4d89ac05251338f92681c253ad1)
(br 126
(k 5 7 0x2065124d3ad11f22673128d1252b048ba268d926117908a3691da8bcb54ab9)
(br 77
(k 7 10 0x83acc18d4aa324c47c8fa95d2494e94256208b9cc35256089b859d7e3f572ae95a6e9d96c6d68c0c8fa76329114e53b196aa40c7d31c60a8e823065a29b5324a68cee6b1b0aaa82e910e1b526d14e8a88474e3413eba54a40c52a746d1a2929e47686d68ceca8c5c29879688de755894d24a7d24b1d080a1c9baea633caa30d12a44cb58333)
(k 6 9 0x25a2146d4383dcec638da874bac48182e667211b526ad1f2588aaced269d063a1e8229a3ea0c28a1e662e62ea502132b4cd02b951840a8c748615ca4d5a2828bcac505d280ccd4a63))))
(k 6 9 0x16688be498a1a5464ac1136b11254dba4093a5c750d485fab9182748b917ae99a843a42b97ec6c928b18889ec7df247c88cd445a6dd303))))))

set_option maxHeartbeats 0 in
theorem group13 : ClosedState 218 (0x80000040c00200000000000000000000000, 0x20000000000000000020020800bf0a2002000000000000000000000) :=
(br 95
(br 129
(k 7 11 0x83a34b509c9b50244ac4588b18887ca83430893fc1d02951361f69549501a686d22a893066e49460cdd1aa31127c97210244be67a3c44f502c12e441a6e5c9f2898c88d1468911a668cd9ea0602a511a1824453d40512b14d84f45440be53a1f33d0897c9823e683190feb58cd8dc054a6f1534788d0969b044d6d36294aa0fa9b408a0c655b0726b1b9f8951128a8b9a0a945892a2e50152c6cfe87)
(k 7 11 0x4dbb51b2362bcc7430d22d8e63f844ac447d118497295172304b9046ced1180a2632a531ccc31863a98a551bec4693a50d2b5282351ead27483a56a5438b94b43e64f1115a951fa46ac63f840be5019fa8c7e91911a4a912cd808809028d1fa9da22897ca94f713))
(br 125
(br 94
(k 7 10 0x9e85aa05131907147be42c498a266a2644da25030107caa453952c147adc8e82a4a744cc58216c53b063215321a4a712b415a71a88a720c89d1e62897c8b115f1b463b3463ad3314e8b4cc54e891827ca66026f)
(br 129
(br 55
(k 6 11 0x4a4f94949e81967aa9275f2528cd60c64788a79fdf2ad13a608b14f5d6063afa9e9b2762ad106d589323e5154e8b14554b01)
(k 7 12 0xa32a2206325ae6a870b19a8ad2e480a2495408cd214b15294145451a0e8122aa51398e9e28c9f24d6034f2d65ae6a2e8ad2649526c89408f1405414554b3f438a9202a510a2956295152528714adbd6e7f153338814d440a6a4fa794154c2336d32a2b6b9f87c97468c14456725a8f92d6df3d07f2d466a9ac56e8f))
(k 6 12 0xd14c5da5296f6b0f9a793f8a88f1fc16d1e831192a51e414fea32dc2d905419bed63b4a3414c7631199fa5e4bcdf1328e1c43f98dda5294f5b841d3d2f21c3f98c41add0b53)))
(br 120
(br 129
(k 7 11 0x379531325266a0a2a6271f2664fc9cbe63f611828292d8388728a9ca043d9be26d11f26689b344ad948ad59ccda8c94a18890834da1c469ed02224c13784a9ecc15b844d35295297d09b4eac66b01096c1cfe4788e9029927e40a74a53d8de30489906f95186f13a4c91c9aa6f4f11e2b4fe43a6a23e5b5294337a259b19)
(k 7 11 0x96a3f5f46c8319a4aa374311fa587f0a5ceca589a4f4396f1f0a5438955bcb51141ccc49622274979dc4ed4b2d15b118c87f4b44a92d226322255b110ad7cc7d5222456a32445521531125856c7cafa9be42bd1fa9a02a537880a6292abd114b48f8995791114f1f1012b68aaf4682dabc9bc7cff431063f93f88a5a272a511a37a6440a429d57c64f713))
(br 130
(br 129
(k 6 9 0xfead1bd1d4f45c9411a31528e8aa2612095b6cf5f31f15593a729e8815c9392d46d224eb146c19b860cdc9bcf4409f260c7d0719)
(k 7 11 0x20d4311f23caf2a880ad4fe1fc8ca628d182688d15abf68e304232839cc06224442f47f408a388c641fd0230622fd438d140531044af602a3901263473dbe4df13030ab49558853a5582435324f4418a737cc50914720c4e9be62f909b58c45124dc57a22834f6321fa8318c4c9bd72eb))
(br 90
(br 129
(k 7 10 0x44444e12b91473f5114483fa8c7ea74f6475114a65a23eeb41e82d111e94888a3d0e378eb1029b93389cfd462b443a6eb9267411d6d19ec648c8c60ca993d84ccf42749958d060e2773f0fe9fcdd1247ca09fc4496c8f8b73fa0cb49bd4b01)
(k 7 12 0xa91733113354c448f8b92c296a0e6689c64b5851a04c6234f627426ed73344cde5ea23091190b98ccb458c460eed10d041a1d138391123e32a829ea05d7195484e69a7b25a88913081438f6a38fbac4391f4ec1da221c7f2967713252889a94ef2d14a1ed4629507439331f5cbf41198fa22832de6627f3523f4b0a7889075ec6422d4a6f04d52e3e26258a7447823ccb3584a657a34519889ee2701))
(br 65
(br 129
(k 6 8 0x2f652a91029d09cc04f6a50aa47c8f4091f3d96ea302aa1c6b3796e404c11ad4a20f3326f4f13328d8275ce443827a1c6f22a25033d)
(k 7 12 0x1554f52121a528a53cadc25f3b4b4bdaa89697b2f16e52c7e9687081809da13fa98fe5e4451e405312962bea6f93788897b013b4529bc8f1f280a72af3dc4c99a1244d335ac57c2499ad6f937857a633b768a305b21d1aa98885acde318a33dd8cb58c73308954c4489abc438c623e8718c7e57ced020c17e9f31f1522a60e112a7a96717c9ac9d95e2bc8892457cedfa27a897ca054aeb))
(k 7 10 0x80d2c0e2889cea626e794bc29df2cd9991f52d2523e84cdd46eb2024e856dd66e1c4495363e8e2c10e280a259b030a95285151233207537c95f4a49cd554b54dd61f3010ed88aa49890375a0ed12622a62280a2444946c10f940512a5439454942268b2726b030af3ea7249eaafd153759f32913268bb48889d93aaa94a729ac04f713)))))))

set_option maxHeartbeats 0 in
theorem group14 : ClosedState 218 (0x40c00200000000000000000000000, 0x20000000000000000020820800bf0a2002000000000000000000000) :=
(br 91
(br 125
(br 151
(k 7 11 0x4aa8c3189e93d0c1d6718c893c056220c636087eaa4a3688a4c051d1a2415830d10651c66ae8511941c8cbe55249494c3519608f14a56250d33146c168cb46082d47ca0f3338c648cab552bd06d328f214ea655e5616f55d628310d5495758994be93)
(br 167
(k 6 10 0x12d4344e4792b4b6aa5a31508f1c48354c640e2c18c8a6cb458a4da21e460a3d2b1d1018a854af4878cbe422a699692b0b138a667f498ad3057b29)
(br 175
(k 7 11 0x7c9e55260af41b64ea99051526505375962609a27995a4c8a93d15acd255f2257154660a16b193442ea72958ec0c99881aaf1517b1d9b8759f303939bc98a4e28c4a98d0a07758c9d261531934478a12954144654a8aca44666612aa993be6067f)
(k 6 10 0x47449893256072710b370710e2958184a4ca7149d1c94d4c435159b87cc0c5edae4e093939dc49cac41460ca4f993c0c998f941c298ca3ccad2612986b04f981d1c609197cd4ede8f))))
(br 129
(br 90
(k 7 10 0x4040f6d19fa8c2961ab10fe20c7d2949b9f95320f4747ba438871589e228da31d13a5686891aa31d29d1e228da2275626d9f80de714d91ee911eb175886ac4404f226c43a0ce2e952ca44255a424a31d29d0e958841a8c9b689b67e23c47ac5d705)
(br 130
(k 6 9 0x3049b9063c9823049d0f966ab4de3ed044a8ad275d2464a69d68fa2ae94084eba563092569b8b2a563e0fead10295083588e94a9b67e20c3cab62a1468d23e94a5582d1)
(k 7 11 0x54b44304faa33342a6e647d371f333b291d9c87caa4a5b59413e440cdc54a724a61b3fa989fc6c819da0c4ce3220ee946423c962224a4653d24aad308e9255a33f057ab6228ccde524e5198e8afb34496db3d1a257d2b1d04acf4ad92a1227ac168ca63ef1)))
(k 7 11 0xa09a27909795f88d8ce6b50255da8f882a567f3b41c6ca5866dce7e15f4b458f94d476cec1cd0d5494b2f4189325427490ab4959f96c45d2c479f2126594c65f9787f152528ed4acfe76837884ea3c9b12f96a227327645a0d6b331f25a85ad0e0a24ac113b05096a2273a187399ad60eeb)))
(br 151
(br 73
(br 125
(br 140
(k 7 12 0x2524a656a52a418d5a4a54a11e79548a92b71e5b15a0c278a9492ab4c611e449074b0b92b430a24de224f24c5075708f3c8bd41cfd52870d1468792b5529d17a1a2755f99a2635717a8328e795486f0decd25a21eaebf5692b08098eae95a242490e66c354a71)
(k 7 11 0x892b4759573bac40f3018690d4255a28699d345b5885c9255895b099a98c8084a8faa56091318c9d6892b29572fd182528893455a30455e0286a94225e268ab69a3453a8d05ccc63a4c4f114998c045694398a6af928622e4f29899494a4fd868991d650666b11a24cd6365849c43c6668e8589e26f129378e44c5f2bd0b63e529389962611b311e249656a0d2456af6122824ca5271079958a5a0a1e1aa9))
(br 137
(k 7 12 0x404f91f280a347690efd0d17ecb474854c25129c837be501494ed424d14683987376be5010c13abf57f1911a7e8a4d7439235a217e4c63efd1a28d84c145291231cde4fcb7a666faf93319463c557e4546f14a212ad295135f4688486f4cab456899399122b4a5b29c46395e406523aa36325153310637be42325f2266651c2552f1)
(br 117
(k 5 8 0x10711f3f4c18e9b1c1c8fc252e3f499ac7091130741c643a4b90b92660f19a0a1305)
(k 7 13 0x52d2efd152344ed526869a8255522a55a5b3990944463d6c88d2512f117222349789f27694b9a8f94684eb44b97eafc2d93f1e4b6ba42267e63a050626a8ccfd4b0ba44a0de2504aa8569cc4fcbe899a98c88a2a789114d5d221c45d34e6294ad449c48d13a59bf41dab9275023a55b195fccc90a4a4ee2a15d5c92168bf60af7))))
(br 125
(k 7 11 0xb59731e4c6a32ae5ec97131a27ca028c87cc6666434b58c7195184311b4e6327ed4e262a67327e08eae53c4cb5a8c3c879b9858caea646e6663a4a14345fa4fca541cf954854ea2710b651bc4839299f8ad75b46332d0892b61213154c4df21c422552818c84092e7ca64b10fd8986335a2602bd)
(br 137
(br 140
(k 6 10 0x405394b5151498897a1fb2d066bdcd8a50a5468fd54d647ec467733111788611cdf3252ca3450142854a05015ec24594a4a1452899d253f54c470617e46827a34bf18d94b0ad676ed)
(k 7 11 0x80ad478a0a41492a9298bc5f24ce0260c78a235384822e027cafe6a8d17a768e9839372a68323c6f13bac8e9252ad888254ad88e0d3b76d7de2a922280898c4469688d1969111730929225612d182868a7499a957efd))
(br 117
(k 6 9 0x2c707106345fa15f54c44e98380deb3b594131c7e12b522241dfb05051ac6d14cdfa13141dac41a061252c4ba4a1328941d8c41cce0f19)
(k 7 14 0x4c4569638acd48289728c5c90144512835abf4828e625d3751cacb589fd7e223f47ec14768712e5fab5598d140459d2c0d176a228d2f5522f53a4347d2654a83296232a50e634512a941bc42f43891a185533f1324454ab341ad41125c9d2a52766a2951f7e89d166224c6a58cafe6707)))))
(br 73
(br 157
(br 95
(br 131
(k 7 12 0x889274768a3f91d4ac7da08589f25ccadda1d25cd5c7b8b144d15696891543444c46678b055819030ed8ad94344daf7b4895d94346228ea4af7a29152a30d9995c3a53a5284151d34b4495bb562c7133769038691319)
(br 129
(k 7 10 0x21b112224e8b944ce9a1880d7ca68b0e244486d058278888a9515749f444493d845a23a9d057a18a6c14d9113c66a0da5716660a2b5f0b388985632522a86895cfd278288d25425e5ab1888aba5b4f49e3ad12be7c88694c2ba8e7e4cd010af60c7445be69f19)
(k 6 9 0x4c4b13443b69226e4af125296a830d28226da3051f214b113b4b4aaaf9389432aaf92ab019a8929daf907b55ebf01468102ed7c8ed80cfe3313)))
(br 130
(k 6 9 0x1d6e90fe7912e8c8feb915a41c5cd755e8b0838c83f57280a5d5e41c4b9070344cfe0f24bc1d138fa647e8af7b83f52e41abc8c8b920e1a7f818b316c83464fd15a8fa3626d1)
(k 7 11 0x5cabe56f741c435329292968c0c1326891aa37e81073d3f9e499ba60e3344385f51a5c438992bd9a74a0e061337c8d1809db3f16657a3627191574667e8f8ed8081c63289ab75f12eaf226226333f818958a989abc1a28d2a6271f7b88915c4feca7f1653df16af0f999c7e0ef1)))
(br 125
(br 148
(k 7 10 0x2641fe8647aa45293212a8d4487cab4a1a2552f122616cfa2565b4ab049a895a1886a56a25264ab107f8992a2565a0fb152d71914675c7692d111317e8b1630317f6b2987e9bc40d627f26696afe8622ad11f292aa48aa1a92ac51e7123a46527869fa50c8acce5a23c3c939329fe06b9)
(br 130
(k 6 9 0x98ac415b274c502f91314493116d2ac1292bc92b4750925689cc69a3f50ed110349cfe7eae4a483691aad898872b57319)
(k 7 10 0x49d4329a9e6f28699a0e1c54d05341ce299b78839e5570b16897303af9fc438b10bd8aaa4de26d190fe7520f253c8388feb12a4ca8f0ee3c6564cc5c8d158d5d0e172a3274eabf047ccd25848f149443887788bf494e2ad29ab98a93f09940983270ea43932256925ec942a4ea4397b318994f2245cdc42fd12a790344c26e7ea7ccee2870f2504de2e4ca990cd38af632f9)))
(br 130
(k 7 12 0x485a2344af4aa6c34642fd0d1468c12e45c92ed17ec1c7e89983886a664eeb12912f27868b90de9b0d1a492a8d3f6560ff090fd4bada5f15126cfd235a34905f534b3306be950fe7e8f2b98f89704b8be9968d2442430d047e8fed14bae633030f249cf137895434b945816c6f2b440afe867f08925298d0de28d262fd13140c66121273c97e379fc569668d0c12e46f57bf5a313)
(br 120
(k 7 12 0x3452529a4c8758894b0ea4d5191d57f1199c1c838e995854b463a155848712568b291a31d8f92b2525650f491324a5d2718cc0ca4a4a1bc7f688608eb258887513d4a95a68ca4990ea4ca228e8a50bf4ed351d29aad949c43aa2229ad194a368622c6f265430eb112ae519254782e8b6ad4f687291a228def1d548a2a652524b114749988981ca63313)
(k 7 10 0x11a7ec1c54e4e8fa0eeb0b94591d4c832c743a4e246ca5a303083a1c274e2e904cb44bea38181c59b032527e8ad225257cc4d1b190fd94868cb62a3f47ea1c7ea227c9d533838aac94d10d18c87588bf44d456972a1d542e4ad39c664a4a4872535584be626bf)))))
(br 95
(k 7 13 0x4e94b013e47ccd45a9da595f246c8d4ec641f27109b9fd2434c951b599010894ecd42cdda4ec66260d2f1344b90d2689731925a4b66a112bd98cb38c8ed22c3a566b54d9414ac46670713a11952c466616636da53355d1b06d0aeae8dcdcb2a1b07458ad26694a9426d3a4a54ae914ab91290ef1952b04fa55d076881554a1fd5c8ca6b1b10188c1d6b03)
(br 143
(k 6 10 0x10d283111525c949688d14a696fd227010e988c1c408fd8d88dace0e2ba68bf62705098ad506519112a626236b312aa09f33383bc43a452932f9998b318288a0c88bf453be5d719)
(br 63
(br 129
(k 7 9 0xa92b4a511b051629a8569525d23852c4c9b2dbc42534789a32252ad2ae9b2028988889a031183ad42ce2282853e22b3295e24648d8f63a6031114a146b3296bf295acdc3463a8089b8c89ec1e4a4b478c04a8c3525137199f8f146443519ba87916289acc444cbe69e97)
(k 6 9 0x11178d3d5f0ed8da5d67071e21fb05135808c77ead434bc66e0ed80c65053c49a8a58c96e7e3e5652244451b05152226222dbc451883cd51620f3559ad6bf13))
(k 7 13 0x789f22068182824aed83bc55223a82c0c8ec1ea220e3dd0796ad4107338384bc9606f19a852c97599330ed75a670d22446ad5070713526d2e444a5205070316111d2d28af906141cd666455019c840e6b33404ed11d6b138c84456b0720683bc428d1b81a0e44c9ac0d07968769246896cb578aa42248ac145ac06261125ac4c44a1a5aa0e0e265253444bc3420cc28920246d614d652b581c64bf3f)))))))

set_option maxHeartbeats 0 in
theorem group15 : ClosedState 218 (0x20040c00000002000000000000000000, 0x20000000000000000000020000bf0a2202000000000000000000000) :=
(br 91
(br 135
(k 7 10 0x50aa48aae43c93d54bc483c244ce5e1a4eb0a938ae4f10eba7a85db1925a8a8a1424568a350d34c60f3334557a4cc97bb51543be43c9253b4f6494ac9728ccbd822f4834cdf30112a0c2ad28d72454a7101388fa9d0f1438f1494b95fab5224f56b4bc97a3aeb5489507e7d29c1c49516aa5821dc29c77519ec5c90d32bac3892ac124a29e1a569b56329)
(br 129
(br 148
(k 7 12 0x3042e4953c8e2a90c128c95468a91476f328710a92c4e30d404952e4f29f084a5552235a222a91a3a655c87922a91995627f0b1368b92c5d61e44a91a2a4f28b256a3b78f12a41535991b44518f2b9082a455991d9cceef0c11a35b0ca56ae60a1528d1e4549952a17279195623057f27)
(k 7 11 0x2121e47578c8c2857af91094f4c648cef1e268cf44f8fe34468d347e43d1e3a4253d82ac456a3268ade27a8cc8d6b0e246572794f8b6be48695b09266abc64bf875999fd1e83833c8c9188b2a63ad177c54464e24e88f13e4f4ff5fa38216ce677792349df301))
(br 117
(k 7 10 0x1154a48aa32f91298c8778fecd28e2ab910d4b652b1094a45f22549d548389530d465828d129609de4644256260c351e3e8c14a8ed06113e71a0a13151522c4a6454ca2a633295c9e48ea0e3b495a4699be62a0ea608ef4e9e48a9529ca1c8aa8e32a1)
(br 81
(k 7 10 0x2025cc541b4c18e8c18ccbc8ca72848344b182bbc3bcf268d0e2b2b20a18ccd4e4f18092b53c304a1318eeff8ac8c3fe562c4c13e65f4b0f248cf984846aa46d19a548db2324694834d2e9ac1868ef1b45c94236c8c97be4c18c8bf0caa11721952b3bd42284c13e9e40fa912c573290ef17c855c9423eb462b33)
(br 147
(k 7 10 0x651f260a7a6b202244cb0507b305727913a34429a44c10ca1ac489969a4cced1232938ae53ebf1524eac241d0d253094a85c922ad1193aa529d5f81c4f2584caa922aad6685f1197ca12710bf5693eb90489c55a4eca4274af0182882a52432662da7c2d98d627f)
(k 6 10 0x2a60e60c351d15a4f5a24ec873cc54358f29f1571b62aef20e2b62a60afc66896c569e20e871424ba989106d928f98c8d117f298aab44aaa51625460ac53e7f))))))
(br 95
(br 81
(br 140
(k 6 9 0x10114b290b94061e404c12867f3b20a22cfd8083c54a4794d1c28476cfe26928a180899c068e182455424591de4115a3a62a13a9012860a9d)
(k 7 10 0xf10f79db44ad0555062a55da280ae478a26879ee226ed8087c9562aa11424e86091468a76be2849d1835f91842a13510f7458f79ac4c94a6a1e28aca51733a39fc495f2768d1949234d6021257cc54609a3290da48e662442a922a19ac069a284d14ea348ea261a2ed10f2630d60ca44fd0f94c065efd))
(br 63
(k 7 13 0x4760af71ef1310d50c5cd2652232a11b51d82c9c285164554322a8f11ea1cb653331168191925cc1272f906d7cab418e664a50181a948192999ac429463998ad458f929606b92983c47bc155a8b3d892bc48eb4422e62b93e422dda22d058ac660f3b12918d823e55a40c6321305098bdd273989124b7f23e0699ca5620a599d34715c88ab0415e2af91333a9278989782c0422905388299d5054ec654323)
(br 75
(br 126
(k 4 6 0x4ae53471a25c88e94ab99485b6a7191b6032f)
(br 140
(k 6 8 0xfd0109f939299f9070e32750e8e0f180d5e5e5b07d0e2d15295a6d08b76850bb6da5ca020715097383172a9ca436c065f0f)
(k 7 11 0x409423fd1d4496c588b14495a6d1f292a030f13e2c4892865e27d232532fa689f2032f1578a96280d1c4495a1f31550923525734d2ac9c3454a56a3426305475ee0da49d35a2c1c173357cc3dda15a891223fd3b98ae4a4a4a2449dbc46da1be62a24f150db0f808ad40450ca1d5cda87ac6122463da1287cd4a3a464ed233d87bb590f21f8397c9c848918aa3a4551d60d0e5271)))
(br 69
(k 7 12 0x3e901449434bd0720f031077ebdc9d8912069a1ec476532f26b3b38c9d729f252245330c684a33075c8409231521f077c9271131978ab482a9a21e9da2b4d07d43ca7353185e8c61031589ae4a4bc4456930121e80a2af93880f713a4c0489a0ef9469474bd0f1a260c75fa0a63da0f3b20299d1c2d9fa878c199cbe32a1)
(br 57
(k 7 13 0xfd4bc4a65a2c6934d0a1808ad949c448ebe2c60a94899ac69ac120a3e51e3f46d41c5ebe65e1b50791a7489a3a257434351322a9d162c109d2468686c1460c768e2e423b4958942c122a82b441ed230191bdc47582838224c1998da8f41e470314258880a24ad668bd4e8632f4a697a31cd450a35ff0f)
(k 7 11 0x2ba6c20b2b6090548d3460949828c18e9c4668494292218c2ba6c8a2029490a36b044a60a80a44e32314280929284b1608b14ad2217a714e8ed18c5e8c7357f84a9732b13a8ccfe763c4c1203050b98a9e22c4f14e983291013c857292949c53a43d1526c345298ac152220e41d3e9b60cedee05341d3646429ca4b293ef938a747c96b50c9b94a4494883a7d362849f8cb06065b))))))
(br 92
(br 81
(br 140
(k 6 9 0x9aa7c2bc3c4a67f2326a478acca4a4c167e4a5df472064a45097e7e1da8aa061e2ae8f11653e067f266ef2027ca533fa381d46954843f06979abb5290ef22c8e1fb3f31c065e87)
(br 50
(k 7 10 0x40c7f8fd97c3c4d60225a57988809db357cc4c808ef8290184c8c7b9da226ed13b4bbdd023bc6358a123bc2fccced68c749f9fe2bf350859da6a873f9234044cdff317791d0c75f11d9883cc75a33b54c543f9fa1d4d1549552c499a0a89b465a25644c3c8a8d18ed1c96c8e0729)
(k 7 10 0x44c34a0848954549a65b151fa589a3050fa18cd218caa9907db08632a4ef95905448829f5a31d23a1d47d8a8751f45e2043e552750fe7e9f4a6a1043d83297e9de252a916280bbc4252995bf4a6424b1252c114d2a9fb0144889a3b2f2ce54c8c4f9523fceda279)))
(br 79
(br 75
(k 7 10 0x1f5610793eb443f60a8925e3b4ba1c4f31920a4654f3fe761d6b13de464250d1fa75c665e831095143898276bf65e25258d1e064bc8ac142dac64e2464a6d6534bdef1d22a1947952452905a593b2ecc5ee40c39a12913ad6307)
(br 63
(k 6 9 0x6509132d340dec1294a649d033d837bde0e5b127949293c96211d83cc460ca5ee117070a3c0d278a903455227b3060a71)
(k 7 12 0xba4bcf2a909fc0e327e87697447c4c25f4176865949e494a2703548689ec94a7e82a132f41c838890bb07308531db078abdc1951283c0d225b2064be66525a217c713f60e44cf70eb38cbc7bc1d520e279119949ee939bd827311581875c55019381c4a69964f2f359430e24c63b2f0829bc0be713289663077b81cc923048ca12eb38cbc3f5193be0619411e973b939ec7bc1cf28b)))
(br 140
(k 6 8 0x41415c7b4592eef0cd33c3c4592f471821295496c7c8ed4059a7387899be49ca85163f45b2964c85d949c52f2f)
(k 7 10 0xeb25f0f0f94ee2aa10ba971f22a4829629794874435522a454a0c6696221a632ea5e5a3dc4bd2eef13b7bbf437c9e0a89044ccd524bab422c98c75de116f7334571ee1e3ad3f12925315758669ed16efa3848a5c54c3dfe15d1d0a933854af4e63dc84b3516891334588b2a61ef91328490f4247ea1f298ea5e5e65))))
(br 94
(br 128
(k 7 10 0x22af7206329cc08fa4c8e2a19b2381823c6f233fce6a111243ce63dc448cd8cc3d8219c304a12265f0f0ceff458879948aa1e8921e16e5f194ba9c44855274918181c51a50b043e94291398a10f73da5e894588905b449744551284ac52e9f)
(k 7 12 0x11d0a98e882a5e62892b422aa1549050eb25e0ab10b17fa0b15448a726c4da3a0974f93f49d4f0598a247d94b0449c2a663330a99ec3d4e2661bc45a9e4f1343e521134fa443ec9448ab4a187993a862af90a71360a29cb132a4a22643aa45894e9756c241153059a43aa48aa86060e645aa4a108b5489744a2ac14f83385d3342db065f0f26649d3e87a2ca393d97a5d4f19))
(br 96
(br 81
(k 7 11 0x1f62aa10f20fb155091468942142ff4a45099a45bc82263a752c43a8a1336771505d44ca4b6a921e89a0a142f78e81525b9dc350f043448fa9794bf48a9a220a1f4897fc543eca6c21423e9131512a1a5123eca6968d21e1fb3b416024bd0f0fb3f9490f2533f20a3448994d1c4fd0d2cc8ef319)
(br 83
(k 7 12 0x592847d0fa414978683eb35420fa9722aa10ecac3c50598a02476524348aa1aff10f96a7278c7478ca55210d97a1e9710d5549f979be4e28494c15fa890de7fa6c1762651c9dbe59a08b25d3b38c9c4bcfe0a25d0112e4a61e5b19a3e6020fd43d2e5d949c65f19)
(k 7 10 0x8cc04479ee1dcff1514f9191e1eef13fca41c63a3fd3b8a83f8e25d25652a907947882c8c40e024a9cc1ef05919fe5b379290e2419dcfeb110d3c9130fd4f67719809133dc4661a509e62a09b869134be327112221af738b443fa565244c7f8e33322a1d489975a24352f07f89c54e329097c34496831d38bdd5227626e020f280a4a9b949c49513f3acf72d8914ba25629f)))
(k 6 8 0x51a1f2527225e7a1dc818652398d131d10e12f2b2469b388a325c91c0d5a10eaa8f30d0ca28e0b3144c242847f90591a25de2126524e9d8da895390511e3fc8d3701))))))

set_option maxHeartbeats 0 in
theorem group16 : ClosedState 218 (0x240c00000002000000000000000000, 0x20000000000000000000020200bf0a2202000000000000000000000) :=
(br 130
(br 92
(br 140
(k 5 7 0x49c9194129e761bc7d42466d065f150a59334130841a658329)
(k 7 11 0x10743d2912143d41949f45ec249e8a5c54faa107d8a84bc97d3e2a8b25689a9e6212fa792ba0bdc91a5f15908878a3a0a2c309624591329d226f27691a5e9794bbc1be9e26228e9795a0f4f7ba26fd09ea84779bd4e4555911589be5392c286a7a4bca6ba28eb13dc7ca4229e63150f212f31436be4cca69e4552b22b07045a84c159cf68327))
(br 88
(k 6 10 0xa195d1c77cbc47449e26c77490d19aef90886c85ee12e63ba466c36529908ac4466c85de252cd2de1e1434789889891949d3472841c4de3be769793a9c4d96f09)
(k 7 9 0x232a11157493249d150e29913b0fb2f8aa8566c71094f5123e448a5d5a262a4c5453a6245626f950829cc231c37a2c95a06af38ca5d2bd08174886ca52222c91454f24644da974f05948a9d42b711253c994a8997b81130d4f68e6f25607559c9d199ea854ec1)))
(br 140
(br 151
(k 7 12 0x44c45a343b6628322a971139892efd23f090ae2f906a4a26cd2521f5a23454a23e94a5d321df1f455422355ec7152083a12712053ae90ea3be52a9469253b43a90e9d28d42b703e93283838837e8f994b0457cea41e7641c9981f8eed19d932fd0997ec263e41d09083287067511f7e87983cec59a65da19aa930430a5c41bf652b9)
(br 91
(k 5 7 0x1c4a92e47cc54ed22a76888aa4c13a832aa492b06528d08e9f29d99a2a21e8728ddaa1)
(k 7 11 0x5cc9c89c1c2e5da752062e52f29206106e983850c0c5390f47d06f96683fc1c6891aaf6389e9117e866a9c2aa8466a7a7d7cc7c4683ec3d0341ca58219a51c54669424bc7c5199a0b33f982cd41871304f32910621ea151883668f2ed5ccec3b481b3427c812eabc7c8a34f60684a5c8fa06a15c8831a24f4ea4cc7c3ea7a26acd2533d8fbe58323)))
(br 135
(br 91
(k 6 9 0x2461325434e90a714e2d74c548890d49522ed14f1f486c245ca1277c96522e47d4962a49495212b9769e441e2a3e5daa1)
(k 7 13 0x12977a9c539dab31f23e67a3e6622bc235f2a774af4538f24691f3dd42c112b8a94125c54a863e0f6458fb5f2bc86a6459a6a54a0c25c57459e6522851f1517bca5dab90fa56829a358227a94a5d720a9af9323c95f26542b914246b0547231825c88aab4c1152b95785cc54ed2822651376be45cc25672f))
(br 145
(br 80
(k 6 8 0x2a51d484638754ed822933315a2a537255ec445c9255ec545ea264ec3ca4ebd8abe41725ed3c4f972ef8a8c106e532bea307b4d9ce3f03)
(k 7 12 0xfe8384b1c589257c92512554be6220f3253a60615aa984af49e9da4ac54c7da20e2a9929292f5f2132f928292894bbda31581893ca43e932ef86894a569292b4565f350be1c465a683cc7d7a94aa612b91032d90307194c35822f40fa56a457a1c5832517a89cc5f212581a1ab722616c7188af5d224a4962a94adc989d2bd848268b681b05a28d))
(k 7 11 0x5ec4449e2af9226fd11f7c877a4b1588c0caf8c79d96e22e3a768b316e913047495f49ebac797c1c8682ce2286a07270b97e9037cc7d07a383451186c9c4957a4f49ac55730303fac58f079d8b1be51124274a76b1c1e5e97)))))

set_option maxHeartbeats 0 in
theorem group17 : ClosedState 218 (0x40c00000002000000000000000000, 0x20000000000000000000020202bf0a2202000000000000000000000) :=
(br 129
(br 95
(br 157
(br 104
(k 7 9 0xb63f8af99ac48289b162529c622f711a28e470125a17325a088ea0b433f83fd5ca49d292d0d362851d2e450a456f15097a189b5445190d82ade7e2aa5cc364f2914a236022e4a58a841d5e51c8c94c753b19)
(br 69
(k 7 10 0x1e24452e1792a27150c460e26b257cbdc99a22495f2604797489ad3d058cc544447174856a25e245492be52216f4109754461569c443e2a7ca45722830f60ca40bd839c4b393a4a334bd8c843cd5f24d4b726a6b25e5301)
(br 62
(k 7 10 0x3c4e911d0e31199883c450d1825cc768226a4dbe42b5137ca0ef115e51b064af7266519258884dc95f209b3fc8d33495d20b741172711f25ca044da84518a37cb0633150c1868ad8c8e91e29121a8cb041e5824885b30ae6824d4972b49abde4b29)
(k 7 11 0x233071134362244c93c36520d656ca6325b13a3c874a747cab502205722358226c182757ba028a96d420feb33043fa5c7894b3c9b56226af93fc9fca49a9ac7c98236a6d222bc3688cd155e2844ba1c713f92c8383f579ac2c488c9d353885ca5c94ab4fe4456e274ad8c96cc325))))
(br 145
(br 77
(k 6 11 0x428aa829f4d1025998da1226d252c11624152293c245344911a92a446d60b456e13aa11f509839cc346022c4915ee4a183331a26d478b12aa9183abc4246f5e9024260a7f)
(k 7 10 0x61344854244257a94cd4424974fc9c5ea522525ec045692e53547514692909780af6334b1f228e3220b574462a1eebd4a4489be824d48c96f150c65bac474871505726096329928bd504b10b18297b154a6120a394d4428c51ae63e94c6420b3f51adda32b))
(br 127
(k 7 12 0x11f0609f3578f91312d3ac7ce247dfa1fb1f35d2c8a88ebdc86c56968b0952461a274454f2c192821e72d13a468967091faf92ae55d0e82b04829ee918fa6c116ad344e20fd2a20aa6c7e923dcb19285ea0a713f5722c486acef74789d22cf93056e1f2754148b425472b)
(br 91
(k 7 11 0xd121e3f1d09d599822455b291158f88695b3f94d7cbd8e911d8aa52c13e9071231584894a0a8fb05a220e36c24475054a582d10f98fa5209194b05a35339a6c4253a41c6d488949f48fa52d16084fe2a1d97c689b44a5a250962c139868b04444425a3058a8c11224ec16533f519093442ccc18fc1484be442460b460a1629d2455b29b5cac21b6b43e528a8b5c9e028b)
(k 5 6 0x11f1824bc9c4763f4b26c28d1222301609014760e8b)))))
(br 145
(br 104
(k 7 10 0x33a548fbdc9986b2daa41c506af23e47d528ca8c41824bbc2531f5484cce5de9751ae4548754a5053790547c389369d15aa93388d23e7f96c469b52e4cc36c155eb323e9e8a18288ec7ca14a84695a1d25f7796d5203aa863e23652e91092a2818f846ab6530548882aa6778f6835782fa84948a128a77d6e0a47cef0a4c15432ba69ec4a45092a425195cc163e1b47b7796d46b7)
(br 92
(k 7 11 0x41e823ac042563dade4b29213050fe4a55e41c2be4a7b5ba0a2f46b09f2db044fb343d91f35abe32830e98aa024047b9d23caf48c9de93ca6821ac77a32a32cd3202eaf6824a50132cd43197a948a6a914719929191462a480a3f19a59ac1632547d5a1e60e23f4b8c9ec244e9a89632b84a5c41d199d91d3344baf44acc63a88125d7a539287b12eb31337489560adc23eb7256ef27735bca8cfa28d32a1)
(br 96
(br 140
(k 5 10 0x1690b7570e627c6f23eae294cf33047d666b99cf505101b49252645bab8af2ce66cd2f2a3)
(k 7 10 0x10720b1f1331f5e247d43491074190713ea4c7d4211d5496f1f41d2b3d133266530d1462bc7d20e9e96c4f5e241d1a6b15e29ecd23ef10f2a137a6e66167271429b4cc042c4e23c56e19a71255520a66b12a2bce32b12a7bc1d1a4ac28d1a254a35bd742f552975086d11d37a54579f41e4fa3dccd388af1bd2a8d0cd2aa853725))
(br 94
(k 7 10 0xa10a0a85f33d1f216297568e22a47bbe543252a2389422660a4ae222831f8489589d4da3426ddea125e4ae90996687cdad25748e9a0874d0502888e913a791258aa3ecd50c64588cd8c8912bce910226d2244b351a20cb3212894b8e92c49e912267478cb354301)
(br 91
(k 7 12 0x748e980cf466c649ea0e20e334b1224648d5494623ea909b46a75d20eaa91363aa74f21ed415894118ce92c4a350817c4a9a53a4893b4ad1966878ced295696c80878ac458ab6523a9ecc325056a35057c8ad275d21e4e90ea82a7416cbe3d93b4ea8d427d1528395a15b1f41c8c8ad8fa0f4b3d8831d248a3423e95669054e9e53623e94a365709)
(k 6 11 0xf923246aa49923225652828378fe33a74948ea797490919d12234466ae38d05115487f41542b306f789421131d4a67a86859a22a1928284c66f0634dc2602b1))))))
(br 130
(br 104
(k 7 11 0x2353b0839dabc3fa762565f4ed2e3f53b2328357ae44592e25cda2528b3f88aabc5ca3a949627f9d92b47dfeb327a4b42c5de50cae2a16660a341230d9fa0e521825b212534af3063a456561831d28294d16b67b0c1c1a6c254da608712e52257d2e3eb7)
(br 92
(k 7 10 0x1d27cc7c778a18cc544b8e2435223e5ee4a48ccfc5bbe63e4662b41087519063dcac94b2c6d643519a3ca43d8d67fc7d2e9918259843e82713052e7b8e91fcb709194bbd198aa2c25e564ae2a1664bcae3e1c449e8e5ba442ce4e5bd565309)
(k 7 10 0x2642331f50acc12937d255a86ac47c8f9227090917cd555a12249d42f99e92b4f487ca44b8a39f5f31f74847dd247d327120425e8e8aa8632bd23274857d2c87a2a49e3f6b7c8f13e5154581231f46ab48fba51984adc16f1d2242663ea19e84aa2c4da661a26632c1)))
(br 140
(br 91
(k 6 11 0x20459bbc68868916655487107c94e4a849e53a4a46556bc43a4a3b35f23a47c966a907da3b04d194a349d9de304a940a0ca3a7a1a273439d20c143ce546a1)
(br 157
(k 7 10 0x28e569064b9fc1ad06af13a74912106615491d50854a0d5ecd059ba511948a18a9131668733602bd1024b94215e83146978094128c57a0c38a4a4f4a3a08a368a5e52b929e4f466a7abd99851a5e4a15f1328ccd8883520d2521e8b0a3579f62a0a3879e466946a99a28d19a282af87a0c878f24390f51a5e52c1)
(k 7 11 0x172608cd5ec7c5ec4424a975c8451c5832913d2e8ca8e8b366851d2c999bc9f96d823e43f8a0acd9a2cd41345832914b2ccf21c5d23043055e7166af51a3a4cd0b6c10cd1e57a9f13953cde77888d7cfe1d2454f3411d4b6b309597cfa4c8ea21d72a35083b02fcad46c12f428ca1a58997c8304d19e9476b1472b94ae52f47)))
(br 120
(br 91
(k 6 10 0x879f3254742da1247416e7612b094dcce4ab14044958210f4b13350cf421e96d18e8877cc7c4589d24480c25363a49d9848b9e96b2342dd8d3b1666121e8b24b095691d182304b3a5c7da329)
(k 7 11 0xaf1fe268fd1c27b1f44e8f1d23a8fbfc27d4d3d94a425124fca53e55e21c3c913293fc4588094e664cd014a64b3b59b341c6661c64a0aea345b89ca5112822a5a31da38af0b64588e9c64a9f1299ea030f9d8509a31f23e58c95fec1))
(br 135
(k 7 11 0x13d3a62af9444749721f361898b15067a1414b8f2b93061b2926a3a4f99380e25360973612833d182458fd51a2653011622b7118a8b951bfc83a561f2a12e50122294ba4ad2d8a34ec749f24352b9496c4adf23e4b930652252f974d04fa2542cba45c85c95454bbe5228e027945858ba45e91645657110e93051a2ba2c7134b2bf2b3cca64ab7)
(k 7 9 0x2dc8fd1cef68c749294624a4ec9b83af5ee3445b8d19dba4749fe27cad9dc962b1109b889724eca3cace98a8b90615ba4451e7ac128e3ef907bc455a3dcf950894c451f74828d3d8fa844ca258222b3b256ff23a2ccff8fa6438a8a7ea2d7223e0feb958c741ee3f2923a94ceda297)))))))
(br 137
(br 81
(br 95
(br 104
(k 5 8 0x2568d1014565e4be566304ea35ee80cec28ef13f89cbdd1a8cca480a2b05)
(k 7 11 0x2be8d1297c888a85ee80cd480bf47fa327e83051aff3f44566a8cc042770f8cbc5173309d9f5825c888a35fe52c7f1b44e6764e6533522b197c93b465e325015b3546676f94090115af144919233015c895d7c16ebe750fe7ed348a8f91f3353f91a454ad4c6333b50bb422c8d9488b4ae0a4152917294a0a8b97894bb4829ee4709))
(br 80
(k 6 9 0x3bc225dec707f43e76918fd1df193d81eccb3d1193a9230631932bb47ea327d7cae421e7d9a89512d43d4e75548533451a1d498c7c8fc150f7e8750f93ecf5150755393245c0632c1)
(k 7 9 0x1fa7f8ef2a6462028b232ed9dae47e9198a91954b0408cbbe2ad15c8d160c140da8958a321deb1328b14658e21e8914e2e83aa9d2a68aa44a8fa688d1548891f6327960bc46388b2be257257890d4961e8c9f482a02948f1415123eb45828d)))
(br 69
(br 135
(k 7 10 0x414bf11a6b1da771055099c548d6284a93b8cf5b2623b54260cac2a65e4c5251fc3fdee8649480ded2b3dbfc4544c60f333b4e26088a9ec769078ad9454a25421db4b45483d7602232609ec76c1de33b)
(k 7 11 0x76bf499bfc404f9a38fd9795f4bcef50c6457c7b949073be767fbc43be8e7f87b3fcde2028acbca2a7aa3c9ebe28eafa5c14998c1143151058a89398e99d0e52f11298c90911aaf3d93383c068e20f337f8d122a80b1c80c9c554ad8ccce5ebf))
(br 135
(k 7 13 0x1571523f4799ecbc84aa63f47f7f9ec8481da4495a6f2dd0c2fca180cd4e231caf4683a96d534b26a19d07549fe15e6b24a848a12c5657696e5f2b29611a579535d5386b1fa8ccbc4d5f307998224a19ea023be32cd15e548a950ae5db3b)
(br 99
(k 6 10 0x1051192fe6648cf1464508a1789f48ca9c7e8b14560a78b44b73b05b378ff4664622b7b2525b5fcac23ed12d83b8f98cd5e8e3e5193f6774b)
(k 7 12 0x54c1cbf03faba0f190ce83bc42fc9d849eca583086b80ae41acfac122a76a027eb46761521f5831946846c646517309264568fd4c906d18284ac941478cc054a4eb457e1ec119a2ab67bb186b0e24a632469ee96304b74718249ca91ec3e96da3231153b4d11a33f2d8609da41da24cc64a9a5cede2af)))))
(br 145
(br 135
(br 165
(k 6 10 0x4cd050b984bb49aa2a8f8ed41d1faa854c1e7a4cdd24a42547194c253398be45496e42662252cd31dd20af469520cf1f5bca49992bc484875a0876a12890f2414b66097b072fce220e972bd1b01)
(k 7 10 0x3fd5357109938c154cbc3e8ceb717a94901252f1928754a5da0f343848ef4c9ec5b8c7838ef28683be483bc48382da0f3da0c04fa58c83ccc4bc05324f450afc22602cd15250880b34b14bae5db3b11f4544bbb4563fc78952af074a358e7bb19291f43c6530919a5cbb47695778c94b72b))
(br 119
(k 5 6 0x1f44dccc9da7e971215cabc82a861e25099d360b12ddecf6c7)
(k 7 11 0x21301076a026d10976d144260321a5a5c3c545a594b8094b099a5bb6a6af2028f89b93880c9c76a3f3b4ac908bf938af78a6ec608ca65e31f1e2ed20a8f95e5f8939d5052d8af2fd3701a5b1c3c63e1d4c12f536078a563e5fa6d8e23468afd5f3327a55e0e284bd4d876cad2e50c7f0ea82a3450d072d88a9da8d1fcf73b1da345093b51b2b17e7487f2d90799a6d8eff)))
(br 135
(k 7 10 0x7ed5c7c9328adb425df27eae42e60a21df2a71e21e36d5f8f1668975cbb43e6124cc7b5084aa0b5f2d8bf2527945adc4edf2589258a8f91824c8c129d2e549095cbf65226466aa4b1276b91073f52e2d8bf45a85db2f1f2909e25883c4e9af96c8b0e94e96245ade660c250be5212429dbc5daff)
(k 7 13 0x15e7ca76971a2112c72be76f10688e21a2fd5ca5e3e3f52731cde264b91a31557c144b9162255a5a509689153b4689741da975091574941415a3652764592e89076ced8e1a36557850bb51671a48768ed9db1caf4a8f992afc839e25f8fd20a5896d2e22284a544dc9484a2271162929214450938d0424a9783cb413242c7dfb0509bc988983888cec99a1bc58eff)))))

set_option maxHeartbeats 0 in
theorem group18 : ClosedState 218 (0x2000000040c00020000000000000000000000, 0x20000000000000000000020000bf0a2202002000000000000000000) :=
(br 63
(br 61
(k 7 13 0x11b13a510a181866a8602bd202878b181ca45f91a254334f29d12ab178814d3ab1262274d25c883a76added4766c043bd9a5cc5543250cd4e91574840606cd2f5125c826cdf0510a82a52f12fd630910f31de2818819e3294e89d0e2509033ca6c528c740c4ed76be296228980ad431e2227ea5234b58089fa1ecd7890f31cbf5897210157a7e405125cd3451a0e879721730f66ced42ed)
(br 77
(k 6 11 0xa510394875415620e2e93047c9038fa2aa120641d05aaa52b124e81982588b54490319ab583edfd31336ab3350c057a6f074a856a1e2b120a79099c060e41e06a16683357a829bc3cad5829f)
(br 141
(k 7 12 0x3046312a5485c88550c04fab714111485809629f10978878a066f425623c5098a9da43c9fbfc4f8ed44bbc4e90f37ade034d16a84c144056e405de27a9f1259fade07290e24e542222a13062a1254b93a6f2669289784a7d620fa449bc398ea5ba742756e2fc839625b51cdea1266928fa16297848e95aa7e02bd)
(k 7 12 0x55c0cd9497b03ab8415727d2d5469f07d87adc19b33838ed4f4a18fc2a2cd55e67073182c6d653203070b129c9441d1f1d33580ad53e4647fac42559b011fe81c94509827d5b880b04a52f41f8448f3012c60e1564a224b93e860973015aa7c74a02938609d2185e3337f8951727d87adcd73b))))
(br 88
(br 75
(k 6 8 0x10f40c81c7c4ee3e207271122ebbcd69f0b643e5e103a5c3e0e43d070ef8d96f2e0d703a3883a6c8394577d2c95c3e3e6f)
(k 7 13 0x7b0d699c1c405de14299a7c82afc8297aff39c6c5b8449ad1f3b8ef2dc5b9ac2dd3b1f3dc3c779421054dc2512284406129f428852249b254202f14d83d99dde996082157f012032719aef26c4cd0942adcd14e86b0de8316ef154c0c3b877a0cde1fe7795c878999a820b6da5a65df1f3db1c3d96e202d1264f234477a0e0a18e5bc2463bb499788ef3fc68add42a3))
(br 118
(br 76
(k 5 7 0x2547116a4bc049aa028ca847f8ff5184dbc52ac70d60d6f13da0e12e6b7f835abc80a8e26d1)
(k 7 11 0x2148da0c9b18e0b5809e28915d46ff0a1344959375f3a895c3d1b948a9146a1152d11a20d163afca34dd7c638cd4b85fc04a9285473b7fa34778519df29068a5e0e779d4a6a526ba59364b4a14a6369f18e88842b34c714a9ead60228d0f1fe87b1de22fcaf28cad2262261e9d68828d12b55c82362677abc9f9f2779fea31de3e4b98fc3d427b))
(br 78
(br 104
(k 7 11 0x95c7c469ee1ef10af35a364d8468afa69ad3b46c578aba3547134f92111a57c4c4ed1f46c3cf70109b358e9a393d2fe3e4fc710a394a3e8d15e4f63e9b3dc0c8f91f9a853613332763992f014687725d521d28d18e7b101468f73b24a3d9d536ff)
(br 128
(k 7 12 0x37c0c27cb73343c426524f4a282adc4b9250eb092d4d640cae06f8190a9b99875414f2e909b1851a0731d5373313682b344d906bd3783bc6c518de20b7f3ea6d6e2767d0cdab94687c94b53da8417e949035ea6cde1ac6696ca34f93129435a364d9bc639ed6a17e8d11a512072904d1ed1a3fd36bd84a241ad1b4f8de224713d82bcae8f9ed8e99)
(k 7 11 0x3fc38887ca446cce6228a929c447cf6c74cbe47ca067f96ea90998790f4c60a49466925534a538d0606212714862a17b1b1c481a6c9088d308bf389461c536ff040ce29b46ade66e910306b3dc3cf24a50f2263e1366f2320b70344a7e662068d2a43364a415d24286104dc0e52829bd2a795bbc4a087caf43c5ff3b9285045ead607190c792be63e136bd1f226d7aff0749bc7d4dade66a1)))
(br 128
(br 68
(k 7 11 0x40cea5ca8cc7034a34469d4b95187d63d744d899638994b90f27d46d11432866fa6a5227d7231d320b687a5d7b0904697a9735a3646c8dc1d034d84dc7dfe56c529370d11352919518ff40d367d0e6445468d136bd3dad44d86b0c69b5f840d7a544a16085e9cd9a9b3789b06b4246f6696c359fe10a9977a8d3f33)
(br 58
(k 7 12 0x2f48549c16c2ac95822356b0310a46abc4283eb051aa3081b456a9b07d10f46b45820849c51ad13056a9707d17e9eccd825ca546393d16e9da8cfa56c57d5c8fc3cc723229a8e4a1727d1d2bd5a83ca7c419034fcecaec6c1bd1a3ea6e66a121e398ce0e7035a8469ec6f579191038cb054616a7b26d8e28f1b1ad2e99)
(k 7 11 0x1727d14657a940f6c11e56a9b05ca7cfa97059688b70635b9e5722fc794d86f4ba142de0e09737b043e8de794da542f56a4b8a52d416d9af13c883a5c819b4134a6a343c26ca33cad455d3e878b725493a7ce62fd47336089b13eb5052ade1ea31468786f5aa5da28d08c9e606878772f56a1e48d5190517238ad55e41c1f6b3033fc8d9bd2e28cb52144b897609f44b96abd0b5398d12d52e51a348299)))
(k 7 11 0x2d5de970e28796d4b96c43c39c0d2f2b06712e33d5c4cd0d388f14ac1e069b157818a50c69ea6d8e2d5091e2a526546ff136424b61ac6896d2e16c9aa32779ad469f0a15aa1e11ac11e2b542423606d1518f909578c1c9ebfcef639ec7f93d4349a5c8f1445de40c81ca5113c6661ec613fc74c44f1849033fc3fe6a28c63bfd367b27da315))))))

set_option maxHeartbeats 0 in
theorem group19 : ClosedState 218 (0x40c00020000000000000000000000, 0x20000000000000000020020000bf0a2202002000000000000000000) :=
(br 127
(br 141
(br 128
(k 7 11 0xe91d33b29a9d97b0f0a568bc4a0a7305098a24d1878a519b4d265e225e0a7121e26689b99055060e415a28d13b13d66a25e2ef018d0b4d0ff3b2d8a30959da2d062e4a71068b3460a424ade145c8f33d11a52b461e2549d11a5093a7328c4a93a8b5fadc4397a51ce99d88b5b8458284ea8d2769db6afe82224294a131d349faa68708b5f8874bcec997887f11297484a1ce60a9b)
(br 120
(k 7 13 0x3ea6292b0489a0ad122a2dd2547c688a91fc567682a7443895a1ea6444309135969aa131854b04d18a887213058f842b44a99ea9c9d939688d154bb43c8a94a9d2335420b24b952953a72a0de9b2de0a0e930c949299aed9dac44d95a17f337493927674cd5a244c82b4447d36bf25a77a6acda494d1138acee6226c5393658d0d353be7a8924a23e9d12135bb5a299)
(br 130
(k 6 8 0x12b17e4bd0ca183f4b742a9da33d4542e5fa0a750d262215558ab4b9848a126cb129c445497ea244f6fe212897ea5da31f)
(br 135
(k 6 9 0x1250b798cec3a6223a57a4c5113a542632749aa4a9dac43445bc848e952e95385ec752158cf490a12ed)
(k 7 11 0x5a9a311424749a28fa7492a12a19365bac46893b51d3d44490a131f53884ae5da29a9db4431d0e2dc9b9dac57f411258a8b147c448a34ecbd50c56622645bac6421522fd6214658a84bf8acc62215220d463b4a745cc44f50a66963210a998a42b513d988b190a5d7217a9ea5c1bc89999219ea9dd32d)))))
(br 129
(k 7 11 0xcd3882fc9697a18f151cac518d125a6c5a8d19e909829ec26489b463a10f74d44a6a764cbc44cb464a17ef90f64f60a4cbc43c6265fb463e9d21e4257214666c945ebe5420bd50be53a3e5114251221d132830f13abf415a3150b795874cb676257413790d3a4f14c83d9371f1368f9e25f86d28d2f2b8488ea748f94395a5da20a34384baa67b2b0f1c1a6c3c6662fe2b3b21e19b3d789ee4ab1)
(br 149
(k 7 11 0x50ac4ed1322a53d58851aa4fd16dda97242286922a4a116ab996850c845f9e3494e94e5346316a274b150cdc4a8a17693abf51ccc88a129688d264871ede21a31f4e89ebf41ee3e8d538d11094751247d32f17692d25b4358b1c6895217268bf439adc50aa54e0a13185ccc50ea307350adc37aca4c57a9d146146875bac666435211f32d1334b5f290a85db0f)
(k 7 11 0x3c50f22a77898931494fea1879ec5a85b7882627f318529fc7e09d689fc508d142a9cf65b8787720c6b03f5896d8e20a78a0c4cdfa548ed18e894696c78a022d64257cb598c3c4cd1246afd473b25a5f90120b156382fcde26ea11a278bb50143dac5196a224b596887265e24b1e25f8bf83cee662028702d5427f43a8c968a13f931ad8369e27f0daa79d9ee1e8b))))
(br 91
(br 129
(br 88
(k 6 9 0x2662564af142443d46d11254ac7b0f675af92534677110f212ac15f8954cd090f24e8c12a47f4ac95e32912b3d83f9ee8e276d647ca49d347848878fe7917284a15a305)
(k 7 11 0x52d04f2b911a276ad87aa4518bf52b449c952a111ba381e34745ca6d63c4a13d8d12844f8d1528bf4aca676254a10c14692b293ac0484a1e998c29d83087f37ca4a24260a09530ca5052322961e0febf43df24260a717488e845a5652f1549051d48f88fa33053ea3a6f23b33495429d))
(br 117
(k 7 10 0x9d0ca41e7688aa4c11295393b20f1154982274b13cc3c22a714e92b5ac8d5382550a6f58c14242fd1f22770f10a4ec9e0b3d5382154f055889d21ef903f91aa71f53b058a8874ac4ee32fd11954c1ddaa1)
(br 141
(br 135
(k 7 13 0x85152a112a969e250d34768a12f67b1d11976a025ec44595354f5e23f49abc49a9691919b018888d2757b291424e919425da1464a9426314e5b6b75380cbc688f14e85c952468a925f1950bf54e2e45390da0aa468a3428e3283a841c5378cbc5da14e29cfec10ed29c4654e435a28541a6678a8c9d0c22e50a78a2c5046b3e9a2254a5459e6033b)
(k 6 9 0x34521a49e5e23445fa2e03050a9234a18c88722c438839d9fde2ed15225f332a51a4cc8cbb454d3b8cc054247de2ef))
(k 6 11 0x2745fa2c0d630d049792b113451a28d423a43e63e99a853a5889d1f268a344c4b9465fa14697cc5057ca854f0f))))
(br 79
(br 129
(br 157
(k 7 10 0xe2e90e266bc40e26b335e3332322764a0fea12e4fb1514b3b9364f513789274d57e2243e9254b93d5aae45ea66322fc99879929354cc65f219b1924abf159509d2b588c0478897222619291d0e532b1)
(k 7 10 0x991338a962267154466ea10f6a691b43899a74b12265240582f107f3d850b34b93e84bac49d162609bd32334b984c1407daea1a49c9b9e9d51180ad44ca1220aa126684a262a5b452cfb3d0a12d6269eaf45089b99a12cd808a2a3a711e24cd0944b353b19))
(br 117
(k 7 11 0x24a68c542151168ac47e8b983bb48a911335622e52f768ed7e9157ca844f5fa84847e12d14e90976ad41431b0a166c1dda24e474a54463efd0cda189951a4ef941e764cd091731513347c8fbf50968a745084292e9912f076882856a5195e8325d72ed97c644262a24f2911b2d4bb3bac8e929c225731524e41c1fc83a36895e92742d4cdeb1a3844b0453a1294ac466c562305)
(br 137
(br 81
(k 6 9 0x1015a89496de25fdac26b1b9b9de29444afe327b0efa39373f8832fe3e2149ec7d4b202bf8d857d2ca5cdcd7531052fc96a2242c66372f1054d4275a24cc6602265f22744be33017e880c65e33b)
(k 7 11 0x1e31f23e35a0d4b23ebf51c4197f2f2a6af8d12d4b11538da757f270aea4a5ad7cf611d2d6be83cee661da8f84d2f4d64148ea4a5a9a2f19da0c414f69aa3220b1f1e2b505d829e2d19dcde367f09d2ae7f11999a97079d8f146452e7707135465072f3584c85b2334b9dc044c92968a749ba962d4a1a3bb4f6af))
(k 6 9 0x4c4c14648ec342b2bd94c04949015ec445a8b91daa17e8b512f1980cbc94a224052f3b22a23e6f1192ed1e0a21466a8442466aa7194bd1ddb07))))
(br 151
(br 117
(k 6 9 0x1311a3091fa34613370d17e9f32d0ef0d2295428399a13192328490768c544b95284a0ab12127c850c64f966820e32a92329715223e9750bf5a2ed)
(br 141
(k 7 10 0x53a0276c648c9bc10944c7dfa0de84c660222ddb3711980afc4edfa7686b22235a2450cf4bf1da458d65cd3b54d5599845af4a153c66030f0ed29e3229ced5a9294451914b8ca7ea7172ed7e8a5a7ab512e224768eaa1218b917a892ec6602ef)
(k 7 12 0x9d94225c730d12e5fa548ea8bad9111527ed6cd6ed1a24297a1fa751cc7ea2d42a71fa8a9622d5da9f86b87c1c203191da43d4efd518c7358ad8829f2a153c3c6b95850c3c9a8879adfa4cc35cee33010bf998d12841528d285a33b87bb51713)))
(br 118
(k 7 12 0x232d18fbf47e8972d4cd80bbc4056a3f916202b51019fc6478b4547131d64b85ad2c6696aeb11975a36978f875d7c75a5cfe22c975fc1c14b1978a024c880cd44bbbd621328b1e2a309995a5da207780ad48fa56975c91b1f27114629d168d3f4ef0ef2b5168d9d67f0eb5a9654591f4b8973a8cd4491b5384bc6ceb3fc654205a9de823e542b90834ad1383b45530f)
(br 135
(k 7 11 0x101146a72022154ef905391e32779fb292325484a606972560222485539743f5013b8ef16a689fe0640477c0eb2454a72c453d0481b44538d158df63a29c53af7410fe8094f597ca9422d422e894bf4f1266f926668c5512264d1588f95385091af9051d86530380cd4758bf41468c5512152d1588fd1d244c154e0e994ad48916a44c6e0311)
(br 119
(k 5 7 0xb516a8cbf452d8f130a77e8f12945ac46031b11d4c888bc64a1325292f190e95ac460303)
(k 7 11 0x82c6cc729499d7c4560a80cfc809f2445015a888bf60a78c7c46cfe63916bf1059f8b51a31916a8ca2414ea38cbe63eeb2023ad6225c35a2d7e2369704ca0e32eb8f8af92eeb0c12a4978aa025d2be5fa94ff071338c8975f892c44928cd52a848894ad13f89b0cd928976894a7f0d14bafd620974d513190898cc44509e24456a4d4a52bb5f9b85d4b9fc1ad2e458a506b83a6f113fafe0303))))))))

set_option maxHeartbeats 0 in
theorem group20 : ClosedState 218 (0x40c00080200000000000000000000, 0x20000000000000000000020000bf0a2222002000000000000000000) :=
(br 125
(br 80
(br 138
(k 7 11 0xc6852348c9d4999f43f876cc5723bd058c832ac40a2634295f3e9fc9d02d3c4f431bbd4e4d40be7b18c9a8510a4666a8d031a142fcd6be7d3f82d8f27d1a51926634be53b3910a4d96207ba3a664f1dd3a23a1149a8526a8d022cd4d29d15f9a9f4ff23)
(k 7 10 0x91c64f92563e6321f31714b8bc648cad446e2e7fa5f399ea9c475a20bf2378ac416a2fc666214f3fc65d621e4c62f657cbb49c88bc6c216365f9897729c2c9fd82595397c84153a1de9d2d89ea32f13ac6ca6a333340e4701))
(br 88
(k 7 10 0xee96877a6e8381ca410f89949640b6832d63626c879de761dcab9950a123998fe8381c0429842d3d0623a82cc442cec4386d489154150a586532d11d94c0ccab9081a0cda1a443c0d0240c0da878189b21e5a0da8727e7715107233c87b17c969945482fc8cf27727646e5e82898c3d034b62e27cef91a0d0ad1)
(br 128
(k 7 11 0x3f8ea4ec8c1fda21fe9b6087548c6c3f919788948f2f18782e435a6dff150949deee3c5159ac3c60a2ab3cccd33b0489a34d9189d244d18d9311fe9790ea513a5c9f282c5482c643f89d3b856cd63fd36cf23ab82e50678c5413ea58c85c93eff8accc4654a2e5178ac3e76851296893721d7222a7f1832914777c8cea1f28112a3ea453b03)
(k 7 11 0x1f40d28352822a0d52d1068cdc32a1e06204d142ae43d88d2555243522256915c80be658caa4454cab942a9c4b42dbc5223e55211548cb57215211a3b0a58795c7f34cec5485b4a91a43cae3fcb48692a3c915548952b8a93fa15a2ed1f2102f92063b90206f233cbc52a9d))))
(br 117
(k 7 12 0x11540dd29d2c41fc3589d2e4fe7d8a9db0f0a95392329c7d8a9da8d1623e95f43d4eb520a2befd3e62e3e61e46cb513a8ec5c205d33d22f03588f90f94e825b37b1962533fc5c20a853f9f42149aa19f2a78a91923287be5daa1)
(br 129
(br 78
(k 7 10 0x2047f47c45c043d8a52c8ef4043d9f32517e425252996b2374a6c105369f2bf4080bf0574afd227d17e20af945a5416b194067e3a49d96a4ecbe28c048f91715d41a3c66461f45bd3b8bba43ec662a4941464a530fe80917144ff8f887999f5f2a1)
(k 7 11 0x5096160ccd1f22a1658311172584b0ced83291428688d1367d21b792d89b4ed099b853a6c8c7495221c32a057221c8517ea52a5a222f1b085689ed420f6b520443d2a26e6952b444591941845cdd7eb91238d8f6a1809fc4290f5c8d10a674bc4344f2b54d88f91f4d89d936e922c5c82c24948c4ca4ca48c52cf6021b5d2b506d0879dc3e66414fed14188e9050d32d0cb1d689ed42b1))
(br 119
(k 7 10 0x2750d10b011a253a1a16285808a98ca0c23e22cd6c180891c04a768a34202c19c8d1398d154ad44c54e254d1878d10d1a4a1497a531f80bc42565893b1f247333b5fe464a947c9d1193dbb5fa16cf121e789dc9ba6c88a5f1948e02a1)
(br 127
(k 7 11 0x22ac113178845e62f1538f176a5443d823063e484286a9cf4f660bc64a4cc4ead452e7217cc154a9ced98a84768a192921414bf8f876a84bf98ae48285296a53bc6e61cc98a2a52bc42e62b05419311dc3ccf4c1172a58788b266306da5a9d48aa757e0ee42933509f450ad64701)
(k 6 10 0x2846d0a154b049d050b053153bc42e612254b92853f3d94aed0a1214cd3e91117f17535232477d0d122de2793d93d23e8d095234facd6081a4793b9298fbc421b551195be765fcf5a23ea154b01))))))

set_option maxHeartbeats 0 in
theorem group21 : ClosedState 218 (0x40c00000200000000000000000000, 0x20000000000000000000020000bf0a22a2002000000000000000000) :=
(br 145
(br 79
(br 88
(k 6 9 0x23e60c0cb510344bc411e8563832c0d72fb075a24af669511dcaf5c9fc3ed12669a2a92621948f8086d10526cf448c35124048f23e81a24ad6684ca5c94bed721e43cad5a2ef)
(br 68
(k 7 10 0x1111356890120c848d6115d6973b84bbae3e424fb4647ca129126a2dc0606b90fb68a02227112030346835c0c80bee32bf25a86a2a0b73b46ca614d1de020d68d8fc0d322a4414baef11f988aa8d689f6c1)
(br 92
(k 7 9 0x7d9bc0c8f95eef1039e99b1927a3194b47caf779d4688ea5484756aa98fbdc5346896e5a102b557854a32eb8fbb4578972648095e81ad45a3eced13781c066a1d6af029cdd0280c0e122d43dc0c2654d4bbae3e7f)
(k 6 9 0xf926456b1c13b030f735ba4569d31940842480cd431819ad22bf1f67b875123253ec1cd033c90332ad415e8d4aa6602c107791a5f8ef5ac0447cb577848ca4999a888b0552f73588d3bd3ad1))))
(br 61
(br 119
(k 7 13 0x2644d91222f01768a14cac40f73bac5f6c70994a81fd6d6751da2206fb16751eb2d10973b95e998087d0993ecf44f5193e93d4cc04ea2548ca84fe4343bc0c9958899206d11327f0809f4cd4c88322a7ba85037ddd4898f743cacc0da240df643e2e3ecfe252889f4a13bd6c40df6235330d44b043fa5a21f1f0d676844c55a25f1fcf21fc3b9f61dc6b47da2b13b52e1fc669f6b12028cbb542b9)
(br 63
(k 7 11 0x206a11da7d92e3b49950ac4112457c8b57485343e48a90ceddb1311522af922bed42bf11344880a85324041ccf144c4d6a26cb3a7e4da85f6c10978c879465f625d321213992e4de07015a840cd457919508bddab9)
(br 140
(k 6 9 0x40cbf1ac22582172572f9013b47683ac0492a72edb1bed7e1da4ea349b93b0357d1c1dab98489d07744b049bae6071f)
(br 70
(k 6 9 0x224af057809ee8781eeeb40cbe898fad47f92b3463e254a13a91f1d60243cff2928ac7cc744b04429f63ee022d4fb16b013a9013443dc9a9bc44405f668a85123ec5092989d8ddabf)
(k 7 10 0x2fcad132b908519532a11825f8bf12eb9768c112eb92fe026b172568b933542b1172305e25090909a2fbc4524fa76c056a4fc3990af727e405eefb5fa245a892a02b55b68e13b093044b91d5b583038f88f9037bb05fe304509823456b03578f727e405ee3de5a12ad10a568c050a345250693367f0150bed7e9b)))))
(br 127
(br 43
(k 7 11 0x1f68917e5a972ed0b544a9419aed5ca6481a36266b97d9fc2063ed42f90a6e94057e5a880afc8a9e2988a147e028960a343b444c0c7696aa55c89960aa429602488a540840c04f9508a5284ad638a13dcb126e4aa24998a18dc05829b)
(br 49
(k 7 9 0x2fcb91de4dc051f17e54936f70a540840afc975c9030fa770993bc05826b06b05e90c6c28502335da53e02fb5c88aa027722b4f609fc609d22d5e24c61a2e54a3ec98a94359f68d0c181a6d7e3ec3493286b04b51337dafe0289)
(k 7 10 0x19c9710d449542857e60a6c769825aaa43b6766096a7f040c0ce940433a857e09592bdc16cfb15405828d092bdc8b943016086b1218d9fd72991424260615216bb4b59d84dc260a242a10ce4bd2d32b1)))
(br 88
(k 6 9 0xff2d0ff030cd80844c04e92b4b6f1112639727910d4483ba1a36a25a2b50fb638ed5c8891d644a04851fd9aa1)
(k 7 11 0x10250afc7db042fd4ab913f9d9511fc9b8189b972b575835868cdd367dafc9b9dec11035f94ab98aa246396a5f84ccd457c2572ed1423ec955f90317e6b46c36bed723ec1b66e2da256a14d3ed7e5a9ac7d96a3c9fc40d6a89528236ed50ae4448fec113748572b54c89d93689afc5a96d1b01)))))
(br 127
(br 125
(br 128
(k 7 9 0x4d933394c5831b19a4d57e31cbf07f3d93531ae6ae85115608235825cc56a24950fa18f92448aa243190ab99acec224c14d89b22ebf4689a9deb943815d7e8d17e2ba6c5c9fcf611a891da2fd1b6f1727f26a9e912a71358988930636235318acccc6a1)
(k 7 11 0x424f927642863982f1226f950a7aa708ba6d7e21e89afdf20a189cd48bcb496943315cbb43bc9d5081364951a5750be44dbc57e1f426cf6a129c9c8f68684d12d2ec750d069aea1a8d98a25820f6ef276a918226b3b989a440a145f91d3b69e2c27f9ca85731512d1373b8681ec7f2a65a8910e1ec32a1d0a474ed508a177ae6622b4a17885ca1612b1))
(br 129
(k 6 9 0x2134d17ef911d43672c10f9424b921a88b0513150a54d8e93e51a23aa113244c342a4eb25608f916aa95cbdc15ca53f48492574a357e9d1e21051339cad5370d609093bd72b1)
(br 141
(br 95
(k 5 8 0x84a249d14d1ed124ed0c2131f4551214a574e86d2342ba76029b212304b97b93afd)
(k 7 11 0x12e25dd250962c7053bc4589ee4e63eb5256623dc3aa2a7d928449330f0992a4ea15d131f21e262fd4752ef712e4c69715508a794b44a344e53129a971125b78bbc4c49711a4396de250e0a9b80b04538e948532132971323da9cb11ee7550898a96a0aa41ec195427fa08ed29c8996a5d6a29d0910ea90a11dd2e21d521ee972850a7f8784ba3e84bf60ab9))
(br 95
(k 6 7 0xb91ee958f74ce76890ed7c8854583b4c72b528f7172ed3dbf416a896087b9a4275daa17c87b22e028d)
(k 7 11 0xf11218aa842361e41562c7098bf4a99d8a93c9171fa83828654047e8fd9bbe41dc31b287e9dea71fe727b50ae49ca028791540496c3d1a0ea9540498845cc4a92d8f22651a897883e93208b8a994f6a72024ac80d2ce61ed2b7b9d43e91a4ed0f11a4cd2c9629d173d9168950b04908a71d4a58a99d87b8fa26624d6021d4b126b011333dd4b11b3b2d91f4044688d0d3d90145a2582b5)))))
(br 79
(br 125
(br 157
(k 6 9 0x29652898b98ebdc2e4fe34552b117292894cd62610b3f09fae66b038bc04588ad2357e404d102eac55246a25822db351019ac0d731517e1a246a74c70c744b049aae62a08d4eafcc10fd43ae60319)
(k 7 11 0x1e27b16a9a9631b089202915f9832f0405fa890d17693b2f5fa14b588cd0d373d85f848ca4635cbb421ac154ac65e14a9aa24344895f972ed26a54ac62f2d2024052a24505474a8ac5125456142535137409fc23b6194bdc3f653011373acca3d9deb15c8f10d7010b1224aec10fe3f4878087f58ae62f03))
(br 129
(k 7 12 0x3c499077a25e2b11192b2889199da2e651e28ca3e024a91919b0547480a2c406331744b041b5374c9291fa26a7ecde2f015a88108b2d68eef3f60a3e48ba0cc112e9dc548b94b22b359d84b9fc754393b2dc0632b90894e842a2516405351fa8ca6b1f3584893c8c9fa751fa3588d8a88b80a24405fa102e92251a9d8b88ba244ddee3a53a08b9ac899bcd6028d0b92246b8087ca048d4ec6676bf)
(br 117
(k 6 9 0x1358d8fd4bc4d8fae413b8fa5d215c983191823dcaf5cc14589da22297a5dee1621cd3ad108176ae63eb5)
(br 137
(k 7 12 0xd176840abe02b908926602c110160a346087cbf5191125540844b0477ac6220818aae4455a2c13c8af0669159dc7d12c146c145898e2543fb44102d18f8ee88a2582f11da1ce0208c9ad022e4faa50fe1e53a589eda226e8326a6b222753dc80ac582b51021f2fd203193a847d22fd2353a404f93dc8d0eda3845c06671923e8888b42bf512bf)
(k 6 10 0xb51118fc148aa0a2fe228d0bf74a622fe2b351056083c913535f92d2771f1cd72fd1e21e4b95aaa48ca5242868b062211640478a25a2c10ed96ae43de5a8f8ed2c61a0eb1f80880dc622b597a2eef)))))
(br 139
(br 61
(br 95
(k 7 11 0x4dc3e5fa3e67e4dc7507ead4eb4b1122256b3f8092d0f95087cbf63e57d2c5091a2e446a847f26a89aaa5a8ccfddb1311a5c8fe3c478a86022e4a5a2a9cb448c9363fbc4788b968cb43f857a583faea579fa85dafb)
(br 125
(k 7 10 0x2d42d4ee571722d4ef470d15a9625c85ccd4ed508850b99a86376a854e5f0cd5896a1824d573017e8b5112c1468204ae35c0428572ed29e330f26a51e722e6ca14e1428776ae65aef112508afac5015a93b2769b285824ec8514b032844284e5023cc547ec060650cdd727f)
(br 129
(k 7 10 0x5f204a527284a3294a741e536b121e4654a1fc5f9fc0450962cd0ae47e265882f95d0f03ea36268e91d8cc7d12c114221e56c792d4d7017e8c121c2f8ea3590f018c82c8da2e91cadc3cafa1e5a8b51029acf51950cdcfeb9)
(k 7 11 0x111809da7f4d46092940572fd078cc5825cbbc4d53147d6a4685abf48d2d880ce478d6d0614ea1142c12723049eb5027a25828d0c146abc3c457a9cb160bbe961732d11a14eb97ec14808c111aafa5c6447dfa7689ccec508f34b80ad67f1301ce32fd2723bcfd44542a720ab1608539db19232790b1779fa29cb1409daa15c8081a5c7da30909e578890c144ae44493ad18fbf56aeb))))
(br 67
(br 125
(k 6 12 0x77c041478ece529589194d50380ad42b962c70a5b45da588465127ca62ed0cb01153159d86d4b4794287e95c296028a9fe0607f8aa044fe2a52ca97cbb542b9)
(br 129
(k 6 8 0xa10eb2953a2a56244d1f1fb0144ad44a5fa8c96220d1944c445fa8c82bcec919ac0512c10fe4d4750e9879fe020a5204ff014589b9fe36b9)
(k 7 11 0x125305e3351016081fe7b015cbf42e4ed809153b65a40622ef1013c6760d2b51473b632a15c9193c453a02a1608b9172143015aa0c5488cc05825b9f84eab4b1639011825b23c2e4b57e9531f050a9cb160bbe9713052e3f09039a9c9d8fbf56a232fd16a44542a7111222ef86ac582eb)))
(br 125
(k 7 10 0x9a878a06c1142b9408b91725f9fd4b150b52366a284b514281ae5022fcb54fc358ff0352c041f2465130f4fd7e5c8bf2e65a11abf132b950bb43f93f3b8892e50a294a8bb45ccd65a13735a3c26a3cae66e7f818eb454808b98acd44059a5cbb542b1)
(br 117
(k 5 6 0xb50a15cc542e6325aa1eed0b19039ba256a40d42b1)
(k 7 11 0x2ab211e34d31d3f57c768c7448c75393b5896c46852abc509392d55f6b80a761633395cdc26a46a2e0211a4494b334fddabf18e1e2895a9016085acb430602a177c6c2e57e2fd361025288b50afc3694ab90be2966e26cb98fa262a304255021a26b2254abf0a526aa15c9822329aa041fab535a957f37182304b54496e024dd3b46c23cb69ba6d6303)))))
(br 67
(br 157
(br 125
(k 7 11 0x2264d61e8091d1023cc653a1b4815891d4a4feb508d4661e43d62c702fc567e23a812528e939215038989729ea18acd4fe1318ebdc3e61eed282144a19887f68c55523b43dd1252ddb3121a98ca497844c0d0d94c05fa204435027f1fb010ba40a9c4fc45a7f4b20298cd4d212eb522b4f50bb632b9)
(br 129
(k 7 9 0x9904195c5f9f8b140444cce1e0d29b12936952b13fad4464fd8089b43d62106809192fcfc3462a446030f44b04464fd1354497e7e0fd80a24b187850c547b16b3703cca6030f09f98c5d21e8c9b4963da5cfeb9)
(br 117
(k 5 7 0x44887c45522331f7ead45882d50653bf63e0d187aa5eec1)
(k 7 12 0xb160bc429d822627f5cbf41fd726083fae5fb01050aa5350c654bf58243c5490afd5cbdc589193f50503ba249e828755493329e32832027e8f78a9474d4fd7c8b2c65daa15c8f71e28921f35129879f2225e2a910108950a9e9611b3128552fd08980854c44445faa153c658221efd08cc04878529db498fbf49f4b08fcfc8fa668323f4b7ece440632f11294c5ee112fd03ba9652f768aa56b13))))
(br 125
(k 6 8 0x1012a484a02631fa86a024e9013bc4365aa958ad4549fa1da892c4c634877ac50a3b49706376be542b9)
(k 7 12 0xa153b044b54eb918e588c1538c1183198098c285822e55211250b04b97ebdc3c6026385ac04b10f12d4b650a9c969194b4962d62289608ed4b480ad480a8572ef0c6429293b6222a487bf4b120a7cc545cbb5420b14c8b15a87e9528c96c41a1e4de22a153b043aa1e0fa3ab0542b98d8c70a153b043a832a854eb945c4c2c51f3f425e22f75a83bed643dee892c582eb)))
(k 0 0 0x0))))))

set_option maxHeartbeats 0 in
theorem group22 : ClosedState 218 (0x240c00000000000000000000000000, 0x20000000000000000000020000bf0a2222202000000000000000000) :=
(br 91
(br 80
(br 57
(k 6 11 0x133246e910e48dd222ee982a4482a069187cc8c3bdfa22e8181881c5ec27cc66669d1114650e22f1943df246c5f2d71582a9c748874456ab10b1888878c9212325cccdfa13b1943df2ed)
(k 7 11 0x24616b118185a93a8eba5219eac41d3053e53a1fd2231823a744ed1c7493e4de727f8187c9d29d1d256a327f91c543c87da77431f620e91a19fcc6ed0f240c74c8ced10e45ec245c877c9d3334e843c44416429d0ea40abd629b))
(br 88
(k 7 10 0x2e476a12ad0af4264627484a560629cb93992340d0d13a57ba53626cb909188a12ad3cc141a65a428a3c244aca606123290f24aa124f448c3653034dbec40c4a533819cd1e1c53949c73223330f248c8c4ce22848439c653034d83d8e61df0343a6c246062461a48c9b9372bab7039482d9c41c6067399a3dd2b5)
(br 118
(k 6 9 0x9596bec5ac2488a1a7d85692a2568663878712b63221e15b2f336331139aa43984bc6945cb5f6b9)
(br 83
(k 5 6 0x20b271169ec3c2f5f63a56a3ec74ad537331725ad2226626c4474af56a73)
(k 7 13 0x335114595ead082ab6129108d5288b244459e55ae90792355aa91234f8ad335f624427e0a8b3cae440e4a40c739987d2b62a2b47d1037dccc2f492a7b037d84acf60a917c895234735490f0e691c144143e95d92ad52251caf10c7f22c1e4fa732469b38c0c5784d9c60640c81c3cf22069b46c544d881a6e460e307207095accdd29d)))))
(br 79
(br 145
(br 88
(br 77
(k 5 8 0x86c0c9895abd1f64a61a988915e99b051d2111419d47968ad45a9314859aa1)
(br 65
(k 6 8 0xb94c477c349490574cf45aa0a11f0d15eb9a788d9fc74bbca99e99421b314a5f61eeef1fe0a07fbaaf612891337d93384915445eed1)
(k 7 10 0x131434e920ab92624ca1250886ca509142488c142cc5f6890a10da97308bd28532ad06b818749bcb58289ca2486ca5f73d2127d913424fb9a9ded10b5549d21c4195f6c14a9051032f69e3b67a975c842beda217a4ebec264fe97568f718ead1053ee867f15a68905a6a423a4ad38c9d4273)))
(br 123
(k 7 12 0x9b7c96a20a9b222509cd5ac711244d257c84b96b11748f93a4aa88f984ee3a5219ea843f8994b91154ab4e624af94148f8b57488d0eaa192c4536bd082abd2a2347326c5a97a82cf54227abd44b045091f3ec5eabea18a8fb828829dc890afa3f151f705a19fc8aaa506b90af418831f8f60a941ae62a0b6c10f61d6be49d2d94ad622d1)
(k 7 11 0x17af90975c97b090a12b58e01c6867d7ca857a20b1b2127da0b431212131fa1a0c46482cf4de12ead4f4c27b5c8488d141ae47da129eaf51315084c7c836389eba420a84ba6a24247b98a257a025d5e2d6738f9c56b0968a742347c95e88ab58e5a88ca84579f64b89550be4152b5232978f8a7a328357c2572ed)))
(br 140
(k 7 11 0x43a0e2ec113d0b72f33506b90ad2258e41c819ec52a0c895c833506b997c540e92268bb4506af638186668fb456a9d1058990594a6610a44c831f3335092988a3c4185ac4d422d511948a5a0e3e7b8b83456a20aa15c882c6d1713d485fb1f60a0e76a712f0f997c44af6396a1f6a115e1e4cd508e3171422862623e713989488f98ec65b25a25e3e7141cbd72ed)
(br 130
(br 92
(k 7 9 0x93cf450e5f1522a49e7a20c38a7715c7a049e92717a737b83f506f745677590b11f71598858a864e19abd2be522361c5273bcf715459292c60629ca191b539625514e589c42c52e28689a84bd379fce747)
(k 7 10 0x5aa0c53915569fb1333450e2a98844ca6268484590644d4f297483dcf2a13a4262a18a9ee8988af444c45906899e87325e837bb0490a7a1ce5e3a50963d0250c9ea1aa49ec4c4e24a47dcc5de4a4e993c4c254fe1f743204e212a6f4d9ce8e21b0324e94c4c748aa3f8e2731033da2ea9a6c3be5e1fcef9da0e22b1))
(br 125
(k 7 10 0x86bdc2855ac707b27626136939ee2a1134be628984af445d2a1f33d17b298985ea1b2917a28f3150c75eec11159d8ed978f722612b0798bb4769f31550845a9cf75e894c4e06b923a14744c748a922b99888bc542d5431d68881d1c5ecbe12345154349e947869730327a5caf652b1)
(br 90
(br 150
(k 6 9 0x94972fd10d949d224f296892906f89830a349741ba622f71295cbb468838b45064d8418a1399c49b83a06b1)
(k 7 11 0x26657e86630d1af8e92a6768303be368311154ccdef0d1ee2a6623de1afd074984972762f56276aa5061274ce22b139c1c748a94362e2c60e4bc74a5f438fc24435630308bb4489cc5fa1deb13b61a23e83b463a0e241c4c45d72fd1630394894a3ed123ea709b47da2b10fd5f4758fbb6134b))
(k 7 11 0x8abdc7bbf4899fa3dc4c9a2b183a071d0e98a88326d620b98aba606226a77ec5c266a78b892af493ae62af90c707992af62a22a3a95ac72264cd132d955494debd7b844cc43d9a31340c6399b0758c4445cf73f48bbe572ed0f73d8fd13188a1af7a9851d72f712f83ac47ea1b5339888c1c2645cbde872f418892c494ae60697))))))
(br 67
(br 83
(k 7 11 0x21211f3344dfab505b5a82949aa265a20b3f43e225b418f92c6222d11171999a7afd50b04898f97d91346821f1b449cd6a3a49e9d2b5112c11d2a94187d9cc8d84cdad066f20439898a25071150af42991746c4fd82464b527c7c4163646c2b27c3c5a80da5d445125b222a16089ec15115ebbd073b)
(k 6 10 0x2d63e830ad284fe2c458c4441a851f172267784bab458a84e6284b125d072f07e8bd3048f7ca84479de3b484ac4c6b5999112846f0ae43666ef099508fd42499c1d6b1f418c116ab113758a3e069b))
(br 61
(br 145
(br 87
(k 6 10 0x8d2848297a16b0968a74233135ca12ed0bd7c8444fb25082a3a6195a7aa16081f542c1136b568bdc264b54d94225c505094b9432b22e76cf5722133514747d6d81a129b3bda2b1)
(k 7 12 0x2c42951b1120a3be22f70b121277ab4fe13a1fd63098fa5c1e4fe4e982088bbdee24b113a63ea15e8d13b449622f704eba6127bc7d6a60c7f3dc8190315e8e7b91e0e2bd3fd7c3dd1e284ff3f082c0d8245c993ed7aef1094b98240c25da3095ac7d629b))
(k 7 11 0x3f8b188a3c0fb3f92a31ac6a615c1d56a28458ad6c71f418a13044ead48f8834de7ab181a6c1d2bd10374884c4ce994ad53a20c2d4a15cc4dda107051a220d36b528562af17a136bd0bd9ec14de136bd5a92b4f476be4778cd8cbed420fd579df3b0d64f60a84d2c2e89b589d363418c12342e4c19ec14609295ebec3f55e3a57a3f63e46622b509ca5a4abf63e232b9768410b93fc64fd9ea8626a7))
(br 139
(br 49
(k 6 8 0x3b424ea120d628f16a768508ea8f10588a06c107950b35629b04bd6a2273741ae5da2545ca44a10b560a6d62af)
(br 77
(k 6 8 0xe92073d08384a06b1142cd0fb4154e4153d25a8386d41c670d20acd58b04949f22c47db349ea2b0598a4a0cd3fc549d242b1508a72c424683588dc81ca5d2bd)
(k 7 11 0x20c4557a5aa2c508b97683891ac72f53a09cdac21331b5c8ea27f2a56220eed45abc47c2d4cf5fb591e0818cbe47ead66629e6891990cb51114f4c912bd2224f5424a53d5edcea644c84dcd7f29783074a851e4b111465fa7d85ecddf258899be5d22e73d82dad06a7)))
(k 7 12 0xb10fe970b57ba0c2e52231d2a30af73b8ed27463a06b1a785ca06639fc81aa67a0e254bdda227632af0ef74874ca5094e827b1d3aa5303253095888924b291d5ee2230d26290a859a0af82bdc869f62bc4a61a493360ab1608c13e425cb584a0b31088bdce3251f2334b13de2290a84778e27b9094e9051070958ba57a9b))))))

set_option maxHeartbeats 0 in
theorem group23 : ClosedState 218 (0x20040c00000000000000000000000000, 0x20000000000000000000020002bf0a2222202000000000000000000) :=
(br 77
(br 145
(br 123
(k 7 10 0x2f44c60a8ab04639825abc42fe2a0e28f3bc58942bf82b442857e2fccd588bf25c48a857a27a508ef055ac049283ac0e021630328420eb1819435f608256929294b030ea4060aa15f8c112e123491baaa12e4d0dd43015e9bc284b55f8851e280a858e16d491128520292901359130323a23512a1608488399ad3220a9144c057a9f)
(br 88
(br 63
(k 5 6 0x45c4ec0ca120a22f2d3489f3bb041473dc0542cd)
(k 7 11 0x10155cb52ae4cd9a27c2dc87474cd6a790479ed6a9d1475761246c35a67259487b3c4b51943d92a32de4334ca8f80a4424b7f06360a52a3bbd6e0a7474ccde244bd21a1e463a483cc04952267a27f3392b053e5b13e1224f1bc969425ea7c2f5221b4509ed6b270a15a8c14f85737c0e8e2066f047a0f032f5829f999cc7f8de0bd489bcffc185a84327cfc12b05969425eafc20691a79be8e97))
(br 128
(k 7 11 0xcd05b9e99a6b10a1fe0631c25d2263d1c3d9fc1cd3e464c73350afc34491429422847b0917787ca459a4cd7e9d81adc12f49829590fa4ec147693abf5082deca13c7f3d9e44f96ebf81ad431c4f9cd7e2925f99aa14e8b506e6f27d1212298a24cd9989705b4fc0c4b85acf6074717e66cccd6bd)
(k 6 9 0x38afc17ea127e32bd20a27ca56083da857e7f0a15e848c0d6e232689c450c957e2f46f0a3a4606b7948bd2fc334a15e9bc3e4a11def181ade669d16a12ed10fe99a857eed))))
(br 129
(br 91
(k 6 9 0x454849e2456021228f2fdf29d1474ccf24e884d1e0a405398b83893eb513b15122c194957252689b4475295a93aa50c651d339db04b6b1)
(k 7 10 0x23a3dad49291977af4416ae83afc80858ad4919d8f70899ea4a84ac43d91227b4711315245f3015e93b137a9a767cc0421b51a3a0a8eac422a91aca0a0e24ad1e3a8960a7c5e97e24abf344c18a8f134468a7a92ca5620fe1fd4abf1222fccd50af4334da253474d522112cd3fac4a39825b47b52ad60317))
(br 153
(k 7 10 0xfe3b58f190a163c547cc1cc18e64748ea848eaf6a64047f41e769f0294c118231afe76690d1769f28510148982bd45adc5aa1a1828b31e2a0b778bb4b1030517159d96e5a0d145adc4052ac10c14583b50131b1d4abf428b113d224c180c6c3c89d1cc44916635f96315157688b1529831d50858c248abe40a13191e8b8a95554c638dc057aff)
(br 65
(k 6 10 0x2dc5885bcf4952c686ff18e31e865722e3fe86304cd428971fe66b1c253018b892c05ff1b5ea9c15360c6cc74f8c77f9fc77860c1d3ef7)
(br 57
(k 7 12 0x465159697b6b0b15e919509ed072522f4f71b0ea588a12f4f683832a844894e3aaf637430a116280af637530bf76894ad4318bf3dc6d62a98bf1253fd0ced03c663530ff735fc046696ab15087ca746086f7ca9c46e52b10c1a98a9c6cde2fc94c6c5f8b1a1c9cf7015ec5c86876a0317639259f88528480af6364fc80a2ac70b15f831c5501608635ec6e86ff)
(k 6 11 0x15c34add1b25c7fb1c4ed3e428928f93b4b1388b180c5c58bfd427f20e9dbdc5b91216f1b7696225c42a02c73587fc6d4e1125fbfc4a8ed6395c7f84bbfd7aa73de8663))))))
(br 65
(br 91
(br 63
(k 7 10 0x105404a7ac4a6a0a14f05aba144a67a828ed4f44fb452958cb43b52a3b562404469231582a842a479254a19e8a1aa72d22a80ced9a12b3b14398a532d285630f0b1548ff16269968b1068aa5629f42880a54b11629f50ccc3354a4144054acd8a84f4d152d7445edf1b4156303)
(k 7 11 0x4b477489423bc6b54bb42a67a326a98ca9c4a4869967a56cee68ac423a576530f2529d8ef91ccd6303035aa43be66a1054cce5b1b768a14649e99b0f5399c608d61a285528a1aa654e1e294a999cb48a83c8d70f52cedda304852f42f5827ccf49d85d3350a2368ba7d0f5ec654e8b))
(br 83
(br 140
(k 5 7 0x2f53b9fa7c2f4c146d1610f5e9cd0f2f043af61e0ce47c4c40c158f17)
(k 7 10 0x60c342a5feb9117608b11ed72850f989a1225e5244d1780af4182ef5e8609f2bd3e897a2f390fe54bc45497a63be54218e45d82850ef80af4cb3d21e2b2c14f89f978c18b8b97f8c70dec15089d9b445e02c71fe8bae42b3052771d4f86f8bb050a27c43d0f2f22a17535949f2205352e60317087a6731267157c84162b318486145c414634f687151df1b80bfd7a89))
(br 99
(k 7 9 0x44c54414878b9ff012264393a2648993343a26029f05ea3e46274a18b90125dfe344bd23248deea14fad44b8a12153e1ee8ba3c9f20294a133538868cd48f041a18992250a1e31d50a7cfe2363d90eff23ddeb1)
(br 94
(k 6 8 0x18245c6c9aad614d079dc0c9791516ab12327ec06360db15252b1406066b1623f6029ea324ec27a8f41d63238189d2262de6b97c051733)
(k 7 10 0x790f2b1058c8dee772847fa5e4cc7f8a93b48dee1fd62162389fc80bdc809ee588f72c6465b819333dc76be43f8834f0fd9991d3b4fd7b9f30707515c7f76c6542b91164ccfe1fd492673b26648c1be474f35c0e022a4970d616e670324622a1d50b23153a1cb63620e8ea16667f5888291b230a9cbeb20dea11528591d24296528e90791c0c296262064a8a877d0d0791a3a7ecedeec1)))))
(br 91
(br 129
(k 6 7 0x8121a911729f1a2a51f26890e2b50d66aa45f8b51bd3552c041f4a57c8495f295549292530120b090952b4ba4fbe5229d)
(k 7 11 0xed035a154b011824be5276a031b25a586761fc96bb452c061e3fc6923652c04978fe348a942bb482a5e46d0f2d57aa731d0c76868bb5015293a3353d5dc609f22a4a576cbc768b90c69ea32c153cec769a65a0e28714e8ca5a47519abd4c29ccb3b15208c9e4d6a58098d0a2d45a90c9d16a3e53a4fc057b33))
(br 79
(br 129
(k 6 9 0xf14047cab4464f740512a12120e29d8c83ea44a1212ac9179aa2602bd02e8de9129602c12269ca0a9a8284f69dc4c40c14fe4d4a510d2d97b4726a44e8ef92969ac5e0228e52ca5eeb9)
(br 94
(k 7 12 0x46442438c6666890e69a8c26082864ef911b8cb067a46c3fcc198854a3df3134243065f1999a9c20b195093a11b7f98c172bf31ccc7fc4d131514d4568ef72363dd1746ce6063939298dc14f7a19153dc8cc6c198c6133173dc9e2654c50e2a8dbfc18d132f13518e5f730ff97cee6701)
(k 7 11 0xf731cff1ef3b1ee7f8f79798c2e5ee3fc309e254cbcc73314e7f8f722f5b478f60f6f79dc4c29d828516146626608ad63831afd124f50514c4657260c4c5fa260228ec12328711b6098f055381cc63998f2194528f71989ae493a66bf76818d12bf14a28e96a771d3b4ca80ae5eea1)))
(br 83
(k 7 11 0xcd5e89533542172a1182bd8985c98ea131c5c214979f218c979df13b992f3e6561f32f8ca85721ed171f32f5ea1c295824cd7208977952c12e50a224439cc46ca56098e635087cc4c57236871525c847cc50f455f233515848898098d7aff)
(k 7 10 0xff0d143a74224f79689d22b17818f75eab443c4d62a813b4fe11a9d97880cd410e1eed2022246f93d1c18d038a90f769fe2e50c39c3c4e913337fa843e519142679987c99e264542d5db2d2f43199a21c5a8bf4498e02a18b8f90bd568569fc8950c5456bb45288916a7f50c05fec7))))))

set_option maxHeartbeats 0 in
theorem group24 : ClosedState 218 (0x40c00000000000000000000000000, 0x20000000000000000000020202bf0a2222202000000000000000000) :=
(br 129
(br 77
(br 88
(br 145
(br 90
(br 146
(k 6 10 0xd411eb1af4de97079808e2c10f716e7ba3eef25d062f4fe6d1d25746b1fc3f90957d6e023a5350aa4bd7dee26a6b17a972935d8f9ec99a2e1d291564534e3099a91f3049e9548fa9237a5ebf29)
(k 7 10 0x1133d0e24188fa0cef5e838a7477a44835bba49b84d5b4f74a6562263e4767ad10418f7410915bd25d2414489a2754ce22505498487b49c42491a3ade530d22e1429f1bc84a6e8f9ed7a5649dae875264576373b175ac8aba46bb290f7418693913e3992e3fc6c506c64ec1e7b01))
(br 104
(k 3 5 0x284ae37a7441942b7)
(br 146
(k 6 9 0x6d2b41d4de9d2bca08de4c9290c70980b344c92ac117a5793a40509838793690d254949b582bf1d2afa12609fe25aa0af4de970972757e27274a757a0c6792659aa1)
(k 7 13 0x2451f19af712e7510174af493ca48ea0296922bd91f4debe334809d2bf3a97a4365333094a745fa45d22453b122b7182668cd37bc44f4318de7966a86031718214256bc59a990a09be0213ae94050d5f894c0505669014cc74c7c4eafc74c156f09))))
(br 139
(k 7 10 0x4a53d0b75ab4507022ad4de47caf2529d5f92a4a533078a06670717a2d4915bc7c2460b3d41ba4669350b7afa6b3720e4ed4b415f86d1335ba74cd7896d4d4bd13b5d2769a860cdd6e52cf56b0123e3790166982132cd5086341c7f9159d8c66d1394a4dac15f84ea0c4e5a27908eca56f4d11b9f9b5073056b25)
(br 127
(k 6 9 0xc118341182991117491f3a4a3a671186ad474a1b0911525d7e27e1eeb70d27b1b47c21e66b7c756ad113d5a8da8a8b53c58217e60a1c96af4438f69e8d18aced2f25)
(br 91
(k 7 10 0x2524893306d37c9582bf0c63d883ccd1fa99079d88ec7c8fc95333787b41c9fa0f5384bc4608e98486d68c142b3378690d125ac9d33396884a7e608db4747e0a49488a130d13f3d94ad18e851c9e4720c74a1b4d21a404f238b040f26326643cecb6a5092a6a4f439b652b5)
(k 7 10 0x3fa84f12fc60a64d10fe77ab24766a1a31d528a53045fc1c8391c57cfe7b88ad446d2524b335e860afc77a4af18e90149480a4ac124a1832548afc3a86d0e2c192ad6525f5118281bd3284c1483982b5a3888bc4a113578a0a99092af45fc3474cb6221c63a24a86b0474a1aa594ad6769f)))))
(br 128
(br 91
(k 7 9 0x4667ebf4449395f2317a50c54578a148828646e92bd6a7b22a464f12d4f61e25aba54a2d474a965215348afd197c81d2a17c87896d4b330a11e4a60f3077c874a34a109e793da441edd22947b3cad6469d)
(br 145
(br 90
(k 6 11 0x35a3c928f72fcea528a11b4c108dd667a44542895e844af5326f0fa24448a2e4cdf4799288d1f4799d86d3f86d3aa7c4f8992455e1a215ebd4f523292245657a997b8a11c5d21ac37b44f27b)
(k 7 11 0x3fa844cd4a44b04578da2350711240a844e8da3fa94de22e3aa853ebf097234f62645fa44de12219b17264fe7b0cd6092e4885fa44ea0b622523554e84d1d25f99b553f9bd421220da913a9128d122bf089112cd3fa853ebd))
(br 139
(k 7 9 0x8ca84c119a4183067a66c6542bd0924c84f448f21e48d8993060e879e8890a13dd05d2b5091369823e4c111a5ea262211231a3c488fe4e8b528513079a86d08f50a25022247ca744e96c2051b439fd4abf)
(k 7 9 0xfe4de22bd092be542bf0fe5f83a9e45fba49ba368ca2622b5050af4c18c87b183295a85faf43f94a1352760ad419b195e8e95a8c11d42f516895fc46a630419a8d28632bd091224a145afc565821e54a2fc3cbdce988ad6769f))))
(br 78
(br 91
(k 7 11 0x47e0aad17f250aec957e828bf41502f91255f877c9551919150ef8aa3f8382836afd0540882ca48291940dc44252591a0a465234157f51123a291752883ad63e466674138ba4528f215a4ac948bba5221d29110748d226f122b58f8bf3343cc640da6f3c883a4b0946502ad0de9520e5293d49646e999bc41c53383a2a123074cde222f15748793f51512543ccdf2a1)
(k 7 11 0x10748c7b2321c5d241425e4a455ee23f178287b1be46f91163f5338b86f91c6542bd0e925525838893e542464f1106e93454a3441c5d20ce4968a944dd127ca864634492aae99a843f87f50c5d0e3c53725c8fa2af911d68a95febf084a4ae97f90e2471f424928ea504e2e95e91d21247e3a23e7b92bfc449293d89dc654b1714a24b29294de47cf73dc8da2b5))
(br 123
(br 145
(k 7 11 0x2b4a104c9fde325088ccc13ef93a4eb2550afc3fa0e0973fa864a0a17c9532588854c95d2bd06f9e837abca992912c10897885ec95d2524e92523ac9622b5094c7d4a44863294579bd7e0ea9294a6f20aaf9ed6ad1)
(k 7 9 0x1ec7c97a21a9960c1474982b509bc45423bd825b4689fcef5a8a111150af422532c10fa3a4a145afc5f90d60ad53f3b0634494a0a192be412f2d92ba57a3450d4948e87b8fa1a896088f90ed107f3d93b4b9d47890d88a256aff))
(k 7 10 0x21cd119b1722e48d33345172687f52afc6092248c9754848be4918838bc6542bd1397f868c8cff3a8830f220e32749ecff20e3dc8d42b508b9ed424151924a21df220b3b48e32a15e8a129452c8c5084b94aa19da1d7e23268934a508d2693354b04285f211a3bd429da7d238caf51315)))))
(br 91
(k 7 10 0x4367a294812b5d30f09dcdd5a27e330504348afc2e478b34e911199a2a60afd3e2d4951729f1e2378e99aa94ff0120e54891234929258a902bf7c892a443e55a41d2b33789051fcad26e93c5c415f2711f333094a460b157484887d40ba452ca45fbe6029d)
(br 79
(br 128
(k 7 10 0x52b043f93544841a64890aa33512a18caf43f96906b21ccd9dbe5178cae45c94a2e489a76a3a4e6b608c18885093248973073062eb51825c8895e9073045ea26222335917aa5be51105d3596b29a0f359d92717a5c93a23d13331275e9ae2ebf)
(k 7 10 0x7178afc232715e891232895fca43a5195087ca32a15e9410f99ba32a12b27f903055c848afd3a1431912e1234b82ae48c92246666c10c6999374ec5c9d2719aa32bf44c541fde21d27f5082a64aa112550be419b2d12f3788ba57a1126126af1091469110ba7d244e2e924a898a150450c9676f95f851e2a1854b290bf898ff92be572f7))
(k 7 11 0xcd07b50ae44650740982668b53a4cd3d8cd52cdf0126a4649ccd54226aa18093305d11d2ca06323e66a7f2353a06f48912ad139318de44a844548d9bc40a254301127998fe46d0743a762e28418c74af66a2851af722a3791a7ea75febf))))
(k 0 0 0x0))

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (startR, startB) :=
(br 133
(br 85
group0
(br 89
(br 80
group1
group2)
(br 73
group3
(br 93
group4
group5))))
(br 85
(br 145
group6
(br 137
group7
group8))
(br 93
(br 145
(br 91
group9
(br 55
group10
group11))
(br 127
group12
(br 139
group13
group14)))
(br 73
(br 125
group15
(br 117
group16
group17))
(br 89
(br 145
group18
group19)
(br 81
(br 91
group20
group21)
(br 117
group22
(br 125
group23
group24))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e0 e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 106] [103, 101, 97, 115] (by decide)
      OMA.W315FirstRed.red_start OMA.W315FirstRed.blue_start
      OMA.W315FirstRed.closed r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e0
        · exact e1
        · exact e3
        · exact e4) h3 h15

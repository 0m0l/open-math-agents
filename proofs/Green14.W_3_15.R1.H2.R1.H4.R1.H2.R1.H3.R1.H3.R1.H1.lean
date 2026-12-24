import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →     r (Fin.ofNat 217 102) = false →     r (Fin.ofNat 217 104) = false →     r (Fin.ofNat 217 106) = true →     r (Fin.ofNat 217 132) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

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

def startR : Nat := 0x1000080400000000000000000000000000
def startB : Nat := 0x200000000000000000000000007f140000000000000000000000000

lemma red_start : ∀ x : Fin 218, Bit startR x.val → x.val = 115 ∨ x.val ∈ ([106, 132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blue_start : ∀ x : Fin 218, Bit startB x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem group0 : ClosedState 218 (0x1100080600020000000000000000000000, 0x200000000000000000000000007f140000000000000000000000000) :=
(br 74
(br 143
(k 7 12 0xc15ed4d212421ec919130b11e12d2f3b2edfe69127359763091d3b48ed0c918979dbf45193e91d363218218b1c9dc85ea2c64b3fe0e7d10a1be2e14d8ca0f659086f65e1ab928e76a265d94785887a4299242c1242f52b2b384bd3643192924ba2676107468f32108d1e676fda59cc3396f49ca583cd2ea69399d3e0be792141fd1c0fe8e76aad2e03aa8c675c9e4de9b)
(br 127
(k 7 11 0x4910739b048521644976484d67914d4ec44cde16234b72b6bd29b4121628d5f372b631d374335892a430799dec12349d166b54d0dac92529263c8ece08727d773790d84535459a863d764a293598e95b9393741e4347)
(br 135
(k 6 11 0x2826b51d3309ad1e261b49aa6293a142268e359e686ab08749ea6224ab2826b86d6c2f90e51ce6adc2c9a8894654e0f53329e26adcec27cf68384091a3f20ca707939a7cb0a1e86bb)
(k 7 11 0x28e48e664dc438e76744e167511683a26a71499da6e9387529c91c2c3ac4dea17d5b7f07b2ecfa59ce62ed3651d37818b0a6f6f8b87a93639d1ca72df33898c3dfc1cc5f4713589adf3310e39921b0aee4e9f1371d53216c184b6995e9192325b103a3a6d0b1217a9361e45f8c9ad724850b48c50ec3170734089991c1c4cd21b0c9d76af))))
(br 86
(br 60
(k 7 12 0x47ccf0cf25d1ca6a3a8ac8cb73fc8f92748cb624ecf5185b81903454c98bd742bd324483b94622ecb4f9f49b588f51d263a6c9389764abcea49c8fa5293d744492c949bc448991bd1f23679b41bc8f34826a649f23d5e264751ea22b398b9179d95d3d646cf4da04589131574b324b13e8ff2ecb113e7fa3e7533d3615c6b102e957c342be5227e2e27cc61629f43d5609f589f4af08158a6d9f35)
(k 7 12 0x9b11226536b50d61d46b6485b184524f64f06d2d4f66b4cabc1f61e8b0ff2bcd618435a0491a2e26c929a61a7564892a9a9d98c5a9d51729236b3c6791a6944a8c1b44791a61408450de919b424a0536e912e116550cf27d46459b4fa28c8b102f11357fa3e679b536b1))
(br 68
(br 127
(k 6 9 0x13717a5ac9c8accc99a3c36982454c1a4827ced0b9a8c12d6b2a313e3a90e9d9494d44c93e4dd74fa0da9921dda13536c657a1e443d661ab1)
(br 135
(k 7 11 0xa321a609274c842d8c8688c96eb33b21b27588558db0d05ea16322ae0f35899f4b389ac643baad622ac55c3626b9065a1562232b144d322c4a19ac2c66b312a69ad1d56730a7378acced0b2ed02768aec4c7b2670b28683aac85a3e6a87)
(br 143
(k 7 13 0x136b52662658e136ed06b4d9570d5ac4c2c64fa189f2e6661da7325d8e1569758d3b2767d099b18979d9cc3ca6dfab1089a4f5d0f61332365941a58758592758460c66774945c5ac34fa5c858a5ccf23d36a3)
(br 103
(k 7 11 0x26b0b0a3a3c8c51c5c58a164ec3a46b42a6c9d9374791d6c4ed465c9361ecc78b8a71593ecec40a1e173714e4d9d251e0626b17496970721a434bd238a33a51e48e6f2702c57ba0a14da6391710ab1519071570d28e43bb56b13)
(k 7 10 0x26cb9081aca1c20e9b262875aba48193149c9da369232c8b538b91dab54d85acd4ed55c4c39a0628ce991887216a33a64e40d0d0b52f53655cd6277f17a4ed1314727465622f53628d33182ed2050e9f)))))
(br 88
(br 77
(k 6 8 0x1e3353f49a8108b4557a48c40c7c717e9d44088112eff5c88120e938e28b679b422c8f99ea32a8a3146cf3688fb24438a639b3cf27d)
(k 7 11 0x811d464932574b93c9b44ed3e4c8cb3f4a343d0e43cff5ca140815ca5c3b4e6998f8a32661e2769713b65a65ff730737e94d50493d552514e49e1e679fe873685b50abd24e4c9433fd2e6d5c891890c3ca1c7eca7ea642b7398793b42c8ba163e4552767a8c3f50a3c947559435da7cfb190fd2467da5a1e1166f48cff4c92f07))
(br 76
(br 144
(br 62
(k 6 10 0xf523477025dfec12794675196a58e623e4f4ba9c7fa1e25c6d306fa1cccb2bcffa49ac4fa3e3fd0f60aec25d7679)
(br 127
(k 5 7 0xbb9bc8c83ccc4381dddb85a28388d44da6836946751e64b3b)
(k 7 12 0x3b5230ea538f54f8abcec8c9eb1328e98c1d9e51491cc45dd0c7acee1e0eb294ec7e9da591020d5da718f9cc748811faa6b24b1d1e3e23ab56789d8f52787ae44789da04ed6790b116a1cee1e8711a1ad6a3c8711fa758c8a3a26a1c8dea52cbb83abc0f3233a8bb4f80f3473a8d65ddfd5e0bb91c1c4ece693c4d9e07b5a9aca30bb269e63e9b)))
(br 137
(k 7 10 0xc92048d08fb244d9bcda5ed342d6aaa28aac649b3684c4ef4540bb409b36bb65293c0c5199e4545199f4d3e85196acf5e93342c859bc26e2b234684dcc5032627376d241ad7a123839367a964b936891c1c9b468989bc28caa36a048aa0e7ac8cfb5d)
(br 116
(k 5 7 0x11a59204204ed438cf43ce67707391a3b0722e2351d938751769f29283b3e469b)
(k 7 11 0x136fd2baa49f42bcd60eb23679b42bc9a811027f98e22b3349e9249c2d55e4fcde0613633cd70716f998815ad844790745dfa41d17a29de96870d28c837a6c4db3cff3586d1f43ed758e0fa4db3c3c87536abc9391957c2c116594e4cb359673abfc304792164549756677193e891d6d590df4b4dc7e9223e9b1721acfa2767d8c89dc7d37612764d93e879de2ea3))))
(br 70
(br 131
(k 6 9 0x242bb17224b2310f355ad2c48d769710e44d210f243ae4e93a874a260f46fa5ae59e324d69b0799485cb3e6aab)
(k 7 11 0x22e2d493d250daca1c1a5824ec57d2e2e86a8c5cba40d2c1a48ff9993b52c57592611e55f2116a2ed3e5245ebc556183214b90f0c19099eab0ffa1a5ee677087a8c53c4d922273512f215cbd41ac359c56a21c43aec8f87957a2629a41909d47f9ad9219e8f9e454e6e1b63f21123adba411e6f3ac4d729b))
(br 90
(k 6 10 0x28c850869d487519e4519728114e214204ea870ea1fe751ad827d5188520440a1c3e8f240d853e770ab47c1c28c87648bb0ff869d57221c8f9acfa155472e6bb0f68f9acf29b)
(k 7 12 0x9aa9c9f047a9c7aa7cda8708709b7f95e48c8ccd491a4e8fbd59ea340af4232a7232a3478a317b212ac649fe874b844e8e7510e86a9c439d29719e17a86c4ce93a90e21a36ba4a69b07b18cf2539170f30d3aa8d0a25c3c8e93f50a33c7536a6c0fa464db0b06d25ced4e17af5474429370d3aa8d02b9))))))))

set_option maxHeartbeats 0 in
theorem group1 : ClosedState 218 (0x1100080400220000000000000000000000, 0x200000000000000000000000007f340000000000000000000000000) :=
(br 70
(br 151
(br 154
(k 6 10 0x26c79982bf0c24095aaf0b983912a70c9304b92b263a685fabd497997a6f24e4395e242a2dcd3781883215f64318221d06a48d721e0e77)
(br 162
(k 5 8 0x81b2549484954e49fa9248481a894948481a1ad44a9f673)
(br 166
(k 6 12 0x6f2b479a066b07a95287331fe4394a4e8a71cc9b27eff4c982254a1c359237a8c48e1a4354e48d7afd12a5e89faf50d91c3c15f23b38b91fac983883abc9b1c90348cc15e923539ff21)
(k 7 11 0x40c8ba42fd13328d3a5b43ca0495246bd9f84a97b518189d182bd90c9413a6b1e6c940856913515ec5422e7ea594b21e9d9047d96e4e4c539595fa4c498db42b4b725a1c3460844bcdfa2fb6f4ec3f481a4327bea7645a661b49))))
(br 144
(k 7 12 0x83270546c25349e76ff2666797e26761578a6c645fa330b9f93f48e1e4fc9a97f237fd9c928aca6b2581852afc1bd36a39184d9bc4ca324da7c91b3cbf79cdc39a922a66f2d4734c85fa772509fb08bf7ed36671f1359f89f818aa88b5466b379188bbf5251234c972255fb4d29a5ea32aacd6670710e3c92327817a9b49de691cfc81a476f4f860d2427a4c278f6795785ac2e3e0f2af2323bc2e1f43)
(br 95
(br 153
(k 6 10 0x15a952048a9024ac0c4087b4ac5c49e16126462aa5b47bb5df4b0dc62e2737b183454567622f0ba6d243fd4656d673d85664a1ee328aced4d4a60f35)
(k 7 11 0x45d1f026647498f842e3f390ef358bd2c4c9355249e1eede1eca48af3dd2e161ede60dea35149ac5607371517989891e1635c730c3511ae1bd362a323399249aa47255184da656b3f26e28c7ba59313f5391324356b5120c9c8ca16454ff1b89b1fe690c1a49cd460d7030d643a656b3b))
(br 165
(k 7 11 0x1f65126a86b24c121a7687dc7dfa0debd5266687904aea9245d0721e779ad149189959c60933253793e24642d237aa648967844ab61e324bdc8c8bbc44562f3309a4e8ad2486930677498fa8c43c87966ba4086b1152cd74818b8b6c569213eb523e4fa8d0f8685328d0712779a0f1515e7b9a9e428d0fae9fa45e8a47c43ebaa2abc4d91f83a7ef695)
(br 172
(k 7 12 0xcf24699bfca4a1a7d94999c7c0b2578c95b2331f9dcfc464ad9fa6a86c3c879194f99e06f868c2992d8970e69f2a2879bc83271374fd27518b51199ad16062925296460cd616055294b3490de7faf53599a1c25d458c8a2c0d0b060c1e667ec8d5e40c3f633072ba7ec8d3e1825560f354943ee8b197f945276fd24a7f8fd9dcce3e0f427d475d3f64e2333f20ea1cd50b15a14e5b83c8e1e95)
(k 7 10 0x10502891920c235a0513af1f64de4681a1e998a1a33234a48ca530b9f9030a58ccfe77611237fa3e29c9f15a6f9fdec28d0fa69fa48d032475142e4a3f457c0e524951fa28611339da6a4ee4a948568f55d3f646af0c65748139891a3f4935a7ef695))))))
(br 77
(br 60
(k 7 12 0x12ac7132147413fd2a4d06f398b50ee79e0c5196b41a188fa54c71ec34248b50d699ac8671dc9da8d621f65b0a51be3e67a8c3786b64ad69616a318ee494de550b13b925379ac97978929bc4ca16ff909f43ccd65752611521588451466f40a744e68a3fccf6396a40c3e826a047d5196b233585b1fea32d6762d60ead)
(br 66
(k 7 11 0x32419df74b1326487ec8c7e9f77ba5a547e819e1ab5246fd44876d14fd64afc9ba3e5d414e7f1d10e99a889917f1d9da8c8e90723b3f9191d0bf9da8c5ead64ee90bd8393b12b518e85ba28871725ea5d4648d174d444af5fa207710c92e50f350775c86b4cc34bd5acbca98d25e85121ab521a4ed55d24fc4ee4e9fc2dff21)
(br 62
(k 6 9 0xff13285c7d4648c731ebc44c9454388b0ce5b3f5620ee2892537ac44652537a6546551123fc6f58a745190e21d92b5)
(k 7 12 0x4a8aa0ff90a2d3a6902d533454590d0674cad50e711fa1bd7a434fd1fa5b2a8358e23fca521caa2fc8726c3448d2fa0bf40d66f22af56a1bc0b23f338dea54ea2448e820e77b4a9152545792337ab448ce63d78851c7ced3f43a4a30d0b17e86f1451951af4aa1fab13a43cc7f2f0375f8ee3c4dea31f6731d23f4de891d22f65e638b17e8aaba6421dc24aa22f64a6f51c8d3a81))))
(br 147
(br 45
(br 74
(k 6 9 0x10a3c98c2763a869c42057afd09f1497ec64bf4082f53f19358bf2bd5b7b0bf25cad318449931d434e22e5fb61)
(br 86
(k 4 7 0x5198cfa1554a891262fcf6990b12bcc681)
(k 7 11 0x7112e2e50a771f6bf2924c8b50ea2418d72146895a8711123a4be5552c74408a34ed122054117e7b529834ec9da6b411ed0afd090a5d3224cf233c631eca51fe37ae40598c9ea6f2aa65460771bcaaa30f293589f4215620aa7d0faf54c83a4c69727d12bd0fa17e5e909ea2057e1fa494e3192fc3ebd5624749dafdd21e61dcc68113e3cd2c8eba40c68151afc524ee4bcbd129d)))
(br 32
(br 74
(k 5 7 0x9d1a4710fda099c7f9e4224bf4095b7b2ba50497d44918a364cee3a0f26386897205fb61)
(br 78
(k 6 11 0xb127c7b0bf5192e5e9622bc732427d4f8909e4f7230bd4be3aff17e3c8b225e4293089a885f9ce762f8c72d62a43c5f2bdfa81)
(br 86
(k 5 6 0x12e891844b89728e1a409e44541e4674cc750eb5)
(k 7 11 0x2e55522e908b951c743da821ed7258bf44990a408e221c31a8c43a5d120e739524a4db422693417e8771c4a8a76898ead446479304b15196a079bda647124825ca38bbf491c361e1928716aa31023fca09ff614ca5c28caa3c9625aa7e767d1410ab193796a2d45aa040879bcaa7d8ca643ba15460b12ac6442944b54f8ff2148c919609f43ba040fda096a4d31a252ebd))))
(k 7 11 0x51db467a771d2a69d96aad2f452aba5e8894e95a2744e9ac3cab6324707d2147228c892557a28c952fcf6fd0815a86f428ad498ad112854b88697e7a9128515ead0f2989f53247cff2bcbf15f43135a491da1cbd3a3fc5fdec5f8bd4bd852a63)))
(br 126
(br 151
(k 7 11 0x27441d0e21c935289913539ac53a7108bd049a50443682715894164843a9d7285192588a6c84bd983498c923839f4429413888311d48e326bbda5454eda2f46a565532ca39d24fa5ed1d4a90d4e4fb48cee2a2b92b2a8a6b2383a045b4a75c9435288123a99a96762f44a91751a04936b821a511f896a5051208ee53a0428a622d4514098c6f3984ac64510932a8bf31ad50e89)
(br 74
(k 7 10 0x2470f26ebf03995f238383893c7b5fd542fe6e9d82fa769f2fcaf91857c8c76a464f2462e6f67baa94448e0e5862e45c8387d1ccaf20c8e1f41081103618b8af13e813ce6e41d0f2b31f3ce7617f6323f3b2be4719)
(br 68
(k 6 10 0x4eccf2462744cdaeb54094b1f2324cd6a63c3c14e8212c4a51f4294ca24cc972f632b106f5a99e4ce1e8723e47cc3c5e964648735e6e4d666bf)
(br 64
(k 6 12 0x172a30a5c5d3e1af0b1632311d91cee3e48c58a0e1e7705d66717153b1c8cacceccf43d4648cbd2c6267679dc5d622671726f2390c64173334388325d6307)
(k 7 9 0x294909829d17e0d6872c49952890a6439ac53a71121269170f653c84b22fd414d4134f72164886a1ea308347cf653c85722e4c19cc2690d38d04bd58a144c8f541e96464c11498ca65464ed3320e9f2664c61623231b26771f9089089e2ba9ac5e82f511f90c645066a90c1d627d)))))
(br 133
(br 74
(k 7 11 0x8515e671cc569e4214d2398f2631924b93a7695a7126e9d87320c87a7e8f9ec7e2bcbf225020f641c6422d5e3fcaf9d9e55b7b07342873308851cc19cf6224c9348fcad239170ad0a28112ccc3090247c6f2123e5f9fea309d4092e56c3cc6274ed204ad25ce223a8125c579fe9dab4f361)
(br 86
(k 6 9 0x611c443a245463a32e8a8111226499a257e135a29549d588b104e8951c642248143ad49a8634095d4d44c8ff31a067679)
(br 78
(k 6 9 0x153304790ff104e2b1102154faa31322147d588f2f50f224b0f748f12da7935c31ced627715d1fe31a0546475d2891e61f8a691fa296438913494d4aa3a44996489ae8a4a7ee93fd02bf)
(k 7 12 0xbf1d2438fb5fccca1c845ca8c5c85510e5197e8126a945f912b504c9a44c68a712324c90e815291750d190ee2d57e4d2468cbd50aed132266da21ea2a64a52d4156724496b4b4387fa5c5c9dc919db19908ff264935894b206a5b3c40919908789de6a2c6bb0f2aa3c9ea8ccfc4b9124fe32ff519f4448ff16a414c82d512e921eb12323b8c7214b8474aa811e27aa327d21546bd))))
(br 140
(br 74
(k 7 12 0x1330ce1cc67428c234cfc8790fb78428e634d9d219fdcc0f307579fe3b61e6b041a64c2ad05b9795a768ed14a3b532610bf4be3aa6da448ddb53b0899842cecf35652f2dc74ed13fc492140cd62bd5b4dbd9c41cc7a0f48ea157a1e55a215da1fe6b2049f0ed4095abf17a8793f4cca697b21919e6afbd88ed64c913a8ebb48ba5ef327e979074be6617f63276aaa4b3f5194d90c8ec263)
(br 86
(k 6 9 0x274d24d45b274e210e8bcd4f2b126633e921a57a9914a7f8ff28d0f1384ce6a5e92d3b2da242fd3a146879f4872bcc681)
(br 94
(k 5 10 0x21c51a2a854c9025909921c23f630d67b25f174ca8c43c9ac5d46b12a9f45888e89)
(br 78
(k 7 10 0x126c11f6990775293335a244c9122bd17388af1ccc6810fa22eaccd48ba04e2b10899a8a50c68b88e992c8b1276b093b3bd9c224f7590593986f3e98d02a305fa9481448f345cb62c49322e812084c96445d633522e57a04e21027d102732bcc72f0b248cc11237f964409f4c63fc6b8e6c10d629cffa9a64e321)
(k 6 10 0x2d8bf99946850aa0992cbd50aed085529322156228c4c885519ac81318a4a645c917525332f0c743cc94990f4fac4205722774927717588aca04379453b4334ed03494ca8caa7d)))))
(br 154
(br 56
(k 6 12 0x14d3b43c52a588f29d13e6133c2049a4bd3a891233ed3abf07958ab45896a2c4614e8a52757e1349d448792255a4312e6088725c43a7d6a0892dc354a5682d62aa0afc790f2a0ac53a77)
(k 7 12 0x8527440a541f83ca749587bd43e93a0b7230f2b94ac1c58ab47f8a787a5e2669dc3c99bff261630f13a37a04ad2da247d9ea50d3b8395a276f325efb4490c518c70d78ea8cb51ae7a95a5b162518a35ccde462d55115a4923a7897f3b8b89f8383ca82f32825ac8cd79793b17a163079d8a36bc8e1e77))
(k 6 11 0x1211264b9e44f92e8e9da86a5447493528d740c91cbd1f2770f4e852a1c79b09dc8ea1a4349d2da24a692924649a9290d353a43dda4ec794843bad63b0716212a795295e1e50ead))))))))

set_option maxHeartbeats 0 in
theorem group2 : ClosedState 218 (0x1100080400028000000000000000000000, 0x200000000000000000000000007f340200000000000000000000000) :=
(br 133
(br 86
(k 7 10 0x5a864c9c5ab3cda991e224ef1238a2bc6723c6460c633a3c44eae6b5aa045f8622fe4644cbf5a9c45f89db24ea1e281dfc8191d48d2978a8c5fc9cd620493ba59e7913781a7e26a4d67f5b192a59d33723246992255353ce448e3a433d027906d5f91789a667222c3d97b032873f4d64661)
(br 95
(k 7 9 0xda8710336a34338da8111a17c46a3d3252847a652a61137a88e90db5b9287e8c2993d94b23b3f79a4c4994a1842084133c9d3208520c9c264da5287942cdd466b0349e5d224c3ca3d3216af11259cba5029d)
(br 77
(k 7 12 0x50c49d1e3382e4ea4ed5ce655c5c93a7b2f69619e99324b935c4c16b4931d322d48d648755f572a317a1b4b54c8934293a26b1749c67d5449c951ae917a61d72950811ed724c92605946b24b6a9a8eae4ea204b96793a79)
(k 7 10 0x12a3ed0c4d455cd74d3ecdc4c88d6089919e8d274609f54655c3e91a4fcf38eb052b591494d6661825191b49abc4c4eeae2af474cdae48c5393a7697a73a1c8455caec3e8621f3552494ab73fac8408fa8d29343272238bda1a1ca1972788b946a544c88d6497279a5899a531724f4928e52d472735b93cd626f5))))
(br 77
(br 137
(k 7 12 0x1726d1920995e993475181b4b54caf64e49c40ce5726b02f96b93bcc5a8da5ca66fa9317252c2dc9d324ec2fc9d0a21b272e46392774ab4f2cf0569e59e2f50d06c81a1b395c85c91a569e43b64286a8d927512722abd409d29d)
(br 129
(k 7 12 0xb50815c9326d02f24e9bdd6b60e642b24b9a38b94a81ee4217d1cf275093a4a8174a74a3a6e20f47127ac9d35b0815e9734b3d883921bddbc51a0f4728e83d2c9386497b372a2412ea7551d6e4626491902bd272b90d2c99d97b133234ee5e6b25e0bf9fd6de656cb94c8b9037d06872f484ea93)
(br 121
(k 6 9 0x11708b25e425f8cf51c8c27442b3c93adcbc908bf272e94e99e41c216b72f49cfc19275bd8a319ee9b585ca4c4996e8727)
(k 7 11 0x31c1ad7a67a8c791460eb0d0fa6b3c8a3568751473ca4d1ac91da15b97d2c27cb65fc9cd635d2626e6ba8c86902569e59e0d649863ab59e7915a35ad4519264859e28cea85b0895242931ac8d0abc84f2cf0f250d372d8d74dceaa3a3a649083986d2a10a6b16a2d50a7551886d1c51939aba966b282cf0b6a5a4cf2b9))))
(br 137
(br 70
(k 7 11 0x10f0a724c9287cd4a38bd40bd493a6aad0a743c8acce6a4d55a2f4a7293158ccec498817a8bd56917246ad51d5b2428aa8e274ed455021855b3b8c856c34a4bd64e1ea4928e93a665f2665f88151e3256cec29d925c97e7a95b4b296b7a8e93d6e6a7b1825f8817a95a0c9569d64e14760921649d4a724e328b)
(br 140
(k 7 9 0x1834905f31c5ca0a2b3524eab8c6bd266206929a8ad274264da5693b5b389eca39da3b4bd4a8991f491ab4e28b2aa17a6b5c89d2e4bd4a96933cb499e6d27467ab4e243c7693a3b49d3da049a899dbcf6ad08aa6b33b79acc73b)
(k 6 10 0x3d4ad1ec6b1173dd6c2b4fa3c8932750227ccf29c9d3d851b245194ef519f07358408f624e5f35bd41acf264ab6b62b67735103a6864d349d9a89d5f86498449cd43261a9ac9d5a71)))
(br 129
(k 7 13 0x9d17e5c92a256766b0a0c74bd4a86b1d46156a2c4e9191d327127432fe67893a1d2c3a60e1325693a478ca4ea1cecd617f271324ac6424d92ad45943287074649d2b4f6710e94e860c5460af4ea184cf2529317e568c99aa3345192939218c9d5164a52124327296173353a49999e79bda87070fa21eb228f6b26ea1cee43190a330ab4f68d)
(br 121
(k 7 11 0x1268110d2719ea1a4e711261d4cf5685ca54797a84333c9291e9383a34a593f0a79ad2e0e56453b265e93850e431912aad13a67cbc20d9f0749cb73b1462fd3f9d8711ea5697e8da5874a7446d2e2e0a3cd4e24c54328f3546d2e0e0f56bd2e4e7b0ad11764bd51a7e82737b9192f9dd5e3224e7ad2dae2771924274a7e18335a5a360e8b)
(br 165
(k 6 10 0x1ac408c9104d6f5182bf2b42fc86d86b7271aea1867cd60e569275f9c45399e484817a8935f87926ab512667d755a41d27a3851a66c0d9c97d6d070f6bf90dadc9c878ad3a8793dd0ec28d)
(br 69
(k 6 9 0x51a640eabd608754ca54649494cab45a8bf0db194c92a0de6b24d5a7105949d4a126956089096493a54714cbf43a99224d8233cf249c3ec6464935526b6f5192ad518a490749b052a09560a4d7e8d)
(k 7 11 0x7510235a64359262b0935f9c4608f24cd465fa347e91a526322355a11a61252935f8bd33c2f64f492ae5fa5e4be664641e46f3ac9d466321a9a92a13a415f9c45fa1a4bcbf9abf4d75b2664d55a4d423ccc529479c85b18e2b3f8c8b9149609725b0a79aa666b4a8fd49c49e929f93f3ec6464ab45258295ac8fd50c16e6f2719e5666a1ac7925e9b199081ceae8d2742b8a3264c67b0a34c9ad7f3b))))))))

set_option maxHeartbeats 0 in
theorem group3 : ClosedState 218 (0x1100080408020000000000000000000000, 0x200000000000000000000000007f340208000000000000000000000) :=
(br 77
(br 78
(k 5 7 0x8f0c62f17e7d8632ae271525c47a5f0325e49df607f2f898ff0f74d0bf40c5e46e9)
(br 76
(k 7 11 0x102737e924504bf42c74bed13458891f475519541cc6744876ba4eab52a65199e2fca3a38ee28cbf8585b23c7533df61d28f12640afe062fc45a3c409d41dc663aa4c97946cf899b45f92340e4209a8f12a26c84ea3ec938e7130f12d8e63b88f2fc8d9e79)
(k 7 10 0x1263a9e40712a9ad921cc590a2674483ebc493224cf3ca943c469648679b5020408fb138f9fe6b24ecf3cab41ac47cd67d0fd16642899d5920d71d15ae93c90b22b1325f032275317e85a0611f0d89c9c5f9fa8ebed12b5)))
(br 74
(br 133
(k 6 10 0x1e27b55c27f193e84e9ec97bb97c459e2aec4c7e93a34879494fd4754a3d4fb2709328c8b4c82b4f2693abfc44a1c47cff358c93a8f11e4939dac97a8b14748fbb6321c4164db191e51273)
(k 7 13 0x3b4c21acdaa509d359567d9a435a3a769cc7d8ed2757e3255a3b50d2245290eada184383eea26d398fb4ba074d3b63219292ab44487956c364e710ea1f4a50f52b6f713458749131355899bfc44c7df6b724e3992f24d1617c8749de64fd2708744c7df6fd))
(br 78
(br 82
(k 6 8 0xfc5fbcc45c5c379023e8e211c713b8409649396a919c57e9917e265fe0f23ccd72f2fe4e4d51526b8d28e35d362689)
(k 7 10 0x1327112645afc3dab4318ea2fc23c64794c9dc2fe3228a242595d4e6263cd0b11c2393c47d5c7b93939196b12fbd44e6c648d0b7f8c123299ac865bfc132cb3c8819dcd72797923266422b48bc6450479569277ab2c569178cc8d621033542d190de4990f9a865c3d2f4098c569c4bf9821048f44ade267d))
(br 86
(k 7 11 0xf30b478b12252e2169707b434f2997f9a45599e3583adbc3ca662621a790b73ca3d62226938f24798c3cc2d467d0f2154869e51242c6d4782a88b9031942cdab11e66b22e448d67945a946595b0eafb32e4e22479112ff858cb26e99a325448f93bec998f6225ff0b3194529442d271971fac8cb97a5ce287)
(br 82
(k 7 11 0xc90ee5fc740815fa65da26481132649dcbf8ec2cb71fa4392610e49c742fe16ed3f532591da1264c9e69a1e435b24990d64c9622b7e96e7d07ed150e10e4991e6d0b136bb448ce62836593bf63206d589da87156434f2933b89314d2d616ed3f57e71093bf48e144ab5b88688b4799c858f63591e39afc15cd6398b23396caa49c8724e3edfa85afc38c4d6a292fd071156928ec34f289)
(br 76
(k 7 12 0x1642da24750859dd9e3a51242c893a838c6432cfb2ae4e7e82cbc6160b6a332c47c2c598ca24da730659c4ee112fb2325fc2d1e10b3bb3c931f64761612676cc48147a256a870679564e1e4608f32128e160f231c2c589463cbf4ee0a25508f78c2cfd4488184b955124fcab42ce7711fa14643a24932a8b12fd2455c86327d)
(k 7 12 0x8704f36aac5b8ea9707321d1210b2ace643a252e10219d1944a1d2621a13c449cdfaa30877e8ee7aa5cea0632d8f21d4791163788b3c9dee6154939e5ea3ed170fb93bf632a323232e1e40cc943cb73c916933eac4224fa204771d20bc7543a252eb5)))))))

set_option maxHeartbeats 0 in
theorem group4 : ClosedState 218 (0x1100080400020000000000000000000000, 0x200000000000000000000000007f348208000000000000000000000) :=
(br 90
(br 77
(br 129
(k 7 9 0x47451bb56f08744af42e4f20f2b99c9470fa50ede6b39a7c438c9519d33f0ea1d68e17cd64994324aa1e1c51cea5ed4b359276d6488f21c35a8e6f2657b2f08d4e893274f248c9342d321c492dcc928599d9ad12bf)
(br 81
(k 7 11 0x3992f4706b3c93745d12bf0977dcbc436825e88a9bf3e1724c9cc44bc4ce2e52f1f17b9aa26a395356ced8586b0d67911376a257e48c90c2dfe11586a934722a56e467dd44226b62f6467dcd65f5711e47d0b07b86d1d7e0df1f0de51e16bf358894e842e2f5b0c9a388ac4cdf2f0de64c7c28efb86a42ff3ac9c4bd1d5c86ba5f0d6493a10f2f15b1e74797afd133f)
(k 6 10 0x44c4953174af4bf17e9d0f22f5d27517e4f9ac5e846a746b5f8899fa2c3ed0e43436c95d26488512f43a257297)))
(br 147
(br 86
(k 5 10 0x20651b3cc91024ca62a48a38a844a8e3a24c22547132ae6a28d1e206cf3a486b24ea87)
(br 95
(k 6 9 0x8e8e25290d4954726a641cd465290b0a36bc0d326b099528a31827346899458f11c5029d24c18c4b469034081ac968d24a81a053a22c9d08d18d0248cf6a36b90e22f5b1f616c6b51cbc92c0d4a89)
(br 68
(br 67
(k 5 8 0x23e9719e33d027fa8c47d2e4c9266710f3386d14a259cc6798836a8d028f0ff518933fd2e75)
(k 7 14 0x3799ea519e47aac3b8ce2aa8e0ee731ae3aa2c40cee182f348dae971496b923ade14459e63ea2e81a2a92a1b6135cbca4887a74878de33e5e6a2e43d916d729447aae1b13097a07254d49ab5d7ae909e13c4d50d31bfcee4351f13cff4b865a943e8635ca051e23e7323aa522615646d726a81a4647ce61cc35a354a5713b585023994152a3d9ea3))
(k 7 11 0x5f51d434ab087909d29f13347caa2368e3f502a31724c881439d223c7d3ca4c5c890a34869553240b3c476920f6fd476422661a206b9409ac116d74c8e94b85c8fa6351891881265970f0bd2664681cbc5c8815e8997ee14165824857248c634c90361358791ae65a6440cd61f54689b04519253c596814e85c99c9725e1927d3aa2d2677))))
(br 133
(k 7 13 0x1cd0e7485c9b49990c3d030c98f92e26b5324aad9af4b4ee1e8187ececff2e4519d23c9cc7ea1e7f850ab3b559439d23a4ce26ae944d1610a39bf4ed139768fda48abb3cff43e6b975187365c5e9aee923a3fcea874b8519d23990e8f146cf81a242254628ccf43ab444a26474ed9d93b45e669f91606b51cecd721e06bf)
(br 126
(k 7 12 0x41c839e4bf1f64710e9797f330fb48e5e2fc678b84ee92893ec988e69dc8e3e3ed231f71f17248d33390585034b9191f7d9cc225328ea167e47c9788108139d263e890e6bf99a8c3c88903ed650b3b27673518b933c770ee1033344a8d970f07d2e497a3e41e666b908812767703a8a1c7d0f2ab2d02895191f43d071e67d9433aa250e97)
(br 70
(br 154
(k 7 11 0xfb2fcad41c5fccc0d72344d9e1ae35e2a3ed1339a257e56a8c1ae9614bcbcbcad0d721e9707798892e5f69719e081b799f3b10e92dcd1219f4929243a4274d5c90a264fd9267d560e32487568d756c438befb13335cec8b5fc0c0f2359de9650e761cc3d9170708943ab6270f)
(k 6 8 0x92d2d2e225472f0ff928a4a8e3e27f2597bec41cd69d8a54585cba490a5e6b4b8bf22444a942657e43512d751c8c4ee46224ad44d462770d07d35c87a5bcd2e21b2928b2149413e8a92cbe0743))
(k 7 13 0x21c6b32c4e93e64c0c909d21926b32d0e9717e5384ebee662245fa744493a773ec29512cf8189d2249d9575328e1cd4e7708729512cf8781d30728aac871dcfb4b86bafc40ab45f9136793333c7fbc41ccdb15408cf1f68f43a241f582788658f713274ab19c3c49d65a8d1256c3c7d95a1acf3172fb44a5cc735))))))
(br 96
(br 70
(br 129
(k 7 12 0x2749dc4c55a1c39a54254a3b0dfc2de73126b793e2635d464d53b3ed2a2ad0e1132db1f1941cd69f157ae94d36875439471da42c9f44d84378a3a26b31951cfc4787d9cd464a8d62ac6b4385cc9f211b4ee50c21eb33583cbc859464590e266ab2766b23ce6bf)
(k 7 11 0x26715262fd17f3513e4a9350f107359273fd375f9563e835c1c90afc6ba649a127358879bc646b8733790f072fd2a8b2920fb2342cb3a3e52cee839ae423f52a9712a22cfb42ece0d22ac2e427692124f49242a4c2cd62644c9ac958c839c84955f8fb0e69510e3fe6e6d0da4a86d76c5c3b4d2ac92a1da4f1f685bfd3736d241a62e7987b42d0e1ec6b1070b9bcd512a3))
(br 74
(br 57
(k 7 11 0x12f271e26483dc0e863264e7112740c5ec4c439c51606d186074d1931d12e639d98925ca697a38d1df7191ea0c6971bde251d1f3fc29a6fa38bd4bcfe321b51d64c2cac931919072fcfbaa84bc8e32fd)
(br 75
(k 6 10 0x324d721c28a147122497a4e648b7818c935cb9918bd0c93a9ae5cc8c8ca2617610464ea26690a4e75919f4b95b86bc74e347)
(k 7 10 0x2dd353f48ca6b1311e3d9726b94d898870fa43d6c8b99244b5e16670fa1ac9d908a38d67142cda06b3e9c44eadcb6087279c4859723eadccf032321fa7b6b8f512f35c64faa32167ea4e4fd312aa3d4bf289e34710b7a97dae09fc8c8f8ca0e7120e41c5ec66ca32464bd5070d64bc8fa3c6646b73e90b584b0d950e8b)))
(br 81
(k 7 13 0x269191ac4d2e48b21cda1cc2d9161cdfb193aa6411ef17a87ea0c8b6b885a0c5f8fb42e4e8f39a741646d788a4a741ccb635d624f90e6d8ca241bcc64a4635b8aaac277289353fde2097a3e9913b8f9ee461ec872584bc9dfe3ec1ce2f0b379544d4ff2889fbec6b3798ca48459469a20c9713a7e946765eade327d)
(br 75
(k 7 11 0x1fb272929a935a5c8c38c0c1d5324293e21699051556969d9181fa7d6487e9f6329907114487d551991a7485a063fd2f91a14d72110a0ee9d09f1cdfa752149a3f51224641d1939a74e2b10713e9fa25e6b24e718193922444af444959a1bfe1687)
(br 69
(k 7 11 0x24f2f0852766b0f14e135320f47ebd47ec1c0f651918fd39c653b2121e14519242ff1260d32390c3d3a21efd4c9ac112ff348fd1b434934559c4e614e13c8f839c442e7e878839453a49adcfab1132264388712fa4d0a22647096d70b7379cc42cff1856e694eafc1c4a74293287)
(br 129
(k 7 9 0x1b4428851259fa5e6d58a4c5f91d9291d2f42da7e4757e558c88f2fe169902fe3a5ec65320e221e326d448909ec3a9cc8742a7c8c858a3ce25b82dd192da7c85afdae3ec5bd5c979275f9b42deaa8cc84e69d)
(k 7 10 0x1d50a9f09e438fb2ad6235a64588d60be859088917e37a3cda1546b7ea7452e422633510af558919119448a724c9f428368cd3b35898909ac3f46ba5a76b123293893224ed1f4b69393da766b130bd1ae3ec64895884cce48943c2ccf0f)))))))
(br 120
(br 81
(br 70
(k 6 10 0x1aca740d351337fa1e216a4bfd0f24f1f9d90394adc8c9367aa2a13af51ff1540af4818792254a1bc7a937231374da2a7aa057acf)
(br 77
(k 7 10 0x2f4b0a2652c44e77578b9392742053a899b85e9ac89a169d93afc3592323b378590b93bfc9b89bc2c368bfa0537378851e53747c8eae4743e8813690abd93b3c58539cf8ce42c52b3e921bd7a5264f1f)
(br 91
(k 5 9 0x2944abb4458590e7298585263281a0414502a523e7f94940d7e699da74919fe0b29d214e6bd)
(k 7 11 0x20627676cce26bf12736b3c1b4855e893a1442af4e613935912bf23acf5284ba0499292cb0613d5063795d3cb3cfa274bd07aa32bd8799e7313326b275f91d67a944dd9e8723c2c1f56219e5b455020e70b24ebf33e2e1458fa663feaf0b0598ac9e92089368fab119e878cf43d62bd10243d96204735fa766a63))))
(br 75
(k 6 8 0xad276c92f4102a4a759647491a3a815eba43686d5693b1930b5b8f54ec63093cd62f0b15740a6d7ab10d61ae765853626d23286738588793b919a481a469b5b8852057a95)
(k 7 11 0xbf17e252261ac816596c3d91e23d965f9b416eb1256462f4cb2fe4e32cbf0cb2dda45f91f27368b71b42dd62246b742dd33f17aff226bf99a2c859563d97a56d7e136b713626efe1ac9393afc7497a24b275fcccb60ef1942c9b1363391f27136bd36c0c85a6a2ba1b69ab13a42827758cd59611939d3458cd57b0f)))
(br 147
(k 7 11 0x591ac28a6e26e1691b3c45afc4f96e4d61eb917a3995b5c91fb9933274a1d04a09e5ea1f64799f414d8aaae49fa427d8cac43685293c7b9d87b42e1e1b55905140db499d059623efb12b0b5b8995f886c8c8c8a21b4f2b114927a82a567a24368aac8426eca1dc9b4babb29504eac9)
(br 135
(k 6 9 0x1295cd84282817692a3b9cc86879a1ab73b0319ccd7a196356e46464a2d2c3191f46503599db2c4a5722e48d3249ca6a797a9530f25ea1d3b3b89d2344a9e5130b)
(br 159
(k 7 11 0x679e4296331f09d8974dd6c52902cf97bcc8f9961f5165b8458eb63258cf14b1f23e679e6761d4aea967b1192363e47cf33b3984657b1f33d37230a791923246649373b8f897a0491a5f3925e32fb11a648c968c379932912b237d89d23446a26920476d28a4a9ecf30b)
(k 7 11 0xa4c74fb06ba17875f99f172b64497e29cee7d825d374391cbc13b409b5721ec32d036b3b4b1c8ca24ed6d0ce7b3c8bf123bda651a59d511367514a86ced931f0a509dae5965555391c64f5292898fa5e1cd7f33)))))))

set_option maxHeartbeats 0 in
theorem group5 : ClosedState 218 (0x5000080400030000000000000000000000, 0x200000000000000000000010007f140000000000000000000000000) :=
(br 105
(br 143
(k 7 13 0x358eb0f0779d93b27a0c4edfa758852054e3b4879025684f19c973b1fb4b3ad46891073254e21e8531c9dadd0695146485fe1135d2969da05fa1e43c984418faa375a7c1de764ecab3981774fa583090676fd5c856cec9d9daab2b62e696a1cb5d69712e368c9549391b54919256c1cf29b)
(k 7 14 0x45c324bb91bb4eb1d648dda3ae5240cfd5d9bc7e9137595749c9390eb648d4e5da7c9ba4648c7ecee424842b84398477ad97691a433b7685ec8c27ca7ce5d61975b639473b8abfc648ada9eff6394620c22c8736b244bab4bb768c920efd94cbca1a0e12b4f56c9a96eeb949174849a8a39d93ba1c8c2ee864ec8ca1eb72f76c3c43d164d8a3294ae9029ac5c4f89b5dc8dfa10e45a942ad5baba7e06cf))
(br 93
(br 84
(k 7 11 0x21f2d26a2441936498fb524a8a1f07439c43b87707741c3dd24dc318ce37a0d121dc6f21ce2246e92fa140f5151464d74883a2c45a6ce24b443a0d07449d463885262649c4751850e9520628d9e10673638933b89933c3998e26e422048551d441328339936753787fc845fe3eeb2f84c9265f1dc28d0617c734c9be1e65)
(br 66
(k 7 11 0x4dc43a547fa8eb924e2a26f9fa8c17d3b76bac759e70f1d68790f41a0e1db233cc3b53f4ca8c83a2a8fbac4a9963ac871f6b70f8c9233ec999398c81a868389750d0650d0732c83bce1e2a6ed1731f10627e0f3517541d3e2e52f43759c4528e66781cea319b6921071254e72324653eca24699adb3c91ca68210e955e93b17b91d45fefd)
(br 60
(k 7 11 0x449ac5290ead1474710f4989dbacf3be93b10e7dcbeb228c2f9de463ec27e0e87bae6a146fb9398c1d679c3e32233472b4b67106f3fe921f5322924c9947f8ca4d0a3a39f64220e8ba7c5cc7cff17dd69b)
(k 7 12 0x12aaa944711215052a810839c52e39851325367508321d2a20c9527cea1067513e499f421e87bda5a9512a3ecd47dc9cc6294419d45193e499f49b87391923466f694a3e957e88312b750ea1cd8e5451f758f38790716e6a10487a664e0be7d21e3aa1e863d0ff3ce1e50dd72d0a52549e16c379d6824ec41e47517fbf4e261))))
(br 99
(br 84
(k 7 10 0x4c6323ba1c43ba4278ce79a1e39a242928724ce23cd12a519211355326520c21ce327aa0c89a3830d541ec3cc98fa547989dbec93648f36786912cab056649e6fb3ae8e3fcbfbae3e650eb4b92a0ca38a5c9534832a0c951137da24e63fd0e75)
(br 60
(k 6 9 0x3e95a6311256adc3695a71048d12fdae8a522cd618c7156b3c7fa26658ad75c7c3cc1e986321acab3ae86324ad93847bec56bad6f47)
(k 7 12 0x7112e254e6751324a875087519f4c6083678ff8f9f4957e8cf1331f3244ca0c759068b07543a5ce2610870c26b294648d6971fe930ee25c9320d0ce24b438b24cf1d71f7e88b4a44a92f6f2266b24c759f74747d6e193230ad96d5a6492f79c54459033588756b3c418ada18979186175c7c79a067d96f478c8ff0f43e9161c50ead1f61c516c90e6439d64e6d)))
(br 84
(k 6 9 0x1c4eac90a526d9265c7c2948787887bcd12cf276398893aa726b96f51c438ea949bc4395b51e76ff6486d1d44588b43bccd767c0c4d493949078f9474a44aa52d707994921089a08f329a39d56eeb)
(k 7 11 0x4bc93a1e6b089368c930a9c648772261f5b10f9190f79b3c8786b65c7c22e56c7c76ae445eb7353184650631c7dfa11eb94d88510a6f0d627d0fa39e56e4a44dd1c7ea324dc7c4d89b96a32950fd243198fa8e8509da5a9cc7dfa4daf4a38839ad479d841d734787add2eeb)))))

set_option maxHeartbeats 0 in
theorem group6 : ClosedState 218 (0x1000080400034000000000000000000000, 0x200000000000000000000410007f140000000000000000000000000) :=
(br 105
(k 7 10 0x28c8b12f45cc40f3334fa5f4914627dd608b1fcec76c5d4b191e21121b50645cec51c2dff25095265060da529d7494f8309f4810ce18d174fa25471f1164dba403bd14fa9926cf222e4a5474d9bd16037a28da91a6c44bad2f07)
(br 99
(br 140
(k 7 12 0x67cd5494e932770fa176819547944a8c4a8f5758308b663264fa1e46d34a0c758831e4897aa5c7f82dc3cff0558b9bd4a0ce8115cfa42c8aa7293d5cf30decb2fa2c3c927348fb1548b5288b22b0b1139da16f510233d3b9abecfa1133347ca7a3efb75a3c0caa325cda3c8e22929ab2c4d69e4d5974523caa87)
(br 133
(k 7 9 0x10eff0519b4ab1e27f9e50f1f0771bd4a23c6f08f30d5436cc4fa0a39898c790cb989550efb09d1e64e293271e21a64f6d1c97b2253f33eaef514628c7221ca33284c9dc9c9123ca1c8b5f99e2fc308aa6f194a49e51f13)
(k 7 12 0x23ecb103898972accf0a665a1df621ef51254ee462ab6d49666fb0c23ae2b1331cd4a6865cc65a55cff92874cb4f5496ba2267d99731494da32ce9266f50fb36a67250414391f139a843ba49abd42f9fe8fb2e9221e8fb2c37a069abece225c8f11e5f146479f41f6972091e32e5e1048fada1cc7271ea7492927675d1d3389893a67712540f283a394f99a3c92a66ff7d88a92e23c97aebee3eb7)))
(br 93
(br 140
(k 7 12 0x40c81c5d271064db3c2f4ce48d96246eda1cfc2f476d244a3ec7ea1cbc1c43b9a5634e8439a49a9c4aa4d4c240d2347cb74505543865c944d48e524ab6b7a86b9842f62f6949e87330794391f07ea1cbd2eeb0409a53a1173ca1c47cffa4a24aa18c8325cc2a308e4a8379845f16c2aaf4959f8ed8b94335d0732e6b0f)
(br 154
(k 6 10 0x4d9267d20e2d9c416e5a8908122e691484b4c707a493b45ccf1fe3ae23553ed2538a741f674a0e16204831f4c61d6fb2aaa09ff073898414683bee4a03d3188751af5ea79)
(br 147
(k 6 8 0x2fc571264da64378ae40c81cdccbbaa8c9284abd62f0f2621af25818f58bccc799237a8f59983d4f2cf3fc7a9bd4749)
(k 7 12 0x81b5c45eaa1e6930706f408373ac819466f1173c5499196d3a495171f71f12d2f68a51c8caa204f23ec5f0fb37cfccf0ca5253b2f0fb5188775c7c409e6a22466f2465f28a75c7e869b1f65b491a52bd7a851a8723748328bd969866222d039292547c4b64a8f8dc74953444cf7accc7abac7a92374a8e930b))))
(k 7 10 0x136939b43eccc858b66b96f0311965c3c439366483ca6d6e970817a83c8faf55e88fa3285d2596a31f63ed3e27c8f524f227c0fe2b352dc525e207f358ac659626af54c436c647aaf4454a4c7e32cb5180c69f9ac1c9abd4308d736c648a9363d616bd22a7a9f620f498cadd2eeb))))

set_option maxHeartbeats 0 in
theorem group7 : ClosedState 218 (0x1000080400030000000000000000000000, 0x200000000000000000000410007f140004000000000000000000000) :=
(br 140
(br 93
(br 62
(br 81
(k 5 7 0x20d2506f1982e4ab493aa4afb24a3b9031db331da818ed99d050ed7)
(k 7 14 0x10750c8fad683a877b13e67d1c42ce642d031eb6b338bf7994da192350c7383d142e50a51ced309433cd074ec84415263b8c1246f5339e63ec7d8a6731257db065e48d1f136d72fe865b20e3b6869793b4853747c6b8df2fbd9371d45f4ed2f21bac979e63984f1db41a19f6254677ab1c504aaa04958b8ed13e556f73390bf45050a265e62052f6b830ae47717292a7e0f0f))
(br 94
(k 6 10 0x1d43a84edb5020e76d4287511c6ae90f212e4fdb50a891323c90a48c699bc8724aa3a5a9710e9f9995b49442a7c7f8de998792d0f24095432d0e855199434840a75364f88120ec1107b8a150e95)
(br 126
(k 7 10 0x9d0cb3ee3e951721331cda68538952294ba9c42aa244f99e5c9130740869d45411414294a76e544cda72d4ac5c0ffaaa1450d4a39a75961fe855c848ef67689f2fe66106d38f9848fa0e5f9c47a9d52b21)
(br 118
(k 7 11 0x21cc2710691033f7486b88165d4c90a1e7738a744c88ba0e878ce32d465510e6140994389ea45c879264f9473529e5be862872d9bc84ca85032d03534e869c5c630bf4c88597cce831528b1525eeea42d17484eb20f0f96a1cc210f4f9cc7a97e5f20e908c2b4a1d0a95)
(br 78
(k 7 12 0x2a441841985525950210661103b2a046ae9033e0e8aa9b7312f41eda526ab47548753cc3ee9233e076545d021967f8cba68d43acff65d54839ff25908b6a2b4d1ff3b45c99a06cf9a9c4428ea758bf22c7fa46973493612799afce695)
(k 7 11 0x698ff6586f204ff3a9c442ae4f50fb4089b548fb9a860d3c9f9b841ee3215c9351ac21d4a816592711c3ac5e92650c20ce61418439950a10ed318d021079da2e978ff8fa168738881324b2bfcea1847d9c44098c7fc7c3aa774714343c2ce695))))))
(br 135
(k 7 11 0xbd0fb473c41f499a75eac70f59697a4ed7b9093b22d2167bcc45dd283b4c26b3b788aaab278a433b8f856552fd1fb414bc5d5fb174d666cb14d9d9419f85366b132543593b5386b4aadc4ca864bae5daeb1ae4d49535cfa1ccd71a6cb1ae6d969350614ab1ce912ed77692508e39a5492b5ce929a9a8ff63b2d3a12ed734c9abc57b0b)
(br 117
(br 143
(k 7 11 0x2e4ac98e5c9cc7f9da7ea244ecd6214a998b2c4e9124a97213f7ea9b3b1465cc5ec64c4f125eaa9f13a1da6551875608975cb5c27f2a968ed1f4951464bae64210ac12f6a99fb245c8be6586531ca935d679f82e69a6d13b51972ed1f69339)
(br 151
(k 5 8 0x22e10dfa96b244e89796b5c4ed172e432a8d922de9d2a4976bbb435e6b15)
(br 159
(k 5 8 0x8ba072d0c954bf42549332cb74fa7498ada96a427f864aa60eed1930b)
(k 7 14 0xea39996a187d9ca0cf310a7e8c13eb248b89ba263adc476d35176483e9da4ec2ca8c5dae2aab90da769945b9f6724d4ed42c768fb3ece47e9134569a41d0b9d93b42e2ec93cd1e3b50b1f63e973390ed898a925e2e85b24f32fd3c2ae6a41e7626b132620d62fcd5314e69f17768a19b41850a4ab24b734c9da2e819fac10e24a88a9c495658951f56e9d99a7c10b9aa72831da96b249f9da6eff))))
(br 99
(k 7 12 0x9d224369da651fa494c67d0da1f66d9687d4e9170733bc8dda274f16793b27e919f74d022a0597438f83510e39a249d0da32dda651f6721a4768fb369cc7a88f12ab77d9f68e830fa11636c9d2a0fb0b7a829a6d4a9f4fd7db247e9271a53a2546490b33e5a6d3f50e194fd274498ca4a9b54a1f723126207234eada550a3db57f0b036d257f152727ab3cfaf3)
(br 105
(k 7 12 0x1f4e923ecb17a7e83fe422ac5c92a9b36c1e8e75076b2e162f8f16793b7f89696ecb8f853e2e3b4fd7f9178fb2e720bd3799ebdc1e8e8320e0215da6551a1c8b1da9565b2429c9aa2f3310a3ca95969f)
(br 81
(k 7 12 0x448bd3281bcb7a390679becd73eb044e8471b49d17a357488f8399ad474b59e6d44885a2e81a4ecf1972d276ed10e4daf4ca35cfaf10cb8b8b917244b2e4e47c4ed7208736ce4aad6512cb0a5918c999bee7efd)
(br 96
(k 7 11 0x610da3883ad1cc94a9cc871fa7d08a902731f5f61f47d8fa753253985cfc3f5f6486160fb4a9ea6ba749c9aebd192fd99a5c4a9564bd497d8bd48479bf52e1d43eb24f345c9c2ae5b8aa1623c96c1e8e1b4bd43889195ae2fd2124a85837d368e6d22aa396cfb03)
(k 6 10 0xf51f49508bbce4e1f48399a2c9990b33c5b3e92b030f3106357490b13f333292a2746d5ba5c32cd79984bb5e4e3244fd127685f53d39326668b25dfa0cf36cb46b8d767a7606a9))))))))
(br 122
(br 93
(br 147
(k 7 10 0x18e95262a94d421e95988f498ada32c99a5682fd08274a74888cb328fd1294cdfacba09f44f9211c894d0d3191a6a28d3517d2537af42a58e518c71e81bcea5512e4f946795e911495434e91116cc12829d0b66386f51954fb49)
(br 126
(k 6 8 0x1339a894a56432319e2e54348e430710618ebfa193526a4d513414b69f1717b216779194196c3c90899a5b17b697b1f)
(br 133
(k 6 11 0x104e926226646ed092d7495c19f44e8a94d4412e48921e8fa549e2b2950c78faa535061a1972988f4ed32cb49286709ba29dc94cfe4627e5f43c6321e6abd0bf12d329be2e53e4a09251cfe4749)
(k 7 11 0x112a396a8a5352550e7f2304da1c5c4392d5f9264cc9dbad3e4b83ed253b070837692599c3c50e4227cf38b93550c90c1d4714528edaa1cfe465749516d75c5d211f691af63e9b262484a1c3e8e8f90f29e87ccc48ccb1f1e85f22e6f1232f8df4f1432792d74c3cb6c7d3a4848bccc214ee37c8ddaa9))))
(br 99
(k 7 13 0x3c43ed6e2261697095525e6648a3d24eb272264cd9620cf37d91f1e66555e16a909712e413a84992f0b07dd3ccb47926a9328b72a52a3d05723e833a89342c8fc3d2afd0c985bb420474cce1e15de63f499a8e87a3ea941a7464a1e4a47dc7dfa44c7dc7d6e4fc98a538324a94d5e1621665c3c39b24208cf2b855a4bce4e7d)
(br 117
(br 143
(k 6 8 0x3f4a917ad725a4da7c7e9524fb242a8737e837a6483518bd4e931325533f1557e97a13efd28d7321)
(k 7 12 0x14390c1c54c4c7e95276c5c988c90fd64c5e530b21625d0644c4bc5d927997cb79527ea1610313262948fd9993185c5d920c98bc2de68f0429434bc860e2150726c94ade2656d6f26cfd8ba7c0bd5253a54c860e26ca7bf4648d7324bea98b844a9f174a6173f2222a62e7991313654c5d9225ca914113cea7da26b7a3cbc838fa25f134e921548c110796a42b7242a97685ecc426a89a1cb6170f))
(br 126
(k 7 10 0x324bd9f4fb0977dc7c288448ea87968a1cb5e61f5930b07532e66798971059214ecb133a293320e6a19673a193f98c2c85c7e1ea91923cc49e5b3167893bcc9fb249a92da192d98c3e1622e3ed3f5526250e823c8a996c3c5cb266628a830fb41cb4879e44190b8bb263ea3)
(br 96
(k 7 13 0x21f3b08587c4c28e7628e27331499fa42878fb998fb8f9232668b0c298c3c7a2473f43c90a1f1f12a20a93334e90f10b2376aa4a48fb4b845c4e1e76a3eb721e11355a7749908fb8f8550d70eb6da4a7451e9235d0f31af6672708b9f923525310f3192799267e97a293f1534925c751da3eb24d799876b254626317147a2a5a98cfc8ba4e98a4aa1cd61f0b)
(k 6 7 0x12a999928b1566b885ccd162dd2524a49c833587a746490f4e86326d7a13587af4c985a5c5b99247dae13f4929220c83354e90b216cb3e848d3585c3d7aa3))))))
(br 116
(br 93
(k 7 12 0x1490a49568f2734c9d8a367cd463a1e146d744456d472743e9e43e0ea90a18de6612e552a58e50e1e49c9f5f869a6a54ccd0f839454d8f414399c2c458c74cd03275f843e46a920a91c2c2ba93273b9492a60e5244b64a48e0f4528d369d12f88843902429962a2546309b5f88515c4e98cef3b1529991bb40ee35e9a9ac2c4a8be9b9189b1864a26c21cca3b936a343c44cce4ebd)
(br 99
(k 6 9 0x831d4678a92fc7a4e4899f6cf06f4497e96cccda1398ba0d0f76a1c8799e152fba387a2675551c449d444e7665c3cda20c1949541d0dda73)
(k 7 11 0x8994341e8e7335c40d0fa685b2066d968cf10b4f11644885cd59649d25679b40cb4f85936bd518859b479a1e83af52e33c8a8d799adc4ed153b97f270ee5fc2c22de66ba6d3af110625d3e879254bc81a7d0fae90319e36a6c3a8cf4fa1f4f29241a1f0796843d1273117226874fb2ddad3)))
(br 146
(br 78
(k 7 10 0x5754b17e4dcd40a4c75b8bb4dde45da06859f6839350a327b292742d570b749d0b6bd76974916e1774985878ade0e0ce07effa4aed3695041606d75f9035b53583879afd8e3ec9ac1c35d7e83cb4909e57671)
(br 94
(k 5 7 0x10b2b29a84ab2cd785936bb04c92a2ec7d4fbfd961235dbfe0ed3)
(br 62
(k 7 10 0x4d49b14b0bf81c2dae2de0e28d0b49df6c126a93a161ff0f3cd963248928e49de664dccbf7db1c60caa24f498a935304638716489b28d0231c5b28e6a55b684c8fb31c9c1e461318992ac2ca48a33c9f69baeaec81855121879b44fa3ef109f3286d4c5123badaff6586d5360ed3)
(k 7 10 0x1ae7531cd31023fdae292d383aec1767126c753c883cfd0340863976bf41e92891a61a673608c1216bb34cc29514621c859cc4388339a246b90b49c89969c5823cc79beccb6384fa1ecb1961d68e87c1da66d))))
(br 92
(br 93
(k 6 10 0x3f5490ff969fb4f21653e5a53c4abb662d703cd269a8596717e6a0f29b26a93d3e5a7ebeca293534e9a066a4cd43ca6cd3242a49a63d96832a047d185da4a52d12d90cc5fb07)
(k 7 10 0x87c2c85c7c94a3e3f506fb2528b8c98f9171fb210ed2f68f35988bd3b49a91fa196f2da4c1c7d90b16e85d2485a2447a6e2626e3e1da8913b9fbedfaa30a32de9e5554913542a920de8544936eb40e2612e4b1d44a93609775a1662c943e0ed3))
(br 152
(br 62
(k 7 10 0x112c709f698f334cee10b79b1d7f130fd459d62dc9fbf485a7ec15194720c8588f4fe4ef314ac9638a30a39fa932718e0de7551c2c6395d51cd45066afd5dbec43ceb9a8eb5b90f7e8b722cc92430f6988789f75cd475a1f4334c90bf57707)
(br 74
(k 7 11 0x3f46121eb70b736b24368855eb5cfb0c9a688790f39b2dfaa90bd3f45489f7e9ce0e53c93a167e9cdf61e74b12e87c2ca7913ae90b2de5a5ebadaec129e0dabf8983263e5fd34419e72d1e6fd7db1c0e655d3e3e3fd1f1d74711796b249ac3e0ed31fe41dda2a6fb25f077e84dc1c4db5ceda38fd2a6a797efb136a79675fb5c5491127e61a19a67ec1e5abb)
(k 7 14 0x20ec152449df68387360a043ee9e83aa46b89ac1d8220cd742bb442d761a507698879f70b34d82bd10a55953a784b67e9a93442d55f62ab354fe0efd2aa152107419cc85b5d8241da66393493946548a9639a75518e0e6c120ed331c9a31c63aa4d3aa8565a44c2f4aabf67efb2162f5d6d7828a31af0f21635e6a42c4d4c64da5d7aeb21ed30f37db1cca6d)))
(k 7 10 0xa92ed4f12e2fd214cd762249b75b5c6b90349c81916c131d7f13093cb69e4d85bd3d063053e7992347d270a98fa4e5fcb576fb09b2dd2e16e9d7592d1ae31a8f352dd823b48f96e970eb5bd1d5247c758eb4769848541a6a749aaf491bb44b921458a93acb57707)))))))

set_option maxHeartbeats 0 in
theorem group8 : ClosedState 218 (0x1000180400220000000000000000000000, 0x200000000000000000000010007f140010000000000000000000000) :=
(br 78
(br 56
(br 144
(k 6 9 0xbf2169b4dc40ced3b8a6c0cf35f8ed4dd0cb5a8651caadf64a3cd33969334bd2d7694307741dcc769ac3b9da85a5c3cd4f47a6c643a9328189b798f36792313648f1af32334da8854d366707)
(k 7 12 0x9b091a6719a0ae241c8ca0e12ccca1a0f0f31d5218f1941c9f4a88e9430a64b5546467c441bc5b999434961ef120e4da4e41caf256334140cfcb886f4ccc75489f4a94116c3acccc740c0c3ecee22a88cce0e10797bec1d4cfb6aa3234d8a5a7eed40c88c1e8649452c7a372d45fcce1625ea1a6c7714340afe4f49))
(br 64
(br 133
(k 6 12 0x28aaa88eccca39b85c61e51c768655487bc42fc539066f51a1f618ccfc9986f51c0c28d7e50ca38e9113c64693d2482a923fc5fd24c628d364cd031e6232517e4d955a189f94f45286a2c963321)
(k 7 11 0x184b08a350cde3093317b233dcfc5c64b03029e673f267213984860f335798c4763296a0a1dd1924b05b887b52533a081125fdee4b330e71531c9c1ae39c1c48ea67dc650609a6f4490f0cf9da1ea535cee286772b43b8f2568831e483192faa48184bbfcaf12eed4a881a42f31e6fb24676d0cbe49c91a5e93c5491d1e4a9b))
(k 7 10 0x3a8c7192330b2a4398d61eb233fcbe5a9e432ca942c92a6cf2136450f68920c441643d9544dc0d1221e42e6625606893490b2166727692ccc2870b4667f0f3cbc497a667892a2769906b4c98e4213321282550732bea24866663938f124e8c91d465e288cfd03093125a392e5f8c892c64f3218587b05f3d96d0331c0f5a3a0d3219ed712a41abd262868c9ea5f3dc855261)))
(br 94
(br 64
(k 7 11 0x28d3335c2c9d43ac9c1d48924b2715e538ff51a5b359998c06f454c5216b8610678cd955e28c8312a793994911305121c9cd4aec943c58d308ea48c4ac66cb45319451d4a2a6a51647652ac2c2a921496163a9129b)
(k 7 10 0x242858c88548e17650554190a1550b268495ff0b30d44254c21849983ac844a986a26393899c845689590d44758c92519ea31358ea46f112e195321845315f194ac8616790c64d93343c24e9f904c64dad66221e4fd359998cc289))
(br 86
(k 7 12 0x1d449ca99fa249a843a2435c9b2d899a92875a887109d5521278299e7b1d483a1cf3110456a6654c82649553647511234ce7f153c8a52228ca168744bc41ae75225262321ed525f2ba86cdc950d2834c98448e2a13f85a4715249330bf0f146670be1d491b3dae4355e5b548d31456b90e7528a26cb2436bb153c817d5231b5c435374c8798c75b498834aabcc281)
(br 118
(br 84
(br 64
(k 6 10 0x15510743d051907186828e9e3ba0f41161a1a0f2d26a14a78a5d0d362869b28d0342d0f3b93343e0e1863275)
(k 7 11 0x2221ee4210e7330a543d90e21c99c0e22133532328314e9b906428512a4288222c933b890cbc97d0d365044a90aa3c8463bfc256430b25ea1c3e322d50f10f0319e222b543cce0e7110e4d84a94687308873989fc84399372310743ccc22d9e4ed0f2f067d064621f4341e5a41e67891f88c8a5a6e82712a83887390a649b12d3da568e75))
(k 7 12 0x6993434e824fe3255087c350a7125e908ce26683a1d0ab512a0a29469b9195502b923227f1948e621a72d465020cb2121a908a8c35213a93348d2b1914387a06d32328183a92b1990c2cc22044cca38ccc451e4648cc64d820c6617214284fe16286a3d26473113648d0f69851d354528b4385c856a99))
(br 134
(br 64
(k 5 8 0x14f4ec9791987bcc90a1e1524da8c4b5522a507218184da5d1979d1c40d4715)
(br 56
(k 6 9 0x751328924765119799192a50f1367591d1c12a610958cd9440dae4d9d68f2114a638a39ff3720632dff3b908ff26f039293b206ff938932e490a1ea50c2358c743caa10f2ac1e8e990d73dad64751)
(k 7 10 0x2a6464d01ea14295524d91d4426c831de4614b2367850e475143e8e8912333d47549d45493f0aa7faa68e34d2725428e4e24e46a9063cde3240e4e99a89841ae461039bd04ff010f738cb2dff3b04dd057207f7354881cec6bcfcb98d77b4c84c8f4854ac8ea206142a641d5723ca6c2a2993289942814d2a792ca851d4a2206830e67526e3aa4c419269530aa68f21)))
(br 142
(k 7 11 0xae885935033f0793ad2469a160ca613ac84308793a838cd461102909d50ab908149841a640b6429330857a04f18a8c74493f48488a7f1527e894288ca0f4144428c9b49069c1e8f213aaa40e2a90e2851e315055518cf51e66154a99fa249aa51a63c5521274f1944c90e3d308ea4b5354489d84d4c9844d8c24fd21549d45489a89a38409943289921c7a6118d9f9d49fa261695)
(br 30
(k 6 9 0xd311934e4234c39d1d2a6124e6987fc863248490b3d36750c740c54939a61a699254c249cd32429b3aae450c3790243d3eca264953084d96c4db1ceaa9)
(k 7 10 0x50511172485334710a3884b843a153e715acd44c471a38b58ac9c25e4ac85322656ad32820d7919fe9920e8aa1c7e0eb5b13f4490750ceb3313f88c5662085679113aa4c1bdae2155e99a388a8ff43ccf4ee6761266638b38873a9bd4690a1f4f24287c1d02a9))))))))

set_option maxHeartbeats 0 in
theorem group9 : ClosedState 218 (0x5000080400220000000000000000000000, 0x200000000000000000000010017f140010000000000000000000000) :=
(br 84
(br 144
(br 74
(k 6 9 0x47c1cd45294c994252a9d1d32791066b94e18d0e511da1267f9d4eda99c422cbe578ed3994a0759787520c56af468388eaaf17d2623e7fd4d0e61)
(k 7 11 0xed4190a412824a4f212950526753088d26c1bd36a3103a8a3e8740ae419ea9d1d3213757a4c2fa8e993084d408d70d791d4c15e75264c28b1478ca5e20a4c1cc30abe5e8d2788d147b0ca47511a1be52410f62951a61136815199415d413fc7ba387b0ea8b27897bcceb2530320e8fbfc7f93781bb50e71))
(br 151
(k 7 11 0x10f089134853b4ea3ce1e29e76a30ed4547695b29438751ff3b63839926951e687879c4a1a524ed8e8785f3f4c74a93b1d441984378ea23e7729e7620e1e815189d8eaa30beb543c3a9124a944799fa638d3879c48f8713a92a6143d04648ff43e8e2d4c743d0e102850c23cccf4a4a2751e70f0c979ced4731)
(br 165
(k 7 11 0x136753795eeb1413b8eb23a77172afad8eb6bc3c918fb299da22e3acfb299da6f9f8538de7ad44538df418f9291131d14e9987a8c53845bcc49bad5e950eb8391749cde45d5e14e8ad45418f90750c98a524abce1e87)
(k 7 11 0xff21c7fc0c7fc9c19c7fc9cea1ff1f9d91f19e48dff0349ea28122e9199e7fcc4948eda0aa222ca508d1ed444c94b413084cc3c8fcec43d1a44895236bb5115a3cea20cecf9d8ad1dc26a9e1e815187fa533f50c8fa533b11276a2a8fd049d9299ba3e3cd43878556384c8f56b5104e5128da891922495a098456a050f59))))
(br 92
(br 144
(k 7 12 0x9daaa34e82bc871a398479a7630a4e214a79e4529859e1322147229f1934cc33b8fd9416a429ace20f33fee26bad44c88d2090f3fea68fa14a09027926849872409554cc6421632a5087bda8e9530d4414d1a35c5a90b473889349cfd1fa7d1fa9530ca44d90e519035a89b4a51906f94a348ca04f20939ea3d216a28fa8f1934cc275)
(br 151
(k 6 9 0x3f5a71f14e7fd1c224a32a96a2b719224523f4f31e68728cee0c8a66324da8e8f311474a4f21364121c795a8f33b4adcfc7690a9a98c1d4a21bc79215029b5187134e1f41)
(k 7 11 0x14747c8ca069387fc0c7ec3d2740d44919274f9fe4ec939d52951e1f31127a3a3e0c6b516a87254698ea790957e9a6610a2948ed3f50f439c6a241d0f1d491a4e87a8c34cc2959883cad49aa53170f25a89b51c8c3cc3c07a9b75c7e834b)))
(br 100
(br 74
(k 4 7 0x514d9211cd94751eb1f2822364329)
(br 70
(k 6 9 0xf517e97b1d0f2d41051914c5294e7b30840c20cdeba4a5fa6132c843097e15e6132a043b47d9e69610f31cd643cf20b61cca56b614c65e71)
(k 7 12 0x2320f29b43c638f271b0851a6c97c64438e2fda088ca4ea39888fbf642650fd0ce872fcaa1c4908e3293c9f40f32128869c7cc21471acb72f38a9410e414c8f2454ed4087513698ca4fa1da4107a41d0f7687d3cd2c4b9164d8f258483cc4769047543cbce2b5)))
(br 144
(br 56
(k 5 8 0x5f0ff98a1c47e332d07f90ea29493b8fbf4a88c225343969e4798f31d6e26ba5250ddab5)
(k 7 12 0xf510e21d0a1d43d1e52a06b03938af1e61f6066f25f2310f91842996baeda1a3441e62a4a4a146ff146854a83792997c0e4e0ed4aa14a8a52204ca5268279a1a6c7f9e62a29591a623ce92fd03794e57d4d0a3c87924e854a93b53d272551f0f342d1eca43c468b7237689533d1f0ca4a9e4853a8cb11a08f432366e658f348d1f1e74753994a68811aef6768eb8f88da3a54c319))
(br 56
(k 7 10 0x7e8732bcb66107e3b4be16a43a8865887511fa5aa04ed9d894bce1e871d6969fa23efd151379dab512979c3d0e43c4d93e4b55e5b3cd2c7f8c23c92750e1e4ed0f10e612522da8279638f31ac98985fa0939bd366b22a76a1d6b2f)
(br 64
(k 7 10 0x872fc4c5da086ed262979d4fa2868329d12a321e8a9ae2d88aa8cfa25c9f2fc8744c9c4a9d68781e50e6506f539f495519233ee4e6310a0bead3c8950f34b759153b431a1c929bd469b23e54497a250e2475b1378ca47511174ed23a8c7d4647d2afd)
(br 152
(k 7 12 0x5ac3c50e2e94a8e919bca8a2aff20e91a4e49e1f4b094c9df63f4b591afc768f3638f387837c6446c3d0a4a5fa3ec5f32d6b2f13e878de48dfe48d2743e9628ef316a2d68f235f8798e449e8e891e7293b65e510873793b51dfe43d2548d4349c94bf69628c43b1cfd5f85187363a1f191f7273f65e61)
(k 7 11 0x4dca551c9d8d7a8c8c24729519f79109a3ed2a7ed2c7da86226324a5fb2f28e086657e9371ff1f0a32fd064aca51a12b4b2fc5692b27b084a6f6fd24e510de7fa35123fc89254439474ad642b66e4aafe3215451afc878c72f043d6d373d494a548216c41252968c69544bf68261))))))))

set_option maxHeartbeats 0 in
theorem group10 : ClosedState 218 (0x1000080400220000000000000000000000, 0x200000000000000000000410017f140010000000000000000000000) :=
(br 122
(br 144
(br 84
(k 7 12 0xeb49c1991628ceb231294cd279197c839330fc83d1d052d645d27a4a0f7d4e947968a3c8ddb3f12d79951a1929999331cd4f8ba4e11b4929c4e91a79061458be264673aa5646af13b29c7b4e82ab4326cb44a94e9da39114644ad0ddb0f2767e81ed8e43a547ea5ab9222a7a78a717253ccc46b4ce71f)
(k 7 12 0x3f56b8bccc999a71f0fdb29194ea944ea324a5fa3f4c2932329384ec7294af55d1252557a6169d1c276c22329d20e5b13a7ea5a759987e8d6591a6a1d86524642547983b4c4dd0e8f2327653e5a87a46699474fcaec5d0fa1bb46987e8fa4ad9434e5a255fa751178c8bf7ea4e9d9993b039d1d2ad38f9dac109a13b30a52650c295133a892d94a15fa25c4a4621d52954482851e51ab9))
(br 74
(br 143
(k 7 11 0x30487d1c989e227d832311213c989955264883324f1aeb1c41888bc451a86a6c6527318991323ebc53631c8727424e6631e1691cb5520a2135e2264c34520a78cb51b3f17aa094e247454a53150452262a0a944fb243f676b3c8ec20cc649d65b17)
(br 135
(k 7 9 0x24b472872324e4945f21ea6c72a22632d54898cb616505598ccfc96896d9e3242d51988a53250b3b4a08bd989343264e98d4687170b93084f8f74760947788f10d6c14b6b21cca70f1aea4e8751e9735)
(br 147
(k 4 5 0x9993382abc4460a9f26264982bf)
(br 145
(k 7 11 0x9aa5a699fa998d313583cceb22353528f4520f33a5abc5bc8ca8cfd29e608fd41ec6a3ccece060cef1b4f4a4a4d1eb29f12d8b917649172673560afcb396b495110c15fd14920eda1d2c7696b99d9cb646511305473f)
(k 7 10 0x16da7a4b1103c5373f0f130666a3cd64b0703dacb49192c75f860d25310bfa2cd460a232526b29a78889e24b896bc68698ca49aa5a4b6625652d53ec2a698d25b71a1c667f0b2664a53318a9e3044cb5d0b399051474f29f4b3cc608c939ccd7e3cc9486119ea2eb1e2608fd0e68db1876c648d64ccd3f17)))))
(br 84
(k 7 11 0xeb43c8ba9265bc451d3a56c4411a552b666968ad9495d222ad0f6c78f9334fc4cceb2cabc1eca78bc7c1857253c3e9687033d2e2e11b4b9190b48e662e64e0a746c2d23123b38ad246ed1989959cea6f9f9274b44d6b31904ca95273790f432a299a97318793115d8bbf441ab406f8bdd50626288cfd4e8d8fa8c85894c2c99a871749cde49cbe24e8bd0d5e22f3187878a228d2763f05)
(br 96
(k 7 13 0x5e81bca321ccabd0fd5f9f6ca3f47d414ea4c5230cb2d34dda9909a1a685abb053a8fa216bf76a145757a5755911fa5bf44ccdebd4383abf42471f2a9f546890992f50642d1724e42d1944af60a49d170d3491e64fcd57e9d)
(br 92
(k 4 4 0xed1db4110a768794151b11)
(br 76
(k 7 11 0x13452a1c46527a3c147e89a948594eafc939273f62e24e6f5e9843b45ec14bf2d6648bd4b646525daa32a842dda8b9650a5242f68f05292bf288518835fa2e5906548d46bd30cc42671f37a4648c91d0d19129a2c2e7e50c5ea0a5fa0c85a9e2ef1)
(k 6 8 0x51934ae89b2c90528d7aad151a4a6aa508d2c8a31bd7a9d10e2354621ea341487568a327d3a890429365a185fa2fc78a8c7888714ea3222bf30cd51ac9)))))))
(br 140
(br 144
(br 78
(k 6 11 0xed535450d727876b5cf65152d7f8d448c6b8397e5386b65d547f8f38397f251337e893904e25fa0e7d0418fc83d1c9e4aaa43983dd35176b82057e734a845e0e5f9c48598cfac1)
(br 118
(k 5 9 0x5fa5491a1653d237f84294e9b99428d0a7d6b8a693750e5a6510e4fa548565a64a9)
(br 58
(k 6 10 0x3fc7d2467fa34a1a6655646fd0610c27d4692ac91235055e4f9418f84aa34a29f473a3b04a78a6a551a15e43ccdfaa914d468ff2676596ae4329723e9337e97ad7)
(k 7 11 0x172850af79932a6860d357e8d27629cc9304b999bf43f4ca132d725582bd10a2557a1945ca546b92a648b1d3572857ed44548d71cc874c8a920e33ae54a0ff34d02a388151eca994a8b93e9233fc29e9a3eb245452aa90af25532bf4688d0871d6d732a6428ccaa92aaa68fa4eca7cceca0b68129485a8ae44f97e4ee3e2fcb9a8a55fa61))))
(br 74
(br 95
(k 6 8 0x7ed4442a2428d0aed2a276b24768ed276d23b47927546f108d21d1220418d02734eb041cc7fcb4a3d34fd609413fd3261)
(br 125
(k 6 8 0x2a35924eff149938b3c1e669f1963f4c15e8815043ab06931f2463069a51e0e25c87b592d112a8c1c225834dac96b82cfc1e51a1f58253830a83331d67ed450f2f)
(br 131
(br 151
(k 5 6 0xfd25a3f62f1f51c4b5023f662a0bb43f5023acfd8b84ebae7f51)
(k 7 12 0x1233b491a1e40e8b470ed2b456c8c7e48c73318752469949ccc819339a902649da28f454cd1f43eca235352051247e469728243d123f4c24ec8ba83338f8a0ccea24ed3f27e8ba6aa0ccdda8711798a3e50dda79a462bcb8ced410ed91a834923f1711721dda5ecd6669f1da2b454bb5033084fc0c78982a2cfed248d351da205d73f15e51d514fc0d1b59))
(k 6 9 0xfd29eed10e8f8f15e8ff13b1fa48f19a8eb13af1216ed9fd644093e23f537fc141cc575492e1da73538769850f2f))))
(br 95
(br 86
(k 5 6 0x2d98549127578f230a04309120c7372ca9228c449c428e76ac98d02f1)
(k 7 13 0x40a6a27d824ca349a9e23b532a50cf998468a4d9517409cd8252457a05329d1024e86108130a35924149fcc4a39da8a88b711da45d3a27686810d6a382f8e29d456823b451a0e97a2e57a744ed0d03494c8a3057d253220c8d51c544e4a3d2532565029d609f43e820606a31022863f08e31a8ecf334e89d1fa831061ad4722dc445d3a8107d2a83ea2e814ed2532105265ae9d1029aa3451959929f58289))
(br 81
(k 7 13 0xa9045caa814cbb4bd02acbddab91027881950252aa5fa891e2ad2661724697a4ed942e65efd408329ccb909d3791a4bcc67e9f58281899d3c10f4199cbe6a102c92a4c124aad94a8925e239829d2f4ad12f989f67efb0ff1fe67c0cf64d4ff3b50e3fca49494ec8ced4c83fd533109da4a6a112454cb5143d52f13051a47ced16b8fa1eeb22e7688799f177eccc4959f0323e1da997f8ad13a6767c8d02d7)
(br 130
(k 7 11 0x1273ec7daa4b90997dd1c5c952ff1fa4cc7d0de7fa157a5c856cfccb54cc440d0b75893c5c1cd3a56d4d960a22d347a9cbc9fcc49791fa9bf5f63f4ad10653a241a55acb5482d8fa75152895ca042f497a367e40daec1)
(br 151
(br 67
(k 6 10 0x1f6810ca6117c408c2a7055185128a881525da4107d2094a3ed3546b24768d32053587881525fab90fd9995352444badaec127e1fa8b1fa85236da3ec3f502752346a3ec87a055aa9)
(k 7 9 0x4cc99b2c4e90757899b5dfb491d699896ccdae3b5971711a9a996c917aa49333adaec10a70ed3f692999989765ae48ba925e887ab50213a710e2350264e22d8e994234c226aeb2350f40ab5521fe8110f1ec747d2357279))
(k 6 9 0x45184579fa810818a8c34530a76a829a902c90fa5297a5155af11125263e235458a88d45424a1e896bb04448998f74f22a35de2472255aa9)))))))
(br 131
(br 74
(br 126
(k 5 8 0x1173b5512969d92f7d8c12a51b1f0a954643310af27c8fd2d6d8b91fa49292d246d4642b9)
(br 144
(k 6 8 0x26cd31fe92947494f28d13692b244e9494a51a9a8ff69b044753621caf246ff698750ea94d743cc97299e51ab90c251c9d5469214da8a3662a9)
(br 135
(k 6 9 0x88a5e25ea5a76eba8a344586320c8b238e6538612b53143aa476865a7aaa545330f3a5d1e4a4ee6335)
(br 117
(k 6 10 0x8fa2349075888731e4495326112f92c0c4fc5ea28d1e25c8792153e545fe9b1264194e0e7494c50ea92a294a5a12f2f3fc11e4aaf23aa5a7e8f35)
(k 7 13 0x5251113669c7479a069193b9a9a64c4b9a1ca41851a4dbb47890a4ed4454a069a85ae2e8e92f92c0c2e64a8ebed3b20640d32ac8375fc8ea250d230a954692fb4ee3e1f481d543c60725079cfe8f3194d14888ed59c7507a4945796cf228a9930d451a3047fbc517698a722e4b622af22e534ed12a1d5259d550c15ea2e45e234907a3c4714e85e8f49da3c966b33)))))
(br 92
(br 144
(k 7 11 0x2d4f6990d34c9d418e6a699fa7d1e61244c9e639b284ccf35a9c6a21cca93a94794a340933326a7ed944c69a8e93335dfb5126a5211b5150c4db4cea40d1d1a67d25e4cdaefd30a1c29a4d2531da89a613e751e70fa184688d5a9d6922364a79)
(k 7 10 0x33c639a8af54a4c9b26a40a5c3b92e1350224c770c69788a342a68ea8a2e4952d4769251d519ad2c69873469da3b476a0450c8d4b926661cc4d9a6651a69a99d6a3cd3587935267497e897d4423b51a48a8a672f9abec8e899c7e2e475319abf41af1799bb69687))
(br 86
(k 6 8 0x34ca19a74117e928791143ca06935122e0865acbd0e50d7f3108ba49491362927946d2d0e4457ef10ce8b95e22e9645d3511127cdc44a6b5926a0e2b597cc45a877445d63c4cf1171199d250ea9)
(k 7 13 0x9726ac91d651e92991fa34d358a8b530421a665e8716a246eda18b59a9fabf1323f47560c847e8634b87ea5d82505114fd351152a56a879fb2f438fd5fa241794685797e4dbce8e94b2446b066a10ec910ec10c190a65a6484326063248d276a29b25e266923fcc190b4c2d410f2f5aa359227583353887907160a1c4d8c19aafd1325))))
(br 125
(br 74
(k 7 10 0x10ea911f4d92d52d0308540cd69e102a5cd488cfeaab914123b513c8795c84389d38d0419c9b43c455214f2fe3efd099afcfa39c2c1cd3e5fc9d83491527e95d2f4fd1489ad3454ab460af68e0fd44a2c53d8247cff549d65b3104c97351408b98893a42d272e4c22fc3ac9d8325)
(br 86
(k 6 8 0xbf17e439643acc2bd0878593681077758414a337a04714d94b4bc8fa821c49f5529620e0a97cc50ea9)
(br 92
(k 7 11 0x7e996923d1374523a24f49a08cb14eda79123b394b40ca7d24ea26a4d8e88faa3497e8194de1d4c7270ff0eb4fa4a7f0b3f4faa311d9b8b1a6e3e49ccf8190b2167d24a3a927b9a367f0529247d0254a6a9387a0eaa8d2c5493703222a8cd63a28c9721c44871a3cd4fa0ca205364451296d25fa4444f0eb4b9e44b8b53f66204931a249b88a1d1b2f)
(k 7 12 0x6393f51c2c3aa2a45693270bd9fa14fd2529797ec927e5fb0424cd21534927c2352d9fa6b4b518fd2d4c10fd8f953490b53057b3f8288d1c57e2f5274d449d6fa4a6afd97a24a88bf1465f90e8918ca2c2c9b4085aa1c4084da04b6bf388792fd1d22226d0e2657e7d6483eafc0fa7551c9d8325))))
(br 107
(br 146
(k 7 10 0x20aad1465be8648d364153a7909717ea34685fa74e2266bd17d270ff3ad3c81a4619c6185afd2ac10792563a2c2651dcfa52c93cbc97d3d1ab90c2a1a4e40d234d8a49c4918bf38d0c2b5020f23938a529b12a0e36f3c97e2fe430ba292742c85a067fd3c85903a79944a8e240ab490a6cea99)
(br 152
(br 74
(k 6 9 0xeb60d3478a1628c4ccbdd75d28622d5230ab4938ff30935414ff60af454a86938933ac90bfe172d09698485a15325cbb475893c853523e93d4e1648666fd)
(k 7 11 0x16b492a49a95d1ff494c897a0a9706e93a6aa360843a8d528d08d146829363e93a6afd1023f65e82875cbd0560af42647a20413692892a29aa1454642657e8650ff51a05da266874151ab91da1daeb1ae5e42cff5fa0a29240d448bd0de211a19d0243a8d52ad))
(k 7 10 0x751e3511053ac88bf4eaa8a2442d2333a6ca8afc264a5a0af15be7e54511414256a2f18b8a5bc50520b17aa86326c710be7faa45050e48ca1d2e2e82bc692ad14e27351409d63ae5e42e0a9f8a58fd9793433a547588ed2d2f7ea0a891d677a48859f4584ca3bbf642b9)))
(k 7 12 0x13af114ea91274c869a641f50ac92a52a1fe9913224e992194ca697a7e90f1d65a95a7852a04a915295105859a67d1a6bd14afd44cc420521828a6c84908f430a55fa10a4abf475890a55fa65a7875c5c829f42a5027fc74223174abf512b90877fa0a3ad52105859a67d03c8e34585a1de2ad091d2de220a8125a8e992205214c98e4e2552109540ab219642ff03eae50305858484c2ff3c5a725))))))

set_option maxHeartbeats 0 in
theorem group11 : ClosedState 218 (0x1000080400020040000000000000000000, 0x200000000000000000000010007f140210000000000000000000000) :=
(br 116
(br 133
(k 7 11 0xd722ea485f9c64288ad45faaa7989b568339a453666137711a5467908282a067222c8c9173326629547178e81123b9cd178ed0c286adce67e2f51d99c661ef110a5b478bd4f27f89b1ea9289c4109b92ac290d150226e87bc48c9367148511117899117a94993a4211d399b9494864a816784ede288830c96427911736a9210341c9642712f64868e49d214948e5153326e41a4aa39ca057eaf)
(br 153
(br 56
(k 5 7 0x15e294afaaa0c57c748bc3c78845c0d7e3c56e246a4bc596d7)
(k 7 12 0x54aaa83196d7474234b73c8af5488d2dc8920c442a4696386bc84358f703579844b86d2f5325485b9e46795246a0d1d05bb2e7e8bc3ce61e48952809d33192a48d156b76b8466468bc7411e32468ab5bb5c16ecb9fa2f0f34bc449c96c649d916cf13b8cafc232735e91352676b719e4961ecb7884b8f6a90f7271218ca4e7f9a58e2f4319ac9397a7b0d63dc0d5e81))
(k 7 12 0xd71ae6d157938972265f997273692345d46f10cb93ad483a2e1029b46606af0bf408a8a33031023dbcd5ec71fe03d92a811c49cd0d36c791a26121a1b1cb781bb44fde60da8b2324662ea4a8d0f9189b24b3f27649d3f2106bc855223321878389ec2055a9b93c4d5e2429cc6489c9c9da26af15a7d8fb91a6d8ecf)))
(br 122
(br 96
(br 133
(k 6 11 0x2fd3f25ceb0e6a58a29451989a0a7505fa7e8b368bf9988f2fd05638828ea6f0ceaba7e8351ce48ca5a93bcc8ba5a8297ed71695c66a96a963ceb24b5258282c9a47d20d470f)
(k 7 13 0x44c4baaa9f4e428f69272a38989ca8e4655423d1ca4ce5f7190e62fc3992e9faa9aefd20a35d2aa917a2ab490824ad1cea6b895276bf25ca34fc9c518ab89c3c879464eca991855c3c87aa487ade26ed0c7548c72fcab3c56e12a971fa4ecbd5ba8e460954b8fd51cfc44a72c77d89689539bf44aaa5d71f))
(br 120
(k 7 13 0xbd22491a2667d5c8592e2fd13939b44f9ae32d2e1ac95102bf45ccc91a2e125465279c9256bc8d9e4ec49e924e4d79ac8d179986b86ba3667178f957127a495741ce43dab616a32268599627d7aeb0b7a08799c92524a954167e8b892aac4645647b4385a54999672327985a8e6b0f)
(k 7 12 0x42d4167a052124e102bd35913082bd3d8792f4bf23296dc616af2269988fbf50b5ebac42d2975825e532115a6b90594bad9632c950ad06e418992704e5712f8a4827b82a041852a09e59828ad216a7dde27111e632c9e44cf3ab8f33dc858ea9)))
(br 140
(br 96
(k 7 12 0x25d0316e8ba2a8b10335aac9997b27e37d1e464ce5e4fd1f272ff4bd4628e8f4be26fb169132a3418819f73322f0b8e9032070b79afc8988d51d15818412063895520c143188344a8c51e7e8194747e822f45567e81c1502957d8a39f6a324f1f20a18c8d2dc9392a9f9d9472dd57335f9cc3793e8f882a551f7dbac51a3e3cd034cd1625e6b47dd62a63fcbed4cfb2141481afe16d7)
(br 120
(k 6 10 0x3cdd626b0f39b2c678ad65a8c5e84fd2597130af0719dc0eae0102719dd5d9f033691342c4e496a549ccde17035193b45c9a8ab8e8711f42f502739dc0c19d1222ca33ec2e66bf)
(br 84
(k 6 11 0x28e3504c9452ea387f9facb27c84278cf1db0f408cf31e8f1316b32eab0509751c6a504a0d1c818995582a244c8eb309021e44c89e711d657a1e81898cb2060aad0fb7598e1cd9695)
(k 7 11 0x4ee4e7da3ebf33c2958e75a242fdfe36985a095a6118e3acc7a09132fee21ad052fc5f86727cf3c2d04da3ac898c7828af5fd04828af5f8ad27c3393e8fa09b692710bf1c45188345d7e7d6390b03d97b3b89c1c85946bf5796512e89a0b17196c775a046ba1e4b8aadbc973095e21ecb638af31cfb21))))
(br 146
(br 96
(k 6 11 0x12713e3fe164749f14682a3e4e8916e105a593ce2d707d4a8458fa95b68bd25440e27299ac1c19c831354544fcce06939c4953988592a83c74833e8b725452e0620b03459c445c2daebf)
(k 7 9 0x22416d122bcc617ead105569d6168118e40caf31d7e710f355cff5f92717f0b3ec8456a1e4aa266785692a40cb67933dae33c454cf31c9c4a8eb21e7344add9633c38ca44cd6e4dc1c4d89b2be0ef328693888c9cb716f2981c4d7ef1))
(br 86
(k 7 12 0x2071318e75c7c20ac740df62be27271d67d882d243aec28189c2c19e75d2c65a560e26c26e0b557d86b9d657d047595f1123e578c7678cb0cb20c8232cf34140a2349091d15391e86bb3ccb20c6fa0903969033acf36189aa41d7496585bafc4a97f498390b1172727622d29939335bc0c938af8589f658eb5bd2626f1)
(k 6 9 0xd70b76bc4c8e9124dbec6b91f65c1c2fdf613e7317a8bb5e0e85825d6f2335c49ce2549cc38952eb8fb0415ea983848e765bc1d3e1db1347daef1))))))

set_option maxHeartbeats 0 in
theorem group12 : ClosedState 218 (0x1000080400020000100000000000000000, 0x200000000000000000000010007f140210040000000000000000000) :=
(br 96
(br 133
(k 7 14 0x8323c18f394785ccfe0a12e31cea5263a734a84ece7251ff492320eab94667279cfd46fb226828969cd4b44ca6c14ea232328ce8f1593b525339133aa1c3ae7f051f653d1e4fe3ea39c8a7a2f3f7989a90c34cb496a541a4da5ec143b69a4feb249e6a3b424ea66d96a1e1ef503d98c9947489a32f33e88e9e6c743afc26606096d24eb1f758953fcbf45840c5c4acd61e11f5cd2c879ea43e3e954152ed7)
(br 143
(k 7 11 0x52c7a97243dae952fc505177a94b6ba8c13ea5bb51751a1e1525bbd58f13095a484f1fa954b8990ce4ba96b7046ade77271fa0ea8193cfd4619c7eaea7520c93c4cbf23a9563bec1cc55b1dead30957a87ad647e952388ce9513b1d552a32d64448aacd0e7e3d51934e2e0e6fd23215673a19c483b4c3aaa692eb)
(br 118
(k 6 10 0xeb2e410e9f7597e20c0cb35185d62353515594ade069f43d731321e27f3927d172469693b3ae870f518a934d0e51c9f45c34cb74f8ab5048b87cd626f5)
(k 7 11 0xd345d350bd7a9f70523a3adae950ff0dc7f9cdd60c2ab3ada68708326b0f7a9ae4fdf6a326a0bd3f6963f5d7316b9134be0e7d875c1cfb08d9ab5c3ae0e255f640e26b906d5b881c4e6b2549ca43ccfa34e0e08d51bcdae28d4927cf37d8c728d6d34c5193f279287d97e9ca0c8735c6b90e35e66bd09929afb9c9ae146bf799f63315))))
(br 84
(br 135
(br 137
(k 5 8 0x2ac7ad74768cf156eda08a733e63350cf1da830ed9d8f35591f759b68233e630d)
(k 7 13 0x1461d6b94acfc1fa8151a6a97c643ad5a23eeb42e321572947d0b081659d6a31d68798b5c659232971750d1920b3110598cb6162dc0da9585b1e3e21d1176bd48f9333cc47cde53bad2a438539da951d6879ac1c8b878cc5076788bb4dda2871d2d48c8a598c5e16e914b8f8e922d9e2e41dc871eeb6cf798a1a1ce919f2f698b71418f9295bd2dd70d))
(br 103
(k 7 13 0x75295471920a4658e0675cc74ad1730512f8ea1e06fb2062b6961333dc0d0f07103a88f32b67625239d04819367da1e5e48c26e5ef307b22d0221eb70351c3451a3a1d4ad6987da1c9b63ba43a51620478c8c4d88145bcd4621ca381b5c8198e40cc7199033cc81ab6760676b90ea321ad31470310e4db1ceb13)
(br 143
(br 117
(k 6 9 0x8d21c23465c750d419ae1028708740c5d5b5103f2948d5190e32e3a1028756cec3889721d0227298c5ca5cfc2d465518f20f37d7fd262210f751e68275)
(k 7 11 0xb510e4aa0afd20a21d6a41498ccd39474d77ea5c769133ecce6b93b7e81d5fb191fab91fad7295963ecd73c56ea30b74ed062e4ea5685a9be2e0831d547392b61ad304a9ecce2ad061daa344c953a81973b1f886a8c1fa563a675281ee7667081518574752a754d811a831d6724455a8ebed0ec7))
(br 127
(k 6 9 0xd72e43ae3286886b1d0e11a56c64acc3546292fb82c54838812764ad04a0d661a26d0374bb43ed2a1af19ac90332dd30b)
(br 151
(k 7 10 0x88a2e1f6b9a39d51d35c3ee62838f5638b981863d061a1a70d53ca441c40c4dd220e6ba346b90ead988c78c85bca4814c481d061b150eb439472b62644c75a1cb390744e76413a50226c6bd34a39d30341c949ae56c4e821031bcea9b16e8b2267abae22ed)
(br 71
(k 6 9 0x2947d8c785a1c7da1a748e92c852a8c7da1ce9414cf1d0eb5385293b43b1e2a25ccb226c785bcc45e2642d0ead)
(k 7 11 0xad69ad482a26eb10ec722e939a66390544dd7291a66393616f1375bb469a0634d03bd9135a8d72dc5bc9dfa3d51375c2c4b95a23b710ad9aca54d4a8a69db472b6260eb711174d748b93ed0e15b1340e0b332161d6ed0ad3cdea7dc2d2a12f4b085beeb2c743a0a4cca532c43b1dd242c85bac7d8fb85ae4948e98a8a385b2c9f3f)))))))
(br 120
(br 86
(k 6 8 0x13f21642e06bf10565a5c294638c87b296160878f98d96a3092afc8a88f85c4cfa44c44e16f5529193b489c7c7a881446270b43b1c45e2623ec752889c7c20b1f3b4aba4b2cfad3)
(k 7 11 0x40c8aa16971da48cf535e5a1578cbb57e232cf81a8c518f3899250673ccdb195f91d3cc4689b36b3dd2c708d42ce967876c4c1db33419e68ec2d7e276832769f146839d2cf6988988fa17195f99d8ea514d8993541e1e26a4d482ed235ae11d4d4c6cb929151e69f97f0b235d2b5))
(br 116
(k 7 10 0x732544390d39a1e79a348e91a474f3679317695419efb438e64d9b4679fe454792345543ab467a0610687bb58e20642bb40859da0d9f0d52867a8c971353ca955ad31a61ae9721e635e92734c1a55b3510d799ae989c40879acdd5b118a82b60687d0c989392b65e15b034784be830d87b4c55845b5e6335768992347f88d2b45f9a6ed8b893b5e6a1d50f2b67f311da56c4616b5)
(br 92
(br 105
(k 6 9 0x3f47ec5c40c3421d4acf21abaa6688886ad50211127889ad4e74940e8e750ff85886a142061aa325e3e14a8567a0ca0a0e8b9674bc67c4e6a14189c7c89b3e1b0f)
(br 90
(k 7 13 0x1d4d71fa4d89b42c13673a491386d1cea42de613c13cee9929daeeb1da4d8ed040d45af1f7e8409d4f3858d71f67f9e70b93a8c205054c5ae83a2e4950744e6a3f476d2d2f2631386c3c47dae8693f43c42daf1f23f2f4386bcc4871da1aefd8fa168151893c7c85a3ed7292fb82a5c3b5368588390d11f13a1bb4cf42cea19f07799af03)
(k 7 12 0x1eb0b1ae8b94186c7c465da35e3e2868bc7cf32f0c243cd785849214678fa5485c1425c3aa6c40cd40d6adcbe7223d2f1976888bb513858a492eed43425dda631eb0b0ce9b8f90d42c86a652925a47e724fcc22aa0b6730da978cc7c7dc2ea2811da175aa9b50247d0b3b5291af35434c3310f23adae194797a89fa0c9f7dc45faa3)))
(br 105
(k 6 10 0xa34fcc45aab415b538aa165251776c6430c9445cc2518a37f83992e8114731768813fe0b1f02159f55418b525d5a87c1c083312163990b4ba0692f5)
(br 99
(k 7 10 0xaaa32fb0ad2a8c30d05aa05f61861a8f1972f1fe56498903498f91f42d19658bacc479898a35066186a8c7d88fbec8fc34c22347136a542a8c2458ad3ccda40cf38681c6333b067a4c7c1867f0b7dafc21b1fa19033ce4e11af32b4cf8c92d1d4ad3ac8a893cc48196bce1713)
(k 7 9 0x6123efd42c8cb2c4c5da464f34c4d7434a093f43662bf7ea8c20e89d245fc9481a4f0d38887081b3e4f0d0679ce4e40e1725408fb0830d216679d4439d6ad1fa44e4e768fd67875c5c75a4f4985b5c65a2e86c3e62b5))))))))

set_option maxHeartbeats 0 in
theorem group13 : ClosedState 218 (0x1000480400020000000000000000000000, 0x200000000000000000000010007f140210040100000000000000000) :=
(br 116
(br 84
(br 135
(k 5 8 0x499ecc713b8c88ea475b868a38b753cec3aaae86d313b90c4ca1a330b)
(k 7 14 0x8e9066d19e8518e8e9ae33c932141ccae8d20c84978c79689fa8e6b9451a33d0a33c42d4e67944db1123213b42d1e49964d70af575473da0cda0c64993255a0c2ad8e874a81ed5ead35d1a6115541cd3126c7419ae711558591a20e0615ad3678cf08f0c28d2fd6c56a6c48e824686716d5b3b63a0412f2f9feb98185f09b21d6b2f038a6e2e51e26cf6989b266379fe26e5f031434dc8d8e75))
(br 90
(k 6 9 0x3b917b8869a17151ce924113627d0f698d743e172113225c36c451ab90d331c974d885a5dae0d70334d3e4343990b4341e1e71)
(k 7 11 0x11910b47c5ca512135c851ae6185a64528484db194cb3c1ce6a8188ea05318584ac2cc2b92723990a13f1748c44e770f6790d388af56891a1f210aa2ba99c85513693142c5c4be3a45d3ecb4cb4c45c8bc0d5e25c3fd9681a1c3a9cc4564681a6c236865751d08b9ed5f374c5a61571748c4aa3acb8c984879b532c7)))
(br 92
(br 81
(br 58
(k 6 9 0xa5c4ca5a72f52dc899d6818812a96a9b09b408c21b672204610418e65521a6140ce5d7190f6206164a91120536a9)
(k 7 12 0x44c339070d09b899eb110ee7ab04264ee4dcc425663190c14c87ea0d2a6526212622608d7539f425503649066b88fd2c81a2f2f1af67198a5c348bbd4b391797c66a2272670aa839d89f2d4868e70f10d5790d81cecd64ec435066bbac324db0b043c3d531353a0435e3e1940fa40cd5d6819de2610335102419930b7a8a98688590b9cabc409ae89887d6d1f97bae3261))
(br 137
(k 7 9 0x10b11a4f0ea7326b0f11e648279d53e9ac0ca39354f84cd1c9a96e9f8186187b043aa0628229c8d60cd61ea912a408eb1ec60cd51a4ecb7986320c99d93128f493a9cc4aa6a61859030de9f2d53643c8790e8111a3dd1d52af)
(k 6 9 0x976bc2c26ca98e8a94a61b0321a608cf1f49926d5e24c8ca64879ae8d4b84da1b0343cbc144da2dc4098cc226241cf5889b425eeb8ca166157883c0c4b60e7ac443ae3221b03a09855295)))
(br 84
(br 122
(k 7 12 0x29d230c153c3c2da835249e5393329da64b4a4b1e16871026398235cad121269d69211f699a48fa4297a0410f5d208551a64d4695a611824095a909d506324324eac11824153a8c4be32888a1c3ceb21ec790a541066a436c228f215b849d541666ac912690c3c850872c9d58313)
(k 7 12 0x4fdd6217232d626ad19e898eb33d0e0ee4099e8728d5b190ee8985b19c67d244f1d68c90367a1d5a14f8cbac8cb252b071a6759471a67589387906260c7979fe89a1ed3063b24ee67c0c63bad0e25f0308141a8c2d652235021264590e712068313568c73248508cd64c3510e230d048c84dc8d8e14d574ea5164c852b0d))
(br 96
(k 6 8 0xeb418eb6488d52c89bac83072629692d8793121c41afe7ea484fc8ca587527ce647d2f2169875a0c4993f1309abae26b721e2bd7e89c2c29c9f89b4d0af5)
(br 100
(br 74
(k 6 9 0x5ba162fd0796cc4288e278839cc48bbc54612f191312886b38c3425ca2f569825ca2f54358e6d0f1518f56992685)
(br 86
(k 7 12 0xa99c44d4b731cd34b8d357984234e240ad45a859204103075acd5d625f0d81a1c08d08347c664626719859855ebf0d60d71710281a1a5066a6157838c3438cd49a8469acb621d16815ac4c20d13308613a81d626b521a8fa268c98502a3)
(k 7 12 0x14342cd307107738cc4da2265f9471717f3f40829d5e3b9f6431928a57a7e1470b10b51bacd398bd426f2140d8f0d04d626838faaf0e285b1c4b8a36bbae3226a611139aa768ba05ea11340d0265119909844de4281b1c1c4da29f212529cd84c2d386a34898a6c4e4244c29c6b43b4d02234265371310397903898879ad7912e75a5a1ce2b5)))
(br 76
(br 140
(k 6 10 0x12f484f111a11799ab4c24352121f1367abc45d2165b4c485d610656a1c0e6832b4c295658610ce1855b0b5fb1c2fd0a1e32344cc725e908416b8414f8eacb328484812a90a8344c9da9cfa3c52aa3)
(k 7 10 0x11312f071213690711651996d798a544b84b90b57cc5ae2bc205319797eb5838af1150e251e2b31a48d340ad626ad12126c98c2ccf57847e1e65c85a6f51036384de43031212fd5e43ca32fd8f2315d07590c0c90bad8f43468af33c4564681b1d370d))
(k 5 8 0x715fc649520e40e26266a311332d473b3184654645afe2e28cbaa2d0ead)))))))

set_option maxHeartbeats 0 in
theorem group14 : ClosedState 218 (0x1000080400020000000000000000000000, 0x200000000000000000000010047f140210040100000000000000000) :=
(br 103
(br 84
(br 86
(k 6 9 0x2fba421b4794c4c41486c4e6217d028d086c4cf69311a49b5c829d220a74a04b60f3aea04f244d0569847bed8e9b11a3ec9b24ce2504670ceb50ea43c9a794090b3ec83c0e2287)
(br 134
(k 7 11 0x1473f4c743c2be8287a043cd029b8f36581ae5145bcc9f210d7818c743de71308f22cd725e9b7994944e06a31f62d50f16a87a1e821dc9b4c62609b57bcc40879a3c0e42b924289865878876393b34e0ee9043c0cce2a214a879db1c1ed0f0320657a2de61e6af25e8b40dae1ae8b3a422d0249a1cea10e45bce1e71)
(br 116
(k 7 10 0x8c9840fcc341484879aef1242879ae56d2f35c7241cc28ad74369118a88513b22de74f1f645c1c9a28f0710e4db1ceb2d1e213c4790e499b4c22e22c9aef18a90731ceb1d28e308c72a29d916af7997344c96c650787891bc5ae8d)
(k 7 10 0x8d474469af150933c9463995e40cfd6b9848e91a485057e88d519d44990e879ae0aa870eb058e93120a439d5fa71206226af34d3620afd226af0793a94b3ed194163b03498d741c8ebed0e2a2f335d310af7990f83c851ab9))))
(br 92
(k 7 12 0x4a50524e435077e92f414e70f1134f91a4351393a170310521cfa05acee1a713f5023cc1c4db193f41e76b40a470b4c889a063dd6c7a87d9ad2d262a3073d439cec87a4e49d198983ca4e067b10a4cc2d1a2343a51a3cd026d075469e48e8434bf7b79a1536af11d9a83c9d6224d51a21a8508142a354e20c8f21e818d647616875285e8ea61073878ea6d10e89ad481a153211a79214abce442c7536d3)
(br 76
(br 105
(k 7 10 0x818fb2510f3c84d90e7145c64578f2ad25e5652f41a4a49c810da1ccf275a493b106234b249c9b654a44088d4b68e4cc96d1e467590bd44190a3a883788812686f243234690f27cda4846d1d5158e83cc1d5ae9)
(br 99
(k 6 9 0x43c4bdfa25e714e5158cbcc484710e2ad9395b8cc0c2b4de49519408ad15b0b28f1989bec9192f21c8e9ccf115a79c56323ce4e06d8abed36e9)
(br 87
(k 7 11 0xde7ea330f0fd232714587497d372f1251b5d2116a5d25256bc9c7a838a2c2fa6c3aa327e9ae5e43486a929286b53bd5461c5193d6432321a4364e28c36a4b218cc0c3d8f33889687b4687b3ad949dc56322424857b79c9d3713226908f343d4f56478a534b44dea1024117a8e87956d15d30b)
(k 6 10 0x4da4e9bba485bd48ac64516171740c8c9654a498c2d237a893c8e1afd103858d793893bf4939c61a40d5ab5))))
(k 7 11 0x6984d51bd4bf24ab520e28e322bc41a1ea37aaf41f5ea10f23546f55e9e41355d4688e994f21c48d0814685b38bcc8e90f121bcbcd1b0b578b2a2a8d434429c41948d436a24362a796988d12730a044681ee168d1e63c56518616a326d02af5e84ed118a93126a931a69f30abc455361a48f30b1c4ee2a888c213727204469858e3d449c5f26d1f110c241e2a81699e55ae9))))
(br 83
(br 84
(br 134
(k 6 10 0x6984aaddd6510a33292a1466564972612261933143875a9e5341d2a71146748773a48738c5432dfa2433b6983fc65887c6572819da8c87255d71f)
(br 122
(br 148
(k 5 7 0x2e4f111fa8864cc464bc4db4d1ae3248290cb44b8d790a62fd)
(br 143
(k 5 9 0x75a550510642ee2988871d6223ed82194b975a8c48c9764c5c6990f9d8934edd721)
(k 7 9 0x21d1f3b24230aa2b90cb8bb5c89a76445239f8615462ec91134ee6a8bc3c306468887dc651112a74c8e7e35c4ab262e28cfd2e642750f12475d1463c69a8d3f69e3a51325a8887560d245c9931757879d9c98a329521ca58953a6323266317878b3a2d5b1d24a90e3d10e56dd282a0c8c8953a64628ca3a5505969d44ab267f0b)))
(br 116
(k 6 10 0x20e53c91c1d1b4d29e838c234ceb2d0c23ac74298d343cee8c9511deba53d19575050f14869e34c98c3cee8cd351a3c4611d63b0b0da8e90e6b95f15)
(k 7 11 0x21632b5cfb1fa8f90f326a244e530723e7d9ae23e7583d24858ca1963e3ac87838a341df653c8f2535d4b4699d62532187a3626b927e8a882c7443a66fd3a84f21c21cc3553691d21628eaa6123a46946755c92d2348fbf48a9159691b1308abad970513f40a9a1ccc28a8991d44c8eb337e91aa332864d351d0c14fdf675276759f6659852b19))))
(br 96
(br 74
(k 7 14 0x2173126a7e857bcc9997e1642e4a6507518e321924fc4d0f6990f7e8a592d4291d231ccb686d1cd947e97a52c7a29f3579828da52d6b9844b55ea7949918e6496ca2bd3fae8a5d253f4b9d616072fd2dc3ab4e3ef512d2f6ca3f445e966125c733a8d32933b2ca3abae3e1d72594c1c75879992f5464fa0c97ac2c3ac64e6fb)
(br 122
(k 6 10 0x2042e50275968811d57b190611d65a3eb4c25c614c92f21c3aa8d02fd0755e899146817e96e265a71f08b25c6b21c79a1ea310f0c2399d65ab94083690e3ccc951d9464a0a899d53221c4d1d50b0b)
(k 7 11 0x454698d335cbc4d6528ac4d210774fd46fb0fb1a7073ec9442d252988fbf49092f0b3283eaba96891cb6c26507d949de263f5f63ac4b653131568783ae46b8ea1b428cdb650b2cb4da755c81aca3369d482a2e908c23f4ea8a9953220abd12f29b13369848e9215c9d45ec550a5948504fd46fb9c89093c6b27247a8ce6242994b9d4438d32be2627e9951c54fb19)))
(br 90
(k 7 12 0x838657d8b2888c4e5335484111a5c4c99a1e6a719287d10735915439c61ac90a7bae267d91321e69a1e0e3ac758eb46d0c918d7b284ba34850d751a06a2fd21a83b4e3e21425d11469443987990787a350a3ecd73252e719494f3eca7c4e16b910746887897a7a361643c91c5446c2c42c9734d1a41046c3e167741ce2e9)
(br 87
(br 100
(k 6 8 0x10d194859b499a167d0d6a587ea2b0d9d896c4c6bc8616991174d50b7aa1aa520e4bd1534d0e4349988185bd5462049086540984f53c6268d)
(k 7 11 0x87bd43d91a3d49890b6522e9298616e90d7a89297e951456322a3192321ac730ca8ca068e91b5c205aef585a6490869a056512e4c91b5111a75368d32321d51d69a047d308899a66b20a89bac469ed0a087839234c89dcbd1a6d0eb909233cd0d7a92f839351d6d389a165211b1320a2154f899944ba0a21475186271908d8894b56d132a23aa1444e5a6140bd616b9))
(br 105
(k 6 10 0xe90fa4bd1f21440a92758e86f48d3e4861e9901ae3e52c35fa1849da0485a9436a544ba530d7ab247e90e11e6140905434fa20440a0c8690d7ab252e20ce941c37a3a44e1f3514616e7194c350ab9)
(br 81
(k 7 13 0x42ccb29e25a817a96e1fe4b50d40c7e32b913f8c8613cdea868b7117484824a4c27b1fe3ee2237a1c1ec7fa1cc27d1fe4c47aa332191a647da163ee66184d7b286baaa651d699c66a2815c9211eb511948c8817aa1a991027a91f86a3592fd10f46421e1f0b748c4c3dea07ad161643e328baf5322348ba5592f1)
(k 5 8 0x11f90c647a8fd42e42bd21e50e3e3ccd62528582ae43d57a0268c28185af5d218494b252af1)))))))
(br 73
(br 148
(br 92
(k 7 10 0x4352f4147ea832111a41d0d87841cb68f819112a237c84fd14750642506270d75aa43ae9e3acee12b4f7d877899133ec8992aeb83b04a3913aa903868a93f62260ad41964a40ca9a0690bae0e444617a8611c481cbc7a9534d94f505d7218690f414ae9f481a4a87a34759ea4dc3626af)
(br 84
(k 7 10 0x48c53df683a346bbf429e5a997319f91355606ad089bae9e44d5e20c872567e226eb5b8fd659510d2b70fd309d58ef503ad2ac709575b2cc20cb3292b610eb6396e3ad96419082f96f0331c638be47a3eeb22663abc579317e93f52cb775c3ce30d)
(k 7 13 0x1253d5d656878a6c3c5ea86a558e0f25fc94898da44e6af52624dd1390c341ea83a1abf26b133086321a819c4daad578795ab247896a495073d4908c238c34868f54364e15b0b30afd5e32c586424c49b4a83ae9e531dc9b38c358e991352d6261e28d5342fe263e86146d7483ac2fd4a8bf05ac0eb27d06ba2caf40d7e83a564ac1)))
(br 138
(k 7 13 0x56b2420b3f56bc4748e952830a4e85ab48ca1627f0b30bcd321b41855b250bf5691a42831ab4819c4db1943592af1368690d528368fb190f38cb2c2bc9b36ba50d4cb1c0b299262c9568818687974ad44b4ca31d1a17cb715e4f1970526a25f91206328756826d5ec77486598e6116e8110e10e74d4443cc44a7186aa446a4a0c779cc43ee726b94940cc779c64fac1)
(br 143
(k 7 12 0x32ca5a0a86bf45b0fd5cad44161642e42c10ad438408fda5ae69286895525211eb0b0a59d49e30bf58221c952428690a2432f3b90e4f24286c3c4a90e1dc87279d552eb0b69f8cb9996e21d05878873a9057882a8facb12126ae56a1f7050eb49485824346488511b4d2ac309fa85a65732175a5c85a26262a91329292b610615491d4cc659606d4ab24c1029bae9e0db139caa5ea1d69922675aa61ac7)
(br 116
(k 5 7 0x81aa425cbf4695ab508d2b6a247521268c22146f2d426c7572af)
(br 92
(k 5 6 0x1ea3f55223d6aeb10e1360a1fed790a5c4c4ca41632415ea194928ea8d24eabcb626af)
(br 96
(k 6 9 0x3ec116bf6b8fb311f6184710c2955fc9435c954685f9f45fa54c235ceb191499c85948eba325fa08148d2a42934429274a9d6da4fc49d2a89bcd051d4f6f5)
(k 7 10 0x2d43ccaf5f9e425c7aabc9a55cc244d213a84658ebf0c263a63132543e92b2179b24789213d435e4ea893f484c2bf5796a5446144c8986d8cb2d8e990d79891356882994950cb82ab489a4261196758c9113c44aa22612266598e6511657905639edeaa9)))))))
(br 116
(k 5 9 0x3994d7fadc5c86d2f8468da51ae4ad47a1ed304d9cca7b4d1a5e95ab5)
(br 74
(br 96
(k 6 10 0x51e624cd1711693c84b929f2532b5c0cb49a793320a64cfe32fb05128f054648c9f69a14ba287b6912f195e9fa49c82b5c82d1cb393136b26ba149a3ded231a64fd92730c939905549234be365af5)
(k 7 10 0xff399277db1c818831028f1bc1be4ea3698519326d1ea6157ae48895a31e5a1ea9734c4c5eac736b248c9ea29a32e3b513885cd547ed24f588a4231d4748c2434f75adcff11b5d2ca57cb465bf662a9))
(br 92
(k 7 10 0x44444dd639a641bce69b088bad1e0deeb11e379cd32c1222469134cb4c968a260936a90204e7054c9057a81b68e37a5a991312062e1e692152eb90a6e26af1e618349484fa4165a5e9191030565847b049690f3f7d834cda4e5832d0a630af5eaa3)
(k 7 12 0x10239a2651a4a56b1c638e20e6c734c63dad0231e261f546cb1ea2b456bd47ac5e2609b63996ad0798892740841abcc25c5314c86d46bd54690b24908cb8e8ca0c77da8d050eb8f95f1356881524cb1173ca934b25a1a6ad40c1445d7156a5a88c4deaa9041d3d4628c659283ea8e3212f2507d4c824c852f196b83b133131325484085f37a64db050c91950526a262bd0541a8deac1)))))))

set_option maxHeartbeats 0 in
theorem group15 : ClosedState 218 (0x5000080420001000000000000000000000, 0x200000000000000000000000007f140020000000000000000000000) :=
(br 103
(br 86
(k 5 7 0x126bb0751419bc55d71312e44d364dc9b9fd2f49bdc27c9b40840a6deea3)
(br 77
(k 7 13 0xa3919d451cc442c843dce9799ae810f37b8f37585f1ef510e2751b8f74747b9d4deb912324689bad3e47d1748c1d662716b84c646eb07522e5ef779ac42f9321473148490ba471428fd45879a0438cd5233f87994c1d646992d89f26490a4c90a2c1fa367f146ae93245a04ca47cb1937b787f9fc8d1b378f33ac5751b9091c75c5cf2bb)
(br 56
(k 6 9 0x2ec2957644dd69f11311f8cac5d625ef37ba3c4bde69192fb9a323dd6a971623cdae2c458cd45889a8139a2c8ca821749bba4f721e3f83bc3c7f32cbd7693)
(k 7 11 0xa898449a267ba044b96a102935dc84b10eb899ee44c5abde6210abb9096443d4a4849b956a57bba40815a995196b890d84b52c45975a9c909025e8a08eb9bb5c30c76e63acee49c3cd02eb8ca3c465263ad2f479130f37ba3ca993b4bde65052f3a646972422d5023aa4ceeb9))))
(br 88
(br 131
(k 6 10 0x4993179cfc194954893737091bba1f231063ccef3b07597683b99378d83cd767f1fe4c53eeb38c545b86b8e69522ee61fa48e9a9510f91ad487b266329091418810e6a713b8d9c49530aa71f)
(br 77
(k 6 10 0x2468ba4e9f1d679cfc91a4eff16f9192328dd7290f31fa360fdd24c4ff3ace31522a758a522eeb409393ce62f711b7e9152964e3fcb5a4631bac4e4d736ba5471f)
(br 122
(k 5 7 0x11987a2eeb1064a88342a9445dd645d3b1275f2764ee423ad438ba0d4af726329)
(br 140
(k 5 8 0x17c3892aeb2947588b1fa6213eeb8d9d21d69323c478fd1b32c54528934edd611e38bad031f)
(k 7 11 0x6b86635cbe4a61e931263fa5428e467f84edd7217b8ff2b2a0cbe2a1d63f94a0c419d61351fbae520e3291d663c8c64c9c2fa772f8aa3c2964e18e4a5931548c978a4e9ae879a950221ec9988f31569884ed2b21277271264591722d072f52bdc1af3191ca464a6e4bcd726e24593912094d4de923cdd21767f2d4c738c56e677)))))
(br 123
(br 152
(k 7 13 0x246825b9c49509daee5a1c487a9495122750f3c2ae428e5e20e1ebba087524cbb117a8893948713ac3d6a7711796bd444e825a92f5d83d6772d9c92f282b979a6ca99291d56aad075255220e2a52444a47538ad4ee49d0f2edea1a55ac9)
(br 86
(k 6 10 0x4dca67e4b83ba4e9b8a9d64b4a694d4bca497a52a6a4f15488eb40d848a8206b73b4a61e4ed2914f358b929083a99473b8f89328ca9c7c519fe4f51)
(br 77
(k 6 9 0x29494c842d4ee9391d3cea25cc798bb24ee7514892f474f329e425517a20cf33f8ea970f52e52e29c7f2a23ad0c3fbce7e1765cd05d681)
(br 122
(k 5 8 0x22e9390f244a5978970b74ba46536111794847a4425d227f93d44292b3cee7f21)
(br 59
(k 7 10 0x14b0f9d9159385c8e29394d449da6e09748b26524a448c565f4112f4b9493cd439f93b29aa1aaa7fcfdd721064ca44de2b2fa0838c3c5d95b50d2327a88b1cfceb4ed130eb3fa5f4390e14488bd17a914b8639cc49ee64ba462a25ec71564865e9309dc3d2a276a1a0e5ebb5293b0e249ca49d90f9fc85d761)
(k 7 10 0x4fc51c544aa5c8a82e9c4954ba44489062533f16f3b3892aeb09924dd623d4a1fe528c930d045293b75c86ba2944ee3a90bad0214649ad52e22c4bd8e9325c5292e951764858e830813f8c749a3ee665))))))
(br 93
(br 148
(k 7 10 0xb543c43ee6eb0de499f6504f32f1363c8792e50a3ac6bc8cca12f4889f3c9943ad071cd22459747f210d77d89f8a891cfcb0c7cb0877b9c3dd6a316e4c897bed234ec48d325b9460e1fc714c46395a910eeb93d9d695)
(br 138
(k 5 7 0x1fdd6713a43face1d4851066256cd748a8c535e638858e76a33ce8228e632f)
(br 143
(k 6 8 0x1a73b0839da949d9224b54ba09414eea3230835289125646fd25ea59639d9fb071724ec9dd0e425549dab52a0ca8129c9f0c25c919879193a9bd46eb)
(k 7 12 0xd346d2707f50dd7230e21dc0ff3b4deba613280f502650e66b94a611378389924c32a05d64d3c93b41ceb2761c5e67f2ec84a6a3293820ce24d5289baa6834641fa6c43ceef391ba42e632204754d9f60aa8112345cca4749bc64aa611ea3fe6e75758810ee6152a8c4d60e4ec99555599190748c488289d6ba4f9f84d5599dbd4aebae1e123a0a334d2f6992e64da0e185318ccedfe95))))
(br 138
(k 6 8 0x7144ce90ff10662a307379b1c56a262b546eb05a91fa0bae267486124546a715a1d6ad26ec73083295b1328ce94882b626eb22697b1ce293)
(k 7 11 0x1310c91c52a156422b6267b0fd43ce227f2343d460be6bc8e42286f33ee5e9712f69c1c4fe0e4fe46485318993f0b53bd2e1eeb131759073ac979085bbac5ec852f2e8eb2b52a1f69716aeb51a9c568e9256fea98813f45a95aeb5184c84a946d331ceaff0b790bf4227413aa522652915a7551bad271f))))))

set_option maxHeartbeats 0 in
theorem group16 : ClosedState 218 (0x1000080420001000000000000000000000, 0x200000000000000000000400007f140020000000000000000000000) :=
(br 86
(br 143
(br 81
(k 6 10 0xf2eb9f9fc4fa0c5167627779309454148b917a2baccfa8a044d8d72e427e6f40a6cda1fc9f7599e1e29b4b9d43dceb9f88127e2e89)
(br 73
(k 4 5 0x369aef13ac3ac998e896d0e52f7)
(k 7 11 0x2444a98c6b92a31d3f488c71ef3f3dadc45d224fcfe22eeb3da9c6b97222eeb89a0a9f2a63ac37bde2e0c675a54f79f89183a94e267f1e43f9d61e4472fa04414f73a93a7b63a6c919170f2d712a54dee9125e3ad2b232989b1d63a9eda69722e3ad8e43cb0ced411e275d9d1716ec74a8b9177531294db1c4dc5e0a4ed432229b2dc88993170de4b9434d813baa894e2915bcfdee83)))
(br 152
(k 7 12 0x8ca54464b575a8c8bc1451aa628e7e414a38b96728cafa1f055dccc4d62682946504f14bca3415760a397d145acd5272919226e5a6b837d9d461274dabe7f89953136c70df1782c2c699e649a0a4d43798e1c66a9f0f39acbe260ea9b0da3ab5c69245471516a2d626227178290551b3c93aaa969294458e2a294b266a2230f192a309b40992838b9552232d45437b1c48a7667cd5f61294556a64cd626f7)
(br 107
(k 6 9 0x2674927efb176f52c283a3219e973ccbc5d87522de613294aed0b3193f49a541fd4e4f9261d73326b1545c4c24dd61d5172ee669489327e2a44d9ea3)
(br 125
(k 7 9 0x2045b65a91097348f725c20d124b9fd2212e691133fa46bac7081444d22ed723d444ebf5548897a26b909344eaa9167cd47585caec5d9781d526b92452a216b9102889a45d97a49a45462449aa5e2e65b1112651c9c41c55ef3f)
(br 161
(k 7 11 0x3d9114d4fe3788297d3b330de3fab2828890d5470b136978379648925d2a82947291060ee971064f9792d8784d92ed32528b8b723a0c4a67e932f91127f290a39fc9cfe1ec8911743cf64737bdc829464146a414409e2a385878cfceb99c641fd0b91933759233ac6b13)
(k 7 12 0x22a9688963899bae2f6128a9aa167b83c8df4f1369f8a8eb146f767d241d6669484d627151728899f33a4c1c7893a0f6449bc96a467f85844cb5ee0f21e4bf0712289222489ee52f510b4a54622e6f7b88b937058c92983878a447b48d0714691c2c3d9d6f70914487f75a0f330eb889222462ecf89899baca327e75bdc4166667c64489294dc1c8f55))))))
(br 122
(br 78
(br 145
(k 5 8 0x12114e4faec2f9263f8714f91eb11624c89aac57b0b12a898bd4b555908aac6d6329)
(br 153
(k 6 10 0x3d93eeb12f3f22e448fb1454e58817d066163a041ed079087b0be832567e9327e75a0e9383f91e4fa0eb17dcd4227194f912418c747a943a61e5f5052fa61638fb3a57711)
(k 7 10 0x9397c226369385f90a7c6392679841986870f21e4787f43eb62c45dba67f0b24e8885f5d8930979f8b723cc649d0c9ac4e1e4b45566b1721e9d9d72141bdc8892e2f482aab2123689cd517759552ec5553f1b838974b46bbc67f29)))
(br 94
(k 7 12 0x44ce91d2519fc2630f27cd7146749d66694a9c1e323748833c8418f63fd9490ca418506949bd3228d22bb1025d89fc861e48bdc10681858819988b0ca9b22e3ee6694a0dd61bc3ed07338393110f9a90f136bb2fc2c5193e5389147cce46b128693a523dc859ef51409222e67e841d74cb3511b3ca0b2958836c166289)
(br 126
(k 7 11 0x4a87f1469f90aec3a8810d686157357d852a051e98ac43c8974c65aac84d0da5298487a247551896bec91a3c6395559e7f3158c2c53cf6328ea13f3ab26e6193438d8fb146752552e98ca4a4893c4559484a994699d9cb24a4244b19fc9df616263a2f4d22eeb4789fb24378a493a435d24223e2e8112287a5e860a258a43551219dcb662f7)
(br 54
(k 7 11 0x3c53f5b85909382cc443d268f638448e99fadc2548f308a8bccfe26c953a90f2551344b1eba2dc44b4c24cb720512204b73ab1e5b0b24244c51c9e720c25cc853187927649511e33522f31a693f3c5214c45b9849c93187a244b902788b7989d65af7)
(k 7 11 0x266bb1764a9171772152bdc254e94157625d134161627e7b25dee751219189fa0e91d84aa828914852f290411c576838711d491994be11e6552ac4484908a38bcc5761548122e45d8f31588839125525e522942c4c71fede2c61f351311628f63c5c58cfe162041628340a948796e97087cfe168bcc5ee4d)))))
(br 116
(br 78
(k 6 10 0x8ea263e1335bc76333f15612ebd3b943102bd44bdc1070f2c28c96e7e0eecf90aec559335b887bc576d71124cc8c8ef0f48576a50f7588cf4fc67c85762047b8dd8e9b)
(br 142
(br 68
(k 6 10 0xbd1718a9ee26f151e75b33ef61417dd9c555f68b99aec47c1d4e70b3dd6e244a090b7347d43465773f45c8a93b25c9dc553f8f95550c222658a9ef3713bae92f1f4889dc7d36c7)
(k 7 12 0x7b90ba1c84f124652839a9e7e812c23ba3227ebb328974a88bd847ba8721bc984408f76389733e2e0caa1dcc4a8f71230b9b878c2cee0fc813292f4f23e9b14d78c667e7514f9b853cd79bbc67e04bbc69f3f5b847d3732a4491a6d8f15))
(br 94
(k 7 12 0x8f0ee1de1e8ca3e970973b88cc3cbb53cfc8f87521eb58584597d773108b21e973b91ecf12e43e5ab908f3b94f53923116835db5c246bb408850cf329b6a205b1746567a044189f9fcca6d5891f035195e323262ff5147b897204cb2d3aa6c4cccf4c4659695d25d31a6833d0298bccbb9a87bcd5232ba8da0ab117663a04638bb1acc5361355dbfdae89)
(br 150
(br 103
(k 5 8 0x1123ba469e4dbdc9ca1eb905d448913b9362674f113374666a3de42bb)
(br 138
(k 5 8 0x31c32ac445aec5d87f79a6c4ed760ab134c5e69135c8b8b71a8c712246536b1329b4499ae4d)
(k 7 11 0x3ecbe3daec1045f1ed7648d634f1f6989af1927e45e6221eb1368974c4589b5226ba244a8a68f6bb3292129c536463daec2f89536ac69e45cd78c84fcbeb11762eea68ba7e754d94d177534fd1744c7c908751ccf62868bd35214b848848a9c4aa8cdb3f0ee3985fb29633127287a5e9e4c4b0cfc3ce9e6d1625b8974c4ba91448c7484b114e75262225764fd31799745890653672799b536f7)))
(k 7 11 0x33d05184a78cf3b8cf19f174fd36b10b78599e82a244486a1af353296e4dc9b3cd8f1507b3f8ea44921498f75c890a7f0b0d778c549fc7c8a89129912f75b848a4c4d9231528278889988890ca934894344d36f7638950b7879e63c5ae8926689a3e1e277a4a442458e931ee3de2e9fa6c2962e91869c2e328fa0d634d)))))
(br 140
(br 88
(br 74
(k 5 8 0x3ec1bc8f7e8eb4b49fa2efd39845d1efd52ccc14af3a6852d365b0b14d7e8fd8da0b1f)
(k 7 11 0x8fbac4d5f64d5fe126a5638931fc7da2c8a90fb9a0a8f22a20a8f21a0dd69d03ed1f26a9521408879ff210a590aec52b1e632d2421be2e29e7e45d3f678f32ec9f14e9181acc44fbee833f13e459551bd1f1799bf48f9350fe41926eb6b833e46f341417e469999f355e86791f26c8f52a065a6513f6b8d70c77da0452a7e8bcc65a3ec8f1a69b35d7a47c999ccc707dd66668fcfc4cd1e8fc5dfa89))
(br 144
(k 7 10 0x2dc32af442d26538953fc98a0e8116599bf4bd5d8bd1334edfb65679348599e14abb1314fe16ff968812949529c4996e9dc7c4ed025db3dfa6108342d3363841a3647cd74093d7642c39ccc8392e75c7d2a9d)
(br 74
(k 6 8 0x3ed1d1f6969fa19273538734eccc82863cc49da68f14c65a1f6974163b0b11b4493a14abba994d27655a5e7e4162f1f)
(br 130
(k 6 7 0x2dc448bb67a048a91524c9d38b1c0a28998879976894084fa4c9d176545266563d4c4c44c5776b3788931c8599eb909d44aed0317)
(k 7 13 0xd747c5eb3c3ed3a67cd42ecb9408d778cb49fc5463845b5d1253a3e67845cd4c935e2a5d18e97812f1da8a5f3f45cc25248acd5e22f46b94a3f5d6bb1fa5eb3d021772f5c87da6245e3a4cdfabb1264093623afb262fd52b1d12a317a26a894e879b1e1611ec709f63d4c5ea63358a99f13)))))
(br 92
(br 143
(br 144
(k 6 10 0x4fc4b94afd5344a951a481cd2e4fb3cbb21e9332d3c0bf554893e4b494bf5769b0d34cd763f52707)
(k 7 10 0x35c678f7415136d102650cf4f9af53133136eb678256774b1a70512aeb44826e0a6f20a9f5d8a3226a1a6c4749144a3c40a9e23a8144a5def170a52dc934a888bf44493b4b692126fda7a8c889d65d8fd4752695a5822522878aaa244099506fd2862251799cb451895498ada04ab184934b8ab282415bd3def3f))
(k 7 11 0x9f2128c5d85d25616679dc216fd5052d4a946891ee27d9e33cf7a9851d9c67d2d2f2524bd9e17c9f0bea8995774f17659d2a13ebb42d4697a266a4a45da5494d2c96cbc9da52107112234f96bde7efb0d3858a4a2e90a634d7b846eab4d1217bcb4989351ed3e47af59f13075cbe7e35e42049a6a7fb3a543b9353fcbc9489f99c857604993f3390bf4978f390aed9f07))
(br 74
(br 152
(k 7 10 0x26d635f1e30b2262c48953e173511f7590f47dee23ec7a0913828f7126b164d3448444b1dee3dc8b98e898f8896b8f735c91a9a3eed71fa787f35c246c73ac7d362da892c4309f71f83cb485b0a1ef3f448b731cbba79214a60e42cbb6b84d96e9dac44ed2d5bcfc4492d5d8a587b1e3efd)
(k 7 10 0x58c2c7ea3a8913a49dfa42e3b7311d7ba164755d5dd3c8d9ae29a91d75058595d2baeb7bc4c4fe3a4448dbee670704fcfeb14d8f116ea68754bcb4cb83ab1d3683d55220bb2d14e9d3f4448fb83c6d055d8b15441fe7e8daddae2765b8913a93b4109d1d58e974163b1f))
(k 7 13 0x2267bd566a23e7bd04b1a69b493a0e3ed467b889bde2e3dca9bed1329e6d63cb4a088aa6b41026c8f6b9366aa6ad52d589154b4b589af4a0aba4ceaa4a60e2acbb155a9b1c446ab3f8f9552d43994ac723e9a8ab3994afb0814d56ad751929282948bb9ac9c9493b54d8f1f7bbf489a3e44d1f26689db6a644e2f05)))))))

set_option maxHeartbeats 0 in
theorem group17 : ClosedState 218 (0x1000080428010000000000000000000000, 0x200000000000000000000000007f140021000000000000000000000) :=
(br 68
(br 57
(br 143
(k 6 9 0x28cfb45c93d4c3e8da5ec54eb1fa969d6811468896393a2e58cbf1fb4f545559f89117a769fab524e7ed3d19a9cc4519265b855c9cfa5e84a8da74a4432c05da14649c05fb5d)
(k 7 11 0x3ec5764e45d279f9152ab277d91589ba47e8389ad5d3c8652f47d488a324caaf526628e5e2f47dcfe5217b151f674cfe4f010813e93f16f4d3697a1b52b25176478a5194d63cc833687d91f0119cbb2ac644a8bd0ab4a50bae90b8a9f5224652d2a8405da2be919a91449a04bd5a8910de5fcb4b5464db31))
(br 93
(k 7 12 0x19437c2c5e95a3c4fb353186f20d6e1bc0bcc62992a51194fe9107d9aa2e3d519233172283f9749f5e9e43e87f5ead414719232bf1e55a2db4908a40d74a493e5b9274d06714d3e1454649cd4fa3d440934518f221d7ead9695451906fd)
(br 120
(k 7 11 0x12a6912a51a1c3695a9112a43943808878c84aab5ea15aeb536266b07aa44ba76a3c1365a17fa6a445762aa6a1cdae90fe698d34a44fa7ea4c9efe7d0809060fd3f497689fa1c35a465a45496aab3f2265189128e8749569151564986b531da2555b1109169a8ebb1f)
(br 138
(k 7 10 0x7d22ebf9358cab4194fb01052a2e92f32022f5e6b5099cd5493582ae9241cd4c65356e22ceb263333f8bd21c74a3f1708a1fd0b5ecc49e912628085ba1643c94928b749d0b98ab65a20279a4d6a4e4f326a1fe7279ba4ae8d669a4f013287dbac5188324ca3208a32da1e326d)
(br 39
(br 174
(k 6 11 0x95276a1bdc9aa628ba4e7ba16f50aa4c5227bba415c3fa0e5216398a4616fb042d22519883c9f449a163fa4647010aa3690b1fd2224e91294496a693a4e9a7584f87949b4c4f9fe471f)
(k 7 10 0x52a5a465fa791d63acd64086798ad426aed2f56a2b65a912027da328f83b9f491918912d519988fb465d66d0e9918f54652f11f35ba69a2d45acbe62465312474f0a69ae67438b83a6474f14d36d542456b319a843c94a6ab2fb15a97bd429afb489e70b13eed097d0ddb012eaa6c7e9327))
(k 6 8 0x204aaa309296e5a1563b4b6878c9b4798eab527e9284510e6d808ab466260b61b54743979e4569e61f53e7f))))))
(br 86
(br 82
(k 6 9 0x45c791dc0d7173cd029f089ced6e0c26d2048b9bc7f96e7da1a798c81e67679c943cc3499c65a68b127488fb1b4f21e4e287)
(br 117
(k 7 9 0x3ca44952923292a1e532bb0e23ec95122633f8698ca0c31a1c9ca2e918872324ea0c7f8a8791ea17e328399888d0c9d93130a22d34663e9f13218c5f488714c51930913465e24c4fb13e7fa5b0d0be43c662a8b)
(br 54
(k 7 12 0x28c1e5054e931087230ff270d6514ff15246938ab7d9594164a89ccc558699472389c7d3e28c8987980a2a9f459f4558d30ee45cdf0b49d4634c31adc80a672745a44319e23cca3939010fe38c348fc65178a818cff391419aa3228e17151562dc9e6287)
(k 6 10 0x4e935459f40fe5bcde1a5052d42e629124a07599c04c5c94fa10e918689d10643a463e0794f9174951347d3a7d0b74190143516919183e98499044e6a44e4f6912722a6b551e85d9bc8196a46625f))))
(br 140
(k 7 12 0xe28748c23cca1c46549bac0834fd0e932629f368651ea3b4ca9f75a0490a5a46c79869235e8799dc4985580a1e4f9c4da990e943871918878a841aecf575a74408814b53a1029d0ee6d80843de69323cca21e930be7993e184795da1c228c24ea3ce2a504f9e6611daf10ff47c7ebb49dc34c221d3abb75879a2c47dfabb52844d0e9f43cf30d279a1e73069a1d3f273c4da95)
(br 122
(k 6 8 0x10b1533b4fb270c216e56d33939f5229f16e5d9e623cbb4e9130ff334f91b1e72f49bac4c51e1228f1c879504a088722c92957e9131cd6e09321d7661176499e449a74e2a5)
(br 95
(k 7 10 0x3cce924e39c049393e49e0211d2f4ee4a8146c5e8e212799a7cfa24e399c4488fd267274f9f44f9e69536cc449d3a24c4e9351a9fd220fe85a44ca1cd013891b3ed3344c5dc9c89899a634992c2cfb15101459061b50d0510d4653fba436a55223b477176fb2724ec5f5dd0c5dc2c22e62fd1763b53f273ec8c2ecf312731254438cb01859310f398a55fa11f5d9e7310ed3f50e1cd1e49c04e2a5)
(br 167
(br 128
(k 7 12 0x918a513f132456e2671548da610dfa22c8710e4f1569f939f48a89352873369c438891127a096a6d988438b74e9f44d53a718a89109d28878a7cda7d91904093939b66211f278a8711bc791fa513cd4a3b445841498ed479036524e2d5773114afd919dc909154391522f230ed918878ac9cc612393bb4e228c930873ec55a665)
(k 7 10 0x2ed6efb10282ae31f24e25a36adc1bd16398dafd4a87d9a65ba4455922410da554a6958fcc45d9e64148720841309272dc79887208eed39886d29496a4652b4d2b251464083ea7c990fa9125a488823b9b662116478ee9123e769f6461e68724e5ba449396e49cca8f0da399c45d95d79828a7d6e2629f698bb2629f9a9f62ae9))
(br 59
(br 194
(k 7 10 0x132264fa43480bb5223a4992fc8c3cdf62ecf39292f1e75d3b422a75d20e29d8084cad43e87f32a461b15051c064e929252a867434e925ef325f018a90191876a169512279a645a95382a4e626d0fb98a4a2dc499c61a1b465127479c602a5)
(k 7 13 0xa23dc438fa512aa87dbcc21fa5b893859f6724ed2f398ff24c49c2c48bb64e12286bb43a64f019f9b42f4998083fc3436ba45e9da36a5522176a317c2a9da859b4fb230bb3ce4a34c4e977271132ecfb357492f34c5e8873e93b278084c9b449932b526a3fa461b1503ccfafb9888790f79c2c959285d9c61a0a34d3cc38a1e02a5))
(k 6 11 0x4caac91a2a4c90ea30da52a1e9321a4c8e94352671036a6e61499462449bc54455266d7491548e0234c6192a0c75893529254dd132acda95052a2a7d92821c55d2122ed26a79c561a8f))))))))

set_option maxHeartbeats 0 in
theorem group18 : ClosedState 218 (0x1000080428000000000000000000000000, 0x200000000000000000000000007f140031000000000000000000000) :=
(br 68
(br 86
(br 120
(k 7 11 0x11317c9484aca4de44cc650c42ebaa49ac8aa7f1f226635593342d4352485afcf69115644c8ea2a768a344e3e632267f9391f23ef72469dc4c558df2f6989728e167d1fe8888123f271470b31840a22446a66b24e88c7ce2286630de40bcc3790288c4cfe87)
(br 128
(k 7 10 0xa790f3325e53d464bc790b797ad6ce7d094a44875acc49188cd3c454e23fa1e663cc4feb2a30792d66abf93bec24499a1d6a146a521e324bca326687a0c7c0f28c9869a2a6aed062a2624f2ba8c96b159ac4c26697a79fe2ac91a5e4e7b88ca7c1869a9aaae260b65593caca5c2d87fba906564c6bb439351b469d0443c654743)
(k 7 13 0x11506d40893c7c4390ba9bece32d1d61f6711768143ad41a52a2957e1fc7143c6493a162ed1575927798bb454617b90f28d2f27220d76f77a8bb1eea89fc7badc4b8872dc7f18d768acd4378875d92f0b12527f55ac8a35fc9df63dc6112d2d663158984b94141adc9fa2aab1065a9a42acfe899466328669841aed2a20d7e7b28625e162d49994ca35d51393a1e3e91)))
(br 90
(br 128
(k 7 12 0x9722625e864cca8d0ed2351715292f4094376c9c999d22f49d97899ada9d10ebd8a8b2cc52f768f77ed4c2744ec54ed748f1455ee2949b5f8ed4748e90b769b47faf47ea3a1fe4a8143cfc999337b93313723133acc9d7e899232471d97d240fabd489568980f335d3d1f2f11e35afc4bba45e93b139393f48c7ba5f43157133b91d1153fa749713f48aadf735)
(k 7 11 0x6b1e25dbdcbf3ec2f52287c4c3f953858bb9889ba167d2922ac632ca74b290e3d8b7558f74d92ebd488ab5349ac75e32529a5593a7689b27498922ed099a45da45b88f122f0f3ccda09b5dcc57a0afcc5da913cc3e97a4daee6ae9))
(br 94
(k 7 11 0x1192629f0b713eff8f9ee1514f98426d029d5dba43dd6e1ce26474b396f2d8f90b2fd2f3dc5d95608abb4e9e4939e65b6e32d9281766a379e45d9ef417a85fa269f26aab98a44465062891f3a5362441ae5e898e94ba756e47cff10e4dba48cafc5ba6a3fa33134f92f22b412524565f59030d3515898a7cce5eb705fa269f3693a07d3eca34148cd55701)
(br 82
(k 7 12 0xf311d2a843c653abb29216f333d53a266f5769258ea44328b61447909c2651d2a96d4626a697b84da744dc765e17c1da8e956e240cfc2a8ed3f4caaad242463a1e5fa3ec389ad3b355f87922a979ee47c99cbebe515b8fb1f493a7e978fc2c859a4a6a6b4c55701)
(br 78
(k 7 13 0x7d2644da0424a6d4fd5d5260222a9113701b58912161c66701769254542792e8ac066a3a622ab1ee1fe26494f244d561ac76a275d25c4b522ab748474c21869b4348d3329a3c9494cd571380adc359f61365b9e64a3ddea096bfd0f194c8a1bdc48cff2dd69289a447cff438815fc64439250fb35408635bcbe022dc40a6c4d89b4aabb2d16e2292a790e240881a9c65d2bb)
(k 5 6 0x1e29b1f45fa3a3e826c74194aa7d51aec368fa4c44dc64e90c236c05daab))))))
(br 72
(br 86
(br 63
(k 7 12 0x814961642d2380840bc5ef3110b69892c2d2779893cd45d8a1bdde33f99886a7f3759c5dafe4629221ccca6b4c5fc8e3e7b0ca3b51f4a85dc7e5e185eeeb23e79843c7c8da4676a161ec878fd9d2a3b491c0448e0221ddb1f97a5c798f617b1f0830d26a559ac4ba1e5e3cdee48c4464e9accc9abcd7f1505363f01989d642c8fadc504b598cd62b13)
(br 53
(k 7 11 0x7b2950ebb292f110e80a5c3ad7644cff4be2a2948694180a271525e9738cd4998b5186a21ee523ce2a157154e88718c2b3498aa1a4ccf344e6a7180852cbddb270619c9e24bc97c344bc7dda2273125e02d31e62fc87559150f2a55192f0b)
(k 7 14 0x14a4ba541dd4aa30379e25d6728b2ada61dcab858830de41cfd6ef704badd060711f84b5e96e69204ee20cbf2f8a33182f8e3352dd0b378b742c2507186a3f5928679bdc99906bf3d852a8c4351fbf98c3d863938319ee162543aec2fe72204c226cb72645f9184190ebb758b72ac31a1e2a0fa808958fd6479bdcf69d)))
(br 78
(k 7 11 0x36afc1ed7693c7d130635b8b71d63dad4ee3acf74d9234557e1845b9b45d9eceb4ac941f4c61ec8f5b8e21e4529131ee4644e2ab53b823e470b216938791a66a715f828c56939175dc8c5186d89c55370107726c5a9374d3d81ee4eb50f2b70ee4d8f6bb9192d0b216692b58aba442e722dcc22dca18fa74aecf60ab93976715284faedd6f5)
(br 82
(k 6 9 0x12516e3f4c51d4344a90d25556ed0bf36a728a8ab768bf17e2a8ed534cb0b17e1572776a1a71809ac4047ac2d7e43c8fa5abf38a4c1db5f3b83bc2cca0e4b74a84b5eaed434e2bb)
(br 90
(k 7 10 0x3b5267707793c344343abb4eee9081479763ad2665093a3c7f0cabb868770655dc840cabb90c050d769c4768753d9018a832c54faab202899ee52491a2b0d748ab48c4064689c54808e248dd27b3f91b4c4869d23e9eceb498808997497d172e68dc54eb0ed74cc5769b03890e1da7135c0450cd70d978ed0ba328e226c76a64fe43477498d7019089a8ea4569a7d4b41332380c34266469993332bb5d297)
(k 7 11 0x6d85a4c21a7112791a6cca26c5fc9cfa10176a1a650de26cc642e2a4b9f546bb0fa4b8da243010659dc3432ba5daab07f1adee26d763dc949e44d8f1898bf3f878a8d773123e3adee282518ac34fa1dc7fa6c7f3dc53d3e0a6eb4daed2a44c7f14655bdc25299c853e51aedea4fc4d4d61ccc426d7627cd62ac9f3f9643f89e359ee1dc9b5189b9783f9147ba5e89bd68226aab06d25e16a3789f602bd)))))
(br 76
(br 86
(br 128
(k 5 8 0x1361b9b449e870d2fc3fcfe69936f707f4f93652c4c528b59891f3ec4094b27b08ee2962687)
(k 7 11 0x1b5027fa6c0b6f14d92e48cff8a9fc2fce21c4815a84da33691368ca3f537889b1454093475247293c812b1f544feeb294c2bb1d60be30c7dfe1d68740a7452886aec44cb286c555138830c7c89d244dc950222a9fc95e21365f6a281294a1a2aff98bdc4397e14abf4be864be6218475ac2812322fc875acc443861aeaa6f18f848ea2712325acc61aed))
(br 128
(k 7 10 0xd341a8c5e9311da7106d499dd6a0e99fa62ed559cc09d418e3615d88f093d861a71126775aa1c10b32d841da9f57e4f4f5d874bb5567d126478811563216a7723c408b2204cabf8589d0f2ab1267688f24d3abf1213c87949886d850ebb38a942d4409b67e1feb5988930bebb529210dabf0aa36a8e1616a93454a5898bb2942aa26b516a3ca2753074cc56a77041954795da8e469b)
(br 93
(k 7 11 0x12d25afb20a7892a7dcc428c9d4085fa764226de22952b2525a3297e3f89513127dda4e9c4416623c8bf4e9f64e3b5151153b4a207f98ad4bf234dba42fe861f7610fabf938790f24c46a51286919c476c9ca34dc340f29b3292a1023ca6d1525d4603ca04ca9b0c29521a18479769c54a07924d4a759c53b19)
(k 7 9 0xfa4ea7c0fe770ea9b1c61a1c50f74ad43e91521f31368711f52e0ef0f0879dd264ebcd4a2769514690c648d87522a839dc344fa3ae976aac3a642275027884da8d060fa9d4f87d071499194ea95e6bf))))
(br 116
(k 7 9 0x5d84da5cf72464d89b9286b9ac05468112e4550d1fcbb4d8399019c9769b3cad42029b3d87d2725da6e4626cb74b899a5c4b85d9edfe690da908977a9275f9f425d15809769b3885b9845b8799f5767b1272dcfa2ed37230712469b5d9335ba5d029d)
(k 7 9 0xf5464369d6359290db0144d253e88ca161b602970fa21d763b4ea9ba186d27c9b0fa2867b43cfc1d5372312f76bae3ead2025d88091f5da5c4da0226d772351843c056a0d34f9f4988ed75a1c1b4ea4c5ee3ad7648c7ba27318087976a6d5a81)))))

set_option maxHeartbeats 0 in
theorem group19 : ClosedState 218 (0x1000080420400000000000000000000000, 0x200000000000000000000000007f148021000000000000000000000) :=
(br 72
(br 68
(br 105
(k 7 10 0x2b69af7253070ff5da1625d357bc943c8f7a0bd444c4fd9c43d563fd0c8fa086b5ac040e6b110ea6c4e022b49f10f4b14d21e0226a7f21e0eb14bd762c51385cc45d89749d3e176ad16eab12a9fa992f29a4ac8e2f1f)
(br 90
(k 6 9 0x4798c5f9fc5d8631fa36b707d9a96eab2369b1ee26cb73aa5c3e8ce3185da6c7e0a25d98cab35850cdef721d2f0103f9f4b7558bb0fa939ccbf44d3731)
(br 93
(k 7 11 0x13e8ebec4a89da59eef523b010b18a90b25f5d9acc4289497e82eab49d12a9f9a8452c49f14424e5d9ad7cfe0b69f1313d5627b9bd3623e4b906953dd6f411f620c978f86f3ec2de0f49569590eaacdc42eac64a2dcff10f4b0ea20e7f1bcbab198cb413e410954fd250b24a27453255eb3531841e5e14e965d08b52cbab11ea79a7cfe23e63292ad11650d3393c956e79)
(k 6 13 0x2dc6b0cf21515031c7d2afd1fe8391f4551d9191fa18867988acd6267f4f8f50deb92149aa4b1525d360ad3ca271515a4bbdd6eeb))))
(br 86
(br 93
(k 7 13 0x106b70fa17cf29721e2f99e0fb299e4d210b30a0d02770318f4be0bf0f1e7270c7232d8759849697469418813ac974a85f16e33cc64c8d2830ba9721a33c6b8085d8396e5e0e43d12d2f11c4ca5ca5a0ecf3c9fc67a4e0fe78ca52a3ccd37b9ec5890b5184197c0de6acf31a1c3cc8314ea23c52d1ee176835150d364bcf75b83c96351107290f3869f715404a1a3af716f339a87b12f8ba5da66f)
(k 7 10 0x67a5c67a2a1852f2d06b3691f2166b043c047bc7e7e22b0147ea67f4bbc44b4c25883b92e9b67847cf230bdcb12823c8979a8971ae3e9e56f153fbac1dd2e0c294a5c54de3013584bbdc3c627013f8ab0f14d9dc788f14d9bd62d3))
(br 122
(br 93
(k 7 9 0x8725c90a4e9f09b8b94113717b59bc26e9628c9b7b90f1fc3ca429f4a837a8c5894690a7cfb35236a5851506427badc518b128c58a42832084fc844da868587f93ac467a8aa33e8b743c3d8794ba669f1294f849589fd2b23)
(k 7 10 0xb2cf06b166024b86b1659f4107fa5a6648d3358828e46fd1134f9473522e2832991a269b67bac898873f8d628e16d3083d9e6a21e7f999354cd6220f1309f899621ac9751c8e0246d2354c1472325ecf351633f8588583eac44dace97a8e6b2326a4d51e98c9d9ef10615189d3d81e67249de2a36794b4e5d62ac2046f3ba2ea32dd2ef7))
(br 74
(k 7 10 0xbf41c75c7c3ca668fc9426da611f4db4e0e23e9b75ac4699e23d826e465bd9c7f4bc2c28c2972d40a6dd61a74f1a6a30de3fa6d2ef709714e9e3ac974d86314c4b9d6777d9693ec698d348efe7dc7e0e41c9b12e9f12e790b7758f61d4614bcb64a27c5189fb09dc7592e9b09f9192334e3f078691f0853ba0e75ac4758fd26d2ea30f6184968e52e4cc58aa22d28a7e62bb)
(br 92
(k 6 9 0xdab10ea24a77308771ad2ef704367239c7d361133ba7c8fa6d9e28c92a261626f58e3e9b7bbac5a42b6755186b1fe27418081bd0aa326c0de6b8b8ee977b8369dcab22e10c733ba6d62d3)
(br 62
(br 128
(k 7 10 0x29a0e42c21ac42e9fd361acf70ff214bad407f90ad52e4853e16b2107f22ca267ac467bdd36bb09f5889716290a7ca64c49741d560d64dc8c971254d563073fb4c25da634cee4bd3634c698754d96e8234c9b12f1d5365b2b67fa3a0a69b9ac2de2a3)
(k 7 10 0x454d33dc3f8d35889f17cb2a5d76790588fc8a9d71b4d8f71e7214bad4758eb34d62163352dc9396efb1d71f10726e6a93c5576069a8cee20536eb0bb9396f150ee2d536977bc343ae6a938f12d4519d61613678a8cb56793526ca0b4cb558830c841079bd053e27c6f4dac43ee8278a8d7731))
(k 6 11 0x999fd0f3dc938d62fcfe23d3a5585f9ee7f4dad44f9064d5253dd36bb1ee43b4c494da26c3baec929aca21fabf2da92a6d9ea31d634c45546f7358bf34c939d715136f73f83f546771467ba6d770d)))))))
(br 68
(br 105
(k 7 10 0x2ee62b50c29f11398913495ee43c1852ead8fae44286f21d325586d1e6a58bb98ad53606d929f493c7d3eb112e132f713e55c5cc227ca0bdc91c5c13763a0a33354293509723d679adf489c644d8ab7b89b0fe9f2ae261ee7f43d04da10e9908798a6d6b01)
(br 90
(br 128
(k 7 11 0x25c25cfe5b07f5392f0b0b78a82da9c89a74979ab5c2ae1614e810ab85cc4c62cf3122a3b90bb3d249a9625fcfc35892c2d63533f9312ac9728699a269d42d6e7304ea6b2f5d83fcb67318d133fa1c17639c9c7e1e6f721d2e27ea9aec4b15689c9e629b)
(k 7 8 0x8742c7f0f33f8f3286bb4d8799fc9ba5ac41ef353f96e3dca6c7d3626a631fc6b9e6399534d5769b58ba426d6226cce26c7fba4538fe454939cd36b16b8b145d35879534d45ba5c134fe990417495350d2358a6d7731))
(k 7 13 0x879cd6ee91d25ba044d8fe5b85214329b335b9cc9b286798b73fce76928c040fe4d8fb495ee26e3eb94bbac05b43a04c620b314289f42c43aa67f3084098c40a6c859415bc3cae8ca1965a3c92d429fc5bccc464c64da675310a98903357488713e575533f8515b9840b6a79a8d625c99cd5d243dee851365b85210f2f8c86b1274bed2f728a760226c4dc044b5533f87f4a87d4fa143f9e562bb)))
(br 88
(br 105
(k 7 11 0x7d21c6f043c1d7695172194773e8b90ee7d878770fa1dcdb230214df4d21e9f158087d56a8c4e486a63017f840516ff438116ad9795c1f62af7246bb37880c8c83a4a48e027d08d9f56b0d0fa5a83ec04db313f95345c5d901a99fe3e9b1153f86522cda2026d4385255b1f435d610a29aad36c044363eeb0ad47e029287986c5453d0a505053688fd3cad30cc4fa9f)
(br 93
(br 77
(k 7 10 0x1bc652741fdd6951162f93e3f91b4bd6b3789fa8c75d4dfe750653f9162a6cf3acde812024051f67a0e3d5d63fcb8cd437c16621cc43262eb41d6a7d08b2f87d4f8cf27cee0515196a7d204de20c8b27c28caa5a9dc56cb4ff23)
(k 6 9 0xf52b424f7b3eb3c3294f1dcfa8510e1f4ad3f92d9180be7956c64de9913f749350bf237a848d06f511967ba4ee9d0428f241cff35063ad8ff273ea7c6b8fd266518389f3f4a4882a5a61989fdd695))
(br 81
(br 86
(k 5 8 0x92a3f390ca47e5b2710ecf10e4dc544d8872027d8abc4195361153cc35131063cc7cfeeb)
(k 7 12 0x7fad4f110b3b87d4dba475ae4759947ec64988658687726dd23ad720caf18c99c4d4658c9fa2e50d75a0c5c87a9f5e23d5d69f1d249492d3cca1d26d3b8831f4eb7a8f18cc3c1f66a26d6a7e8b50b54dc9e2a4fc194aa14c91994c74f143263273fa167e9dc7ec64748fa082b59886345d3f8fa6cda49c89865939253c6167ed3c2abd47e83ea3e6d78a6c78c659f01))
(k 6 9 0x4d487882f50f526e4626c79afc99a1e8367ba4951ea26c3cd36cf7492af709b7abac4e9561f54e246e91f46547898a46e906d11675268cb010d2338f70db278087349ceb6b95324727799f536b5))))
(br 92
(k 7 10 0x7f26c569e6f70c27a8974643fa060275856a04a0c04878ff8095a6110a750ad12547d03393fbac568611fb7d37880954809fd02977ba8c8e8a34861e12e61569233a89c90aa30fe9b24215a6f2dcc21ea8698502977b89b1367f0aa308751fd3136a8c5b86f214993588f93c919dc51899909ef533fa5e02d3)
(br 76
(br 128
(k 7 12 0x9393626d272ca8c4f891b3c7f84d96e474d09b268fb155188ca47154b81ccb2a710291a5e7ef1136a087f2b29741e3a928a1a6c99a5e90c64de11951c55077f83e936a3233211d23a6661f43f90a9b519192325190d8646bb17e8e877318a9c96160e6773f87f4dad45684bbdc875d856bdca321cfe25ca32d4d6d3)
(br 93
(k 7 13 0x18c3d92e156d70b34c1e487569fc26856cc6a29b21a3292e33d4633c29d2e4da889fa0d3b192861471f33d314a4569d351086c7dd7434d8f5698650f64d055194855393765456326f24e21a9b75a0e0fb318abfc9895a27cc616174a42978584f9f5a617c90885bd67f4505f56cb4fe484454437f9a4748a790b5e321d68512d37a8ca8ba53723)
(k 6 9 0xad06f56891ab67ef1087a9e7e7b9ea9d1d6788eb8787f232f14193ea30f313ad774ad45a95a0c2ad8a8b52b5eed3)))
(br 64
(br 120
(br 128
(k 6 10 0x25c9d19e07d1a5166d2764624ecfa9a8c1d36d1353a0b7a0ba52f1d10b3e9361ee97539434e93112e1acfa2ec9d1fd37231d29da321169b91b3d4735)
(k 7 12 0x3a5769b041cff1f4c44d8dee91d3195d931136246989de16e910b74c64308eaf54ba9c26c96c1d195dab423f055947215b1f44d192472d1d62d691d9672f53a867ba47599ef50b2ba59f1926226dd28caec989d6ada98cf4bc1e576e93d5519aa8c47e3210aae88bb6c744592b2d748cf0e967c8c9ac3dea9d))
(k 7 10 0x2169727eb714e3e8a1c04209d53626c7f23a87c2d2e49d0b2166743c5f53b9ac059ea30de4b843a5c2a8facf51833c929e505859dc33ea625afb9fc653a48d312621ea32969d491a3b0112e51a1445a7536bb))
(k 6 8 0x184a309d90ad45189516f4130867a8c4aa7c418f530a7642bb09aa8dd213fa6934748d630bd53a1ec1fcfa39a5c246bb7abad2a2ec3ad0ea30fa09f94cfe878fa5d5af1)))))))

set_option maxHeartbeats 0 in
theorem group20 : ClosedState 218 (0x5000080420000000000000000000000000, 0x200000000000000000000000007f148421000000000000000000000) :=
(br 90
(br 64
(br 75
(k 5 8 0xfa3284cc8cef013b41d4fa1da7338a1c3b9fa3fa8c264ca4ec931263ad0ceef7)
(br 81
(k 5 7 0x264b91f45f95a6d1fa69a943b4ee4c962eb132cf)
(k 7 12 0x458f33f86343aec10769aed0e1632f24e69bb51ea507b8cf2fd168f17e43aee4e44c90a6235e93231d43b9235fbb42ee0210ebf76d0c41ce256923479435fd44fe990f3838ad23d922b549242768caa51212fd7652e3b232c256bac54e3e76c1d22a717e3a9e61b4eb20e7f43843bad0706d43a7239b254e3cc75a1c4c4ebaf86d439e67d588ed0ea56d4436a621da5f2e647274c844d2393a659e93)))
(br 69
(br 88
(k 6 11 0xa55b9a6772629b03d1b46ae91d23583dd92511a66224ee63ad1546c324d3314d8bb5f85b89398ca43ac560e7d1321fcbb1767705f5dc9d3671)
(br 72
(k 7 10 0x26c9186f1dd4a5f9ac1e46f4d87b24eed07b93bdc1ca0e4cc555a7f0755b8b71dc69528a545476c1d0ea71d22fcca1ecfa4c51d22a48e7e2965f490f634d0f07bc8d3136f37b89926ceabb0772fcb20bf35a36a7329073e88acbc5f9ee451d689cdc9aa1c988993dc9d5a93)
(k 7 11 0x4dbb435ddb2114a15537010874d9c425c793b41ef293ecc4a209726cfa510499fa7752936569e60207b4555aa726c43a5ce2c90777495a3883b877a8a532117e3b95b010bb328ee569c64e48c7524e7b889cc523808710b3013ce2a7f12393aed3699)))
(br 88
(k 7 12 0x25e7f3dc6bc6cd30fe1da7f8d9435ce1e69ce42ad324d8a1a6c98992933684999ca352c9c1fd260fa7f5183ea4da64f050e03317b8ab18e1e35d46245a6850da5283fdce7e3fda62627f1ac5f09924e026d0d649a964e3ec4bdaeed8d8a5cc4a54a61e679cc2948751848e9283cfc98cbd3623679236989f526bb)
(br 72
(k 7 12 0x26ce956c227314d92ef711e3f52e6b09718d327f1d23dd923f487add4a3dceb34d0ea707498d6e0a27348c97528973d8ad1ccd3438d326c973aaec7483d9d64b9d5ee10f4113625cfe998089712f5f24291bfc48d075d9ee4bcbc1d4fe5bcfc988f65292f27768e93fcbf17e43cfc49d3283cbe2a44c7920e4bd7c91a3a83cfc3fafc838a19fd2f2f1d689c3e5293)
(k 7 11 0x91bb435ddb21156246554d8b726d4b0111e404bb4d92e710e221d4619e76aac38a951e1fcf72721e8e6ed2ed362947b4b901202791d526b90a551869976871fd360dea32951e0a52c8f3014981ae027b9f4751c52ec91ee1aeed908738087550ce21463abb4931fe4995af74d83abdd29082324d7908369cce2ed19256c5428c7f86d649ce7624e261362fcc497a18a8ae49b91c04fe99)))))
(br 93
(br 72
(br 79
(br 131
(k 5 7 0x23efd4d43b97218d2a43c6338d441625f318ea9303f8b99fa6ea22e66af3)
(k 7 13 0x11f46c8fa6f2311f46ea691adcb09ea5b851236933cc1951f758be2e49528c8d37511374d97e4ec8acdd17a49018ecd447e76202a5a4bf43b4828e84dc8d624754ad31d6205363b6361eca59b88ddfc4dcfe2e3f4eb26cbf8f8b7cec3d6a2eb87d0c45676476524c88b851a963b4312aa4a3a4cc8cb60d3909ec4a5ea9716351c5428d49588a347592204850d64dcc67d4cc8c821374b12e8aba4eb27))
(br 74
(k 7 12 0x14653a04082f5318633b97eb123e1dd62b71925b91722f51408a72c4ea3ccd3438a707f3183f98c8234ceab128c1c3f8328a263588635b8ad43bac839460b69b325025b90e971079687325c7fa1da61dd6e54496c7dfaa52a23fdda49c5b9c483cd43cbb43883d3cd455a7b)
(br 69
(k 6 12 0x11d26c991070c69b3eac417d625f840926438b721c1cb48873b93f4bea669843a0e91cfd0fa897c4397e7bbc8798bf151e67b7bab4289531de763b4f7699fa3de4ea5)
(br 64
(k 7 11 0x591f45287ea0ee66521e319fa146ed649623f54a7716e699da2c4b9a8c1c3fafc7590197a3e29c6f1238fa5e5f3185c9932f3b8b290717cea0bf2380a649a921a8cec64bce7e47c7592e6f2fe2e9b0ee54e6a228d31fec625f073ac4c6c629e6f3b3194307b3fc9d3225f0121e4d9239bd45e61d69b0ded38b82f9fd0ead)
(k 7 13 0x8eca47521c9b22e87a6e21e0e8e93645443c827551b2418c98a6c4d97e460fe4fd36650822fe927d8a89b83ac4194be17cde2c56e1d6a30652fcf741a3a83ca45897ef34992723b0f2fcf60be25e5f3dce33549d0ead15a32a9214ced2772f09aa0def0f3882c5070f7e82c94476a1e97ced6ea5)))))
(br 76
(br 79
(k 7 9 0x1fc3cbac3cc3cc8c3c90d375108179887518b90f29b0851e5376191c644ec7fa37535189bdb52d1361d4fb6191c9c4d959202811d64dc8de62767d26c4297c5c992769ec47e4676bacc625c8cbad4743)
(k 7 15 0x2b4f2428e23ad0f29c768973a847c9a76d84acd44ca1954ea32ac644395a51c9c1bc7fa3eeb276cf13f37c8d4629c87242759219897d0a15a6f17cf29b14e12e4da8cea17c1e8ea79569fc8c8794d885539213ac3d9d6854387fa323c95128c1c7b0a2a192d8c919428ad3cbacfe950a58c93649dee0eb19878fe8b))
(br 88
(br 66
(k 6 8 0x1dc1eefd3ea2c3ac871d6f340a4c246511faa53ba8c3b9ae21e0e43cff1fe329fdd695077438bf3e87d43c4b4958cbac822dc930ca812969fcc60e9f)
(br 60
(k 7 10 0x8732a4c3289f9d65f2ba7f2994937a6c518398fa4321ea549837cfc9085f328f32d9ef2f33d367707fcfc7d4d94a7b867a6c753f8a587a2c56e76a18ea3acfa174751c43ac7a17dda6515dbc9f69226c87926465e7791d60e9f)
(k 7 10 0x20422ce241d3e7508729682951460d3ae9fa7d12f247517990e814983ec1c3f4faa5458989f4410758c9fb074f88b1fc5720c43a321f43f9fa699d4a3070fd43a0ea50ff7e8ad1968627c279fe878cbad2a61)))
(br 92
(br 79
(k 6 10 0x1f49510241cfa50d2720efd17e90c652a61081519543ad2a5349bd4ca8cec145d24b9d7431514852a41ba840bb69246535252b19e691d460e79)
(k 7 10 0x7b97e610f69708742a6c4a4873e90a3aa8c10e713092d50519428e9137413ca945f8fd41d191fa875286312e7f0e93b955461fb010ea850cf3b9e41e4be5f82f9e52e19f3f3f94c1d6a33a8759d4f26f4da042049b4283a935768eda0aa281253213c84bc6493126ad1fa69a94c295))
(k 6 9 0x21476a323cc7b15d0a8112a4593b3b84dc8caec844da8e922545b99e8b12128e4628e36879dd067912f7b8713087126cf24753e18479458971cc3b6428392e9b2952ac9)))))
(br 105
(br 88
(br 79
(k 6 8 0x1f4810db31454758eb9c8eb8a898a443ea02389e64e9b2722964e3ac3c90aa58f88d994759c62b190837588a9f480a2ca33689b10f8fa949ca2a4ed398fbacf2ad)
(br 69
(k 6 9 0x1b55d45448cc4504c936a2b731928ac644552722b3b48dfe07d8a9fca349e5e9b0de3dd153e9271e52225a9117b97c5487c8cbe276b722e6f528ff06196bdc7fc55d6ad0954283aab62b07)
(k 7 9 0x7f41d22a706f5690a4650ea31e64650743a4c12d3f8eea623e6f8ba6c29cde41cc6107539be2e464a08a9bae53074286d1361952d568638cbac97a821cc75a1653073fa54246ed41c83d7cfe49d4348c4d931136438fb1551cedfe1ee6d1261b55b2341e1e77)))
(k 7 12 0x1263dd4e122a74a87ba04791078f9da9152adc4a83fa6c454fe9f3c8ed3dc3da027b9f49b29516295460fa610773f8da71137014b8eb49c3d8458eef7758758db531fe77a5877938f407f9ba9d0212f499bc40a9d161ec933b9841db1f8b8ee9748ab4104759852a50483c843aa063e25c9b122ad14a24d5a45d36810ab36842a8c9b24dd64b9ddee1bd1714628e62ad09b192a39889b919234b9de02b9))
(br 117
(br 88
(k 7 13 0x56a2c8f20e9f0411d5ea27cca569554a9151ea8391556d4c27e52b99a89527e867f09f919177b91f83bf494a0e1167956adc506629c8e6105319487f27cff8a85b1fc45c36a7c7b391e64a9cd729b10a569fa1e4653f86b9cd360ff45dda56d638f95345eeb398c87d2b5161847e8fe8506522a793fab4568ca1e485ba8ad8ac653ea3)
(k 7 11 0xa2ed454184fe3dce25449c8934e49e1dd2e2a27f30bdc5b8be287237f91310e651e4fe8fbb4277357f821e6aff45c5522ad1134f84da7e3e27c26e96950f54f937137682d9263f82d9d47f9c88ba04e642a6dee27e7747c3b8814d893139a0a04fef710249a3247c8f9cd364c41853f4107535ca20c3393ca04feed5187747c2329f9db3c47d675191747e96ed1023bbdd2eb9))
(br 126
(k 6 8 0x2470112948b249483b93c9180894a4452bfcfb14a185233b7bae480a324d8ff2827d528b924f0127227cd7191fe48e3e9b36891bd43ca464d9f59eb1)
(k 7 13 0x995f87f922775c89122d5a17e0c9479dd631533cc7270bf4c83cd45390a2649032730a5fcc4409433ba5d7224eae84860264c9ee61f6621cc7d8a9dcf558808e988c33945432c9cdab10873692ec9569fc15c634c95a10e4c9fc989d57233c56c549123e19f5d93a2a399b56220245522b114ab919ead898b92b4b10b12e4a33115a1dc379b562a525e869b))))))

set_option maxHeartbeats 0 in
theorem group21 : ClosedState 218 (0x1000080420000000000000000000000000, 0x200000000000000000000400007f148421000000000000000000000) :=
(br 139
(br 74
(br 93
(br 140
(k 6 9 0x10a8708730a952309f3090aed10a474fd25a7ea952325eed30ae4768510a74da053ac91d622d4a3ac6b429073ad3ab1)
(k 7 13 0x10525eed2161e6863f4d71f44d4d656a9c9703da455b310d74192f438781cc9d966863e885a4662a50ad489ed7e3f4388a4ccdfa29efdbc9ac9b8fd3b6927d29331266505461ec8931d0d3ef51e6445232ce98992f3389362e4634ccbf7e93369c1c4d848a5da625c4ddad11829d62945898f40a225295591ae5fb1f))
(br 105
(k 6 10 0x8fa261644c3252f1f7bae4859da0c2979bc9f89a0e13e790c291079648ed48a5e3ead04f2330f5381dcfa9f428a4a5e4d9bc75a7c2265ae90df071723987b9bd4e4fc7d22b1)
(k 7 12 0x11f1112063e4cd3b465dab90ad8990f7a9d20de1dc9b9892721e615291214f8fbf49b4bae448a3a29592bf136ad51bdc26d221ad1f26d2e2322b89b8f8fd26d2226d2eed0244ea6f4dbdd7244c7aaaafd06f39a6c4653e3d45beaf1947a7562eb)))
(br 64
(br 93
(br 128
(br 161
(k 7 11 0xa31ec7ea5c8e9757ea943d9274ed2e1fab9529dc6b8793d8ed474fd1fa65528795152f4bd3c518a5768b17e89ac852f4ec642d63a27c52d25fa06343d2cf74bd3a8915b48e3e6b91f27e769b26a2d535448f6ad)
(k 7 12 0x4ebcc5e69e9d9af230b6999e67108fa96664ed337695a07190d551f11291b5d3b190a30ed5a93a71aaa6219ea36bc9c5293a21d624cd7e15b3147c379458799e7d51c2c9a9078e89f7689156b4c8f8a7cd420cee42274a57b81aa3e504faa50898f8fa9f5890f23e9713e87a3ea533c23f3325a4f2351bf44c6765449c9da7eceea64eda64c44f9f5e648448946ed3f6469b))
(k 7 13 0x7594382ab43e81bd372d47459d3bb28d7a886b9969e44936fd5c8cf1a6f73ad5b1f0ed3e89f18c9b34c5454990962fd5c89b34d5b07099c7dd61655ca5e19562eb1e849ca3328d718512992e63a0e2991432873b32ac42fd463aca397ae5da08590ae4a18458fac5fa14669dc421d321dc6f4d9e55a0e652c84bf09e45ac426c8758ab4978eb82a253b19))
(br 90
(br 128
(k 7 10 0x2753193a2c3b91210c857b867bf5161da91225a6a703cd4afd7b8992943b49e892fd168f0d732923224cf34c678d71cd12fda58cf34c6797576c2c448cf6bbf6721f44797e6d0caa513a4391385a24769facf93a8c1f66a3cc8f50e3a21c2250e73388651dc448eea38583cc87b89db211e6f70ed44a8dfa97)
(k 6 10 0xd758bb4829f42951e0d776c4c1da65a797e35d391cd131f51889113074bae44e54e10b89a3f3949d46ad))
(br 105
(k 7 11 0x3ccc997a1e8b2da76a024b5d2910898c90f74a02a313949cbe47d573dcde9b2023a442c650153898c666614a7593c3e912678fa7c8090e23eb1262f7404de13137bdd1f4d90147c8fa252eb924e1f44c51958a94c25752711f4f9854626c3ae3e9f3c83b8529bcc2a325e2733185a9d22ad)
(br 117
(k 6 11 0x7d23dfa1ae734dbd41517699672116714ec644f91f23e434d9192268cb2423d92f53dc8c8769134b2732313f3b7ec7d4633ced1da28c2b7e9371f4bae44d8c226d2223f1926d46ad)
(k 7 12 0x11319127678cf158cf3cc0423ced8c89aa67672669fc847a95b3588f43cae99d2e023b491c648952c9dcfe3eb91fa7489b988e94054a404e92767e9f59e106734484d9bc2726f4dcc443e167e82684d9c9bd36a508f30a247490b1d27a954c215512975c86f06b5ccc4cf2240732bced3647616a55f91324e9b5687d1dc3a59e9b28620dea49c52cd602bf10147e7e67ab53af7)))))
(br 79
(br 105
(k 7 12 0x43a429980a32bb08544830dbc9b1da88a263e26d1f09126cdb312468a864923326ba76d3e627d808911153b50a0daed48a9c51c7dd217693a6c98a3eeb0908daed98a9632b11620e2369120be8b3eac62650d138083eac54e11136ac489112a313228ceb44a5e3ead)
(br 93
(br 140
(k 5 7 0xbf0e2c9112b91928e92176a64a99e63ae661d48510b217e9dab112152877164f52250e9d)
(k 7 11 0x1361f5457eae47993646c9abcc7eccd73070a267911449272763ae8afd51849d3535a63517994524f5b0fd4d68b291499aa4eed91882c9c298b1a2bf666274588b1485223d1324bd14eda1bd479841d22ed919333cce20e2b12e45568a76a44897e9319384c5db234d8f526c52d141e4f6eda18f328a5161e514ed489e448eba24e91a49434ce6ab1266a4931939795166aa3192ce89ba289776c84fb01))
(k 7 9 0x4059240522bf07d679120cf7a9f48980a32b114f43e0246501999333b4b1088d26664ee7e898fae464830bb444d9e28c9ac4dda910836788fa8dda975c87ac8c42c4c7a9c428b4f7abf49ca2a9b0e25690a33d1f9cc6562eb)))
(br 86
(k 6 10 0xa51ee4e8f229ce21db19308358f2b534e02c9097359ee35d7646452b4cc22273180a641e6bb3d8c64d84397ebb938a71766f69a444553a2fc890dea55d8a77580db3197a1ea7089a949b989bda6b1)
(br 88
(br 140
(k 5 7 0x404891121c53aeb25e87b4c1c53a1074e94a6baaa62bb)
(k 7 11 0x9b2fc489e6891da799761769b34cfb071068792717967912fd5187113a9b10a226bafd758295fa939ad3126693883afc22b3dfa489f576f5146274e22744e9dab50fabb4d95d0f747aaa9d13398976ed93836a6a79a462fc8941e67550a342a4e4cd775b7e8a2a9c6f1130f69c040fa8f939134d8bf2269b4e8772fc3b60335226274ed80a6d6a08997a1ea70be37a6da6e9))
(k 7 12 0x3246b8ed48a247b9275c535123391329a936d776ba47694a5192329443a454e4b864a8c710a591922fd0fa53b4cee21c9983853851964aec905776a65364c49712e4d9141ec99769c44c89b52a7513011461122450e4cc056abf0f7528872747e936a53d452c65920874e86b52bd47693621d3a0875e4d6fd52c05221925289b136a57693b0124ef5242414d74ec6532bb))))))
(br 144
(br 74
(br 93
(br 131
(k 6 10 0x131c1ac6eb07734c4fdfe353193149c6c4cc8c3e9ae3c851589325cca49f9fe49a361725b92d7ed2da71f11934cb7968b74e89d252b12e5fb33)
(br 143
(k 6 8 0x42e5a7ecc42e53e4653b4d0f796848d35faa527e2754d9da0a7ea5c0a231d3dfa0c76350d361629d3f632eb)
(k 7 10 0x26c7705b4d899274f626eed06576a454a4b4ed10e43de7434bba4938489447925e3650c5ba62294b725e86f7878fd4b47eccc4f8a52c6761a72d4cbb646f516216261a689da86f714e4cc5fd0d4a4bc2e5a2dd4d192970631e9e664bad3b25098ced0f3fe163ac799d63ae86c912ee94e9231fe91ae491973337e83087b2c43da650b3114a7587b0f69d6493b4b5334312e1ed3252ba5db19)))
(br 105
(k 6 9 0x1ee52d4e29dd224ca764adc49ca5061aebac244d64951f30a5dee0eb3f9847949ae426c4e91847ce69b465d652e0e49476c6507458ed4943193e4dc7c83831c1e3f4b24a8fc9d22b1)
(k 7 10 0x9d2e41dabf64864cc464c9e7e1fa61193275287e8c220a813fae52e1e6324e7731922ac7f2716e7b25d3af70ed538614e88ca75921fa8cc7c6489b488f547d2ef75c8399fc9f232ff1daae825d0caed3e5a47cf55c876a5af541c3cce69b98839d352da4a4562eb)))
(br 79
(br 93
(br 62
(k 6 11 0x144758eb21dda3b47f99ac476a644e89397d32e913b251fe29e4c54d9dd0e1e4c497132ed91c047593a32451a4e992e44d9a6432767f9d691a69014c5fb1f11b94a464d5e63f66707)
(k 7 12 0x47cf2b10299fd7291019f19969da79588d34651d3b48c9433a5da794c87aa3a41cf57edc4172b196883ae63a12694a02b97e9fc7a9d2ed489943d5fa2e44d1c68a1c45c9e4fd8c8911c44d10e48949245d26576a94a18b13283d9fe4d0b28f996020cab1264597a91d14e4da65d2850818ca4a2682ca44a7116489326b7a8b7043904ee21d3240c65d214ae90e952c644c92346dd23a54a1ad1b48bd4e29d))
(k 7 12 0x10148afc404f53eac480901529014bae4839253d52226c3e93aae8999f4650fb311c50af510a14b413fc8fa668538c656254443e268fca447eba41e96b11fa278fd30b3c8c91f94a8c47e5249487c651f67a5d72eb053a956e49c80994809c426e3e47e4a809f562d3))
(br 88
(k 7 11 0x7e8eb8ca74464d621662bb0bb7686b23d3a13c5ad5dfa1333169c0420ede6989d5d841d0487bdc20e6b4eaedea1333148c43936fd123769fabb0d626662d32461ae0e9d809c43cc6720c917584d944a541d765243ce9252bde4a2fd073f417f4d89bdc5d992ed9887753c2d52616aa79dc3fa6cdb3116a3fd367ea943f96a26c2ba92775d9a7231fa25299da4489dd7669c1e027d)
(br 90
(k 7 11 0x1ef2513a9984baa34d14d93a75ee1941c43513662bb1318da26d776ba48393f48c267553886993cca990ee6786b1f57608f4cc8ca533e4e918e89acec4eecaa4c8c9189b2fe6313768a7c8c9fa66839235d8a593a45fb01)
(k 7 11 0xf73b5d2a5048bd5ee9d19e24b270594ccc4cf3f546bf1190ed48bd47e9323b4fd48c044d891a329bbb4f23b4d348ba54a0ee41d7e5547d2893248c4d9f593010875f8871f4a24cbd4919062fce26b993190cf5f96e24b1b3cc55603234d876a6681246a694d7688367a66718cba53abb)))))
(br 93
(br 116
(k 5 8 0x534809231d0fa174ed0ca454a2679f52233d5f42ac42e8fa236cf5ecca4048dbb4f2b9)
(br 92
(k 7 11 0x83a542047d3f8f34cd7e1ac7d0a2815195414ca20ee575313d98c3eca66b4a8918ed8dd9d2524e3f6661ae3b011017e9514063afb0fe1fdf707328998aacce52fb29b011e61fe67073ea441be5a2ce6b50dda10f91a930749483c04fa79)
(br 88
(k 7 12 0xa6651c55d21f430895187ad35290954898c45b3e464ec809ea8c944879987ac6d0fa19ac404ee2928ccb4ca202fd4496711443c0519388870a6224c6914abec20249df75f41dfa255db31091a375904a4a24ed9e9191863266518dd9dea454bc8a267c8cafc9e0211241e026321c154cacf92851324812be83a143243d3199e57c9528a46627d)
(k 7 10 0x119214790d683a62928fd11b7ed9dea0cb1d80a445663221c2dc5b9ad1238d9c389f5e241c3c8fa0f23d98d2b250e243c255e3230f228c6ecef510e2254628a715fc05229d1299281f722bf7a92546454d0a3cc054a09a3ec053a5643c6468dd9c148b3254643182898d2276cc52ac9))))
(br 105
(k 6 10 0x898ed4a8a752adc1e4fa2027964ab448893c051536849e029b272aaa6319101368f2ad2385be62ed49487a26324ad95a28d36464c64f013e9314550148c76c6dd2b1)
(br 117
(k 7 9 0x14b4e9da24e66950ed455231311b48d1376a2aad092a0f4b19e53c98d2ddb1327827bb54652c94bb4cf4bae420e4f5c86f1f74f26d079891b19f23267137a844e2aad0f248ece89867d9de2f522a45627194e84495b31129429e2f5089a774f8ac6546b1)
(k 7 11 0x99bec9499e2668549d62f50ed1db330eda7a773f19eaaa6327919271dc892ac9da5293ae61f01119232ed0ca21c439ae63449b42bb25449ea14b35c8d1b319f5621234ccd74aadc3243ba0f4b20f012fef53e86d4aac44cd1651afd3af1))))))

set_option maxHeartbeats 0 in
theorem group22 : ClosedState 218 (0x1300080400800000000000000000000000, 0x200000000000000000000000007f160020000000000000000000000) :=
(br 77
(br 54
(k 7 12 0x1270ab339e647bdc2649fac49d20e9317229ae8a7c8d3f13274cbc8aa3c49c1d021328f1332f2d3150bd274970735abc5587da257a4c89952b1c4e9120932589937964449cc5c91286a34aa11b151da56d7b230f21c56244a744be2a838499cd290e645a36476d35ad4448895a82bae54a5e8768a6b91129d09d4de4a8aa7ebd4094d455232771324532a3)
(br 68
(k 7 9 0x8b49c22c915bbdc2ea1a0f386974fe0b979c349d48aec3b53256cbb11a4cd752a1ee551169d40a8c2a90d1e54a5e88f48ca3246fb4eb1c5b90d3b53217c86c958e06511a41cca8f2166a27539919ad7ab5)
(br 82
(k 5 7 0x1e474a14434aa35ad49511d4349d6485361a554cb1c428fe434ed5198e3a53a81)
(br 131
(k 5 10 0x5d17a2f42459591a74965c89346abc1169d25972244d746aec2ed16378e611a8b2f4aa234d6b5)
(br 138
(k 6 9 0x264358998ead426af45a9768d05964a7427455a2e5ea44964fc5ec8df617a9108bb992335ad51a4304e97a9125891b1c2f5224cad43396e9d7d8af0712449935ad51a5f)
(k 7 10 0x17a6b10a2f48d48abc4c9d23f89da054647497c3522bb091125254cb1c104651c4aa13246a2c4caf4d6b52ae2f5271255a8fefb589551029548a742057221453e1a915798e1e446ae44687f5ea44995a8939f7410b7aa8bd7da4492ba53a5f))))))
(br 69
(br 72
(br 91
(k 5 7 0x274b54542673b5ac1c4e883a9a9d7896a8911a42cb12247ec1)
(k 7 11 0xb50694e95b4d095588fb4e95d4a55a15d56aec2470756abea27f05793a81288ad4499e17a23e3a86c8c2753e49a24cf2a92313ac10a4bee3a4938c9c55917b584eced0215b2f4986b2746513a710be83ab6a24bd0d938712f432b04ad0f72d4b20fc3053e6b388ca56cce6a8d0bda79126789d1ae8d60a8a089479d2b19a840d54579ac4eece8f8e89b91e6f121a7913350af589332324c60a369b0b))
(br 87
(k 6 10 0x499468510e2f546810ed3686d3891511e2fc8c8cc1d020da5ec6460c9cd69917658a5425e5f8a919839133a4c936ab45687f1b451a5f1564849c5490c1dd235d828d)
(k 7 11 0x224479b493bc42dc8dae88f1f84e9c4d6c1035c846792728a8d359c53e26607e9f359c435a04894ead48590209ba34d6b54f8224aab50d6c151825a342f63aa6adc304b244d74498e6349ac4c8b7449541c4899fa2a12c9383a053ad720e235334bccf0818ca6a46c1d763ed150534f90b4cb3d075a8d70b23f0e2329ad8287)))
(br 81
(br 133
(k 7 10 0x94cfca69294667f3b26a4d6761d2af9f9494ec2e440a94ca4e55948d54294899aa4ae993d6c1032515f4d3582754a44a044d54d528ee6d748ae903550ee36ba44ea3c3695a2a91a6b4886d5ecdc369821b4c10d647a2572039369026b08d48d02304ca8f0aa0726b3696740ba54a0d647afe4cec2b5c747491f2514a4ed7d494da2952a5ed35234f)
(br 91
(k 5 6 0xaa7f07752a6e5b0a53052a4a46353512fb0c13b8b92952aab)
(br 147
(k 7 10 0x304cf11d2f5f6558fb11ac133efa4913a7d848a65763ed3f3684caec46aad4a2642ae6b371568ea751229f2167d446097a4fcc15599e19f351573f8e90d3ee5f2514a64923304912953a3a435d5e6e33ca526b3707f7db243a54a48a76b73b)
(br 140
(k 7 9 0x29e3eeaf232b6ab8bba75351f65dc8e9f330816b95635cc17dcfc259152f55e5d957370994e88f46846a3caa17644c74bd1f69d408af3ed5a294469721828d52a7c6095e6d0a58e85295f675688aabd3a812f4d73b)
(br 154
(br 70
(k 7 10 0x53cd72bc295922b522448746b9f62ee9e35cfb2965d9574f998af978d72ec4eaae7e0c16bd6cbb0a5a795eab9bc94aa9f60e6371d3212aa7da74275ee5d8f70daa535b269e24448a74c9ad836dc455abcbba466f3b)
(k 6 10 0x23c36982951721b6768517a928af9d93a8a93b13afb1ae57a2a6b3699e811729283ed3a812e676891024fd490af2ee2f5b1762bd5737a88559ccaf0cf40b5e4a56d3f55c5c97752cde767f))
(k 6 10 0x172811ee992f464c54264d67d9566d33c2acd63b92a26e4e9ad02a514a4e8414ecd79ba244fd3792a42091a79aebb918a79aebb8ba5e21b230a59bc84ada6e97c56768d))))))
(br 85
(br 91
(k 3 5 0x1dd1274bc4c1)
(br 70
(k 6 10 0x91294999323ec855c8839ad22bb13b83a2a184ed0a6e641d15aeabc4d47e18493030ccd373697c4653733a0f3b359211b5254793313aa69b5f6c1)
(k 7 10 0xad0799fd12a510a9f1e6a68715291983a547694a26a915e83f43476915aea3c2454a2660e6b36abc79a5e224990fe918a8359f6711f626e97a2491359fd4ac70a52163a5548f7684cc8e3f232fb10baea3c1da719388f85a326b36b04122799a8618c90708e3f14a49d821b60e6baa85edfc7714b0b748a54bdf69d)))
(br 93
(br 70
(k 7 10 0x67a449093b2c86baa9f64ecf786a945aa4248a7433d224e9373ed0d155435228352893107aa9ae86a0d5e810930a530e649e15aae984ca9509121eba4ec9da04b2484b50a683a44d648df622a52a461a9f)
(br 74
(k 6 8 0x2b421c8f0b13e2b526439c40ee834286ba0c9e27c8710f33517062049997c2b66689a098c4344f409513ed5a7f)
(br 79
(k 6 8 0x13a44d6c44ae43ed3a4387dc74184d67da7522710fb428359f67121d3b1914a242a5338912669099ed727)
(br 64
(k 7 9 0x10d05f33cfead083abc678c66115e48cc35d56a4c42cca3b50b5a82fabcb0a1c85a455a991f61c4454fee93ed5a20c93a1dda127bb9fe1aa505b449261dd0624ce246445c6179a5e8941c49e6690abcc69d)
(k 6 10 0x44a4c569121ad2243526a50fb9a893a692f8a82753543512229ac389654a8713543925122ad4984988cbcd2f439543a5da569c416c9614925ab5223cc79ab5267f528a524c4fc557992797a1d3a77)))))
(k 7 11 0x122c706d8c8a59ab044d519789191ad8226af71fd5f3b077528a5578d7255830b1194dd2710e4666e10f354a64ec70c71b63293abc0b539c951b4b358b711e5b92797b045964e0e618d0f250a65f9a96eb57d8c11829929e9b8aac767ef314a21c9919852abc49d12b53064a8f2de1693))))))

set_option maxHeartbeats 0 in
theorem group23 : ClosedState 218 (0x1200080400800000000000000000000000, 0x200000000000000000000010007f160020000000000000000000000) :=
(br 134
(br 93
(br 72
(k 7 10 0x13550c4fd27ae8d69b09f83a344d94af72527984d97ca4a9e839ac544c94a5a5120cab113eb925536112a5127a4840dfe6ead1792f261458b1294ee830ad3bae40bab1294a243a54fe2941de6e2950741ab483ae51b51)
(k 7 11 0xa514a2253e4aae4a19158ca6494a6a8c8638a0a54fe99123518a5276a0a54feb9a8984254a564929095294c3515c89b93b1ac9c15ebdc8e6e2474f9dd441852a83d0d332112124eb531863a942894a42a54fe2d536b12824f9624c82654a67c9dee4d42f93b5299f27768283372b2a7ced47192922d69f358a8954849d84de4648ccf90ceef6991414ecfe506421ff2351ae6a2121a8c1c505eea8a968681))
(br 90
(k 6 10 0x811154a51a6b22a4a52258bec4696f1b0fe5b85cca6423b51540a8c243274c82b4be17c3f9275f4696f154883ea7d628b1da4a4ed908f708924e362bcd7154883c99489a247ba52fb49d629b)
(br 99
(k 6 9 0x242c90ed91815737a89862a9903dd335130a240fea57b835cec8da4c4bd374ed567f0999c9929b8aa4422aab318930918aaacfeb1)
(k 7 11 0x6d2651d1295c8969fe826129a67c84505f624b3b8a83cd129b112bc9933b9f99e810469854a1564dcdd3f0545068d35cee2a4fd4d26cb9add1291091369510c94593681046a0d7a20c5f45a444c856b243f9469940855a3440a6d22938a8a30a39da0426e6e9da44748ab46a95ee116ad1163fd0464c84296760fe99458994da05da1151ac1ca5123484c622cab3f89f972f34d9b562af))))
(br 140
(br 93
(br 74
(k 6 8 0x78a249094d27f2db39645291d46d827d50c608f12749da9f83278b1063408af1cb06da1f69d15a304fb6d1131da0ccc9191aa190748df751)
(br 86
(k 7 11 0x4753c498a0b1d4a7fa24454e27896448d8e5c9e21f4d72666b8fd4358d240fd4358cd451682147171e4578e29d2aa4dcb92788974863a098666225232dacf858a548c8d24646db541a88af2e24c8af1fa762a81)
(br 70
(k 6 8 0x324308a38ab048a9fe648af4d440c547fc85827106ba8d8289052cec9e7f84fccc7244840db6a2b9)
(br 78
(k 7 12 0x31cc9264484c682d97ec2814c9e25950c2049290831a0546c10b21864220e5c62a5f216a540ba4458c70aa35cccb231e6a4cc48ea267c6c45a666b908a5304cf27c3ed279983bcd6423cd8f23409c44f8418ee5526c3e98d022048d92d40a658e0b248e929a9ad0506127c7da1c8b20caa38879a0e49e868731a066689)
(k 6 8 0x59146813047f9843d060c548a9ac9ca049a8506ba89121735126a8942c749aa3a294b21131da193348423a5540a8d827d)))))
(br 103
(k 6 8 0x24c4086b9548199a2c2a9028314a308814e881264a544a8c4e88d5588329af34754a5c89a8e6ab1aea34484e9b49322c8eaac8d889359161134ecd4799af1540a8cfac1)
(br 138
(k 7 10 0x4eee24da0440ab44f8409f5e656a64c91d2448fa21c4e6767d558749b4730da2acc27d41ac4294586e29d4088d0933889d1e643a4d02ad64840bccc90b898526ad4c826cdad704ee4a9b0821aa0cdae90b3985066b861799f562af09a9028d498f309299b5d3a28c833cc8711b22d46d7448206ce83043a052651b5ca493b9a8ee24ca340bccfac1)
(br 133
(k 7 10 0xa50a53b9fd330da4e5024a8ad1375b11d4b5024aa9512a31433a6a23256226490af6463a4951468152abc13783126ff528f1146670f15292651bccad44b1c276da2bca794fb693c6bbfd2614fb69b55609e7f9f4d7458b91e67d04e69f6d3fcfa9d1e68e8358db1d5ca2546c1)
(k 6 8 0x22cab156c726a5b65ac12462ad4a246a320eab5792728de21f4519ac4ca0a2547d51bec3990e1466b3ea2c4486b3eaad829d)))))
(br 116
(br 93
(br 82
(k 6 10 0x29b359ba4a484730b29a4555a769fc165214e9da711da3b490a4e9d38a7c2168a9fd5a26d2724b0b4e8992bd0724293d0dda81)
(k 7 10 0x2045c89da4a7c4de4e85a64a69da51091a6e7e15b35a789fa5e9b03ca053a244814c97e4a2653535c3891b3fa444c92219d3540abe6f1509156899292b14d8912d448ab66a0a27112d9fa6d3e3b42c430ab5264fcd44e91548dda9b40c1c9aaaa49d35ad94d2048ad7420d5b352ba9a9866e22a9b1229b96a24d5b358391b276a8a6727a185d0ce5a9327d2a2829e21e4f1ae8f140a764a89))
(br 133
(k 7 11 0x17a6145c8ca6bc45284e6369327247a2e2aaf2226b9151c52249ad4918f106b4e9065ca44da2441e5e2489dc8a93a815295b1e28344a8c17e6a4e44ea8c8928aa58d8913ce4343106205e614a8d4887914a2951af31e6419221ed553a1626d08d4ea0412c8d799462350640a955e2c44db5c4548945a456b25)
(br 138
(k 7 11 0x15ac726e4be4aaf14988892a9455c44aea9236a4d220af45cdca51169d4089114612c8b579b6a28d0715a89f246924ec499175b0b11634945ad60e126ad31c235224f926b5048dc55a6ba8e6f3513a1f69d928a315a8b5aadc3885a89d23a4471a488b0e29f08179abe0e27c48839ad497a76af589b46395e15ef34ea064a9b)
(br 118
(k 5 7 0x24613b1748eaa83286518896381c46f839ad6a9f09ca35358b88993a46ad)
(br 123
(k 7 10 0x9d51c9c16e9d9dc94a689f13a91a4836a8c9d928145473b051274c28b9bc8c9393549c4dc8686276a32ae6e15f5d1e60fea33b8a34fd3450de62774349cee242714f8f340a764aa508bad84dcd5274b68648c5185198517279b86b0a52ad3a8313b39136518469ac814ea7c3595628e761ac814dbce4a89)
(k 6 10 0xa52d42ad12c727624ea5a4ca8951a1a8cd628df65588941caa95a6bad5162dd23102a5106244839c88d79a264a9d))))))
(br 146
(br 107
(br 93
(k 6 9 0x4e95a912644693ac112324d5a5190b1f49aa42714e9dc2d67e2b442e46990aa38a74be1327d2349d6088d2fe1fd0b30ab48595a38a759e8109e21d222b53510b4cc8cbe28691ca441891a1c2d8295)
(k 7 11 0x9988dca60e49c7167a7417a9b06d4dac41369136a96939489b0da49d3e1617a40a7456a4cc9093858499366d38ac62aaf085a0e912653a0e24ea44996789d33d4611541d7a36ac48581acdab18a9c536b51352649aa16204fa42d6e9d45846b3d4649c94adc51a3457c2c4693a58915579c4b91f6297574165285a5526c1))
(br 125
(br 93
(k 6 10 0x13f20b4315627e719a97c4d67e4fd43bba1c081aca64b13285693b51095a6ccd2216248ccd4a4744eccd832727e9189fc1c3289d48a265225e91c1c9792289a8a2a9b)
(br 96
(k 6 9 0x9115994aac4884accd3b4f99209549ca448bde868d2664bd153dc559173389833bdcab22e76b70891c4954e89f11a4ea4455cec389334ec75ef27)
(k 7 10 0x15ab111e48d6e2dd562dd264fd1508b5bc8d3691036a063a5693e4c861275152a26d2945b9368948a8c2953a4484451b1511548a9556122f72469dc5536c7094ae433c5216e9d9c89b38ac53e146b95689d1c4ad22433d299a85f33d029317a225ee8aa6d22b5)))
(br 131
(k 7 11 0x11126a23d6e1e66d25537291559ab3c4e8558bd4da74246b69394856d462aaf2768aa521569d4a446a3a29613a8d9daaeaacf9a89345445ccd6ec108f4091b4696e4a49ab3c94c74398d6aa8cf234b73ea7c94a2aad4586d2f449a7d154dad415a953f846d444388b48cd4e22349d0634d93a8b1224d84faaa7c9a91a17d16ad11a1e4b52b3559a89d23536893588acec27c9594a6c536da27d22aacd4fabb)
(k 7 10 0x13b5bce42dd82c91e231c45b04e25c95f2dcafced39bca3c3c51222eb610335415822676d57c4eebe49b0652156912e4205362d5722b522890b79d841d7556c17b860c6c237352672760aac1f4919a91b93a8d9f5514618256a755626c57d5b4d13a24d578db065216c4089f52a6def43))))
(br 92
(br 131
(k 7 9 0x184b1136ed2364d59e1569f76b044f936b51434d9513b6920fe4d97c5891a234ed4dd9c8ed46da23446aea90d0c46e92236daa19c446a6a7d4f9431da8ed44475264d84d5ae7f278551e49141d2450c9bb397550c9b2f891d151da8db502bb)
(k 7 9 0xb516e5aa94cf135679262ac55a7ddac1096cfd124754a16ec94a5499189b102935a91d19eab19e94a4d821371d0fb7d0898e848cd4fa5f11246d44524f259c91d44fe952a21fc87546924d551198939341fc9b1d13e7d2fa0576fb))
(br 86
(br 131
(k 7 9 0xfe116915bca41168da4e5276abc5b91a26a22527293b516b52a2276a89fde2254439167123522bb0878889105ba462a1adda8b5a845933153b55e1166b35cb492f546234308b4bd233511548a357749)
(k 7 10 0x22c3ea866bd345bc54cf13e4488bcd445c9ec61567d296864ecab1228aa2d1e22a8b6bd245b8b724e5276849a45ee24c3e9229aa2eb6146893b54a16a9167d54224813882dd228933e260813892abb3242242ad1663cd46d38855bdc4394abb4aa46aafb))
(k 6 8 0xed24e608c17b88376d54d70af76911234a191d6bd443cbb57707091a4460c75ee2c44494a9130576fb)))))))

set_option maxHeartbeats 0 in
theorem group24 : ClosedState 218 (0x1000080400a00000000000000000000000, 0x200000000000000000000020007f160020000000000000000000000) :=
(br 134
(br 145
(br 72
(k 7 11 0x5124c63a0c63856ac502f30f3409150f7019a851ec6a5a2dfa45c3ed8e5ccfb3bbcea3790a1bcd8e45c58bcd024114a2d51a0bea523480b1c8b28864db47731de649c9b1363f8dec722d332f27e1ee2e2b4eed71e63cc964d5512b8734094a294f645c45cbab127d3622e5d2949f1edfa95)
(br 76
(k 7 12 0x4fc9527c3e8f2c713f4a93f27e955189b63c641865e4abf457a86254a712aa331e3217cff2bdfa0639fa8c28d0a3ca7e9527c8c9fa2356a8b05f3cb1d3627037c9c3e98c9f8de9b5196a28d1f2b4a1aa26bad4fe40433a14a09847dd4444894d050110b51bda8c5785151c84248af51ea218cbefd4a921136b54f898954790fe3ca6d8e41)
(br 88
(k 6 9 0x14920c5568683a520be7f465e6930858ca7c3198e23379104fe1f747204465072142883283292371715ef3014d06ba54662637ea544488b484f222d6a9b)
(k 7 12 0x26cad13ea504198441a08a726cad29602891465248352889112ad2952629d1a28280bcc2fca48d051bca94405213c929429ed2a4c50147d3eb91795282bcc220c842948b41c051a48493c052ac90cf5c8c926a5eea2b9bc8af2b48232430906b9908bc95ae9324576a21fcc2428ed2028cbcc41cecaab9518d729224d1a28cc633d173fae56a81))))
(br 121
(br 64
(k 7 10 0x25f1511b9fd1c8d89b3e9ee27f17808c92d4918acd42c6427bd0c2791b3b853cbd1b8ac6413598a444ed1a3f9dc3bd1c224ff3f8d82d53f3b09bc38893fcfe0e46448a34162919ba867f286838f79fa6e2f51)
(br 74
(k 6 9 0x992c498a249a91990a02790f60be934c9624c4b1b6a145c932119404fe99528468b13fd1e0e41c9944984a387b1f66a25aa57e91727d3691)
(k 7 11 0xb92c47921c52a141515ca8e320f28ea94fe173497ea245c9928d14a29aa57e8a6a951a910a54991a2c480a3aa54482fcc5150f63ea3246d3b3fa94a8a628a8fb2da1d3213f4dea31b26b01252a891b4be4a8d48b1c5a87d20290a3572137154c8b53f519588ab2628aade8dc651246c46df65ca6c4d4a252a35229f)))
(br 125
(k 7 11 0x476d72728f1b045d2e5e51d2f8d8948919ac1c5067f1b1799aa4e1dd22202815a88b7ecbee6930a2265255284e6021dea3634489fd45158d93f1dc813062547780a965ea31328da5e16cf752828ea2954751b08ea56532f4489f27e27e5f4aca41269594d460f43)
(k 7 9 0x13f14324d369f061419268b2422e44ec413fac4439562962e5f5352967691a886394348cd68ef525e2448933e3e23224d1231c7720d0424ca348848a8c93a5cd6a22645891224444ac66b4d26b070ee45b3e8efd))))
(br 99
(br 145
(br 116
(k 6 8 0x2447da4a7c7993eb10799fd22ad10217e9290a74389068089126d02277431da3ea6c2f87d3dc9e920fe91286939f43ea6e4299)
(k 7 10 0x132389f4799493887f4487f937494cc9492ab414731288c92c65216273799494ca540c2a505933a74fa4a8ed1031722e9513a1e49d4089d0fbb0d14e3490ed3f52a3f4ed274fb214c9173cca514a252769394b4325e798ce7358c643ed2728d3213eb1254e61123f2668ea92f345c7ba654a1e64cc748592f38a743ee6a85a4ead488a514a892448107951a653701))
(br 161
(br 68
(k 6 10 0x1e562f323a534fa1e651a954756bc449eb623a81267412c438cc6923cc734a84c99485a4e4da464afb111b883dc7502ae8b52b66ae9)
(br 82
(k 7 9 0x25b0b0fe4990eb110b789355752d3c887234c2c926a92879a54fe24a5f1469585849a74e2910921a493bd5312f893a464afb1368d9658b893a76b1a49992793b0e2c9266823f420616ed0c2c912a22e954c89940bc4f719)
(k 6 11 0x2642c5223b4b1245327d07aa0a5a27d9207f298e67d26a4cbf5f63c632951f6b51194c8ab21ce948ab41153526a4d66f2928e88d45222449f64843a663224446d3eb52a276a65d27b)))
(br 125
(k 7 11 0x5ac52ad7271324090148885a4440a7e37a654a254ad898d8e931f09ba3c6c92831a7499a4a6b2724a2b482246924ccfd12a3096ac67f2fa7e0a53f97d3f8dbcc8c9190bf6d14b0111252916e23cd0b408b3a94aca252a5349d1324e87d9897c96851c2e9a4ea2410ef328e16a5a484ed9c4e97c20291564be3cece92a94203632034f798731566b13a6351a266b33)
(br 121
(k 7 10 0x99a9a7e96497935999ac4d55b3108bbf443c2d4a1318da2ea56489fab445cd6a52a246e6a5953985cc522f509912a5f9889a9f62a14db3d248b94fcc93c6493114d5b4c9ec9ac554a3f46b5542b5e23b91a7d13a5454a40c5c3ea033544c644555a8c848ab66ae9)
(k 7 11 0x49d4a7b23e07d4aa44f627e9507d4c9134d8c93f8080ee2ac7ec6a5298674da8c4d9ea4c489b18529136314af51498aba5262053f10290d8cc924e5287b64bd48c936e951c6c5688d3e96242dda5a52f14aa3788b11494d52212a9f649ec9691b5892d6485f2544ea227148a95ea2630b16b85da4529554c4f697c9c8c898a2a419396785a8e024542455a2371949d327b11b9aa25d333)))))
(br 139
(br 74
(br 145
(k 7 12 0x7e98a3613f3549d8223e7f13334a3e7326a83529270a324a77433dbd41c441a349e1cd5e4d4d73cc545aeed3fc1c98931769551dd331fc29d36a315a919aa4f01131a68814e9330c27f28d5a4fc3e89d186c2a376c645051941eaa8f90747c291ea83a3f63aea36fd)
(br 121
(k 5 8 0xadcc49a8812c94d988b909d9ab0448892a57a94b28a21e6b338384f10e14a7357cce3367)
(br 153
(k 7 11 0x811eb6527c3d5011923c50319b38814463e0c767a19cc0e6f14d63209d8ea06028914d988a32ca83262737a883262738ca949d93126481199162342b94a469fa5d225061db31112ad26ab292d44a04c60a5a4aab1b17246a933125a295da8139c1c8f91120d0e1fc6091f9f9e2531193d6ce121b1ae6a343398519058c93180d6e4e7b)
(k 7 10 0x4656b06b8e5227b1653f87b2a33f8c87a974892a2f71eb3f418b92247ab04c7430a1cd5222b42b52331528b29ed821651f29b3180831224a79619d9373f8ca8c1fc730fe49cf65950614b5139d0c9aa2224298d454a60a8dea50c64ca60f1b))))
(br 64
(br 128
(br 121
(k 6 8 0x13516d9ad6c56e6a26efb5512224a34438a89fc53d15a8a3696137357b9ac32aaa2e6ba42cc9b691508d48cd55b31)
(k 7 11 0x4e9934763e5ae62a3146584f647d4a175120b94c9ec988a3aaa95da465352737928a8cc7c5aa2b315692712f38a944d65e18d46890e631c1d3a0739a8a231c1c154a3be97285a941766a890fe9395e399ed1b3311a093936894eb5d46192a34e45b667072f298ab46b891b58d783a766a2629ac1c4c9ec4d53349cd66ba8ddb23))
(k 7 12 0x2d505244a356cc4455e676899bcd12063a1bc48a93110e6ba8bcd5a1133513598d443f89f99bb573071455c6a253d05518a718c9c912830f15298244a8ec60aa7d2349c99e44ab4305129d23a28c51904679c53a3e88956bc43993e1c4992e59e0929d93d4a14a3ea643c882b93dbb666584b12e5350a34ed5646263510fe50d8b39831ae50e11a4e9647d57ccde719))
(br 69
(k 7 11 0x1195ac7ac6c26aad8389913e3f636c10c1a4a6ead9ec7e8aaac456a44c19ac1dea1823251a41d3a711da649f43dab4898c8ed324908d44e95a6149c1559aa460e264f64c5828d80ccc56c7eb0636304993d84895e7b808609327b8c86089d3f49b588fd4cbd457ac719163988c10d6b1bcc0457ab60f23)
(br 140
(k 5 8 0x12193c8c1e6a54384ca9d0a29c529ad1a2951228c35ab64910e39d9c51cecfb33)
(k 7 11 0xa18ed4d48d27a7e7d07d1e4c64d4fd3d81951b31164445314851a7d39ae4264ada464621d3549e6648c918f71b1fa182fda48b19cc879accc33e669193646d339a8cece50c6b26a3d835cd53152bcc52835bf5224d50a274b94d52146ccea228ca195b4ea3f2326a93cce76f52b657421e6a2496429f519a9ae9624e9d2b6c109941d1a42bb6463f5270aa525219884ec9e93a948935a366701)))))
(br 144
(br 74
(br 145
(k 7 10 0xa8a92546630726293899141799327d4c5fa4a43ceba491625c9e64a4ed4c97c4e9db3ba1bd499aba17c8b122536161063f7ed9cb20f28ea641fd35ae57442bb4a6bf66301286798a3a65fa167b2a65da51c2c93f4d91b09b538f74720d9c5c937311e64c54776d0e9b19)
(br 121
(k 6 8 0x216234fdb39644bdfb310fa98bd43f4a1cb582988a3c6c80cbd43a6c642e48da3967555319a896cce320f594d9e8707)
(k 7 10 0x4c54d1faa5126415199f888bf48d4fb0431898d351a6bbfc4d6d217d353fe5a3fe9a18c18d72730e633a7dfb0703d8a551d9cb2296a38f842bb42469efd9883dcc433a86c16b83129e53e7ea32caa7ccc4fc649eddb438cc2c5351a11673129398ce9f7e9651561faa33d9cdae13b5d2ba28d434c66afd7a81ce8e3bb04608a4d8dff4d052ac4c1399334fbf6331b)))
(br 79
(br 161
(k 6 11 0x1e69fae413427bf4ed1224c9f4a48c61e69138a74be13b239dbd4a0a920c1398f32c54a9d388fd235723b493a667697ca3cecfb1923a30aa27683b6463cd4a714eba447c9b8d9e725)
(k 7 12 0x519260ac8f9c4499073ea34a64dd8c262f53a66e4fe0ef31315c87e994ed7a8fd0ca8d8085c9f63229452c042158252bd4408399251ab91d83f48d416aa590ff415fa7689d99e4f4151b3108d528304de8d3f5231f1324885ccc4a58c8fd839f4a613ac10ff4e94d4ee3f0105c98662235831911a4e892a03714649f0735ccc3a4f54066a405fa1327d1828d8c84d3b4e91fa93bd44ce764cc653b23))
(k 7 10 0x233630af3da4c98951398e949830632989cc74ad6c71b0a72d4a63a567b5880b045351a749af317f9193f48d1ea8c99e9d125b988db3d94b58d84c8ff2398c7488d3ed94b5156539625a8ab24c7498d3b794460f33107514c1155a0922b1265ea132851fa76ad4538f74ca343f4f725e6bb38c1aaa7602304b126499ace59e9a678694ca7632040536ed4cad413681678389a4914ca75d323)))
(br 153
(k 7 12 0x2c429f2349e92a5849c6d23b3ae49f848a344e9c54a678469549d44c949188d8d91b0beb3db57216a7d1e649a744e98c5a92260a364b07182928fd2ae3611b070aa35c8c4e8c17e91b1bb3bd4a19f6a78c1112cf2e48e93afb2d9413c4c151c649392711a8111a91d9cb214b4f0288be91225e65508d79a05f60e69d21c7da048e9fa21d3a891277ea44ad9f6838ff3ed07ac92309f07b3a34d701)
(br 145
(k 7 11 0x49edb310fb51c643ccfae9048db4e233d4d2692b011821725527480b05460f238ba5015a89d04abdd0128d34a79eef31014688dd64e2cf48d248c9d22f34f26e0206b4ec06761c50130480a459f1d2ce29a4eaeeb53396719e3707)
(k 6 10 0x292b595151c9c4642acbe678ab51bec26e3ae9b18b18fbbad34ab4ec7a93b83ca6871b014e025463a4c62b3b2d22056a26d233f8385c9cce94ec7a9f73f0e9a8cde36f3)))))))

set_option maxHeartbeats 0 in
theorem group25 : ClosedState 218 (0x1000080400800000000000000000000000, 0x200000000000000000000020007f160220000000000000000000000) :=
(br 99
(br 121
(br 133
(br 73
(k 5 8 0x9cbd445582908614e5ea2cf3f4de024de264914aa68b1245359c87b16289a96ba44e2b25)
(k 7 13 0xa53d4308915292c15944a654a870ad3d44feb7013fabc9f89d1223107d4e86b46ce4892423bc4c3e8f6af07d4892d456ba9f9768e30443a24b19ea186024fdf6919a8468ad1f53219471489fc4e50e6b0e23ea7430a2a4051378a254aab1314968e9b8d6174529826128e9faab3924b154e83d8f1529157dcec9bc4d12a3))
(br 138
(k 7 9 0x15d86c6c97a46575d35b156fb102989337da1a1b443a46fb0998d9f655c36a28d147989f60fe91868439ac38aac1ce66fb8088910e9111249ad5d3350879985790f338d8a09c6462b4a51fcb19d83051a7f24c5e887568f11554a890ad6481e9f5829d9a8990874ca242f90630ac61b19)
(br 128
(k 6 10 0x9a90f2f14f78c5c186462b5353f49abc62e7b13a3b8f1226771222b54a611e22b448a94c24cd44fe55632139adcbdfaab1479a87f28e464649ccd666fb)
(k 7 10 0xab3ec464f59ace49aa4a2adf67a864a1b511568dc952729030a9ea39a9562ac9a957138683d957254843c4f64d5571713750c9cd6cf72374bdc10da89fc91a67199d84f3f48cce636089306b25d01f53339989196087344d1d562a22264aab10d7e9559cc6d26b1))))
(br 125
(br 81
(br 68
(k 6 11 0x306924d2544fd0d4c8234fb0b27e39c65822563a6714a9f2b4899361544f85a442791318c4f9c84ec648ca6e2a1fa55a94e60bc3f5325b23a7e95b0b15631a764f01)
(k 7 11 0x24a4ac2c4abf418248cee4a4d6264aa343069211ac19288129a4cc9ac9e1691809ac25525406164682548d488fb2327842cfb3b26c3e9361f4a32305980a9485919809193eb067232437a4501122808489370128c8c80a9485a4a8084a9bc779f89527c7a92a9140692c1938e9404a51029b1d22b626929f62a9d))
(br 77
(k 6 9 0x38a4443646995a88ab254a7f0e9296469d048c4e2a244e68928e3fa3e21a99274436624d62a294bd39a262607952c649516a7f2764701)
(br 85
(k 7 9 0x52a8e80c5480a162967255e4f4929a55e4e404e98acd4998ad2461627c29a45634326a14a99066913f9152641c47da4b053a0fe911279a9b49387daeb04abc556207f489171b44c4c7b8453f9d20fe912358206d4aa7c91588489ed1273)
(k 7 10 0x274890710cc87225321827d3a48990f014ead421e2a22539203159a84c9fc9d224389f64626a91192489b48989ab428e31a37352641130b48a0349899314549a8fc398e94062a12b0b4043ea7e928f46e662b4951271ce66aea1a27c2561691a4a3c48c6e46b1))))
(br 133
(br 128
(k 7 10 0xc291359127b0893dcdc304a533c4c788a52249d938989292f51f2791a6c2454a295324944386d579355adb44c8aea64da449951e24e4e55e164911dd6a993da4c27495295926091717a52bc50206598abc8f86598ace92a949b4c86d194288f29d0af9b91726f8393a666b4886b12593a94266477888991cc291036c9d3778a6d12a3)
(k 7 11 0x64982588b10c2a3568ff44ce4568ed64c542254614aed25433a263a12b43112a356bc4608a32c55a24c4692924e6e2364a4aa8d9228629ccc4e4c2304a52553aa31519c8a4a6b39928524bb273c4e29348bd420499295124e8609627d55844bc5360a6870ce8b2468a9154e9129b14aa1a4c5e926254f54e912a348890a4d922c48a94a6708978d0c4e8528c6f144a8d5b13))
(br 137
(br 77
(k 6 9 0x78a4448c544893301080a64da528a521b152487ba951592a4c80a2a64a744c4914d62a0998aa8c1168f9a86d0ff1514a7386c9e0245c52d75e289)
(k 7 11 0x20b2522a609551f53a405122722462af70c7019a87d22480a4e328b08aa44c122c639a87acd5194e9133b16212699091405263de6ab1369214d458c644cc8b4ebd447d3b011394e9e2495ee7d60848bdc48a742fc054a404a3c643054680cd62a0ada4a322448fab686f1097cc50d9ac0512ab))
(k 6 9 0xc1a69fa4a5263a5194a49c8772926b93c7d3a524498938cc162a4a43d5223053a44c7c3d506435fa9c89393ac456d498cc55571b)))))
(br 81
(br 134
(br 123
(k 7 10 0x7f235252dc428818ba6cab12224512989478aa2caea72324913d95d4e5122875757e622659e14ec91365ba462b3b26a5584dcfed62773522e9b89bcc4969a2bf3b8a95750c22e2b4798852d8cb913e58e02991154c49dc04fe30b245585cd34d615480a34c21a49544a464efb)
(k 7 11 0x13b8a9518b89b91bcc1ed4e11735117278093b15a325328b7689389976a2e2b130c924cb9a2e7f40c6c151808215369967cfc0ff23a8d2de62e448a9c5764616c94b264f017d8cf8dbf47991f456363ec27ddb132e6621da992e6422247f2e5022968135c3fc5c4d9032f13216e7b4ec771368b44c4c28ed729c24e810c9fec62644d9fa24e4e892dbee02b5))
(br 94
(br 128
(k 7 11 0x18489a46a08f68515e4d8af26d133ecde42dfe1dd192547d9272d4d6271364c55e5a9047ea4e1d27f51c6b4dbde469911a2bcb93c66a3c63248c248da4c6a3171d33f4d8cf4d49ac56264fd152d5f622e6d17b31917234fcb51ea26a9b67bc616811138f93f7d859093a54a3234553a1517ebcc4566a7ebec3d51a5787b78c2cd64bd1312778c2d9e91)
(br 103
(k 5 8 0xf522a7abc409e929070b44dea91092a061603edee729ac2c9ac6de2e9)
(k 7 12 0xa7274928fb5c88149c53a149c985d2f713a49c817b84ed2551233214c8a72a290bdd721849d489191257ba4453830bedeeb90818596a13a8112579985eee99f8789722e49c93999d45e656a9e626d1d226495789720c30b0f3429fab91e6185237ea644cbc54e494f53c4226f5494c29108149cf1268991e73f0e72330ba5ee7b14e92853bc6322bc89a455b15)))
(br 139
(br 128
(br 133
(k 6 8 0x304264da60abc4ca6c4694923cde08d32b066a91182568c115a1eddaf198a5449d362b4cf48899a4f514ed4a26e36ba45693936cc44e676a557844ae42ca956a81)
(k 7 10 0x13a35d12296d71ccd60f7674a85a9ef4f35c544fe8c91a7b0d64685aa346b8b635d466b4b0924fc276aef111af7a8a6d02f311913681be94d33c8f15da69559cbdd330811da8fabc66762447b91e1fe626d132489ecaea322349d9ab044d87f6ba251713))
(br 137
(k 7 11 0x2042b6899898c4f860a54f68d1da55c640f6951e67d262ad225030b0b28f8489e6f5183193e898c2d5a06f051aeed13176d551211331235194fdf455eba26de22669d9c8612169d488969daa7275922d4f7232f1568609e2f724478ab44eb252a47ccf0c9244639abdd3f3b1323c54e185ee325da3b436bde46244f61ea9d4a4489930b3b58242c9988185bc43c5aeed09156bdd128b)
(k 7 11 0x15a4a4788ad94a9dea3c48b11a9d26ecf102468ad98c55d31b07ba05d24a44aa52a77a89d8cbcc325e220ca74898209164cc4489ec244c2a51e664b052a49c850c9989313d89152abc2b4da244ad5299ef10ed649e6c1409432953f1e645b044ee66f18c8834d441bb48ea62a19e63b46210737277439c85c91541cc43090b437b836a3aa51318a912ad2929d78a05d30b)))
(br 144
(br 74
(k 7 10 0xf32642330b2033148d326d21648a941e4a5498a7c2c3b63216603234c90b49d2329d22fd0f3808851274c9921335d11727919b44c50a649ec93a9626f7113ab89d4a6364ed1b39885c7c29b1385c044ea528f8fd809ce964049d10189c2e4ec1)
(k 6 8 0x67c6c8c8b524ec10c148d9e030b20213247c06460f6264da3b4cb01989012035d1db2760c4c08ccecd72379874a74cf8d8276ba7313b27202b504ecece64050a494b722c3093aab93bde269f))
(k 7 11 0x398101abad5ae2d47ab06766b91bcc9492380849ae56a4ec7307394892cfe77230a57499225523277bbec7a8f18c8f34eece4947aa4e523a460c662a494e94659f1b099bd46791651e6693c04ed6093314ac911a4a94ac107d46833a247d5ba45ef13)))))
(br 87
(br 121
(br 94
(k 7 9 0x9d13f9192c3688d8ac6c8da2a404e99fc2c0ff358b8fd1d29d21a74865809fe7eab1158d9153dcc64c51510191bdc8ac6e2e405152021d30140a7412a7f0da8125972b19fa6c3a51a134611d2f70992455b150612353206956c5d23013f8b91728d1ea90a654e7b)
(br 74
(k 6 8 0x234ab18292a4c4d89326ef6632362331b498b121537671433f56211b353f60285cfc858a517d563c4919ef674dc5c9f87eac43f6ba2c67e5f9485f4ec9dcfd4b80917295ef0d)
(k 7 10 0x2748d2a248962234c2404e914a8aa353b0b20218474a354e272614043dcc28a891236037d1198e91a244f156d44fe7b0e94c53f809237b9018aa6c117b89ae8d08a98e4aa89fcf614e3f9ee7611a45cff158d8f72469fc0464c55370d)))
(br 85
(k 7 10 0x8347ccc58ae7212865cd4390a549f93f419330c3439aaf43f50d9f8d713383a762e45458d0c488b93d495588e94eccd7a05d21ae925506b111586a4d171b2024d57a2c49114a76c0483b5c9aaf62e264435ae60bb44c92122abd435227f18286a4c1c4954190b48ac51713)
(k 7 9 0x4344ed0d4c602bd26a24453b26421326d28f2312276a031586a2c2e5397b89cbdd2214e45bb5922544ea0e8124f311029d9168f0da3dc3603172264289bc6c4192b4312798c4e2e27245a7e83058c9e628ac4ca5a7e2441951f0145c8d7a11e634fc404e9b9a268da2d270b)))
(br 96
(k 7 11 0x11b4712255667270b24947123522f709d2866b39c6c1ae667a8cf6ba260e723263137bbcc3d9ee464264d793c05164644cdeb1b2667688d49e031311a234b108b38a764e1624ec9dee2746b22e369f558428b139c6c10b0b89bdc898cf8c93b0b3137ba7de7210957b8f58d84a9fc9887ea7e02f73d91b01ee6247c9c9dcd626f708da0c7abb6162630142c3b6633389a2d5717)
(br 90
(br 121
(k 6 8 0x2f446a2e1d222b3f92a6d7a2267495f92846c561a734fc6c246028697a33d3e4988521b1527d36f7)
(br 125
(k 7 10 0x14f1b162f728a2444896dee9327e8a89d19e719283dcce0214d91a9c93748429c4749f499dc413a2ac9c633ed6d628b27e2c491cfe36405ee33c4fac53123a98a24e923a8a84ea266a22b3325f239fc0516bd0b11631b3dd3e21d1b0b193867c6d027f058a7e9a28e7f89bdd2658c21d021376321e029914e116464547d29c898984569a9915a8749a444f9232c68980ac5170d)
(k 6 10 0x10d3f9ef010b17683ea1ab18d84356347163317ba7c908589f48998a1a2247f11e86a62f780a2c47880c8e4244d251aee9031a923fa7f2345c057a405270b)))
(k 7 10 0x8cbcc5288392aab8d8f30b14da54fe44c41e3641e26ab45c5c899131d31b5591b79af409b5eba61623e19d2145cfaab044c0448c851650c9111f018ba6e264948f22ab71129188989a2c89aac2470131889558449cc2463a256032313e4d6031345af5f645d250d645dfa4ec932ae6a11b174dc044da4226d438bba5e6f7))))))

set_option maxHeartbeats 0 in
theorem group26 : ClosedState 218 (0x1200080c00200000000000000000000000, 0x200000000000000000000000007f160820000000000000000000000) :=
(br 74
(br 131
(k 7 11 0x25e8671234b70ad5b88da2448c35525f0662dd0619c5f4995127ea1ca44ca2e21b3f50e527126653e87210b124475b4d34c61c51aaf2fe0a34159c15a8b4966b6f99856ca48ea4294dbe8616f292a280c7449706b13a48e90d94d667e48c889632d24644972545592c52386ca49aafe4cc3dd0edeafc868e7f)
(br 146
(k 7 11 0x5bab45b8ad26d5e13651d451d16e13365a8c167e286afa7bac4eac23fe9e244969fe9fc155a7b13524e57976be4cdfe3129b16582d8491a0a0a43898562ad9f83accea1abc28e6685bfe9e97146584ee1fe6540432c2e9ec1)
(br 134
(k 6 10 0x4d48da9b370bd9a8bd9394d2f499918a69de3b3f0a8cfe4693c0448490d768213f91d45274c82b52e44c6c7b12148add7a123512c521a6d1c59e7e25d5e49caccfec329)
(k 7 9 0x5697c2045bbc491569eca68bd9a8a3c465a8911b15e9f9754f4b91b49d134311a2f89715248a2422425cc2adaaae425d514d85d23513493fbec236ba5048d5e897a291729f211364d67e42e9f23a696f2bc4dd3c3b8a1a4677b3cfe3b01))))
(br 86
(br 116
(k 6 9 0x112a908954ccc29a899bc6427e899b95121cbd9ac6c246a2a68bd22d2e56c6f1559f97d1327010f5b2fcd67e4666644421e22a928e9aa066f1514986919a2848aa69a5e8911519f9fd3323)
(k 7 10 0x3b90ea91374fc891ecfe67a04549e233d334550d40dd42474513b158ca1a9293712f255e87114957d2e449fc6f13a25b2548b3ceeb126e5c89d26e2053ab1085ce5029b9863249c2bdd73715eafd0c469112de52a8cfe4b05))
(br 68
(k 7 10 0x3b937414042871d80ad49997a4691b5461aa907d2cebd80825e663faf6324fc9f9fe911274b936b51520fe32216a25b9fe1ab112714d4c9d7378cc1421a499dcbd5890d1dc58a02bd5a92d05ad1e9a43c34bd548592f445a4441a328aa4f334eba47f99e406ba468e94053a1065cc65018e9372e4610fe3dad61a29a7f3b8832e420c66a884120d6f3f0875361aff0ea86b3d52a3)
(br 92
(k 6 10 0x25ca314693d74484b54b9214c8329fd471d1358384c9463f8cc348d24208586a5d622427f519dc0cb07a390d4889321d2d74946a9)
(br 77
(k 7 12 0x43946a920e9906f4e8a90eabd328fab11621054e97a9126483ac4fa13321102b138c940af83c84a34c875a0f211fea35489ba4a410ea3cc64aea527d08daa6ca2a55e7158c3424721288594af92ac52f0117a07e23d461a8083ea1a969462a20445ad440a743a94340af52e4b53548c968bd9aabe0ee9)
(br 62
(k 7 10 0x40642913a448880a0a915eabc3a6023a502991d23a430647218c8e9838c11d3074590524e85ba43ca4cee9d16e20d3a49907232466ce92a657a42c933bac43196e464a24348ac65fe4350118246c659e1fceea3)
(k 7 10 0x1dd3b2113ab10a92764215e9d58860a8c51aa40c63fa5d7ab132c6426f514a4871fea3549351fc5794d48aa421c83ca5264c9c5630d038a76420de9d20432af562205470113f869024c883d1c4fd074c92124275a6c355212354a6458a5d7a1033948c8a97a4090417e7e7741d3ae9)))))))

set_option maxHeartbeats 0 in
theorem group27 : ClosedState 218 (0x1000080c00200000000000000000000000, 0x200000000000000000000020007f160820000000000000000000000) :=
(br 84
(br 145
(br 74
(br 76
(k 6 8 0x8311a7327e4ce5a858cc4d87f4860e2bc7f75d4457827d1dd62bd82750c6499063ace70f038d061e758eb1daf52b67e262ff1da96bd430c1e425f)
(k 7 13 0xf523a76c845d4a2555621135da0c340de1e1c4c13a88f98c9328c8307ad4d063729d6e4b490a1a370a0c6ca2ed58851304a746d3446c57c9c56d0dea20e5897c1b94eb743e6a25af5908a73b4518eb5bd850786ca4a18eb9890f8d94b0a3a5d4420d5f6715a869eaa5c3d1b17))
(br 81
(k 7 10 0xfe1d7552e4caad07f269728908927840a24b515a7a88798d128d11a653fa9c3b5023994e3381d61a510cacf1024c94f173fa6c1fd321331d13240c34ca3d51d1eaed16e3fc34ea45c3293f2bc641fdd62dd130d27e44bd51a8321a195ea534535124da48869da754197277)
(br 116
(k 7 11 0x33d726326440a6a18d4d03fd9e0ecf5c90f10767cd5120eb4d33cee9307f54e9a2667aa257a14532a70289d4fe09d90d9c3a9dd020ef0d4fc1fd634d0a29913f194fe3189f9d4eecf3887f0c63fcfd4e9b1da4e90f8689b2767e2429f9d69a2450f083d9cc20ff8c9ea5fa9c843d4bf3f4c89098d3f1211a931485eb530de7713a3d5074c9857a83)
(k 7 12 0x1e2f50eb2d5370d126b921a0ee9315a86a6d9e0eb4da257a1d7192f47696b0d3ccbc4fd174e8ca13226522658688fa7e87a645eb069d10d32a45ea2746510619e6e3acb538c3438bd536136bd09b9bab61769226e0e1dc94bed070d44ac4329222a7514c94e41c839d5270f3514d854d47869da991fe9d21a7686558a6c7693aa78c89927486926650ca9113a48af41c55e3ca6ca77a97321))))
(br 153
(br 68
(br 139
(k 5 7 0x28c5c9677aa333516297c442b48cbf5462227ed0c4e87e8343a041d719979626f)
(k 7 13 0x25e6328297d9c8b131438ad4c65a3fe9a7ad4c8a99e83907418ff518f55354341c7da0f7514983a332f2a25bba4c633c67c2c74a3246dea43c43cbe0e63b388dbec679d719a9883a5483ba517350932f8a333883ab4f559c9aa3ae91d32f3187320c3a63a5698ce220f670aabed0756a335914983a332f23e4ddfe83ba6822ad672332f2366792d88ba5173f))
(br 86
(k 5 7 0x3c8ca3c52a6312643bac41e6a18c4c4c6b59f97c748e94993f20e74a5e6343946cf)
(br 74
(k 6 9 0xc11d61fea7cb47fbf6626525a4fdd6262a3cb582f52e6a3833116aba7845d3d265cc74a925cef65d2421fa634f3189d3b498a8f2d5349697288c845890e43c9f97d565251b35182444ed41c5ce707)
(k 7 11 0xfb0bd589469b9945e876c5ca99479fd65755894653c88d2642f508b5ea2a07376c460ee910e28cca1832128dea2f48dc55d2a720e439d259c97d4e421f68ccbe7e242eb131909d2650cf97d3c7492d9083543c1d22518878f243cbd1ab9))))
(br 141
(br 81
(k 6 9 0x4bd0f26a86cc478a3e2dd35879ff4d252418f5a4a3b3f21a749192b4863c49fbfd13150ca2251946b043b61a7483a9e24d4495acf)
(br 65
(k 6 10 0x2545eba4768a9cd5518688da2a4425289978731fe8945d0d4abf42c430a22331d219dac589d29798e7e1352ae3286a26a61ea76cd6870f1fa10a4ed454707eaace7438384c9ccb92c7193d58321)
(k 7 10 0x17a4693c46a8e7f10e1828d4abf47497233d1f4be1ab519ea39311831997c847e8e91c4b96788d1eb213f5823c47ed25123f4ad15a48536cf0fb3d52ac12824d5e23d4f11547dad44abf6928931d4c7e95a21c254533baac438953985cca4ba63838b925239a558221cb13a4fd2622993531c3d1343)))
(br 125
(k 6 8 0xf554c859639b91950d4b978a4cc51593cd4419534988abfd464564e24f292533141c3bb3e5f0d22a4c420e2b2d126acca60e1835917e4e4b4ad49d1916a51c365f3f)
(br 133
(k 7 10 0x182f528f191217ecc43ac4ab05ea4d6322dc7494c33a6e62112b11126731d4c5b8b790a4c17c6f1da7f5888fd8cce0def53a44dc7f5899ed6254bd4856e831fa43c418957ea26622e490cc443a5af56088ccd48cc85d743)
(br 143
(k 6 8 0x52c4a5213b8b587749d2e7f7312f445564bc97a0511318872ac63077558c675518774fc83a5e5f49d8c1dcae902639091d4467f43)
(k 7 11 0x272a38ea421471d1269aca6970d26a0ca5397c6412729a5cc44767e4c6420a3a094f1976d0c4bc3bd2d264a490cbec6444ed4a44ac84106ed9f951988bd21e6b6b08323487906953baac4665e909da9498e870729e1d67e11b314665e2c48ccbc4852f299cea611544a3440a2a21c7fadab476a6a21e870ff3740c344d61e3b4fef51635aea20ff6376c654717)))))))
(br 94
(br 145
(br 74
(k 7 11 0x2dc35a6c1d89913ea624ef54062e2367b26e7e7f07723830ac4fe0cd3646848a6d6e8315e1dc8e0fc7b3f8eb4d91a73047602a7448af4c8f541c5112f4115a83cb5621071e93580ac50a264f212e3fac48090f7aa9c19602525eaaf6085126aa69071e84d8fe49a0a5ab1282968d61860ead0f5a9897308f593abd2263)
(br 77
(k 6 9 0x16b0131a440ee93c052215e634c9ac404fa2a7014cc844186380880ad5321d501214a2a4a9d40ba4408fe1d2814e88b8eecf1066f0fb4065e3d6368398d223fc7fa026f1fd6ab1)
(k 7 14 0x18c7b0915aa5c26a52809629920e485ea4842448521e8dc2d19318653fac52e42c33e8b194c88d16485a42f524248616e94ea0c24e8ccbd1b41c228df43319073f842d4380ac480ba56a12e3fac53227ee94ea2420e7958849d2530962970d67f4c8838d7250979797d22ad0993587aa74859538ca66422329d027643538ca6416e6a20c9696a63a990d16a3f907419fa25d2a7)))
(br 153
(br 68
(k 7 10 0x2543a5170b1d25884aac4a7398b1419fc2ace60ab80cbd7541a344047ed24819788d4647ed4c939fa18280bf65f49ac88d3f474a2dfe29c29e032f1ea2ae0295122b28838dd2ab1282968ab4296ae99a98c10235c065e1e42fa0d2a25a8ea833f24e5acd5d2b7)
(br 74
(k 6 9 0x3fcb71fa2c4fe2ad6e5d1fa4696f4f1079a883cd55e5b8353ac4b56248a5c9a9fe5b86e9e2dd3526e609632d13558859488f560d04ba630674bdd6282f5282469958273)
(k 7 12 0xb1083a448ca665e90963011822464226a631fd62f50855893242d3ae902c68af50d7010f52faad22282913a4834b9294047f925a3ac5327d0f52e9199790e287212332f4c8a79029774a9c97897748975885f48833c5f48cbc25cc2e9132565354bac4c6ad)))
(br 161
(br 68
(k 6 11 0x1012d65f491fb190c69fc9c414b58fc2c232a4bf63f1b0ad8e91d0963bd263eeb07bb79635beea41ca8c7dd68d9fc2631717541cd6170f)
(br 117
(k 6 12 0x29e9156c4d48e2c4ba47c42e9f2526a5bcc4c626d4921f3139a5415ea7c2d0f92a3e47e42275821bd3247d62f51024896243c2c66b0b47cc6ad)
(k 7 10 0x16e910ad4893243cbf3111f4856fa388ccc50253c809630f9aa5c809057a901538b13d4fa3d47318d2ac10a4a5cc1928c18c899255fa1654bac49292a2dd06911214150651d054ab05ea4c4a4a7e4d5ea9741dd31b16b11927919306a76f0c72797894d6482a0448cd67efb)))
(br 169
(br 65
(k 6 7 0xb11fe67066414cf6b182b7097a7f25489fafb0ee2c4914d8ff206320cb192729abd5822dd0f262fd1317ea1e411d5131b)
(k 7 10 0x1250a3c654e4ab044c8c9a54a7a4a249a8a4cd443a059e29c956085392b7319e9b98c2c252c133e3612afd1568d19e9b97bec2636b8b9258792597bac98a6e1369be4cce16f370ffa69199fcbdf62173703d7dcbdd6136e916248ab4244ba86a5458922cf14e4ab042d4fd0a721905321315a90458a5e75a4a263663))
(k 7 11 0x818bc7ca3c64a59d2969479a84d6e67b2de4f490be4c9361ecb7538a719c9b4acc43a54e262893052b1b24e8dbec22a45cdc1dea212f5190897304589d4fe26af548cfe362de2c4e99acdd47858b147c5bd1c19eb10c255a566247c37a6b177a826d631786bac9f9159bbec8f9fe26ae9434609fb1997c6ec683)))))
(br 134
(br 145
(br 74
(k 7 10 0x4a56e0f2ed3da447f95a578af938af11724cc2ad3f91ab920e9a929939070512ba6c124af83a5e630c641add225041b9942827f4194443cc71742ac44288d15a2bd1a2bd367913685a89510f70f05f3c9d64e99)
(k 7 12 0x970f274a6c17d22ad0d6122e95684a4f29351ae428841add1210a5a98c5a9d48cb3c83ca52e0b73cca5264fc41c3c51c9c2ba0e7f1f641add222528b99e792d536b11262e5270ff8c96a551fc5aadd464d8ad9225ca8c1fd224dac62e10f5896a9726c5a89b58a8d9e2b4751d229e421fc4185e9b955471922e3a4c60fea33b6a62b4fb3ac9c429d227ea71fd4609aaf3ca6d3281))
(br 117
(k 7 9 0x51ab49090f47d46b923a28e8ee0e0e4755323a9ad2e1e09bb9d063e2c4a5a3a21e629a8cf2a67f9ba8e2e810be3f894d6c909077358e0e4a55325298a6b4b878878993fa8e2e11b4b13f94dcc4089394d8e3e95)
(br 125
(k 7 10 0x4955a9113127f358da4e26c83adc4d912a32d65eb10ad4885acbc754ca2c27f1b52d0e0ea43a44b558867ae6931225ad4e5e0ef3124f3f0c6971ff1551a0411b26c7f58a0ca34b8fd4752727f1b0b7518b748827a65fb2f4488324e0e95)
(k 7 10 0xa726c8b162559dc2265e951da44845a649b6785c932fd12a67848a5d5e464974cbb4c7530fd2bd2a3b44da04954c89b16e4da4454e1e3b5353f9365ba540c697908a9a5e1e22f512c6a9cd5227758a0c5892e878ad9f99e04d67a62992e5fa1eab121e1eddab93b8f52b4970997ea252aa3))))
(br 139
(br 74
(br 145
(k 6 8 0x10f102af49c539c4539025852d4c88dbd507588eb1623ca24489ed5a7f15a0eb14692af588af4ca6c5463e182af2025463ea3a5839906af1ea80c3ece8d)
(k 7 10 0x4fc8930476cc4a1c1c50e6250c87cc51216283204a1cd5830b25e588fe1cea6131185354691f7e93c8f89f85b6354e627f51bac32a5e26af56091d23a811fb112862060335448889dab13f48d26a3b4b97e91a2d6b13f9cc9fa5e2e48d5792d8883fac52f7698e0f33))
(br 69
(k 5 7 0x54c41889306a70b23227642274fa3054e2332f4495b33)
(br 86
(k 6 9 0xa71318291343026e5f31758b19987b085ad60a89a198c26d6323246235d616c48a34b598876aa6eb48e32a3)
(k 7 12 0xa73043e92f538fd3b5534cd235187ea9c48e3e13744949b5bf666a3608a8946ed5889c8e70b4cd231d690841bb5627104d69253883339790b82a253b1919e0af3ec1c2c44690f7ead546071235072f11aa34ea26661324ec84449322349b4ea8c769074eac6470129e20e0e0cb2141419432a250eb54c92f202530fd90a5f4f25e82a2497c654e3b44649e631822a31f75bf43adfa769fd46b9))))
(br 74
(br 145
(k 6 11 0x15d474ed07b26a6b25c4dda479808539db2d988e92e4b183d3426a4b885a87691e53b4d3b6022dc96ac5eb29096bd43c9c686172658587a9d64e144579e53699)
(br 117
(k 6 9 0x15f2bca9d3ca7c9409da7d0e167aa630f13624ec62ac8325263a193526a4ea5b3f99c1c28dfa103439f8650815c9ec9131851b0455ae4ef1f)
(k 7 12 0xfd1fa653d41fb2f28ccaff1722dd3a4d4b7968b97ec1c322fd3b66247ca30c18f9fa76d0c98dccee4c458a5c7eb05ea5953627f4313b6516e2e5fa5d2867e8f6559cc172fd9989a9cc94976866383c6caa8ca3b85cbf4a1d84589dc195327b98898974a1d3c55962634b896995830b)))
(k 6 8 0x52467982264c7531192dd296081ce329d4ca0c7493a195196089b4cc2c3b5323d5074e9072d4c13e89d10e5bb054f33))))))

set_option maxHeartbeats 0 in
theorem group28 : ClosedState 218 (0x1200080c00000000000000000000000000, 0x200000000000000000000000007f160a20000000000000000000000) :=
(br 103
(br 81
(k 7 9 0xeb58c34235830123208d32c65828324e4d4adc9e9e0feb18694f49e020474ea048b24a4553575ac6327d28e99a26419274d6024b4534eb1b4043fa3244d530d58854ac4589031326b015aa24222758989ac34a8c6562ad)
(br 86
(k 4 4 0x82abc89bac489135783ac4d5293)
(k 7 11 0x23489c65011267d112a904cc942360220c898cb04a94f8eb22c4692e48a0d5ebd10b47a1a22442e4aeb3d860a0a7d43490c0516b512e112978681f5d71906d3ae32c124a3ec91bae329704b87d4ec65d6af41ac4798ee3ee9e8c89091958c8c90ccd2e12eb520a90abc44d3e4bbacf611958a5c46b0444c9092f1975abd062269111ac1122468654650740abc4760e9087589aa526b9)))
(br 88
(br 77
(k 7 12 0x16a710e257924208a09fc3bad4e27504b4e2a93ac6493b262bceb0113e4aa2a0fe1fd3eb526a9f902af838812552f2509d28dd651c9487d4fe2a839dca386f449b56a2447d1d6811d69512986915928918fb158c90b749b55eb720e2bc2426525a7541a6ea92529bad61a2248325a2266e750eaaf8c875102435153aabe0212337a740d5d21bcfa484ca6d20e91a528a91585ad64abd)
(br 81
(k 6 11 0x4050d10d359f61259aa4e6b21a9fbef0a7724a759f63045cbee4e54d3c1f4b9a383eb05f675c649394d4b4969d6320ff295c94713efb23227d3f86bad6e89192ad)
(k 7 11 0x1074bae4a7c345cc6423e3244adc49499c642f6663fa1aa97d8b91730d07596a2b19759190ca25e330b09ac1d721fcb98689d304b98cbad5e23286aa56e83083bac3ae0f29648490e24ac95824050d0ca3ce17191f442e4a4b60e8cb04465d64d51983ae55e15a15f378abac3ae0e23d1256ca46091975c156e93)))
(br 128
(br 87
(k 7 11 0x29e8c9926d13531b044e97252d82930609c43ca36961f4b9204468fa609b52607518e3a6520c4696e7d519ec3c9d2305061b49549c2c20e915e8498d6a36088d648c1122bd418c10813589974af51e16f074aa2c4e88d1324e90735c84264f6a36489517d40ba57a9b)
(k 7 12 0x4a94622689459369d089bed062428323289458939951d2268d5c89512a90a2c7d92145a7d6e1197dd1c49c226334d368952263a22444954b74e9590d68924aa6a551a9f08b3194b1d51a8f51b045c92720e7d20e2253ab7458c10ea5853f3fae49a92e235828f1f63f88b47a254622c25d166f043a42559285b4f34b484d69f08d435d222d3a44adc4c9234d48744af536b5))
(br 133
(k 7 11 0x12112aad03fba552bd04ddd31554937758912d4c113726d6ae90bd54983190ad4896a609058c84dad5d37f47826dd2b5305feb71d64e84ab04b94983060a4acdc908b93052a2e5274f3283aa2c950a6cddd7055690549c3ac974aaf499242c94d875ae4c11820eac1a68b74e8831f4b95ec86322748b2f497455d2af)
(br 138
(k 7 12 0x28e32868a34dabca0a4a126af899195451114126aa0dd5138ca4a8151ab42d43eabe1a226af56826d130d0af89936ad54af48699216189c355244ca315e49c34fa26d050710e2911229d4589132527135688b08b54a4c3a92d82a75d20bd3dab45689b74ad47d8a395b6108bafd0626748a6a0c51d574fc4c8ccdd46a944adc28d6e20ab70af4590f33040a74fa27c5069afb1fe4fc6c4e8fa8b44a8e32c1)
(k 7 12 0x8cabc95146ad2f4929124a91951b043e9123acfb498fb51860a3c5ec1c74ab43a57a8945adc44d0726d6e2bcad2f43c59226c829467d20e4da54ad48adc9fa0ec19287d1064dc3489878a7caf51ab41f522575921f627c8f2aaa61a2bc89aa55ab716e518af3892ac11214145bc4d3e4b8b71fd460734aa3a4d49546a7d820ad3dd2ceb1d6955790d0955b91d1835f4fd46fb08941e1aeb54ae52729))))))

set_option maxHeartbeats 0 in
theorem group29 : ClosedState 218 (0x1000080c00000000000000000000000000, 0x200000000000000000000020007f160a20000000000000000000000) :=
(br 81
(br 84
(br 103
(k 7 12 0x2ae7e75bf4204ca1026547875236871d731262246eb1171b538eb89a05130d09ba6c8f75823e6ea6bae321354d9b5d21238cd352d2a226c8794e898bc36a1c1b50e3fcddd70d44ac44591e1fb1b3ad132371944b047990d22686bb63610f1113543a05d6ad)
(br 92
(k 6 9 0x7f9fb1b25e91a7efb10d758930dab71d67553ca429e362830d29ca6a1a87a4dd71f0ab8983b91150512b58d894d448dd0494894c3e6a97c4c9f8773ac7c40a82a6c65d6ed)
(br 96
(k 6 10 0xaaca5151fa1e67dc551a96cfc3c63675c5c998fd3ac7ebee7e8b89fc5496ac49691f7ea9ccb19065226623f487a7e939491b3ac5bd263e951f608132917484eafd12f43e367d9b54e1d490c6e3ef5)
(k 7 13 0x32a9c26c8f869eab108aa054e769e21373fa2f1512a4d626ed75ab41d7293a47d9d6f55386d14e2430d236f576bad2a22a14436ac431a2e9a949571b16afb2be558fd3d652eb0538464c54141bf6364a5d73f2367d9fa46d0f3d53775c3512b7))))
(br 134
(br 90
(k 7 11 0x14119f211920cac97d88989c042c48f0d676ae69e56a7c3262a1315cc6ceb26290c4dda1929a96f13192fb808fb10a3ed12b7589dc49e464b9271fc8d8a94e08b9aa4f15569131353f43ac9d12fb1d71f0aa3f91b93bb5720ea24efb80a256e24e7d2648d9392032789a259e81)
(k 7 11 0xc93282359265192ad76c4c5c9012971522a8b64bcc106c92e4194ad649727b7681fc36c65e6c98a89b67c6c08980c5d7209322652b97da36fd29289883113353f8838c81d9fc9b22a3c93936c65022243e9e56e15a7f13e4490f3bca41e4fe0ef4b44c9c93f1ccef1b5b83692f4d8cbb44495a127517e9238cc7d72eb))
(br 139
(br 92
(k 6 8 0x3ac47dd6b10899a89ad36265754d91c04465d6ad85ac4d1b93bb43f6021b4fd1fa4c4feeb76a543f5e63b4adbccf60b598bb6361927f44c9cc648c92f1133714f517ec7dd681)
(k 7 11 0x49d1915b758ada8cd47887aa6d35465d68111612744c4e0256ad48092a4652914b359170107780a3256c4c7ac6cda3cc4d8b545c062a2c458bd49512a4d6264de2a09a89a04958fab5d6c911393a6a1e7155744d5d69f4695b2b7350f18dccd1f7a844e668b0a7a98758fbae321127b1061194e9133589a2e024cc75c7c89c052ac1))
(br 144
(k 6 8 0x324b72024bb047e95644dd68f1d67d08cc7dd63ad621faf32ae02b91921eccf5a9010fd79a274b20289c9d828b1d67499223eeb4057225c93a75290b73f63675c7c938f325efda5c058295)
(k 7 11 0x12a910eb28906b10d64a4611aca23ad628913a5b8655891e4a8af24689bad5ac91e63ccf64a4f3918ed5a9013cd1b7e858ca457e26ed75ae452c999264a5154ccd76711727799193d6362748a89e93b0a8922b1989b04405821125a9ac53cd63050692bae46494892b636113192b413d828c95b6749626cf)))))
(br 117
(br 84
(br 74
(k 6 9 0x319da94a4c44911484614988f76aac588f541d263c46522c9353b0456b244a46348494c36262167718d562425588b94dcc94a1afb14e9092986c4d26b7)
(br 92
(k 7 12 0x11f2528f9cc2528fd061a93039b3d561dc14d5e2f8ef3f498998e6cf12e41bb48ca4cf32f099a3dda23f4945c5ba448f53876adc754f84f9cc4451a7721e8f5590b11aed26b0f21a4693e3c9d5060ef0f16e879742b4389de830d49c4c194ea23d130f29712e47aad9e5044f9944bc640ca810f332a7c7527a0d4e0ca8c8f2fd23e94c352721)
(br 86
(k 5 8 0xbd1d44fd927911f455928705256f339790b27c40a9c4d5da4fb245e85a8f31531ade268b19293)
(br 134
(k 7 12 0x53957130a7c8c8ca9f17478f332f1b25d1246c9723d5646c7328ef30a74496707a15c6345cdb511d4e3234dac41e42153e655884dc8332ac53616417642262a7a0c2d6629b589954e053a091a2ea96870a74d89717ca73984b246fb41ac4458a0a153e47d571344af4918ed246a790847838ca5135325293588949c47713115fabca4e29ba2626b7)
(br 122
(k 6 10 0x26a38906b11214d48f5884462e466168fa9d0ec11da50c9d24d62b70ca1bd0e0989fd364fd0657535448731367f2ba83c8995621329d0cab1224f2bd)
(k 7 12 0x27d825ba344bd0e54d6233c164cb5d89af48994145c9788744c9b355ec548f91f09367cbd0efd0a9a7e8ba6d3a135215064da9a32ac5922c51f2bc67a3c2c53e891234d4a2448fd3289f984fb47c30c2d0648487458b122526a760876c4c39ac476c845894d90a9c236be44d569fa256f19))))))
(br 94
(br 88
(k 7 10 0x2e495133488e6ab2868d91583a7c5260e7a8d622497a0d9e9705252a9f29dea25c4f90d27d2e8913aa19354fc1c538614f92ef5419fc12a45d133126a4bbd54e11253a2f3126a8bbd50620d5315e87cd5570b23e48c734e95a12a4e9cc31a5dea1b4af0353d5064b52a912d6623ec48c398df47a9ad61a9b)
(br 92
(k 6 8 0x44aac1dc7b67a7c44c4fa0d9e262196267b0ca8385abc1fb21539054bd21678186c2a7c844b60a53e432547e1697)
(br 96
(k 6 10 0x9501d4ca8b4a99eaf13a47d2a089cd662cf11b1f44a7c448458993999442cb7829fa254a1c4e6a899894f928506668fbf412a73a5892d1e0b0b2ddeaa7)
(k 7 11 0x2052357c2c9195a5a89b57b3c4290544cf609ea9c852ea704fa0dea9d1253e88296e5f56844d5a52deaaf2dc3d4fa136af2dd2a75858899e62dcf53089b27ce6954e827cee4d89f7a9f4456264b936ad6784b87d97cbaab12a1fe269f13721b138a91385add1291))))
(br 134
(k 7 9 0x1e6839192326a7d2469b5796a25c18d2e831238a92e9b40ac48980eeed89c555a54c3ca6c39926911074f936b558adc2b54e236ed4a56e24c769dc27a243b51fa5c1d3e09f9ac4d6a4851320e8cac42b519678b144dda8116276a555e13f1f08d76a542568e253239a92320632b11fa8cc852eb9)
(br 144
(k 7 11 0x25e329f04fa75253e84da5c4fc6562c9107286f54653e42d4b28e8599e855781cdfaf513a42c641c439bf5ea2669d216329f232ae899c650a8b0859fa4b10b39c94ca24b333f5ea9553b0429d82122f54e92512358bd43d522589f53e44c4eb2494b044dac52ab71fa232fd5387f15e9313157a0eb14a89698467a9647c4d232754a4e6c114f328cf3b889a4e0e9111991850e5ab183933233438fa5d3eb9)
(br 139
(k 7 10 0x2b42bd368c91b9a84653a830ad489194ea6d02b1079a755a274955889a9368cac53e25e54d629b1069f056bb6268b57b242548ca0d621168f0b17a8b14fa0c3f8a7a0e1695578f526b190af8c9053d882bd43d9e71939a048591989a2c44d113d91f4c485d24e69553b0467913769391850607f0ccf71353885a266541c42d22ab4a91314b899ec2c672464c226713415828322644d22609cd3eb9)
(k 7 10 0x3244654ec10ad6497227452e4b2960a548c91e5b825cab8cccd438385c936632ce13b19998b759e867323260972838d8b94cd15145291068d82763298d5d1ecf91ac4c78609728926719064abcc28aab6be192608b15cc1c558b167ab68f13))))))
(br 87
(br 121
(br 69
(k 7 12 0xad2a4174e9256628a8eb0b11554a9c2652a0fe8174c0452e2a8b88aa030d3c91916b019085392956cc42b61b1589b242a6163f85d3e899933858bd2ae99c86371920a90bd54e29f0b1070109380c1c8594b5a602f54ab0411af599a968585e92154c66361d248af4fa242979d248af50624248974196a280ba536cf)
(br 74
(k 5 6 0xb142c58aac42a0e2c52e9b21642d6217d26b90a39d6161ea7542d26c1)
(br 94
(br 77
(k 6 9 0x48b3c48c8448c144e81bd335112540a759e24a8180ba49789f9182b99f2f45cbdc8e7e19f0d06397c649fc94408da48cc6364041f4ba40c964eb1)
(k 7 11 0x49ca5c4c3192151e325455b1b0ad48c541f5d21d28da5c042423a63a6345d024651309740ba66b0b1622e4b1478b13eaac27f471474e963335582c6b62c49d8cccd158d860d1d4f26a631254c4ca26260d1c60cd41b89d1da063246deb531028dc5e1683))
(k 7 11 0x3d48a97260c2c7b26c8d9150998db3cf6465392ab3f1e48ab25370d08d92790a6d621631b60921046dd289cd4f6cf2c43894528b293f4f6935ca7c329d211b53a04389fe1a1132c63285a0c9090d58a6d922362c5ea83608468eb0b2ac3aa4d72a9))))
(br 85
(k 7 9 0x4aaa41add2b9074a0d7a9d0fa18d2a41c6d418ed1c572b11365c8589f47e9dab931848552b999b3c0cab94a88aadcb954890a2c072b198d4c4cd433d5633522ab75ec2c455191264ea43075490508d8392758c057a4644f9ec185da4d51958927075c85cc9c5cc1c23573192a59f13)
(k 6 12 0x7a8e944cc619432a32a922e42192a912191af4242c95487303a9632739858c9e36635ed4c8d874af45ea5ccfa9a2c33ea6a1c5d370b)))
(br 96
(br 121
(k 7 10 0x162bd2a42e5529317a22b192799e1d490cccfe2a44bcc609f2f8d8f6bd4b827cbc4d6329785ea431967c6c8c91948487679192435f3fccd16a708a90693c64f58d845636832022f6324912a2331b419d4fe19eb91215ca4c27e4abee6646636834b8404cabd242205353d636a711582a25169f)
(k 7 10 0x953d43fd524588ca5c8b53c844654e33d2608ccb54e83588934a9054bc6f1ea5067e9f19e4f8fd25f19a9899c647ea7e3612f2674158a0b199fa5c0c65d9987d13e89898a74a91b16e464ba2dd2b33a988ca9c53c14959fa2d7afb))
(br 90
(br 77
(k 7 11 0x80d4c3fbcc1d292a02733ec2455380c8c202ff7d9471fde73f5ea5c484a91013991d91af6161c45ec054317a2f50d58c8df62a42c64a1124c9ad213a4b180af5e7272629289f4548abce1a4356e2c40e74958c943cd630d0890fa43512b15383692eb192ba57b1b)
(br 85
(k 7 12 0x41c89ba489c34a91621954e1131ae029124eb13eaf4434fa15a63058c34a98dbec9ac2ea613f252b66627ca989b3c24eed89867a5d3e0eaed25e90a26cf54ae43b563399f623687932738983a5da868a5ae44356f13469cc975487991f45626539d24d4b79889a97cb72170f809cc8089f8e68e17c235e685c066a975e879c35010fb98c148da16e921a4c42de629126b015ec4d1689)
(k 6 8 0x10513e2254e4bc67c6cc7531522257b3313a5484057a89538652b53f130975385ca5c6785cb3cca56c9d3e19489080a44fa67a7c49549978ad2263624325404e999a9d16f3)))
(k 7 11 0x908fb26d9e04dc6de6cf86843a9dea13179a6cab1e42ea164cc67c6df68744af44184acc616255077dadc539f612ea5bed0b49893236cf12233c87a26634b19f2155ae4549e609fab552f364812b3f8daa56ef1))))))

set_option maxHeartbeats 0 in
theorem group30 : ClosedState 218 (0x1800080400300000000000000000000000, 0x200000000000000000000000007f960820000000000000000000000) :=
(br 144
(br 79
(br 161
(k 7 12 0xeb09a32a9c4ba7e2649accd01b381fcc23c8eca6cfea2491d63ae3e2470d4745349a8da8a030f21e9f86527e953b8914fcf61749494af51231765a7ea3a65388993cd022a47109ab53c91910d949c45795f4bbf4fa5f1490ee8e51c81ca61a103a393e3a48c93a695147eba75)
(k 6 9 0x4fcbf633cd031517e931a685d53cccb192d3f47d29e664cde63b0e9b194b79a069987fac69327e54696f340c45d4d988fd3eccc9e530b19e73f75a3e9b))
(br 84
(k 7 12 0x10e4b52646dc486849ccd1f9691a8112632887529331564894149d1f1a6114b48ca7877039687fba63aa688150d198694b29aeb46e3e2e2814c54d999d40ea912051a8e88ea04576e620e463ce7f4186d443f51da392d7a8aec8c636a23cd23aed1e1b29)
(br 74
(br 77
(k 5 7 0x1012c44a6ce25ea23ce7e8503197465588eb47cea9107f1347fa34a679)
(k 7 12 0x8e8e996abc1e61a3a5254c66a505010c3511d686a82af04796a1ab1a19fca3899a8e47968af1fd1f2475186c642c48ba94fe1fcaf3fd2e13331a065315e1e4814b8ec40886dcc4b8eece4a607432f830ac44ba8286abd062c4eed30af29857d75828d0ee40494abc34c31d0ebeb1b3857d0c3f91c94c344de369987f2be8691a0cb99dea25ec4d529a1baca3a531b2333348cbefd))
(br 64
(k 6 10 0x972c4331327523e40499c7c4b93633b38ea3f53147ea23b23a474eb3f1a64692d25a545018e8d6864cdd22345f0beaf3ec0ca78a1d063e103b2c644d96343a38f32cb23474aea461d8f39fd06a30d)
(k 7 9 0x14b5ec20e46fd23e3ce8f19236758a5c3d3f7988391d44588ab26cb13aa3e475712c41fe4741a8875d1c2f9d69794d0c2c5263acb52c52e4342e9267f5291d25297a9f0d4d851cfe7d0ff432a294c351b03)))))
(br 74
(br 134
(br 168
(k 7 11 0x262a9117409e45890285040a6c7a4d5293c96752e8291131a18ab498634747ea1d061fa9f3067f3fdf62629ad9d4b759254a60626f032534322e3bd2da6610e9419d681ceca3ac6216d213e890894f9e57b10b694894d123477e89f0b6a69de1f23)
(k 7 12 0x1123a8e6499fc1d4fe4da449694d21632b11d679848a7e473108c984184b1c69d4fe26ca94887f2a61f4111734e5a488913ac216334d525621a6912462467769c3e831f2822c491ba941244a916943e823ae6343aebb434cc287861988549ec64a1c26e869a9fa9f48830cc464a465e324488d330cb56329))
(br 129
(k 7 12 0x24a96bec091439d418d2e7912d15d227f10e3f8758896418c53578fe444be7da18929927f252a8a1df72f09106a7d8fa7f8e8b5a1c4d922c9929412a2a3c74c7a8f29a2864a45190d4245413f90e592c64b90efb96d9c3c875968a3d1451e823b6a3358d87f5ce46e9)
(br 139
(k 7 10 0x4b41dd5126675a19231ccd32464b5a69b8fd2c4b8631cd5e20cd33f87321c7f2c84ed2f433e84b90b3334e3e15cd33ce632f1433f84fa45363b476d344bb250615f433acf311f3fc8c25caf7e8a5404fed315e4f91f2bd07331d821ebe7f11d311a63d4fd91c7d1367)
(k 7 13 0x1d4a195647519439144be8aa6a5a8e94ca6a3a3a443bee5a612824b68674bb494874cfd561cc8346844aa2a51da4fca67b22260a34fe2970f2a2e93b8fb122ed4a551232614389d92639ada1fa5f76a531b3ac56e9ab6c8c7da960c65f25253b3ccc1227d3193646bcd3f35))))
(br 84
(br 116
(k 7 11 0x1e617c760ab673ba4c91a7e1e21c4f9c56b4111b48c3a90e8da46ada28ed48e5b030e623671205da16a712627528e76a053e47d514d846dda86a9ab50ea76cb5233f0c21234ccbf417684896b1b48ea335)
(k 7 12 0x27c7f15e53282123a0c34a0cd61e770fe205113a85ac8e769b13545c86a771da8849c354376a664ce3e8715e08d8b99418d1a893f82ad227f2ce076af819312be7e932f84498c4ecc68d1cd4e05f49902af19c24e067f4d88d1faa0c34ee0fe5d2342bd063ba4c1754a2bd261fd029b3c84f1849b22e9aa9c5f4c440dda2b652b3a625947c46666545199fa06fb02f875c6a4481ad50fa0c350f2f))
(br 79
(br 116
(k 5 7 0x2475113f4ee362d647430fe91a5b03080bce3a194b52bf4705f76aa3038d8b55b64735)
(k 7 13 0x769f74326b3311a0e3412044f9abcca18f39a93b0fea1c3453eb6245e62030fa1cd4ee50d232873512376c3536791da3b47da492d3f5023ec7d819472473125a7ebec04f8da44eb2fa768791b48c3889129ccece14e967d9a83a8499c4a09de1e758ff7e98426ca197dd6879e414d361ccbe25a9b3a8fd3ea461ab1))
(br 64
(br 139
(k 7 11 0xeb4347c7726c3b87f3ad36790af4192e13580ccc39bcd4e1fa9733c75a1467a4469a067f4d89121a57a5c434fe9b3c88326c998ec608a75aa250f2f10e27e834891f1a679c34545fb434b8ed07f769233147c48c3536b1)
(br 129
(k 7 11 0xd31fcc248ab44b906af0fb4352e122972f8855789d94cfe9b0af489263acaf4b85f2bc4ecba869fd36790852d4e250cfe699368704399f2d7d8913e8eb2461ab128217c75968a0c349dcd636136a797cb69fe46e9)
(k 6 11 0x769dc76a6c50d3576a1c1e74719eed9889143e8226ab2dc476d04f234d0f2f0794d6e21fd0fa0ba42b74187831a5dd67e92d50522b10a53b9374d8634fc8f9dc9b4388510b1907f0eeea429e56351)))
(k 7 10 0x34c34d565114a49d04910ed87a3e872823c8a0c3c9179cbc3fa6a47da63b4754d83fcd51f0933fc8ea20eb7148ba41793cc6f1a24c971a6792161e215fa2147548ac44d83ac468624c791d631cd488982444913c90e8d3e84690e918683f9227d1363090a2152d48c3562544a8a8aaebb43f89d9fe6b1b25e3fc8c9da2276cb5d303))))))

set_option maxHeartbeats 0 in
theorem group31 : ClosedState 218 (0x1000080400300000000000000000000000, 0x200000000000000000000080007f960820000000000000000000000) :=
(br 125
(br 84
(br 47
(k 6 10 0x91d2448a0c4468697ccc2674f2ecd41124cc9a81b08cfa7a330310e185d25465e19e60c14256932f81c741953197bf428e8ecdd277b85acc4c692948d065f0d)
(br 58
(k 6 10 0x444a2b04910eb3d50599906ad2d697927a0a461fca341943414e94be672d04488e4dcb51d4f8cf09146bacfe33d0f03091449297599e1ff4920e622251b4649199f1d11275a0e830d)
(k 7 11 0x7f1bc8108121eca4d1221053294d024190e6109f52d4614e989765e1033125f4186a2433c67a94224c682a04fe3a50d4f8cf0cfa0c34de224cf43846a7c8313f8292f67860a36527f0cf20a899f9bc10699cb67e5054a67a1c3b67081235e64d4106879aab441a0691c7428d3e7fa622acf39fa470d4487aa069aa3494c35d63dce91128725e5323a86a6d9f51)))
(br 129
(br 79
(k 6 11 0x24f2d1471d11a102c19394c438759390d24b2d58848c559cc9c8d7b8a1a34499032782a241d64e4343acb56274d3cafa9e2ea3cc352d5888d82c6482887529d646e469b)
(k 7 10 0xe21c64b2f13226e0a5f04d97e7e25c2fcfe5e8725e3192625eeb17d0643b3c9b905259379388cc142264b2f758eb04ccbdd725358759d50125f514d83ca0a5293414d365d2f9fc4a5362789b2f84b93c4d97d0e14a5a55d44cdc445d67512958a022948ca2523a0d9c828ea4c89194a025297c4393f449292664648d2915b2f75d44fe95))
(br 134
(br 79
(k 6 9 0xcf2864ca2419e994dc9444c745053526aa5cfea233cf54668f1b0a5b191da18499fe8951c9c4da323f9d67e88d9e6894891925ceb11d46252910f228d222b15148d2448a656323)
(k 7 11 0x9ba46632363ce46246ff14148d3279cfd47671274fcde7f8ad16a893fd2c93bdc27889b88a09053253c9fa6de624e334944da4e5f809251d43f5124d97dee1376d0ff4167cbc9289e7f89b1564098cbe3f431a450e46d2706344cdc4dd46ff0be2255d46ecf2f13224767574a8a169a59d2f94cfcfe95))
(k 6 10 0x91a6d191d22248cb3e362264e1371b49c575f2ca156a68e967c6d27a3833d22fda8d249c94a4b91b67a471d0beaa34f518a70d629d3e961ac94a5c9312258c6c1fa914abcc4b94a44a8ecf33))))
(br 143
(br 134
(br 145
(k 7 11 0x9f15b33a867708ec04ce9b10f3ac4a512fd3d94f50c3f8894f95a6b0ce9ba5a541369943cb5a0883264ffa8ba47594b7e869a55193a434cd6748ae86b103ad2c7ea0536548751ea9f1125683a955368112930937a0aa4fe11256d4441aa4fd2c6228754ca6d2a155759633f1fb515d632a32a67e95250cfd3b8fd678a0a55332f)
(br 117
(k 7 10 0x1dc4fc229de768307b9484096d3fd2a670fd0819dc66427b41d8c7e95226d2a2433b8c87f2a49da04418939484507b40dd67677b992929c0ee2b7e8fe1bd528326ec6a30f7484ee2c521a38b129a17eab219487f2a425d56526967b9dc26d325246b51a7c9098e8343)
(k 7 11 0x28747324a50a53269a6784a8b12d48d3bd365efd1524a84094a294c92052f5310653853a052e6315694a76244fd4b9deb62949125c4893653aa416b41286971ed261ed9277a684d89b7ea0497c6d9ed3)))
(br 139
(k 7 10 0xfd1199094f331334695a1a6cf48dfa56d3f8ea046994b34e3a0fe85dacc91297ec8d0629489464ad34c4a5fb23359232464cced369524699828eb6a726c91a0a90a0d52324a513eb1bac404d73313241c8d2af5)
(k 7 12 0x28ea707a7ba0c82ccc2d6928e9231ea7b5391d4d91d0f6ad41ba43f4ca8c9d24b4fd7a8e9464519a6609d6f5358970f64b9d6ab29a489fa4b4fd4b982a30c2a53b8992941ba5ceb4d899cb44a5d64a65a29453a8eeb46bd5521faf502fa76fd57686eb1ea29f4d11af535ccd3f21)))
(br 83
(br 134
(br 64
(k 7 11 0x50e1f2126e4861e8ba8c14a44d0e1ed30ba4644c592a8a8f4323a92d6e1ef31faa38a0ba4a376c6c2163253cad143a5a6dd243c54936ed0512d5122d55a7f1219fc654723051d6dda25c89698a4d1d011ee9714ba394b80cc44b9122948925e8f5b79851922ed2422268280bcc518d63aa66472f)
(k 7 13 0x46c91ba47589717e474f0e928e461448ebb6373f11d79a4615138a5c9122456a3456a1e861e6f71fa3fa8eb70f043a44892942e8f7a1a5de62948d91cbc4863643ca51d335799190914dba6469f23628c236630f28f1b3d8f328f1b4492928c7fc85d60914fba444a8e46a9))
(k 7 10 0x2ba8cd32332312357bcd2f07b9094697cdc516d2919231748ec86a24be762b61f4314f90891a9f21358f707d245e6a78c10fa5fa1c86022474309b3d6365451d91cd5d29f090d3e1e3cd338b84451276cde36918ad1364ecbe2365f4fc8c4f9edd2a9))
(br 77
(br 161
(br 134
(br 79
(k 6 9 0x8196f488919f8f74fc99b49fa89282749212d63aa5296245d27e96a90c8c2c44aca55516290d1e46eb)
(k 7 11 0x59c083528fe462d6367715b529d70309791858a323addb2337d3c25d2248dd245d29102992d4fe0a32c5235b46448aa41d5228137cfc468ea114b55290e24a2296a774b89fc0c4c8eb233f9011d452bcc928f3224ea81112224eaa93784069a4cc8c7b864a44b59fbcc7987ba052e9fc0cbf2f2362d27e9299098e460de814b831c8dd6af))
(k 7 9 0x13f2bc51cfd3f8eb25d5f2112a4487f5290ea909148e6a224a58b8a50eaeb90a7c266465292e2bc57cec358af9da062e2243b51da0a960645c52c0c52e6a90c8d3f011233aaa23b49f9a85d90858cb476a9606e9))
(br 155
(k 7 12 0x91505210f34f9ac48e36214752452120a90965535510319ea6146912145920490a0640e726baa92125f1798c04798ed8d84c9fc5053143aa42aa040f29179a7d1240cd31a6f35289113ef311b4888da45fab10fe405fea31e68d94b2108dbccee2836d819315349976a032f918798e427e6f79a44252a33f95f412d61bd46ff758f31e61de472f16290c6d9f0d)
(k 7 10 0x6794b1726a14735b6c8c4f95d20d2a45cf714d92c84b24849dc5c91c0cd7551fa1da818b93f31091a7e6a25a5d90891bb52581ba48ba76122a37596726257bdcae843a24a533ec72f7989da8c9fbcd2f81858dac3f44fa45622d5d2f3206a68753b51937a8c4b480a44c681820ca27533cef2f119a6ad6518a6c04cf97c86470d)))
(br 134
(k 7 13 0x1d63dd2f48ab48d91aab1ee1fcf21ee8942a944bdfa3acfea31191e55e4c94a2bc69ab5221222abf5468111a2965e40c7ecbc3c90b3f2f8449847ea450e1fb2320633a86eb5788d88dac47fa65252373f9197c3ca942c4c6891feeb3fa54448eb5048cc84ea5051d7b8913adda1d703147239492115f2945c51c6c3f95f2308d8cbfea2a9)
(k 7 10 0x48c3f95f1713f8da46415212c8b79fc48e428babc7b9213aaa33fa1aa428ece90a5e0af28dfa8ec8c97897cecfe57c5d2a0fe57a349194aa2a6aad286a096297bb607011a62b52315aa5818476727b13f76a940ea5f5693b76c8d52e9))))))

set_option maxHeartbeats 0 in
theorem group32 : ClosedState 218 (0x1000080600100000000000000000000000, 0x200000000000000000000000007f960a20000000000000000000000) :=
(br 134
(br 103
(br 77
(k 7 11 0x12e47d139ca044bde6a906d7489dc06423ce5e3a521548938de6d0f34048a379e4bd15a4bde6a91dd4c2a9014289ca0c3cab48988a9bc05021eeeb54c5c1fa3d3c81b9e4e61e7213dd52090a3e474f2431f4b8f729d0a77)
(k 7 12 0x26a774682770189cd454a951eab071083c3e628da268942821ce6b50f535a1502242eb54a9c838839fc7bad55a2a71b538e91d68f1d6a75489baac791eeb5242a93ba4c9191b4beb62768dac4eb4863e97))
(br 128
(br 77
(k 7 11 0x5104ba463d4885342d041b95337a3447d2e47c6e244de26b4d15f234c62e12f5b0afa7c8e069524e8fa4648e0648c7bcc62e8122e474ff47c938e653e065191903214f629c48e861bd238fd2c3586e1acdf5b4b9dc37837c9d232471f4083f94c2f8ea6f141918f798a062e26a7fa5c8bcc43a92a56c954689758c8cee2b69748e066d)
(br 68
(k 6 9 0x5355b3b0d6970409ad1e13b3bc3c8f898810c2958fa8c1b45b1ee89a46819da9c47a2644d2a21e8f95ca59352de275f3b94110f89cd4daab)
(k 7 10 0x1ac9511e28cadabcd7230a32ae3e97057c8e261d4b3a066b4794e5306d5193b53836a8ca7a96a70daab98849a5444e1f5b2acf62aca70e67fa471f23f5b0b18f94f2ad4f3b4b9dc9d9560a72dcee4611e812ac4a91f233687494ba1a3c87a471f0b7186461b69a534ea5345aa3cff133d86b246a7122504c951c7d2ead)))
(br 123
(br 77
(k 6 9 0x11327247c7c5894e3788fd04ff75a62770989d68123e79a86a52f8a51d698a04fe49c972d74d07f9cbad3137c5c4092e3fc3fe7679a1eb703)
(k 7 11 0x2628315298a8ca68ee9710f4bcb73266252a9c2943b91e895194e5b14a2954e29c53bf52e44d2714a3ba9c53a3e97ad9ac23e9322698add1247d2e25436a3ca752aac51a2645c97418930f5224ea7992147e764c4718ba054e1571f485291fe2de7694a543ce824851f9da051e2548511f9d8f352483a0a044ed02a7063234818fa5cab14b8fa4ceeeb))
(br 143
(br 88
(k 6 10 0x918c94e52f192725395b41a249dab64ed5b4b93b919dc4e5294ed2e2546da68c991a6c91ab61bd234dbfc43d5612ec94dc1c13cea31846547398b89b09b9c95a975e850e5a9da5d2aeb)
(br 83
(k 6 9 0xa2899d3411d251a4424dd63252f21136485ea1469375aa49d9395053bad897d064648dfa07574a6e0e146499d52307548d473b07f51c5dd681)
(k 7 9 0x7f897276ada8d037112948c94a73675187f1d4ad0a23c96a91a5d441b8da2ad221dc815185195713878a34bc3b87b1aee29cd2dfe0f59c841a06cea30fe4d9571375d04559d21d7411d691518eb53642192792821dd56614a9291c491253211fe28dd7415482d51207f1ba6e0e759d50293)))
(k 7 11 0x56d0c832069b15697c1c20f5d136319088f1570730a54af92149c83c8e9e879dc40e767584abae260ff1740cbd1dc919e4818f3919b53626aab07f56931399234ba6e0eb1162af891c84485d66fa78ab146eb4ee1e48c9b242f516e61e4251bad52a7)))))
(br 129
(br 131
(k 7 10 0x48d475144764297d0c55a3c3e81fd5aab2f66a246e996855cbcaf94ac42ad260beab1d29b1563a5376f3f87f24cab0b2485d29b5781b55e7b26a8ea4a9b121a185bcd626ab47c04498932acfa03589aad1ecf)
(k 6 10 0x25eb66084855f2306d55b066e8f089ad8aa91f4f91a6c2b523478a5286f7092a3e47014dba42dd4a106a50ad529828f7b8c1808ad10e4c9ac23a9e135aaa34ee1014e4ef5d4b42d8daad47aad9f13))
(br 94
(br 128
(br 77
(k 6 9 0x1311bc4193b8fc8493a462432349e8625c858380dcfe1fcdf4b8f835c8c3fd0ca5835c9e43311629087f1be971f3bd4c33e6e1bcaf1fe8648490cd6622045189cd2cf77ec8e3f17)
(k 7 11 0x2448985f4a91e0d71341c8f9084a8489ae9b1341e2eaf0ee5b8b726b171de261843ba160e2448547aac1ae268f89aafa6508bc7cd67b988af21e7708545cd71f0a28f91a8c484d628291296a34cc8cbf446c9442d0291c5c2aefa46a33218f84d56290aae0e97))
(br 131
(k 6 8 0x1564dcbc559369513208197a425d21d36cf09290a9141859d06eb4b9350973bd1d5645c98931948918fa5d36b1)
(k 7 11 0x147233dccf9ba3c0cf48646777ba6c5056ead9419199e33e431f09b8b8a32dc35abc3d9565b8854e5467f0917aa3e1615e2be2e1cc519bcafa4bad6211e6d0ad35adca39222b4da9b15a48a2e89048e3e87a8cee1fc6f4dbadee22e9120c56a723dc7f3b8b3a6226ce48fa62ad8ba6d9f13)))
(br 84
(br 139
(k 6 9 0xde5799e914ec4b54d29a4d9c94daa9d45790b3ad4e19e754dab42ac9b7b93148d4e29c3aa6d9ee9090bad4e29cab29aa8a6d9f07)
(k 7 11 0xdb4b0ad47c4c41e529310f21c8c90e8f7a885a3c94bae2641ca7c2dd2a710f89853cdc308ada8c1dd2cf19ea190b2ac9b7b89b936f725a46a9dea0b72ae9a43ceaf71223acaf3a92987a9c234ee4d88d535d6cf898eb3d4a68af94a9c475361844d9d53308da6d45d2cf838cf3d482853bd6fa8d1072d55617c754dcb453aaa19e539b494a352233c46a9c938791912653c1c518f74a9dc9b3ad363f21))
(br 139
(br 74
(k 7 9 0x15ea99acafa6e7f80a6c4bcfe379560ff010fef74d8eb42c91c055f130ab9984c5414d9fe030714a1d7510ea6f359413b88086b56c8c35a0ec92952e558404df0714a1fb01919cc324fe850de449d280a5d371f)
(k 7 11 0x75378ff1329e3a9063043abacef1f202244759d44ed22838988383abc4054641875ac50183a5c55e162b52d7b847e727515f577589da163dd0ba794c33ee23f9dc85ab5d23a4eb83844eae20e8625d473b1576791f4bc2e02a722683aa23accf25a569fc89a3ae97b8568569fe5aeb414e90fd64a3b078f85f26267cec4d55a4edfab10d68fc6474923123a8d2d3b8fa5e029b))
(k 7 11 0xf655c043d5ee1dcc148e023a50141cdc50dd22475380a6c368b10da1ec069693885d2e5a0f660c04529272dcab26cda60bdebb1308fae9ea2ac54cfe49a6e021f4404da969fb4b25d630720e4ed4a1b47598464a0230d2c1b69b2751848a3c3c9dd56083399fc141839ccff5324e20493399dd363dc1ae169d93655c044b54583ac52f1f))))))

set_option maxHeartbeats 0 in
theorem group33 : ClosedState 218 (0x1000080400100000000000000000000000, 0x200000000000000000000000007fb60a20000000000000000000000) :=
(br 87
(br 137
(br 77
(br 129
(k 5 7 0x12509ad1d7ab115a4ee6b0114394a6a6348f9b992ed21a5ba4a434a1ca5622dc86a5a979d5daeb)
(br 84
(k 7 9 0x5944c44fc849af719e1ec88def2b2909f8891740922ed25a5959e949da1d242af911486aa4650b9892f1c61a1ee811ee3de6242ced2cc5c2f52d3dd03211ee505030dca9d48599e51d237b856a04869558ba45db3b)
(br 94
(k 6 11 0x54d173aa05012fa8cac41d4fe51cad4050246d2c7b8752c5e645cf54d6027349c318cf0ae7291067c34ea9493526a3ac5e0285)
(k 7 10 0x33c1d4eb76856c6cf367d4c80a463b4f64e4ed7599e631d67ba02768a1bdcedb38419cc8c9e480992850e63c90b953a8ed42d4b216f79dc5c42cb1404da759473cd0110131c8c42bae1a49c518f73cd01919b50710aeb8ba542cef728693bb4cf24651d43287397599f0d1e8b51b41bd2536c846794120e67ba69633e77350de918f64947967c34e69f))))
(br 117
(br 84
(k 6 8 0x3b41bc2350d3a93d26a71da5b894a6aed87a3c7b8951b41d7687b9da9f878a729af742ced12651dee76c34ea83)
(k 7 11 0x20c33216419d450cb714f357a87526aed56c342c50a52e5a4a4f7ae82970b3ad5485bce2e244b125a46bd44c5daad86a54909215b89cc5e3233c1e4c65bbb41e526169866a2348ca6b390e290a32254ad0b66a6141a7c1ed4e4d4b715b0b16e9a9ecd615d1233920e859a9fc4d59e8d22f0b41af44656224d1914f9aa32836780eb439b9fc64a3447adddb03))
(br 85
(k 7 10 0x80cd4ed46407f9aa7e022a5da3b6627b1da1acca8c8769ad3e11af724c46bb4298c276a3d52c109aa453e23440e329f41b3c1daa92f6a68b91919f534f9170e654a7c889da26aa1d76024ed453b68f034185eac4818755ec045494781bb51f07)
(k 7 12 0x2c4cf3dd1b22eabc2c67830af4a92164a69717539ec306362529f14e27c7594aa4f62a6161c52f30483c6c4a64a33d021d4418ed527b81a4c26a633589ac047f22f0b5690b3b6320ff17216bd13e49d353196e56d278c8632d8404c6bd859b6461354fa068683f995195ec042dd3e81bb43b56e8322e18d7aa73d8479070b2ba8ba545ba4e8c8ed9a9069f202968b776c0d82a3))))
(br 131
(br 129
(k 7 10 0x86ac4679ec5ea5a51e1a0ff2f1eddaeb15d2dd473f8e976890c359e46c8c8e3472448ca548c9475ea3d62ab0c22f947548a5c844cba4f651ced106adca5d60919a9928ebb492ca6369310d909214a87f23c95242e98087f0761fc3ba59e4953a5da27c635da0c63d868c90533a8ce32d1e5a9108325e7489f9d61a7fa39b5629b)
(k 7 10 0x74b3c4993625425682a974bb44fe8e5e9691db4125d4b4fac426f0d9090f53851c5d54cbc1847f4190f49a55da27ca1a6c2568e4cd1727d2e086bf68ebd42a0c43d2a4fa4d62eb095469361362ac9b4ac8426d2a4bca1c8553294987b4050d1d61d2633d936bd074c5cf6075a1c8652a95393b2967b2429b678559d719081368a74ba6d62f3))
(br 77
(br 129
(k 7 13 0xeb2427b50c3acf24bcda1b4952374b4bd22ed14b97a86adbdc3ca424a52d0ea7975875929adce41ad2991a7e48cff0f25d4193255d1cf336ac42c686ada7ee912fa5a76a18b10749eeba6b50eb61e4e925c216975892f21b394d502a39b67e23d0d554aeaaa6d05a8db25a592558a5e90d3e4701)
(br 134
(k 6 9 0x1377683dbb5471b0c654e2e33c1e46d25d62ed8d84aca458bb44fd1e46eb1522c4f7408f71ee0bb5767cbc51a5e58c8e9e29d0122e25e46b13de86f3)
(k 7 10 0x6b0aa9762e8d88f858f71d72922eed2c647372462f5178585064690badee2a5177689527c25d22bd58d0c3b68645c7695a92d3c25ea62a2a72c67e544b13b62f438580da42af54e53d9f510dab179ba4484a185688b435ecfc1cc3ad2e861b547178581d33f5e8a34762f4f26a14e7b9ce2e25c4292e8390d0de701)))
(br 83
(k 7 10 0x26e3a6860e93da16b70b1ea1824ba0e16061adba4f6f321e20d3747bac19f1919f1b2027b798968f746bd44859f1975c3413261214f63d519368858d92323625e16830e946923319ede62b4f575af412e49863267173dba48d843ca4f70d7993f24c3da6e8f0937bc35d6a9)
(k 7 10 0x3a5db1b0e913f45e72a35e9431eee954c2c18d3fa18cf3b428d7a4aac4f786bac2c6463b5d6748e92164ed0b51c8c76b0603030e9146bd1471785890aa4589db171da7bc35d61830181816deef31ee48c87c65daeb0bd12e60c5e16242a91da87c35d6f508cc85178591721a8ba542ac7b3aaf5e6053a7a32c181c06868f)))))
(br 103
(br 84
(br 77
(k 6 9 0xfe41e771b27686a5c27f237d8bf91e7f22e910fe9d8f33ac8626f7105a99511d67e4be6a29a5e9cc7f29a768742f54d909315572a75898144eb4122694bdc3c93e2333779c861aeb)
(br 85
(k 6 9 0x1d31f1d22430d81c1c9991ba99d23de1a3dce94ec499d43a94e7e4747923a710fe2251ef7292a7a330581bec51c81cd53e2068f48886bec3b51a46526773a88ca1a9a9de1f13)
(br 73
(k 7 9 0x89ab67b07589c6c1ecea075899ed1b83c0c292773a88dcd61e0a72121e292773ac4e1aeb122569038e9d2475ee46c44d5aeb1ef0d0c214c87b391b434ada8c0c662a71b3ace912f7bc344391d7b88d82c0cbe4b54920a4688996ca0a1e5a3dc8dc1438cbe3b032a21fceba0c34eafb)
(k 6 10 0x11f3dc5388f4fbec1d4112489d692f323d4f130c2449135965244c7221b414d4908e944e6b3b4090f5392e40c4fd0382bec234ee1da86a2498874448ef0f122754fc4dd67b))))
(br 90
(k 7 12 0x46c7bbeceb4989ac4c7bbacef0d13515a47c9e262266b46c8690724f139a9ede601c423c6b38dbe9e739ac4dd611b3ca27357da7c24a7b9a88f1dc53d3e47c9c4f880a34ee24aad1fd1f35559634844f91f270924e64b35498ab24c4984faac938988197cd5f622690aac97a4c23c89a7c1f4fe77559210be4064a7f49cd60f03)
(br 96
(k 7 11 0x2ea3293c84174fe1cd222451b358989391b1341c1b48d89cd5e647c8c8575126d1553688132bb48d9ac4dd67da7c24b354649688f46a4d3e1193388c91b554f9ac11b559a92d8c9dc464b68f558ab8384cd3f25465f703)
(k 7 11 0x1cc9ba3e9b06ba79218fa7c47d36bd11b588aba3697a6d7a2353581bec4a4bd40d1a85855c0cbd11eaf83b99e9e28298bb4e21ac773f93640d1a9f9ac4c47840ac52f17a4cd3f218f840a42a716341a4690c7e1a2c427e467bc349791a2c4a4a4b2f9a8abac633031477e8b115b2f9a8634daf5f697))))
(br 91
(br 117
(br 137
(k 7 11 0x4350317a97ce481b244a94e24ced3bc3c4a41e66aed358ed3ba7c27e423b606c106376853a4c611ce5216296d2d5d2524a6ba9f9097a25a98bdced12a4e55d1b53e29c46a4cef298681372986ac4aa88f94a5eed81a441cd3e29a8d0a70d11a2366a2357a1fe1aa794814e9b21049a9ca1a3e530d7b89115a8f8592f0aba08aaa354148cd45751ba0c35daa9)
(k 7 12 0x17a90c3c27e532308f54cdc48407a44a45eebd4dd0c3de860a33ac8d03162aaa07293b4f74d840ac4f71eea91374492221476a44dea353c3409f91c3491c0c81ccd622973515251a470d09f4493626d63039490d7bbec4f892c0c8689321a5d53c865209354cbc889034b88698d0348a55da07931a4c4f90d819cca384fc34e649a5d6307))
(br 96
(k 6 9 0x20a51a0e41c1b48d76c4e6aa91135191355c8420e6e28c9f06d55a3e260be5d23655a4e0e25a8e946a92543a8fa1561c5071d44bdc4fc05f703)
(k 7 12 0x15661aea4e52c4c9f1275354a26e6218c9f7dc343ed2e1f6f527e9b91af425c897d9370311f8da1642e0212f4fe3f1b868f51319493380a24a4af418e5e1be9e1224dd4f35c9d3f0d7dbf4232f58f90755896a8e160a385a24a725286a4df613e8314e44d270b04788352a635389aac14738cc61afb7b874cdc4fc4c48deefb1f68d9134744a4f655a369376c1e06a9)))
(br 84
(br 118
(k 6 10 0x3ae1a20675c35361e51d11b9ac3c8ec348dc7e0f4b05ce831f40e1af726a8ea3e283078d8a3c1e06e911e3fa8e23c7f4887728e7f2baaaa0686a7cea2534128260cd61f13)
(br 123
(k 7 11 0x1270d0753ba0675890badea74cdc1464191e6186c7c3091214a8723ca3a7c48a627f2065293fa39867627e93c351da884f09b2ea229f1ea4d9fceafb098a7d0ba3817527a3a229f0ce0a277519fcea25a989de1f13)
(k 7 11 0x23b070734765efb1f623481c760e26e9fc0e1b512067a93f7da0e40ceb869d475a42434869de270f21a0a3a3a233f7d85f3d454541a5c35d61d67543e262a31b3ac60877759d43b90689844e830d75c3d271f09ba19d27da260e944d229b5a877464c211a8ed447497d0f4988f47c82bed134484d8e418472770c13f8eb3ba4c8ec44eb0b)))
(br 96
(k 7 10 0x2351341c235473b6021f7414b4889da7544a0e8ca3c49dda3b60e23c7698ca1836c951e8d809dc44d034860247cfb7b883baca691b1340e8e1faa723449e2681a2622224538fe44d124851346c066a40ca188f93816c8d3ad0caac9e065544891b0f9ac4dda9f)
(br 90
(br 79
(k 6 8 0x1037da5c3ed2e7f1f6989d67509abee6251cea50d0726afb20f133fc042787f3ae723aca4c1c7d39a9c1e4a38689741dd2435d607f74c1e062069a931939eca187353bae26ed)
(k 7 9 0x97a0a62ed0ed24e825190f7bbac7b94b4c5da2947ba1f3180c4c44cfb7b91341dda3ed433b450536a50fe7dcfc4692554c87484ff07808f7484e944c2b51d76c1c28a1fe8369529439f8930732b9268d0f289a42485d27f83c04ef03))
(br 81
(k 7 11 0x4de7e4fbec27c478fe4353e8929626147294db0308f4baf4a08fea3a7df72708f89c2c419ea5453b15179a3e6e484bd3d427f3b86c6e3e0b19faf4a388cd1e1a4066a9f7dbf450d0d4788ca7c4d5da859dc76a168f8982b53e7f22227e6a49ca4f77d85449c91776c644367230bf53e832428b93e8f2428988cd045052721869de3eeb)
(k 7 11 0x10b1da222b13b5fa85a54839131630730af429d122871b40ca1c7d3616247d0c8ba431f7a92123e76d2e0e20646d434cd0539ac4f77d829e8e889db4307f24a7353cd6269f09b29e1a10d49ca4ed09f9891e52c49ca44fd1e1ab18382b65ebd40c39a7df613f431da6324e3e97))))))))

set_option maxHeartbeats 0 in
theorem group34 : ClosedState 218 (0x1020080400004000000000000000000000, 0x200000000000000000000000007f960920000000000000000000000) :=
(br 99
(br 88
(br 65
(k 7 11 0x3c8fa9f2aecf0cf4893a8f09d758da21d2e21c7945467a74979a9c44783cc344ed254f9b4fa25ceb48847bacae9054aa1a91a88ab18ccf0da7599e7d12e479a66a7f132baa2a1d68f0c6973c8da0d28f19e790cf408eb33e6a9d15f4f8ab27e866d3e8791c50f190fa0d3370c6890d231a5c82a3e7f9b522b7)
(br 69
(k 7 11 0xa311c5196f4f1ee57c3e8f35290e6d07d294879acccd69f03c94d3711e661dc8d94e465be262be439b48912545519a9a95e67f29e42d461d646ff2a618646af8434de914c8a512aeb0bda7879afcd6668f)
(br 81
(k 7 12 0x89a44929339d9f464a1c74a2692a02496063a67e4dc1dd224485343925254ee6a23c439b480a5c154523ca24c72713b0da44c94fa4ecf352836b249f9339a9550f1911e1b4a525e3e405fe17a43bfe6a1bd372cea6c067f0b)
(k 6 10 0xb79e449d1fba8ff999ac7710121a714b8536de531ad22435320c232a452a7f0ca4e8f22026327444954d6870794b91f27cd61f4ee1c438c450e08738c6c9bbcc3e9dc444a18ae067991cfeab))))
(br 128
(br 77
(k 6 10 0x25c8199224b033d8a33a52f4d19249dd27b8a589cc4a9891938a39b9314652729f3589c545d92947dee74cfc5e83d8f34d748756488aba481bdc36a5533231237b84fa0c98c8dd21e49145626cf)
(br 67
(k 7 11 0x1292527fc947f266476069fc645d939226ba9fc2c3c85323c6511eb51060c6774e99e3719e3296a6b489031164e8ff1564871146630f24ce329f2664ce325a9ad13351418a91d818a7a44c922457c8f4899240c794498c204d67fae8a1c761a09f4494c1e8ca5a9ac51a3e6b27)
(br 72
(k 7 12 0x42d1d16f1f29a42ede48d3316f378ea522ba798f8cf23eee4b23a91946388ae91f1f5bd3c2997a47ca6c8dd242d46ff16e0d67f559460d68f45c4c7984baec799328b74818e6a86a2e260651e4d64123d4727)
(k 6 10 0x25cbb112a30895b87f22a5763e91adc2dd761e73545c9dd233c4c85b9fd12ab0814783ca253e8b899271569389f3c855cd4818ca25467d095456322a89add4553c8f36482ed17673dc45c4d32a5))))
(br 72
(br 103
(k 6 9 0xbb2ac9b12340dee26e0b251055587baecee3cd033593671042d0246a63154dc4c4687b4d92504726cf647bdc919124de2ae91e647c4e6a83)
(br 68
(k 6 10 0x3dca308fd654642def251565d88b2adee711162a5033d88b3b87924f2d23e7f8dc558de4a4872ae5b55298379e4d69506145885c7d571307badd3f37889aacfe455fe0f6a9226a9ade3e83)
(br 78
(k 6 9 0xb0c4c40ba49c8ab308830f723c962a20c61256466d1057f9153f86947bac7483b84ac2d466f12a4d9fe7e28c8abde6a23e067b)
(k 7 11 0x26a549c43cd2e951e682854ba50620c418839890ca589c5423d1f8a83daa503207290ab294819ece24eceb41c54fe0a9828ca46a8c22b1337a2c44cfeab16e4684790dd62dcda53cb713c8f3da0cc2f723e3790d21cf7928e213c6f3fd0647c419514a8d5d610f59414711324396e831562dcc21fd1f94a552e1e67f24aa33dc7b92551c554abb))))
(br 84
(k 7 12 0x4c8ea8344c478e22752a5d83dbdcbb3fd46414988f675bdc75aed06692223cc77388205119b93189a2546544755d8811029d2623a9d6bb0ff3885323f1923331409411c6228941a1c8983dca6462772911f98a47517b88110d29913199c441d444ca073b8a95d0439fea2eb5d87f8fe814e810d047b8bb4187f27e268120a7b87bcc5d616a329fcf64b9c4ea1c5230754eefe98c4d9e9b)
(br 100
(k 6 8 0x1c4136a33ac2c309023692a4548a91e8fbae269d0959183e94b231319ca2b134585290e8d518eb2627d21d06f7)
(k 7 11 0x4ad1e9a9a9a44b89b67c448a91a20e7eae9159a82ed04a0c4c4a8ff2dd51469a4c222a3f91a8788a243dd462ec9d7f8678cfb09849d117130cf3088a8c66791d3a833e91f455311fd0e19e9d13a27507154da0444aa6899ee3fd6a44c7f9a417695a0a94c214af7504bfaa2899ef7110b93a065da542092a8986f14b3b7bc34e213e9d116a51068705da07513ca6d0299))))))
(br 93
(br 84
(br 67
(k 7 12 0x37cfcff47c939fe8f8dc2d951488f340d6a16a812445552622cc622e6a81c446b071fe9887fa0e7e25f0d13319cd43fc0c4666a86a071521a9acc46e10646e673faa820ece33266751225a8633fd460e891034fcfe1d5337fa3e40d0797bac2a6934cc86bce6e40c97c3419cd4e2cf)
(k 6 11 0x4fe0eff0b51027f8393f1c4389fd9e9b0f37492a2a2e914e5b8ff1063737c548614f3fd062eadc9310629cba6f4487b9c59e9114e48c5ec7ccf23b2f3b851d15034d48a899a89033aa6c82a44feeb))
(br 94
(k 7 13 0x75d450110e45ac44684492f3328dfe2c4fa759844093325c4ba8d62790874499e25e8f9dc3c9361849b18cd63ba5c9a92f4db3c224de1bca61f46f4d844d0ca3040d7e7f612c4ee2992843a243fcd612c633ba5d2a33c37a3e1f48e9dd2e4d4b74489b67d0498a6a0c6819ac774b88767a36021743ac4f979fe9733c29e919a52e0459f9a4ee37a6c21c864bd9e8d12e7f99f0b06e4badd0691)
(br 134
(k 7 11 0x815ac74a516a870f21e50e1e4752d5162a280a6c874aa641e68b2383cd16a52969bbd9467583ae0ea530ac4a5880cbc96ac48aa1e6a4fea210320d132f7b8538fe990fef30a73fa1d022c481927ada034f12921d0621cb183cfca196e41d362031d93841a250743cbcee1c49b10e043d452e639f93c58ceba18652dc81a885bca4639392721e5e4052908794d467e7f3fd2a91)
(br 74
(k 6 8 0x29aa507148a0e9721c1c52e2a2917588d43891122879f93c5049926cf22245d11231ac4812943291623a1d227f)
(k 7 10 0x25f1d294870c21848340512e909d238c224b5f20eba0fe6791c619aac49a8f73891d8087ba0b3f25280cbe4a41c438de430fe89236cf2387f1d33549cb730a445283fcd45914a89748a5165322953511221d4a7f5888d21c0d60e4493c20d274494a7f12752927449bd228b083405221064c9bc489367fbf8b71bc759fc419013fb3cc281)))))
(br 103
(k 6 8 0x12f1981bac5888322a4ba6d2214eeb11375a6d52bd0998688110e24c8148cd606244819139abac544d2488348da332227543a4d52b5)
(k 7 12 0x216b112e2ea4425d22eb0f72a5d6162eb0f64d915759d2b51eebd12925244a2c45516f74886329c89c54f775aa66a2444065e1fd1b8984065e930918a88f27e63137bad489854a25ee25d62eb86849a3c9126c7b838a267f8aaa42052674889808771121dcff2f115808634e91222a8955a3d22454f712f014dad42451e23c9b26f0511e4fc4e2a25d1958bae06b7))))

set_option maxHeartbeats 0 in
theorem group35 : ClosedState 218 (0x1800080400004000000000000000000000, 0x200000000000000000000002007f960920000000000000000000000) :=
(br 93
(br 129
(br 116
(k 7 12 0x12d3bac49a9365b896548694b4ee9104d65e79b4a5a81151454af9d82be8e1eca5769fe822c43f98455817ef27f2e2af3185f18c7743a466b1b0af1419ba6b4fa2951535414b458cd4fe2bc9ada6671912e0be17d2a9b9786b2fe8092a9b1372f3fc8c455519784da9e44cbee222c9553d562462565e9b3a876a2a256a32f4b50f11)
(br 88
(k 6 12 0x3b8489dc6b4347f2f12d5d6be07f49978a4cb5450c27111291d3487b395f4a4fa4b44ed123083ba26df750eea4a232fa183b92a9114a759861a7f2764ed06244ee11d0ecf)
(br 151
(k 7 11 0x5b9dc9b24a3b937490918b8af888aec44b24d4489dc5ac7603430b728aa7c452278933132eda4820ece8d04f3ba3b43809f4af9114ce9e29452bc69a12aa548c8110248de6a22228909b3f9515790e8115150d029913a2249922ea291a483f15f1fcd4a2a6a2d63b432869b09a902b5a2aa28d809ac2a68228f2926b1512a309353bd05230d)
(k 6 8 0x21c489dc1852e3b84391c4396448c367e5f28a1e4614c85f5486b2a2351066148abc54522184f140532544ed0f31d40843bc5010f643a46520d678a44a4a1b69081489dc2052252986827f))))
(br 134
(br 88
(k 6 10 0x4d89bbc9dc458799a6774d9337b14a1dcbe43c3ceb14a24c75c687f1f4a58789325dd6610f3a896e6986b0d3bf97c960bd2f8827f30830cb47911f69896cd551bc994ee91)
(br 72
(k 7 11 0x10ea78ad2de73525a94b4c96896c7d12768d32b36394d0c4a52a26aed3ccd397cc48da460e243c55e63b529129b498d171129495d59dda77a192969d0445879c94713b8930d644bcc418811ddd62b67779d650e1ea579d68348cd34a869cd51f48dd351)
(k 7 9 0x12d30a5451d1579cbc9883ae62614a81e4fe6140d0c2b281438759852b511a63f91934e1e2bea21fd4118502e90eb43887408876790f3acc221e6215ee90af87830a0c30a4dd69510f2d4cf388769dd5940a1ea2a9)))
(br 139
(br 88
(k 6 9 0x1d67f13b1e6eb4a93548d7a971e68707f79891699dc48e9e0ff43465359d88946d0e1fdd6831e68f94326e80b4c52bcc204ae8fc8cfe24648af59e9b)
(k 7 12 0x1369191a5c87136318a52450626da67f091989364cc78c8c80b4cd6af1013f8f15e8af45845bcc22d22d33b88f88180c8cd34d94307f40bcd0e0d6aa9434b6be9f9fc26cb25544b98cd335abc48cc648da71f4ad2c2245d9882e88744a9c8094d1d6439ad4344a0e6621ca910e21cee4d8bd35a444d8ee0f246d3c46974b51a88744a041ac87a791259d2a1dc9b1ad16a57994307f2a3434dbcda72f))
(br 94
(br 154
(k 6 10 0x113411d281113010c2b11624bc2ea82b13e94f224968f23eac47ad06ce2c461a19412366226e2dc8c43a360291)
(k 7 12 0x7b21ecea911b010ee468f2f122a248e9548f2810d326c92246971f41f6d2992a8993cac4235061ac46a0ef6247014cc3f8fa359364b08780a34aca46cf3185f4c46991a6b4591f28e5b91ca396e89095808690fa6358c8cee910a7949d61228950c287598fbad062336925e465d2a70b72e8a19851283998549dc8aa6de73f))
(k 7 12 0x4dd0c1e4b233cf398cbc08d30d9d4b22259aa94144686247514a662950c218c3ba4c19e5d2f9067b4888b2aa910b69b40ba43ad0646c8d4a6861c43ba05e633d1199a1c3a51243c8749935514b5a188fa3a9521d2f11f5652a97a0c4c51f4a898c450e937582f91295076a1d068d25e0f1b898dd31199949122459dde73f)))))
(br 105
(br 88
(k 7 10 0x9726c45536cf04a9027f4d88b5b99f031574b8774d89722c792371f4a56e0f29b67c343592211245cc50d75823eeb2fa5c77558f140c4346b37a2c3a87748a5c21a9721b0323296866c650d01286474348f8f194c8e9a0db1509192cdb030faf19b9fd36bd)
(k 7 11 0x112afa9b154a450489488e98aa530d02065ee98a894c4ce980c0c12e20537038084d92645d4e812a65e40c8ba9e262a47892e54a9c81c052ac910145829c9b74a2e2a22b4b86875a9c24d4e9b54840857ab6a4ba6231506d4d95e4a6261fd2374c042ae2697b3e06b50f24c8282eb4b86155c7d122529126d9e136992241e2469ae9a40c35a366a910692bcc20d644d04f148a5602bd))
(br 103
(k 5 8 0xc280ba4f6101a5c4d36af00ee91469530349848c0d56b5)
(br 91
(k 7 13 0x17aaf2ac162631260ee639aaa42a68649c35da1fc459ac931521f5315ec4e2a1acb10c69faa4bd99bac4d9490815ac044785f23d435593b2ad064d9e65e50c49ca43ad52555e252d0d48bb423d5f014a855ca52f202af09b0afaaa4e522bc5793729525da59049ad449abd922d42eabd227d079225e254857d1c559fd228f8995505a9d622ed149888af4091320c9b48c545aa2a91c05d226c4dbad6303)
(k 7 10 0x10254a97172328b843a267b26d52f313a4d841a1c4c62b1345d3e0c28bc5497a26ed54bac44cd613b1341822b2d35a1c3e8be27c7135c4d263b5011013f9532f44d370328298913488a91e6f18c82a5168abcc8abad4e1228c8914dc0c4c922f380af425891136b12e89a936b1043cc66a0838a9fd1217c17cff350be9b58a45d6ab)))))

set_option maxHeartbeats 0 in
theorem group36 : ClosedState 218 (0x1000080400004000000000000000000000, 0x200000000000000000000082007f960920000000000000000000000) :=
(br 128
(br 93
(br 143
(br 99
(k 5 8 0x5ea5c3d93a5252e63232a32a651a0c51a4e27e5ad65370b179a794f3fd0626452dbd3723)
(k 7 10 0x3dc9fa24a5136999a715077488d36794b452d628ca720c8ec2d4a1224dd36469514f4ee865b846a44b14d8a329e9dd0cb71328ba6d0215114eb7a0a4416e9748a6d2a2c49b0b191a4450522950c68b99e8169c344c9154084ba1e3fa64aa3d4449f4c22dc939ac2556e0de414dc8c44962d326248c5db6a3a8abc41a50e4d8f73b9330977ba5f2335a3522bd))
(br 83
(k 7 9 0x891123cd23a78d62949926a89a1a5428d2f3e92f988519f418491529ae6e11d48a942d66a89a1a04788a1924878fe551fe50e46614c912bd21e4bde612f48de64625ef30b5749639789b51c8e6e1172d5eef3048d344e12a91224992dc8e870d)
(br 77
(br 161
(k 6 11 0x12709993a7e1fcb4a457a53d8f2317a93a162f4e911981a168ba8ab19a82fc0d6e2540d65f534378fb6948af4c791a5c2c4c72a852dd30d0a64ca541fe2e8110e4cb1cf2a5)
(k 7 12 0x48af42fc54408f2a511748b3c1e54a28c4c92f48af4c7679f448d9e4bca58b98f3102c56e79a5e910b1919e4be5287967c348b8a319e98c5e16097a457acf146a5799350e99a97c3e8b18692774a5c1bd4663a960612240a8cb12062a29aaf5034896a6b2d21bd462c62e63cc44bc97add2e4bcbe589274cc345e851a04411fba6474f))
(k 7 11 0x12f0fe57a543795e67a047b9125288e24652a545790e8135897946813e92374c0c25e5bc560650c7d1d23ebb646c7099224c23a4aa28278ab295286b128c81cbd22bd1357f8c71fcb72f95e1da28d0f3f53c3dd22af1639aa872f8187fa45a70d))))
(br 105
(br 77
(br 103
(k 5 7 0x26b3b40c5ca08abc5cf30d08f9b562226770ff1748af474840a4e7911e9924626c7)
(br 99
(k 6 7 0x11722e3a64f31127ac91f74a5c8a9d30306b2f899205358ac4c23ef7286e922b133f84cbdc86c4c9c94da1ba4eb23)
(k 7 12 0x1ec29b1f3fc543b916973cc349388149e2622c57e868fa552f1713750cf258a270303cb241ecee91869274d49ccc44cc562e53c649331581ad491a3a8a86d1fd3212e55053d79aec8cfa55d69988a325e8622ea38f9b56224a6f17c8f8ee9707a0f63e8db4d7885f0d297469aca0849789fd22bd)))
(br 137
(br 72
(k 6 8 0x8114e55c350324e81adc85956434da22e462dcab44b1c11b0d11b3591a62185030f623cdaf106b2fa369abd14e5a847c2cab6388f08351a357a24e7d23e06cf)
(k 7 11 0x9aaf4478d223d9ec70bd18e9955844c354e07763a254616e649dd032f43ab1d1e20ca3099678614484b36aac7b4f8a714e9f16264cc45ec5458858a7c9645cb52f5020c29f649b4324c27b0ab1e58e5b83d903355aa25167d1925e91711ec7858790ea5ea0436a548186d5ea64d6031c351e8106b4caf41926141a7cf6af))
(br 143
(k 7 10 0x1ee76a32dc4b946bd15314628cd75d85b1c42c4c52a34d4d8ef51462d44bb24ee28c5a9ecab4f84bb244693eb58b825dd2519ec25c8f51c2c4b90b3baad8e1fc970ab4fac4a35e9f45a8b58b8b124e4b9467b0f6588793c5470b29e93aad8e1ec1e9acab1178ebc412e6b7ba357a91)
(br 83
(k 5 8 0x156459f42865b9d96f3b4914594387c344884f9166d116972bd92224af2456b17)
(k 7 12 0xa33ea7caf0a32c4f79282f522af8bcc43fcd216e7f3fd228903fd46bd2dcfa57c5485b3c3c8c77b8c73fcd20895a87f5e98ef7086a256a24e8b63ba442d8e5e9fea33e8bd31c74c0d5e2acb70d615f2349cf628e16c71e2bd25215e5f16e611ae4644c0d2206b86b241e4649b4d21326b5783d9fc6b48a5452cd655a8c17a9152cd6244ff207273dbde868f)))))
(br 99
(br 77
(k 7 13 0xb71f91943438792942463e9712e78d65470b1237b899324ab2466d0d6a5978648eb1548c4ba2a91d769e22ef716997a5c324d6a5a1c0c9a935408a6bc5272f8991d49f26a869b64647c9f2744c8911fc9d40a2c4093ab7102649d4938af91855a466a5f0912644a24499ae9b62a127a0a2a990f21e5926b5295d24e790ab22a65369273ca640f255cd64e8aa459f13)
(br 137
(k 7 12 0x4d48f079938651e4c60f2892bccf28a7723e16a311e54cd6456321190ca3ccd6b66b318af859312e2388913fcd423e3211e7b8ff159aded0b79a2c48a6a245352dcbe0919acc41869e8f97e2a0f393a327f42c5ade286a2a5d10d3884f9f487a44c64bcff350fa48add12044c0d3e4c9f428cd61fc6341a459e1327f0869fd0b4c96f449dc489ad4aab)
(k 7 11 0x12f9a96f1555c0c0f67d21d3eb587f55bcc2e23fc9c33d064d5193dd6de622c49c52abcd6a38587b95e43a167b216a3a1a3c50c4e52e4c5e2439fe2fa9bdd55907e53938ed4787893733cf32735a8e171f)))
(br 87
(k 7 11 0x146c90f124546bd09b14e8b2962473b5393626d170d6487b1221d6869b132a75ebcc26d920a5cd6464f81e66aa524e6d45b262e0f64d51649c8aa3546455274db24b7868cf3c429eae1fd164da64518cf4d9157889b46a457b130859ad0d5196e2457a1b4912dd1e19e63192931061b5267b11e52886b2447ade2a8b8991350c0f64b9ad22bd21a4b88197a2651b253703)
(k 6 9 0x12722e9b04da451abd67a8c4b88f28e974888993626d2f035bbc409b89c34245d2a1891899134dc0d6e1e643c349f13b9a90e48c0d9eb5)))))
(br 116
(br 93
(br 143
(k 7 11 0x4ccec3787b204ee16e40ced06910c63b91141a1c2473b2f99e9b079788754084b9556225d2328c184fa43a9c43c7f28e76831469b9f835c8c4db3c7b835d152d91a5ca092d99a26a6bd04f1dcf569858d04b1a96ff91c3426cbea189b5187aa253f455314189716f4901ea87a9a25525ba0e661499dd0c1e2919d9fe832624aa6e46c7)
(br 83
(k 7 12 0x464a1c7424487448f61ec89859ff331121ec893783aa1d6b1b0994885f4dc8c45489438f621c611750335152788834091d1131b0be50e7e9ac8cc2bd07d448afa8887bcc4566aa185ad6499a8c6d234882466e439bc30a0d030d)
(br 77
(k 6 8 0x18f31122246b64fd2331e322f4c79897c16e9131e46528792452e950f22f50607f5894d2a0ee205061fd2b03528b103cbb606a517a63cc45e927a79559fc8cbf43)
(k 7 12 0x294819fc0d291294ff3b236978aaa24a54bcde8708963a160a98aa4444c460621b1b48c52a46152912ba818ac0e5e2229a90385a671b48c91923819238688724552ed9f97c7b93f858a3c64112613f90b518b748c8e062f666ff09d21a0c68298552913d94a20448c343c95332aa62aaf2466397acf))))
(br 99
(br 77
(k 7 11 0x8aa447692aa38fc6c0912fb3e4622e17e4e7b246f7a182355b76a44918a97686d8aa043f9153a91567a0c919da958fb4c8c8eda1c0c8ba6249c40aa59e122464a949d02cf4e8f119e5793a912765feb24c66a28c834ea062b13)
(br 137
(br 103
(k 6 10 0x1159acec46d3e4ed1ed3127124c22248d2463634d19069ce4a9454b68f1158c9ae76a30613e9228c8309f4115062fa466aab)
(k 7 12 0x7d4f85b8fe3bcedee4e445bdcbeb114634ca35889a9f51723206122aed35e229af140c9d998d31a69aa766b22c69a6aab7b8234d6a329a445a65baae3e892324c66a1068da7caf6989f1d43ac6c1f53e57a3e34c8cac4ca2bd1f2d843a251b3b519194d458912d329aa4a32244819abcd1613530a445b8919aa255715))
(br 143
(k 7 9 0x1ec4a9ac14143bb5522251a83077b194911b5d45676ab12a2733b4183caad1b0cf41ab73b2f88f12e1ed1e5f0cf45676833e88f0ab49cd69523646c8f3589da3cf65597c8d82f99e4b19e7b9da0d22d3)
(k 7 10 0xaf2461e33f99ac407ba6c5da681bb48e8f391bdc5490d558af21aab8189f13e3fabda7151176995d79b3c2c42a63af70b7a0e763db3de617c4ed1248c93cecf6ed081458819d93b57c54132409f47b9db3da68f))))
(br 103
(k 6 9 0x4dc4e2e4fa8c89848a8c3dd229b0da9f8b85192e44cf34d9b61ad303a92d58c4d4608dc354f30a26f326d5ebd)
(k 7 11 0x11f8a95244c448693110d2a5032fa267b76912910c23a8f251830bcca88c25443d9466153c2c7892ef757af422aaf2ae2685863089a3d2257cec456269f22a0a8c9e9aed489630d698ed2ac14e168cd342f6172315e1a73b2bca7151162171914b156989dc555e832321ee8ca7e9d2c537431ee7687b96a58a45123b4af52845cdc9d08b69ac49689b2ae5e918ac4e06b7))))
(br 93
(br 143
(br 84
(k 6 8 0x8710e710d29512243a0c4a94648d118b90ea714e41888a9c49a228343a243f83d8d2a353851bc448dee833b88bc450eeb2229d878cfd0d1a63cd9d2a3ad237b82753b44cfe0a5f)
(k 7 10 0x131091a6a82a54444ee8626537231622c506264a0a452b0d0c23ac41a7e972529978891a5ca328e6b12e9b1233c8c283588b726d252464d92335a549f9432dea65f20d22bd27e759673dd1250cbd46c319466b0973fa325ba0d621ef43236a314a8bccc5b9ee82a0d22c7))
(br 83
(k 7 11 0x911322aca5488a5264d6950614caf43dc8b0ba9548c344ce7e2673f4489ac5dd61ecf79191b0fe893dc1a5338d8898b91c8da7221c37c5d0f449ef5b0d34a8eb34dee1bd474f08d9a9ee51c8e621bc2a9c434dee519861aa9)
(k 7 10 0x3f8d6950eb8b89fa4636c71d63ac48a268614148ac48bc1662bd089829ee246f79890510ea33dc8da468bd0c829ef3123aa40a33c922b19189fac6370d093af6168d8632ab3f918f1529550f38ba467f246af758518f348af59e12a2c4ee63939af9fc8b8915e891bad52af18e54854bc4b1b68b7ac57a48c256de58a5c7baaa5f48cfe869b)))
(br 99
(br 137
(k 7 10 0x12245ce4272f1859d454a7423e66465061fca4a9e9127c8c9168f78ac423cf328d62a5061758830b641a7c75878d36168f6991f46c6991a6b06b5363f0b51834dee06faaa3e16f14587917c8f93c3b8712dc7faa87f42e8651ca5077446baeb8fbc556891461ac3faae4e0d68f1a68310613c6135a8c41aac5592794a6d22cf)
(br 143
(br 105
(k 6 9 0xf71b478a94cf0a3aad3178952890972a4e229b2f16f2925f4148c34276a53c89dbdc40bb43ddd6756487b3b44b92a7554876a8c4ec7976cbd2212a9725aa92162ac95759419dbc5135d)
(k 7 10 0x1051124352eb10954893a106a94492758a8c9c825d63435597b4e4890f1449364e48926cdca9c94bd89121e6b44a55470b22221cf73d9563c49b4bcb131a6644486a1c448ba226862a25d225338bcbc4888ba3c7b2733b54bdc14c610c288d0cfe25cf18cac506eb))
(k 7 10 0x4ce2eeb19e8bbcc5889793d391a6a976c6c5799e2f4952982952a7bc2da624f3b122548a944c2de61a70b2167bc94489e23d8ed4cd07177589dbdc25d62f30a5255470b12f7b8f785bae868f067c5dd634e36414528f15799ea38582a636ed0f169bdc5667225aa90a6f17bc2e869b)))
(br 94
(k 7 11 0x11367a8c25d56f11ee48c839b8f7a18a94a62609b44d9e915184882a69f0598c2ccf79abc4155e4bca3678753dccf2c43f9ee58d0d361fc3aabc48bdc22522cf1e228d9eb1898b1098abd02f110598aa54e11a4da44972ae3eeb141488aba983a9128f24644c7c44a6b138584d932811134581ea6c8fa5cee91292f17b83cd4c11f133183d23e973ba459ed3)
(br 91
(k 6 9 0x1133dcb113729da6758eb1d7437b8eb898a73dc20e8705262eb9faa412e71071949b4408f798aa429d2a4a6267ba45a6226f72c5d70d)
(k 7 10 0x28c18d3652d46868974fbac3b62621c20dd6f744c4d90f3f548a344c226eb40bb428e26f70c21466d40952a78b8469371314ef386840bb42be6e4da4c4a662a712aac8a78993744dee9f051ced4e5043692ea73a9ee4c41c69a9d9ec1fce297768612623689b3d91f26d2e7194c35a6c9)))))))

set_option maxHeartbeats 0 in
theorem group37 : ClosedState 218 (0x1000180400000020000000000000000000, 0x200000000000000000000000007f960924000000000000000000000) :=
(br 93
(br 94
(br 68
(k 6 8 0x13191a9c9d2622d25180883635527f0fb419014eb1c9194e48c3a932afc956250c538bf534d6622f7254d602b5)
(br 64
(br 145
(k 7 11 0x2dc909dc0a317c7cee0bc7fc854e510637fa8619447e16750aa4a8cb0112a96a4a2568a9d1fa5c80a4a2752ecf04bd0cb633d3a909bc25e3e1d50125e86839fc0fe55216c65150727f432d8a1d16162caa9908c72551d18f25282b4d153a5f)
(k 7 11 0x6547c4867f4318efb0aaf3051abb03a792f53c8da3292cfca790b317d86326286d4c51a62fb14628e7f0b8f91b47c5891d809545a6023aa1427f21538de9da1a5c23335496164951b7d91b1cc4ea0c92a16a38fb3c3f85da290313a80bce4307))
(k 7 12 0xa2850a3cb428c5f3f8a3cb506651233f90622c8332d0429cfe0fe63c8d07312890701aa9c5f3f8a341c8de27520e0a328cee4624620d9e65a88679bc07fa0a8caa5051d4296b2380a645a91f0d29d07f20c4ba3903378818fdfe754b90b3ec3e9471f678819fd1f26b1b8389d22c50d6a7d28a51a0c0ec975189abd60e1bc9fa19fe46b1)))
(br 134
(br 90
(k 6 9 0x14341c81a868dda4a3083cbe0651e36295079d9dc4553f81a4e8da3e2431b2d25f8391c8389dc1e3609f53c1c8fa0f3b0389de0e751164fa66474b)
(br 76
(k 7 12 0x33c486a667cbc9798e4886f518378fea5a19214be0f030a331c865a4a319e83c84c7a391f41d231b075caa4250ed24844f9fcc76794f47d460fe53a443f9da4194f2122c9095328680c9d229f0aa8db1c8e1469f9fca707f3894ea922c216d290a7e960f431c7a791023f95349e4251a152b23)
(k 7 12 0xa4891c0682505daa5a041dce252d02852925254613e3b9f63e09780880c753e5d0ee1f87f9d90eeda1838a927719f21839e491aa651897947033cc639463b49529e4323a788e97451a42a52a25353b76c8e8614c51a9c90a474d8f8811e78d2a29123ea8c860e0a23ac848111b9097c579c59ea906fa3a0622de651c91d0f1a1d48351927159918919169e48e3e83994839ea48eaa5127679cb522b1)))
(br 129
(br 131
(k 7 12 0x13b76c6c25c5f2bc438bf6d3889d808b4a9b7bb088aa74318ea0fb8d43bb6232f0194feb112fb0a462a0c6239474a9d48788cb42952e0ba768b54ed844bd3cbe4b5471511daa8d9e932f3f8ed1db1b4fc8c5493a1743aa027d0be57a747721)
(k 7 11 0x4a9f4799469d0af3e93a295359384ee9aa59082c9f49dbb4a6a76470122a2d4ba164448894c94b5d3e8ff2bc7d0b290ad49714a4b863458a3409bd3b2512f2dc97a3a2a24682d1c9fc54ba147a696452d74fa2373f4bc48d022d946225226f4ebec4a8ba5a888c952f16cc72d42d56f214e8a905ac96027d0c72d4be37a75122244fd342064a1c4a9a6a742564e57d691529590bb54b43))
(br 99
(k 7 10 0x173263630ba2d4fa20d3b5309d5191da1c9c8e8ff33d3a2d438a925186311287418cf49a763e3b6871b11d3a89dd0d1d2e9da4ec3e9db4d14d3e9db315a86324c0fd033b063204be7507e498ea23b3d3a50c8d9014ac74244794f9f4518ce1fc5fa1bb53323)
(br 144
(k 7 12 0x287231e67fa3f0733d527512aa184ca56031d027e3583a3ea93aa3a5d0d69d9e6409323cc9913eb5a684fad4ea1e66b2144fa64b5809f4294972a6160a2a927e4627cb50a927cbf230fe42c29f3b3bc8d524fa9686ed24619f2327ef3839430e2a523ecf0cf5464707548794fd4f1e648d1b2fc1c3891b3cca19e72340a5d2a9d)
(k 7 10 0x1b83cce4fe7d0fe41e2a80c740ca4a974ed0a27d48ac441e5a083c6e2a919454d3e89197d0776ad491879943919d52248cfe2563a29e83bcca1c74ba3ec8ebcca1c8d3a1632d1f648d1583850cfe898e9741033b9199e19f2383bb66aa9))))))
(br 99
(br 128
(k 7 10 0x98ad44d6b617b358b8af978bd56d4da1c0c2d4da16a99275358a88aa9b2f4c449d7b354484d4dabd67c4c22b273195613b2510344cd57a0fe44d275ecd56afb079a68ed4343f8f71710376a656a4c49d0ea36ad45a99e3fa644e89d51a057b23)
(br 103
(k 6 9 0x933b489a74107134eabc27e26bd0718b84890d3abb63e3b41c5db1f9189d8d32fbb6362375313a2f49db6c8c717d85f17a2e91536a3c9dc6c2e912912364882ea44819c8a4db50da39d626a9)
(br 138
(k 7 12 0x127131e224d22ab0be4c86b1fce226a22a9a919c8fb40d132068987f4f891a263f9db49434ea71a3ad481a4628e89273231db1b8f8448fe6d7d8a39b45d89aa44e606139489471b8f84956e474819ed56910b72a4ea559c42f952817d881127a3a46269d)
(br 118
(k 7 11 0x13e48c9c0bf4d54a2445d6b310504eaa9122b58f847e9aa9448b598cec272b59894116b318fc6c0be4aa464e45c1c53e48c9c46d6aa6a2687030b28c823a754fb4e861633a97c7125a958f88f9313887526271ad9390769fa4b4d6b23)
(k 7 12 0x4c47b11327d7a262788f133ce4915a8bd05ecc5f645cbd91cb44897b4d1470d475528927e20ca313948d35f653626152fb91a7492a2e47da67d8549b67e0eb131521d626fb989172d454cec54bec28d52146a93c69a13e49aa6631311796a4a45d25a6c0d122d417512555473a8519b69a8e8794eaa422521a387540af646f7)))))
(br 94
(br 103
(k 7 11 0x5893a54883021d3cb19ac05470b14622c23b0193a8e9e83bcc06993a8de648df61d43aa026d21428eb1204fe25a75518a39d642a91e69d89bdc55e9e24a80dae4e2a51d83a364d424a814d5e74f8582049f20cdab1102909069d0819a93542c0626af)
(k 7 10 0x7ba743a8fab510127e81d1c3dc83c0e03355aa2444e068f844cd616113137baa4476168081bceb23206406469d09fc2ca1c8cea977b89890b9c89749c50e6a50e4b0380ad512b709f8989da0e0641c408ae6d7989d04e9634379a5dee25c4cd4414f3f40a74174731023e85f32ce5062869713f36cc5e6b18587d1273e9b44292536a64a793fa195b4c4a7cfd077990d8990781a0602af))
(br 91
(k 7 11 0x3dc3b64e24c4569693ac55f130af0ed93893c0516b5898b511e57c4c9585c841bcaf28e49e024049f7bad6270d0a31074894341cdaaf5890b17f2f92f898ef4722a89a0e4fcee9128e7b92651d629f123235f64fe86455234860f015a8589154091350cb5a39d4939120c6f79f8f711f157d8f725f158991551e0e912465aa264952124b3fa191548d2183c053b03)
(br 90
(k 7 10 0x1550af58bcc8aa0e53e47011da3b53910738d1cea48d078092341d3926a4ec768ff1791c061a771e60eab121a58bce2a44dda15f3f91f1306f46835c552386d3d0780a2c3782ecb50d7b8751b438a730d8a858ce48d87ba691391a45da4e43b9398ba463ea920644c45d63317b871265474c60251ca50ea46e2e4cc8c9089cd0ca712736ac62f3176898d3c58a1a2c66b138a81f5623dcc43b663214363e9f)
(k 7 10 0x3e91b36c4c2e82ea44fa2265346cdad30fb0c7132e86328cda246206265d0e2329b53e1c4a79faa447c4d54e9115f0123e838589d2ba4e65a54a8c48a025492741d3eaf8985493e6510641d225d0aa22d3b489f426b634891b4f9411169dcd6026d69c5c45e2629e8da0ef31e64fc4d5e27c898819da830127622e5ef3698750e215e6d538af89bcd530d))))))

set_option maxHeartbeats 0 in
theorem group38 : ClosedState 218 (0x1000180400000000000000000000000000, 0x200000000000000000000000007f960924020000000000000000000) :=
(br 83
(br 93
(br 94
(br 68
(k 7 9 0x545191ff0b282828ff3ce5a5d45d5490118439da50a7f28650646544a8bcc43d0e1a152814045ba322fd06a70f0b74e90a42ca0a5aa97d88dc2c43aa496adea64047a90f419accc5b8e654d350b79f9066243491cd602b5)
(k 7 11 0x7b07b3990e75098db4828507d838a91467dc64de2168ca5d077f9070f185bd40a286a147da98a8bc67e1a6431991a6490890d9632378af119859cc8d9bc8306120e1680cc4f61443e9dc7f9064d5210752a9f4a3199187f03ea8e9f0b085954fa13a6357c652e2668b1e6af05798e323fa5c4861a0c27d91a0e0e81))
(br 134
(br 145
(k 6 10 0x8920416c833b9e68514d16f5528a442dc8110a4a9134320ce62869f46c8148aa4a49122243b9164f9c44fa460eb509f838244c307a189f204550e6618c90708390bd55299)
(k 7 10 0x44c3c52c7c2d697070a5a18a3a4b43a69254b6b61524cc545a8ee155158ca948c93289979212969dc540ecb53f9192a4ef4783bcc388289fcd3408aa2a2a19a650eaa5148827e0f430aa1d4c3194c843d04a0a8c9120f215482a68669c1d6b1b))
(br 144
(k 7 10 0x23a2ca441dd0748ad483a6685907106818ca743892253d071da915a94f41cb7103194e885275531194e985329f23a76847e0e438f51d0ed8ca16854c87b41ca6831cccf383aac3e85f5590b46502974ea5447441a869d3b531143768614ed34f64bc7b50c1ef4396a3a76a445b83ba46865f918439d48fa664d47479a3e99a3a5d12341a760ea9)
(k 7 12 0x38d341c50a175231d20e41cfa1dc79a470738ad42763e43ced8c8b729e8ca8d438e882cb5f620ca1a0f1d1433da0eed8d81bc4a444b69d0ff505057d8a0a254653d0788cb4225471d998a18b520e760a38ec64f54c85196b7351e9a7326e226864ca76474eda6a46464544fd1c810f48a912112874ac744885ac6d233894140bb446e86698fb999319d91d799766aa9))))
(br 94
(k 7 11 0x2a68bce49cdec404fa39a932310e3d519bdcd51b2324b8a339bcc7b9233dca951adc20e7d5a84b90e217474d485adce6b544aac4659e21f198d8b11a50f21ef5102678db198590b0decf0978d9471533528e89bd6168310246d5217446a324cdea4ce0e8131881153358b9ec8c9351028d7aa262b22a66b3383a2de6af)
(br 91
(k 7 11 0xa5c4d564f88b86ad41eaf77daa42d61a1130b051236167d9e29154a8c53e1612239a3e7626e2dcec45c4d3e13f4b03fa2ced4749fa5a9436a4683aa64224697c4cab13e8e9132ad234b11f5491f2ba2ad354a919018acee1ad3)
(k 7 12 0x51c5c1229a9b546a921a22ca979abc8393e1164fcd41e335449351dcfb5d01be169dcd52336d34246969dcb62e48d3756c2474142c0436a1f0786b4c41e1e8088dc8d074889ba268913580c1c20e91a5c8491ac23b91283c351608d29d3c27731a1a36774f89f11b4f9e71510d879e68941ca79e653e2a9893522b0d4491b839cc53c15dda779190d4488b83a4552b5))))
(br 71
(br 99
(br 125
(k 7 12 0x1e4a30914eadc80a6a09d48d253545ad41c62a10e46a25461fc9d41aa499a3249c939dc4bbd69222b27ae8b527c3ea466a2444e8a7d244ea44f3283012ac9ca94654647ccf25c4a8952f55251d034ec6506b1)
(k 7 11 0x24c7b1478acec19e7d51848c8c895a88b23293ced6220c3099e43a767b54bcc1ee498914499e7b5488b0653d9135b22b3b5ab4c4496a0cf224e6122ed33c48a24f6a90913dad6771f0d35a893a8cb54895e4d48aaa45e85ea056207d488aab19a8cf2246154a8c47ccf5496ad39d869bdc40a9e328553ba624d513011193e9e65a8d34c8f34ec551713))
(br 94
(k 6 10 0x25c9390145c49cfa43cde1610245c2c4d6763ce17137ba8c839f6b71ee5490725d6221e871139a8f34b883c060643ad512ab206163318982ae8eb14060eaf)
(br 91
(br 129
(k 7 10 0x22aa92468a845a46e6770af5893b1907b699012e682a4516116b52a55689276225564ec77464a50f65593345a269a20a890892ad236110258c662b130910918aa0277122895abec7693e3b6aa0ea7b3ed3b1524b5daaba383aa2c1dd6aab16a57cee0307)
(k 6 9 0x24616d341c7b9da3b5563dd0713048a2448bd5eefb11369a7c16a18452bb55313558f7122ed13eb51da49aa5a7210f7a58f74588b157131ef4b226112a92e6b58fceda70d))
(k 6 9 0x4093aa385c5c8982469f2d5490b2ae2e152a33ce1af710e44d564f8919269f13749aa6424549f2bc27dda8aa031341e061e4839c476926122ed1fdcc47ced55954579ae1ab5))))
(br 93
(br 131
(br 144
(k 7 10 0x16e774355112e8ec0491035ad2af1a82fa7c26abcc2990a1abcfe133579e4758c8999e56ebd23e2447317e8e1cca6ccc4ce9a86c7cea061a0a470da8aa412e3796a3a24e9a25a48e9a712063207e5f15e715489312e49c8c2fc0d6e9d)
(br 154
(k 6 11 0x2bc2f6ca2071946d62a8a03450c2141c6a95120fa8d944bd5895f162a97692380876c6d23a89fc4b6068e886ac4890af41d442885131952ed8d89f3cca8d36469107d21caf5e8bd7da2333)
(k 7 13 0x3b5433ec969f73323af32b21f68328b338c9195b8b11e448cf2b7a4af414a792a45795261152b49c476af681246233473089fc64a3cb6f6b11478da3e91d44fe25a8115996ac44b5e60eea92de4669d0491d461e47d1d1632d48c34534fe1aca28ff479b8a7af4204af9dcb66609fa2d1ced8d8ed07f2c9f41473faa65a2dc5893b475468a919189d2baed48c5b85faf854d3d562dd5e266a943cb62303)))
(br 125
(br 47
(k 7 10 0x4c54316e9f17b2f12363c7c318fe54cfc2157a5053a8917a47c2f64677a28c713a9147c514ef23a68ada473531e3a16f33152c71624ea465b4f0913ea925485d106b7184a92758e2dd7af50b79985ba5d3117b236382f563339a9518184090abd13358cb4389235894140a767f19)
(k 6 10 0x1627a8ee7d29a54a447f87f17a8eb1ce64443f9068e97481a752223b5d1221d5532d11d4ccb63fd069d43a248f835d3c38b1dfe2dc81a74fa0fe6320d0e0fe5bcb5229729a27e3aa5))
(br 143
(k 7 11 0x6316f5316ea4b1c1969b2121a43512528bd98c6c2961ad30a35ba92475492661b2316e184ca31c30af5ea2f6324fca3444f617a86ac49d4b85bc3c5ba36c72228d88746e833f4351215344a32c71128c8b1245eb0d09d2dea642cb7308653d546bd918a6c850d52a0c0a57aa0cf19fa62184a2a9a28e62bd486164853169843507630f586cec28cfa2048939af64677)
(k 6 9 0x3dc5483bc64f52f9fe7b2422e8a97b83b9eb5d86a944890e236459f881a168dcfcbe2448d90d81a94fe11148c0c5ea07337fa244650217e5e1627a9f458a441de76a53f844addff23))))
(br 91
(br 125
(k 6 9 0xa909d81a45122f5eaf70a9c7d0623a80bfcd21469d0f541ac4fa23e7723ef504593b333dd1f96a2522c7)
(k 7 11 0x485da24a8980c0c2be0648d530b21643442c82a62919dd22a921aa569c7c25a3f8ea91548558d33b8a941a451209f13e6d8cabc448ee919883e93b48a8c51d2258b4e4606b0fe9a12258912839db4c45840516859469a3dc894044855281bb676a32061e4d64350344aad4b131015784ea4448aa424c835590145abe062c5a707))
(k 7 11 0x972749a962f10b1898465e62ae8eb14060eaf17a578465e67f23244b4d6224699ac455bdc55bb55208724552ab0731da44956915491b0e63baad62d38f8b134c8ca02ab04fa4c9ab4d626d146202b145c8c34d165e9520c2549742e91a934449793f3555a262609d3891aab08b3883cd0193a2cfeb10ab589ee1cc912471d8faa5f6c7)))))

set_option maxHeartbeats 0 in
theorem group39 : ClosedState 218 (0x1000080400000800000000000000000000, 0x200000000000000000000000017f960924000000000000000000000) :=
(br 125
(br 134
(br 93
(k 7 12 0x11b1e7370f3acc1c7994352e0e089319e7370c24099216d22a5c1d2a7ba7c5195141ca391bfc4a68654e961cc46eb3234a9ee236632928c92a255324654d126b32351cfc21d4a468a5458b54092a4047e8f713701aca04428fd8393f8ca5532147412465f12a3994394c1d523167720248cbe4ba6c3ccea94c1d221e6a99ccff05ea52a92e93f4a49fc052a7ba6c80a1d132f)
(k 6 9 0x418eb12e458399d5d6b154b3c22c93588f71134592949bad522c4c91ef2f3fd46b7080cd54758826c8958bac97936f70fa4d90144a8d6e08943aa43cd1283ac59eb5))
(br 94
(br 93
(br 68
(k 7 10 0x919e69f08cd050599c7c7594b41666ff0a8ccdfe2d48b4d880ccd0e13a991fa4939cbc3cd3e2d63e10599c6dfe1fe3990f332d65f5325e3fc99cbe033515348c92a3333202b59782498cb58d94b4be0f3f)
(k 7 10 0x818c9ea45499c8e0255274464f5a2885bd519999d75312598a02404854da1617c4c4b70525491a8e333f051cc5eaa911942e3e7f9ee232ff1fe73978a0a327d0ca734a85bbd41cd2b19a990b0734a87351c667ec1))
(k 7 12 0x44c9708b5a83ce4ab555ac47996e2253f8c89f7aaa42a51939867ccd0616eeb1cd3e42cf50679ce671979854839bf4a997a2ceb1123f519a3aac51906224958e93eb7a492f28c25ef54659e830e69f9fb0427eb14491922b491fa8ccfd822ac2249b58ad52e11335112b77b94701))
(k 7 11 0x45926915bbac64962274c9192b11c64a80ad47993a22559112a58f352a54f7488733dc28a3a4ea5592bb1314aa321134fbadea232b167897bf421d1a57c8d23a41e3687a4a54f512a5052d23547195d9054bc465438291997ccceb10e3a92a11287146eb8c90728dea8d2864a9ea254a38ccb482a5e414eb13eb18cb3e7ea9)))
(br 128
(br 93
(br 74
(br 145
(k 7 11 0x83bfc7996f49102204fa59d2f989538f8413f52f0fa4d663372630790dcc909218ca0e2448c88cc853528b0499a485ea6a654644863283abca5d3e5e6b17a5b9e622546132fd13f7fa8e9e48490cc60e4bc9112e8ba1aa33f63e9b27612c4b98e9e4d96513f1f921494fe9b21a1cc4c91a63908739fabe5e1255123e9f9cc8f93ea896e9b23f3b2fe206d246abe92242f714f3dc3c4e92239cfcbf43)
(br 153
(k 6 11 0x1254d60e554a3235fa42cff8e90b020d555f7fd3c298cb1f13264c1e9b2113226af116e9ac658250d312831f44af44488d3f435c754a465079a860c7483a759317)
(k 7 11 0xc123e1fcf6730a6cfdfe87a6e3f498dd63ea3052a049aa9297a5844cd57a1820d52f4f1825d040a3aa54894c48936a3262409ce434311747e7613b90b056e43c60c5e864848bd2e0ed314b9094b14aaf0ff3715f438b84d63a4d62f4b296a1c860e1934d2cf1d12efd2b2183639aaf49a8ab146d226632469932129a08946d3dfa192f7a1c365ef3)))
(br 94
(k 7 11 0x10727f1910f519ef2324628cfb1d26a41e6626c357988ca8cfb150832c91942b04504828788fcbefa4c5e64e47320ef342d0242dfe54c234ca3e84da351935c843d5fa4dbdc7f9431198fa87613990b283193e82a90a514da8e46990b73e9365d48397397935a1ccd0e0b7b99371f2764dd0c7ebcdee89)
(br 134
(k 6 10 0x11ac90b52acb8d0dee5189132452912235928b05ac566a7e8fd9b87bda6868197bcc4d89ba1848933437688b22446b242254a64bcc99978c919227e9b4ca054723)
(br 79
(k 7 10 0x34cf308d999433cd07a5cd452686137439abdc6090779846c1c47d31204ba530ba3d45d4e8fa469ae662dcf341c8c9834f26e460d640a748d0ba46902710bb2514a488494ee9210a472f9944e84397d924c9f68721)
(br 139
(k 7 12 0xf74849894b35cbc3ce4297cdc4894b4ce5e29499a7e9190c1c4c546698358fb2f294aecc5e60fa8ca8e460f679c8498cbc2249e3fa8e6e1ec7ea1691a8d2f8f95547c1f696234fd99cbc9a9e63f66691c860e1fa245da3b50a54c91a8cfa990914b897b09214be0eb512e26b499192f4860e9d21e52d2f3593b43d0e3f5eea513f26b63518b8cd5ee27f1d2673597a268681)
(k 6 9 0x64cc4c197bcc4bde7230a55ba5e2948d2469d16e979f46564832c2d2360d3c799254d4fd536664c529536463ccb4ccc52c8d8307))))))
(br 105
(br 134
(k 7 10 0x3b88b44cec0f3bda6cab0654092f3b36844ced0acf13b126ab22e9e1f5362961956323488af962a585b9571345cc4438e645a0512b50651155a9dc1b56a8ba588b5844a916b0994589155a9de762c48aad536c9)
(br 139
(k 7 12 0x22c174fa4fcd448aba42d3b7ea049d876cc55607344834a44b35514d369db3111321cb12ea46769f51627c98a1c45c8d2ac1083a467d60907488ed448cf30476ac53e41cfd3b43b6466787f22e0e9108751a1645a2502b511328d1a1fa3ea6d6222a8d5a82dcec5aa6d3e18239a2ab50fab145850dda4ee9a6d0fa1167da68978eb052ac9)
(k 7 10 0xa1c3c4a83e944cf58c8c6096a22d6e0c1559365fa1c4c2aacf19e7360841d1e107aba459f4b5a8cf3b4750e6a59f5620fab1264195620b2329cd835d16233d235a88f9cd834b4f8a58e64592ec913b3e90e42c64cece64b8475927d22683a1c368657e91fa6a3a73a5b052b21)))
(br 133
(k 7 11 0x2bd46c104d8ca98b255e19efd5a83892a53195822be268b29e8995e28d2a28c51a6e4c6268b648318bab12943f5465aa059f170b14b89b8e42865da9cd4b7266f360839d3cb122643a24f326d6a264a1ac458a8610245d2e26f35791707dbac8c33eaef547426d19194da125409949a8d28c9f59eb1246204ff48d5e9913a48cff4c8194ff48ceaaf4a81ad6a26acf32d3c22f3578bd5193eb0546bd)
(br 121
(k 7 9 0x3ead43dd6a8920e979211433faf49f9997d3f5eec10b543426e5e0e6653d696bd51b3c2c57a518c9121304c61fc8da5af4f643448d627baf448ef628d93174d8c13d4aba9691c34a5c5c465822557b0707d2968d4844dc35924649ab04815ec4d16af)
(k 7 12 0x4c9928d17acf578bd14d43e424841848587cd53e1844796ef743d7ac11ee48498af50d87886adc43e0f3545ad55626d1711546a2c4ab04a68c19a88acee3217d8b917234c5154daf40b59db057a112f786adc5a94b5eb3d4713)))))
(br 93
(br 84
(br 143
(k 6 10 0x9fa9a411235b9233dbdca991199a1c22488ccd23318e658e2e5449186a5412b6354e36235a61bc46c4667212661949d90d91bac26888a1d1a89be80fe69468ca37bac3792ac116e46a26c6a3)
(k 7 11 0x12d4869f0f2a69995d79c5c439464fcc1146899bc6c4ddee2b66551c8c24695484ea1ef174849a13e65246a392351ceb217e85190e752257a4a43f906611464d2469510e8911245c3de2f7d758a33dd499191c3a84d1d420a437d878439d55e09f0521ca33f8d51b3125a4ee42ad8891da3ce6aeb8b89525321838ed1229528d218d81ce0e83136246b69528e470d))
(br 94
(k 6 8 0xc27886190890bf479a6719378f106151cc48cc8646992362564648c91a56f22643990e82a2662144289d45b9719a984991ee893e9331e28cd8c9997e3ec1)
(br 134
(k 6 7 0x3dc9f1128b065768ba9511a4a8f728c9f9469548b2448c8f90b199088d21409a5f918f346d1f8c9852a99)
(br 79
(k 6 9 0x524999e658d493de46951e68786b3c5499195110a3086b1f5235b8d860d54308fa95ac9ef350d63b435a554a1fa76cc454d1199c7c525079187e9fe666b6093334c99a366f3b44dc8d3321)
(k 7 10 0x3cc79cd460d24f7414838fd3b54a1347e90a7521e9d23691bb43a9117e94f4eccd8321056a48c9bc9371474f41c46cff630f3578993fd24fa42c4899246d348c88985cb448bb66207f20e9b91a2228d93638f8ab1ad1f11b768b9bf4d68fa949194a3d9ee4b4fd9985ba8d330ea52b4e3ec123e3e8c1184ea1854a5746b4c64676a664295)))))
(br 94
(br 121
(k 6 9 0x988fac1132246a32c5d6264810974093244cc425e327d60b3c4d51940842cea953e839274859853220a4151f33548fd08ba3cbc8f2b6c79199195312a8ba3cc4309f562af)
(k 7 11 0x8314720d5f13025e3e9d1068d91f1ce268960aac44d6e293139187b15e8b08b609525308b899ce8e09d558f745c4c549ce1e1fa5bb04a94f8af2647e898c1616c110b1fd8230ac4a3a6691a1aa941bac5486560891a628f932f121633d338990b2de628fb050647cada3eeb0ba5b93148eb61625d48c46ade3f0b11f5b91967c4e1ea3))
(br 100
(k 6 9 0x1319fca49b26246e7e86a8c2948d9a8f33688b26c478daa3408f344c89a2e1a23c32a6c46a268ba1af354abc42c8b4794b3dc7bd748d988309dac14f91b2532341c48d0294abe1ad3)
(br 96
(br 84
(k 6 8 0x7510b47ceaa30d241d134f9313abac24ced147989d49891e837593311799a173179abc1ee9f43cda23dda0eb2d3b642d3)
(br 139
(k 6 9 0x3b50f08f162714594d21f193f53ecf1d643e1621f0b458811e30f57a8c998ed2ab333f50b4894f8789988f89cd53eab156135579f616f3)
(k 7 10 0x25489095698cf79d9c276d391bdca39da9985515639358ab1dad31ee428c28947c4c25c73698124ead348a1e4cde61e72d1e6fd0d383879bf448b4e8ecf1a634cb7d550633c34e8f4b4884e9a70779ccc8d90f89bb51647c2ddd6255a62649d25434d9e6539d7447a325ba153f21)))
(br 91
(k 7 10 0xfb1348bacd31a68906109f3e9cdd614b69a554a22c9528d632112a484f77584588b3e92b531d6a358c344a50547e7e27f1f21e244839f92d8fc2c91c4d4620e8f07bd351b310da91a0f2129648c87cc67647e370d699232473725290c4c8ca468989f43e428f1ee3deba465fa28cf71473f4851b3114f879234a7162469143ca6252751228d89c35d6a9)
(k 6 9 0x759e6fd01f52335859215243ea450f758af1fa89a8c7ea1eeb40c5c7ea7c22d5e1848527c25ce24da2dd70d))))))))

set_option maxHeartbeats 0 in
theorem group40 : ClosedState 218 (0x1000080400000000000000000000000000, 0x200000000000000000000000017f960924800000000000000000000) :=
(br 93
(br 143
(br 94
(k 6 10 0x5652378a54318de289f44aa7451858947231bcaa990a34190ea903fac5524053a8912e4f88945c51d04a0dacde17c830d3a0a568e12b4d2c651aa73141d6e3dc514faa320e4187d78a564691)
(k 7 10 0x9b87924646b10b1918b186848ac4a19a637a66429f078d054a242914eb1c3c93a444b11c886b24992c4ca28a51a0286c8e82435a612e90a1ab12a69192364a7c86add229524648cca69883becd322f231e848ceb17262909944a9070de49bae42917e8990de51bacd312254d63238693aa9))
(br 131
(br 144
(k 6 10 0x2f4a097a9d07f869e44c5294a9557ea1a4e8750d686a0251504318fe4f9f57a9112a4f94a4981aabc5eb3c9f91a644e92a4447758aa20b1256474746e52a9)
(k 7 11 0x43448cfea924a8da968722e45cb7c36523cc48c6e8e9d8f349449c6e7e2648d12c57a7c5ea52769fe46324a92f454c36b245ceb12691aa4a19a625e46afa5a54246ce91894c8d3f54911246799dc48e22af0a53fa7e88a7ccf8b94127c1f6f2771f6a93aca0bf44aa360ff3f11b9fa7df63ba461a2365d15951e37433cc1f6d22453e3f54b0fb45678808cc9720c653fc8d7ab1))
(br 125
(k 7 10 0xfab10a3d352d58d244aa52247411c5321dccf1164f9e56212b3f0ca7b9494aa7d230d19e1229528d92c70132b191c355f3f8a1bdceb1327bc8d3e123488f41ee71132b1328a33dc9548c349d9faa41d69f33c4e9d651cfc3799e4fc8d622350b05f33c899bc944f8f32fc9c4fc6c7b89f4ac8d22bd)
(br 161
(br 79
(k 7 10 0x11252bcc52c5c48962908484cab152858a0a16958a0a91a3d249944c6c2f93bb794117cc92a45b8e2b1578908b77ba44a911b448892a91b51cf21556e51ca927e5538ac692214b122e9fbdc5245f75c853323)
(k 7 11 0x908955483caa42f646b13b98e1522958e2257b1b0eb17af9fc4ba36264639189986a2e1631b3dc18cbf233ad52274751f499106a90951f4c68ba457aaf091588eb1fc9097c2c61b6d2426510d58864c356e914a8789fd8e48c4d2a2578be4a532484df0d2755206f3e962973ac2de024648a1627b9444bc84bf230f7379052a49d28a257b3f))
(br 145
(k 7 12 0x914f91b578fe9528c3b6bb2111b8b828a449990851d0baea4446562555e9f42be422bd2a4853e28c99236b1162895e9ac8d84e922b11fa99908914f8b128d5355076ac62e0769950a9913e3b562912a64216e91484a3236519191955228e992aac57b31169505225184aca4ed24476aa6423b43bd1c51b3d630d)
(k 7 9 0x2f59e2a6aa4d45ed452998bcc33d460fe67a8ea6112529fc1526552a7de7171312bd2a28d8e414a359c639fb315484d59e7d0a348834a44ba28e722a513315ec2c9090d5887f27c3f93e6513ed35286f0fd5497a7f08d35a1aa3a7d131b))))))
(br 99
(br 84
(k 7 11 0x3b62eeb10e4ac6c499470b11b10e2bd2aeb769ee3dc3292a51a4451b261743044a0d0e4a895225460e695192272899b8c94aa8e161e441a1c4983ad0dda77143439473252b117585344abaceaed24c444f25192a8969c7c28c9d8f90528651ab21cc4ece60b3f8581230b9fca49d8a320e7f1f7bbec78896c7c91102f1ad94d5282f5124e97c2f50d299d5d713)
(k 7 12 0x12742c5e8e7132022256e23e899d489c057af10592bd9e33c56226cf9391b49c85bc47b8f785d0c27e8e0e70520a46a8e1625e361ee5d27dd71f0894ba4efb1637587349d9f135ea443594628d223b485bc52a42ced1da85a455ec9))
(br 94
(br 84
(k 5 9 0x58d1c7bcd420407aae9d68e6558913121a3c8deeaf08151d23225eed3)
(br 88
(k 6 9 0x9f22e78a5c8fa747883ea449775878a27013cd46cf041bad0b2172344e8e2870b19f13808a1a5ca1c9de6af)
(br 72
(k 7 10 0x7595651d5e591571f1d62544aa756e20b4344d5f0b0ab78851bcc51c2d13578a30fa8fa547f0ee459ada7011a69187b20aeba58ab2bcd32c89d2ac4fb4ce64fc4055e69c8de21a70115e7d9018fa552ef70f75b8b74ba248fa2647d13698f744c7d5791f44c45de24fe3e8996546cf)
(k 6 9 0x22657c2c9fbdc9bb3c47d9e8306f274492267f5784e8db2323e4de16cf51c048911f8088fc043c4fe9f6990110120313399b55e99))))
(k 7 13 0x12741c4fde275889a742e93b3ea44579fb0140c5c798f357845abcf33cc348fa263cc939231357a7c1631310b9f86558aa48988126a4593e3ea45da808a30e62e8cb9558c5c5891376c355ec915e3ac93a542be26245d6b190812aeb48ac61ab7))))

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (startR, startB) :=
(br 89
(br 128
(br 105
group0
(br 93
group1
(br 87
group2
(br 99
group3
group4))))
(br 88
(br 134
group5
(br 86
group6
group7))
(br 93
(br 116
group8
(br 134
group9
group10))
(br 78
group11
(br 68
group12
(br 118
group13
group14))))))
(br 101
(br 84
(br 134
group15
group16)
(br 99
(br 88
group17
group18)
(br 94
group19
(br 134
group20
group21))))
(br 95
(br 129
(br 128
group22
group23)
(br 93
group24
group25))
(br 107
(br 93
(br 129
group26
group27)
(br 129
group28
group29))
(br 92
(br 93
(br 131
group30
group31)
(br 105
group32
group33))
(br 86
(br 125
group34
(br 131
group35
group36))
(br 116
(br 77
group37
group38)
(br 83
group39
group40))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 :=
  fun r h108 hp hmid e0 e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 132] [102, 104] (by decide)
      OMA.W315FirstRed.red_start OMA.W315FirstRed.blue_start
      OMA.W315FirstRed.closed r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e0
        · exact e1) h3 h15

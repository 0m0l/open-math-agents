import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →     r (Fin.ofNat 217 103) = false →     r (Fin.ofNat 217 101) = false →     r (Fin.ofNat 217 107) = true →     r (Fin.ofNat 217 97) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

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

def startR : Nat := 0x40802000000000000000000000000
def startB : Nat := 0x200000000000000000000000003f0a0000000000000000000000000

lemma red_start : ∀ x : Fin 218, Bit startR x.val → x.val = 114 ∨ x.val ∈ ([107, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blue_start : ∀ x : Fin 218, Bit startB x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem group0 : ClosedState 218 (0x2000040803000008000000000000000000, 0x200000000000000000000000003f0a0000000000000000000000000) :=
(br 140
(br 94
(k 7 12 0x590f26384193502f510629c8340ba44a51b979218f8fe4bd1f05f19d4f0f409211e48b6a8a524c3ca1e8fa5ea7639f429ebe46d0f418469035f094d054e992390f106812ec5990675a59943ecf28291f1fc5f399034098e18f1d1e90f27d168904b9aa2240d021fc409d56a1fca59d54a8f)
(br 82
(k 7 12 0x3e91a47c8340aec4ec63ca4faa704f9c5724091f639fc3e9d421b215d83ca2640ca33b2649ea1b05539433547bd9482984fe3aa1474a0a3a442ae48291f53b1eae1728fcf51d2272da18ce4a49b2e54913e838d881c147aa06e94789491f82a9c9690d4b642bb1d65e4d0f7979aa13f571161e53f431f67bcbd720f27d252829c58e93)
(br 70
(k 5 9 0x2764e481c7d12a911e40c8131d12b506f2463610f949d4891ef111f87f428d531d26b3)
(br 58
(k 6 8 0x19432a9c5aa0c409aa8916a4a4835484f18d0353934599ea27b0f46e3e2a4b5819f489ad210f377c85b40c7323e5240dab2d2060898799d020fa44c0daa207692d51f1d)
(k 7 10 0x404890c33b049a9cb909359893539450b0518e50d722e65a276949fc3fa1c948c759a4cfaf90c6214f29488914e8582843e06894388522482a9c43aa526d514e549aa5a83de1e7d089ced4e850f72dad63a810fa112b57a844ad44454e7d1f818d12b304b4487211b25984fea74281e54e8505f539f52699)))))
(br 122
(br 150
(k 5 8 0x5aa643c92aa52964a93223d4a21ca5ac66b010a72c47323e6e29247a554b7f858d2d8ef9)
(k 7 12 0xeb1b097c6ece3fd6b1ff1b0b17fd5e062253e5b256166ff7b9432cc3ca7e367f132454994ed4a18f157cbec525522a4a53f8295fe7d20d2611bab9e54e13247c833caf4a08f31d5888f17a6517a79448791113cb1c3ca3c4c9524f4bd5899602204ff23c4098f1f48df30f1d2264e93f847a644cc044aa4ae95890d030af61f1110f88c7512b5))
(br 116
(br 130
(k 6 8 0x2c448a3c2963ab90bb97885aba4c4488d9a5453286948ca547af4434b99395723e6e1599bd7c564913f51f4f20c0c4d8e2106b529ce609181ac4ca194a1cf45acad731f)
(k 7 10 0xf91fe438eb4903e94e7a959129347c7fad68d87fa528dab93d1123a9045c966235623fc8f3ad252303081bfc44a7cb62a2a2a86f711f2729f1b3f84f4acb327e42bd256449621fe8b224833a84a8b69cc7147ac446a2494aae52636479d6060fe7d0949f4e61f4ca40cfd52d1e7514b90a257ab5))
(br 128
(br 94
(k 7 11 0x8312234a7a8f26c348479cc93106479367f488ea5927a294bb1324f90a26439f48294b0c687414e6063488fab50755887d2eaca293430b62fca6972d6391e8908d2a89f26c23683aba1e63863ac6db4b3f4d21525ac4cfa65)
(br 50
(k 7 10 0x9143c87bf44191a828549d5f2588a90c7a5ac4d32d14e5a88925562123419d4894f84d1a5171f0a72c61e1632d48c439631b1630f4192343c694cc445c88f5887525233a3647ac48221c87ac4589a53303)
(br 130
(k 5 8 0xb914a7c9122257226cd32d08d9a8c752c7cae93218ea5234a63551293)
(br 150
(k 6 10 0x2e4b6a514a9a9f424675296520dea1a4ab92bea1b1c8f7ccf44f4a7638b147a6c1f54e1d52252dfe57d111572934b3a92ab116a3ea658e5c8792c51e89)
(k 7 12 0x951f431a942083eca512750fa14a3e96c6914e9e14a7d9e84ac94a49f4869fa247039e9041c54a3e94ed2510ae9f448a073d9194d0a64dbf424725818d531c8949cf61e790a5948892d886ac60621a8988ad43e8a52a4548f29516281a3e9e04d3cac5360e44fbfd128d)))))
(br 92
(br 130
(k 6 10 0x7ecac8f91d3f65721042dbc44cbd0396885254a58e824d4a4aca5fb6112f40e5624d292573944c342441a49a895a86f3552a1e4479066952a720df272830f44c2149fab92d43d4ba1c7df33d)
(k 7 10 0x294256a53f8fb639f4a087f2d5ab0d112a794f132897f9ee2d6071d1aa2572d3182ea253248dee2569ecb5fa0639da9444a65f7211f65289689afd8f88787f7dbf47ec7c9ecb4d21eeb30a67ba952612aff2371f1130f81ca4134a09438fc3e7a2432b19492a8687cf4fa47dfa157253438fcf4438af932bb90cae5af9))
(br 134
(k 7 11 0x127412c4528a51f74d589a4538fa990d2548123795899533110997f9035a8934b497cedf64b45ac0e0b391fe2ccb520a33a94548d226522652267b9f454a56d616303162694783dcfb3d4ac8fa226597ca425f2d6392925a5aa6696445ee24447ad6062532d1219797c4865f3b7d848dad2f207394860a89)
(br 146
(k 7 10 0x96c4c499e44cc84b50c77d81e61f29818a97cd2c2d652fd24244cf725a757c8a59faa9234958feb59488d23b4b589c42a31d3548eac6723f47fad68d91f039483ec8c1bc739b88f8de4d6a9fe2c51f2d7c9231947ccac1fa6e2295)
(k 7 11 0x48cfb21e4287ec6e3e9b1624691310afb639116aa247c887bf4f90b1878fe223fcf94288f81cac7b9f60c6fb8a86a974bd828fb0b322c9f268499357b0594863c3c39bde4225252c3d130d57b8ab90247cdc59b55f285137355f31f10f4791b8fc0d2b3d))))))))

set_option maxHeartbeats 0 in
theorem group1 : ClosedState 218 (0x2000040803000000000000000000000000, 0x200000000000000000000000003f0a0000008000000000000000000) :=
(br 90
(br 129
(k 7 10 0x7b88d588ab9ac248ff3cac4892d9bc8d96e8b035ae439a25322dc8fc6d361cc633f44763e87ca52a87137526529d9290a76f1735921a5c887234a64a4b9abc04d61c4652d616c3fab8ca8ea5ab93aa7c235362f54a0963f2f53215a4ca2d12135a7a7ae909b90ed291c643c91982a644660a2534b20a8c97a8b74a94ea0c30d125406530f0618689b4f6534b1255e84d4a9cd628f)
(br 122
(k 7 12 0xfb4b48ca46f711e7793e9d92d4663644443933197b90111752c658e11f490c7a4d045052b2f69337404e9b79841326b27c4de236f99818d1e7f25b6f8d9cc0c29922632112bd2c6034b08f44879294528c24da3cfe22c1e66e4deb2749fe360a59e9fc5ea258f39)
(br 94
(k 7 11 0x1629b1f49c81c5369129426d22499484d9fc2a99533010a56389f52dee23c8d9ee9f3a880ce4733fc642468323cf20754588c9c4fe8f52847887293fc3fc6d36e911d8ca0211d8c8f480905749853689)
(br 136
(k 7 10 0x22669264639deb1282f70e65890f779277bc9443dfa0d30d11b4da54ad7bd2420d321630d23693c8d0fa789904f3fa1cb14dc0487889d76020d48313def19091869398ca1e4dcc77f9370998cd75277b858a6c86a660289)
(br 143
(k 7 10 0x46c94a0227dd32713e1842e94b273fb1c1d44fa58a53f48d9295bc164e8b12a145246528d4153e7305288f4b90a1e297217f82af2796a0a7f24e3ac85fa1170503ac14fe225171b749a44e45c9d53e21c7fa029f14a4e4613f86944a6d8e5b)
(k 7 10 0x8918e4f1726aa1b2715a4d90d2b53e18e9f7d8ad24a712e5fb2918e31df7392824164e1254be969f7b89f1fe36e91017f889399014bcff8d80a5ab8529e6727f4d93c1d53e736392127a3f4ff86ca45c9d4b11054a61a90a24d32d))))))
(br 70
(br 140
(br 99
(k 5 7 0xad294893ec56843ab43facd0a26c44a7d7a29526f7)
(br 135
(k 5 7 0x7526c6aa4c8f2024450111303aca1c24c8f7dcbc444bd32902f7)
(k 7 11 0x5497a29513429fc2d97a3a926153133fc0489a5e264a92960211f4b11f132730577aec295062b2871125dcbd0580c6c1ad16529122dd363a46514ad51294995943841748ad137b0a3e0a49ab837b548f0ea19d121df2929e77b548faca1ca7889778b694a6747ba66613e7524d230310a4d86f498ad2a50e24c429262149354accfe07f32c6c8da1b4909194c4456953030e22b4e632af49492f86a4d3ef7)))
(br 116
(k 7 10 0x54bfc5ebbd2715a5e8b326d1d7fa52f71254057b1b06f86867435fe09394adc2c5fe8699d3646c94c350e4950d4a48093c569cd3e056deccf3316e529b51f0309f32963478bd15b37435163f4bd3988fca4b49230d12227cdb378186d1627322c9aa3a10a5ea3e9f419fe3705)
(br 128
(k 7 11 0x564a79672cc9aa7ce72713e3fc6c4b49ebb0de53d6204f19d376d53e9610eef0e69f28e8facc0c2a4b13987fca46924cbd5dbec58eae2f6723545b99516514e620c9928ab12957614a2dcb49695d94c7cbd8dc141a53222c7f5994b252d523d4a0fe2f47f47c9c5653647c0d62112ff195530f)
(br 104
(k 6 9 0xacc0c77a4af7047a551b81c750d12dbd98e2932d7e83984aaa576938ebec9d8751fe821ee7f2262221c54a563b0f11d3c85b9d53205dbbcd32d47c7ba4c95a1a9bc0e5305)
(br 134
(k 6 7 0x23cb13bc928c7778952c6072918e31e5a4987f2ed4513647b1e72fb12d49e5e18f3b17b36c0e7305)
(k 7 10 0x9b3ec7dc5416e937d89340e2a4acfb7eca43f51f87c448285e926fb3f4294b629489a445705949511df11047bbe2a10ec71de8f88c3e92ad049aa5fa244937b92b1fe49a92bd0ad7bcedf615b490fabd0ada4c0e4626663a564cc7b9fcc756c543dcfe638ab98e9b8ebee7215b56bdc569294ac0c7b83148cbdd3c9b4a8411ff4956c3e2325))))))
(br 65
(br 135
(br 122
(k 6 11 0xa71325eaa4968a95eac4308f9465522a44c99c8b9ba044c94a1174b12d264a5a697aa98088529ea4949ca949bdaa622296bd8cc6c4f495528bd1fd628f)
(br 140
(k 6 10 0xfb4bc5cbdc498f9236295aa85166939e93b13cf78ed2c5993617249cf52d52c54529261347bd0df21ab652265a112792aef78eaa4978b32364091ea5a58a52262a2244bc679da1d52bd)
(k 7 11 0xfd3ec3c93247df224d27126a994830a4e54ca5133d0a7a2df253c897dae42167a1133711291d0e5a2152d7db4436853a6d3d3e8d5969115e8477d81276154ca5fa11d54c45ef2513617a2444ea70bd32ac426c9ea5126355295e99c52a3e5ea2e9629c9525ab104ea50ca88be5230ca9baf64e52cb713d9d9163c8a796c6c7c89352ae48f93234962652f55301)))
(br 140
(br 123
(k 5 7 0x264f524c13eb9499d41735782905474ea1525c9fc86a453285086a7d268884cc35eaa5)
(k 7 11 0x54a9452e5ebd10a27d7a8911e599d44b4968faa92bea7d75f257dea0b32a50ad510aa57789f152779e5211f277c4c295dee95e9fc449361f2d5204750efab8ef998fe47cefa2af5522dc27c8d32414e948490d2c5e9ea8ba9e77ccc779016a973570bd9ca464161b2f52aec1fc914350a2957a47d11052a3c9fa79218f891aee5ebd8094b1358fba445cbdeb1b))
(br 130
(br 141
(k 6 8 0xde3fa9452a7c4bc529a6032d1692b29ba875774a1497a2ea1852d866e48c47a9602bd0fe2649b136a54583fa953f1f)
(k 7 13 0x27c214bab905642c34948fd5ca1b6310d5b823eb6a534847a1a6d4282951f015ea2c4350a2de3e3a57a7305be5b013a65e4a5de11eb12962657c5893252cbc55e52ef9e8294d32d044d5cb99c95774a142960274af66e12d32c04e92e63e0b996a149324e90c7e1abb1728692f173574289f43526f7))
(k 6 11 0x48c4350b6310a5e9cc49cc67791547521ab92645dea23d7a23c5e93252bbe5a21b2124c29daa4c8895894b2d08980af65ebb0524a37d21b41428978fe9f4984fce5eaf7))))
(br 125
(br 50
(k 7 12 0x5042b33d9cc1443d4e5349ec14fef91331904c9ad4e2dd3631d3e18e0fcfe9b18e9f34cec1f2a71d4b16388f5d88f10aa710534a6c3e58e9f2b89f214da1cc43d364fa15332d0bba08c70a79e9e47f82ecb61e957c84ccb562f50ff214e6448c7112674d863a253e48c7eaec80a32c743d1ebd)
(br 60
(k 7 12 0xf50d2b711231cf53f858a24bd0fef5318f52f539132f7358852f47f99c7ba4f2f39a9c7a9259689218d2b878d12147bbd5023dcbb6a8214ce3d4fea563a6c2a4de0b9939fc5cc3e2e1fd0f1211b4de48cfebb95a4c4bce62e5291213f4bd398732e457431023d4ad39cbdee0bb370e74363a7c4d93e5895a15b0f14e58b1d0a0b1389cc5889b4b62ebb43d262c50f162c77a8ad24e36a42bb43c91b1d7a8f)
(br 130
(k 6 7 0x86a6c89112638449b4d32d0e625e9f7b85ccad76930635c8e627c8ca9dee23c895d89f26eaba3d8e85)
(k 7 11 0x29444a9c3aa52930937b98f3b3d42c4a929af94283ea4af97a8a927c5dcad260b147bd427dee5da4ed25113e4d8d13e4a4a3b570f731d3f3b428a90757ba7c2c57687cad264e44abe5eb41047a1493878498f5318eaa513f297bc64a4a5e296c709ebb908850ea730a92e8d5448ff2e4d53fc3c4493e47b1d2a1cc47aed0f21e47b1d632d))))
(br 130
(br 55
(br 86
(k 7 12 0x872249117228a1a2ecaf8db2b434d32d11622cc222e4e398894ac8b5dc7c117435c92f14a678692f63a36237438f8b918f393e65a1763f916b90fec70f9b0a7a74904639b6ae8529e50e768f94e4ad0d3890d29e3fae44f9163f6562baf91947cae23d0d36a4c27c9323cd24348f528a09364791249d7c4d6a27c90d949b52303)
(br 74
(k 6 11 0x2970118f0d0c20ba86a951646ce646cb71f0f93a54e225663a562851164ace67b92b4061e256d163a4c355f23f4d52951d073592265214e52ca5a2252fd1b5d24a48914a74a526d2461b03)
(k 7 11 0x1d43e47ca4d4e15f9ea9c53bf4ea0e61cd260533d3450d81a9cda9103cb1d260d28b0494f9171b0ce8d86945c353625a3f9a43c89f3f916935c87490d389170347a943a54a27d664343283986a3b1926e8d89386ba54e2cc4f25a49b1c49916a55ca145884fc74ea14e4f9d45393e852689f0b62e50a0b6b9215aaa72e88193eb3126b127a40c5b27a7348903276e98ea9cda89)))
(br 73
(k 6 10 0x4fa24951452553e7335410f9ea729b80848a5e4bd3ea768853d5d394be32c7080aed03232c7a590331e4614f0187a3c22487a154e528952248ec653eb9)
(k 7 11 0x22a7f2644c86520642ae50e39a9c1b9019690a9b1032154e27d72344778d32d56895cb44fc0c9759099438ad4787f08fcdcef34ab4b14d91b12d174eab90fead112bd4fc8c4aa020a739a444fa5421f4b2ed2a5b8f8a71a2992c45d88b3aa560646d574842ec3d0ab70b74a88b5683fba51926e3f916578d8429399eab5194058e4b49f1fa56a2d72a5)))
(br 73
(k 7 11 0xc71133d2e41f33d4a9731f1fa1f4a61327d255372522a264bd5144750ac788bd452d153e8264bd42b1dee10ac77a87d08923cd5113298e97b4b1aa4a51f5c94f92cf6071904cdb58e2cd162533d3082c8fe63cf49b25a899388f354b98182252f96bfd5301)
(br 77
(k 6 10 0x18e870de438c72ebe4908a97b8549fcf5405f2690612a4fe0f57ca539353a040d301358fe19c6b53a641bc673082d90b93538813fcfe31e02a52023d54a5849eac2f91ea34d6447d255ab1)
(k 7 12 0x1152544c895c8d2ab70a53dcb640d222c417cb675448bd17a63058a22911625ea262a5b3f92f2dc288ea1d49a911ee9935a9c17a5d444b61b4445de2c606ad488b10ca42a9c539f5328716e238132695bc9c3bcf552c5459859cf4baa93f852a543289923accea0b33a97aa944a2c2f46b5395a588b12b6462b5128f))))))))

set_option maxHeartbeats 0 in
theorem group2 : ClosedState 218 (0x8040803000000000000000000000000, 0x200000000000000000000200003f0a0000000000000000000000000) :=
(br 130
(br 141
(k 7 12 0x48493c0c4a55abd11222444c8487ac21ff434a94f29569432428906d5392e2551b2912e46a65a2083b0a42fd5cc7c4453993c348fa7a14a2652b3b1b53d0a5888ff8f84fcecee8d0e24688d122893693d19532bda1826d1b1147c4896abd93c044d89b529594f8a508928c37a44a5248eb4f0fe3a9129f2b84b91ad12245aae44d63e4065e3ec9b4f995325dc8d112c793797a9f1114a2f8a53ac7d0719)
(br 157
(br 92
(k 6 10 0x23e5d2b4fb15a710b59e897a0c429226f8689f10aa510a6f31890bece24fc6b3fc9c10a449bd4e0de9196d3e4341be5e5b43bbc47c8fcf65290a62fd)
(br 134
(k 6 8 0x24298c4425d264bd4a4452122327bca6424c4854aef49e5e5544a9135188ca4474a2bbe5e474a55164f39)
(br 86
(k 6 9 0x8fd0c50d3f372b23393e5d89f3cbbc889f214491d0c3890ea72a68193f372461fe6e4f50eef949942529cc8df6252518f96f0a794a72670d257d1b5998b1c56d379191148ddef1)
(k 7 10 0xd53c448daa78d351d2463bcba2f493b547795e523bde33d13714aef9486aa246ace52998a54106d52524cb1d4e1125d1e26d1124ca5295036c452398a3e8d518536632331c9927a46ca54ad10895e834cd45ebe55911a5657b29328b524c93974919b42d512bd1261129b5a9468d6a824e8dacc547793e498a1d7cef3bc8de301))))
(br 125
(k 6 11 0x11d2332f48cb581d6866f4fc50e2a9f9183b95a733546895ab997897ae6ae93024765a1a5f2956849d133d113150899bc86021de37abf29287230e32f8caf42d64e4566e2546f07751bbc51a7e4703)
(br 129
(k 7 9 0x1150f64dc8c1134d4e6473d1279e91a2b4b97c96b1de469375794c7c3fe6e26e3a4a63e24494ad64f0d046a8eb25bd593d89ca6a8d29a47eaeefa58ef2ae3bcad255468d5d8ef3fc1def1918972ae8d0da51875ff510accddfe23aff444acd3646494dcc414f3f94851d44bb9b8b928e72564209333711d3a8d65a88521c935dae6af19)
(br 140
(k 6 9 0x809df2916656cdc97849b1d438f8930d69fab8abca4c75ed2c568775caec444850febd1434451a2657b2932939167a5d5d8e9b)
(k 7 10 0x224d11aa56972f90adaaa7b2924250e7226d4b9497247da2112bd9ebbc3f9de43c954d88fcd539369292aa8fcd4aece51a1aab9a249b8d513f29a18659ca6d7a26c354654d8651cd12bd9ec0427eae519113d9533bc56878ab51b57a58893444aab4569dd7647cb3a1f111124e468a7244de69a8e89cbfcc74a4f156d5d3731))))))
(br 125
(br 142
(br 140
(k 6 8 0x2d6afa8e9f04f31e970f0e3271e26389b3793f2310f4289916c204ea949c52620428de27509e3baae9ca65ea4a57b2f)
(br 122
(k 6 8 0x2063f95f8791b4fa6c4c636fd03aa04f29c8712243fa1e83294a589e27c6f3fa14b4ab2a89f5e2a9)
(k 7 13 0x126831329b14a49893a794e152632825a91b294d87717a4e56257e529b929c44c92f9d8a92650a8189d96499498774f487a6e4a7d10a2169e08d3547e354c6792929094f38ca494a4299282a93b86a9e44f98c24e429912681ca53695038aa49f49810fa09c552931069eb911398a1a454b50e663a3692162abbc50a2a4549dc147153aa7d26136a79bc2d9469f818b54857a89)))
(k 7 10 0x2270108da494928844a369a31d3f1469f9d97b150752f5fa8781bcee26527494ee1b2f0a92d68e379134564648c89a2aa512e51a460fe9722a9b529a67627d152823f4a346c34549130f4990d146ef12a449369f1226f8182253e53c057b29))
(br 140
(br 142
(k 7 14 0x264bd21f130de8fc0c4f94e48c99ad70f27d2f089bf8b929ed648e5f954c91316b03948c72d57a2e45cad42cd125ea9c2e52e31d26a52ae2e6d697ab208d3591229dad574bd269f2d8970ae3998eb329c53906a53dd2c28cfa448a711b5723ea3818f12ae4f89aec21f6b338b52354615738a4b5f81844a06992f6469b)
(br 124
(k 6 10 0x14a53a5c43cfa56bc40ad94d5de2253574185c97a9f12949ab43c5264b906a52d824d06a52b4f74b12e3f506bb0fa568ad439325e8a921433a0c88bc66607d92bc6069b)
(br 141
(k 6 8 0x2b4309f489112810be18c97978ad2048d87e0c568fd05b3cab54a20c8f8634dc9ca546ca47e84299489468a729494944853ea644e6ba23491aa90144cbb29e5212f7d12e3dd9c4bc3d12bd)
(k 7 11 0x27e469514955b2916a4baf478c4c43451bc5df030854c89f9497a43ef62d68e2f5290f18799ca3b59478188115a3c4655ad1b2911a9912725e8a949022358ebd91a6c9b85b28e7e3c4a3bbe2611f9fca4992f646bb))))
(br 145
(br 77
(br 94
(k 6 8 0x7d204d511240642878f5410fe8799407d8aca64a23aff748650dad516613d3eff80a34748e94464a194c71298f8993f912d51354dd2ea5bfe02b5)
(br 76
(k 6 8 0x47487cf4d13bc1b47d888b520e3af50a9214f22a2949f5e24756a4a4bb2c51b250933c892c3de25a89f1dd1b01)
(br 67
(k 6 9 0x92bc42b495928c780d447896243d1b6d0f231d6a0fa56d243ec95e21ec44a8c44af66746bbc3c56246ca3409253a51b1d07d43cca57de2f9)
(k 7 11 0x13f1d13e9fa3f151527cc3c87a3e1fc0faf5496d66714a589eddf11236788779fc9f6ac044090610f9e9f52e2c43ea9487a22695a9114685da0725202929f41d295a4a6219c9f80903444358d524d3f4d5764a8d1d22d48da4a621f25b16a6924e4aad2066acf45b29))))
(br 70
(br 86
(k 5 8 0x115166a59769a92546e87292aa564c74a64a4c4adc9666788f112278c9e9311)
(k 7 11 0x11d2231313b47e3ae903798f4d21e2227c7faa53b1524b93e752264aa1e3b3111f6aa52439395e84c97ad59a87521d7d1aabd8a82f53ed523effa6c043fcb59471fa883292b313a447dab0106ac06d647d466b9d840e3a55e227f91d4acc47fa06328ef015ddcc89a4a23e9aa8c94a96021dca4c4c1ad672509f5763e49c05fe3bc850a377c7c529bc5994a77b1e22d1))
(br 90
(k 6 9 0x97a5c9f17a9a9aa8e9c451a3e4f4ad20288d6cf613e3bc04a8a1f1d202a1a4f119d87fa5cf14d5278d9fc5184fcee22ef)
(k 7 12 0x13b1c46abbc21e36a90ef475625293b46d52830d59e8bb8e86d58859bbc20c873eaa47f4c86883ed0dea93528b90770d6ef1fd321fcef439f41edde1d4f2444ca89518f51f33d222b99ea9e9b4988e94c5122e67a2a5eb1d4f89ea4af91de2a4ef7a8ef24c9f92c455af11222ba7a9f42eca57aa4f1d389134d45293f4313f7a9ec43e7a1ff357ac6cfe1fe0ed46444bd1662cef6f587c6d5297))))
(br 135
(br 141
(k 7 11 0x3a8a5a69214d532f524225e02bd1015e8852f65e565314f468cd652d507f549592a5365e81e553311594d8a51f4bd9d552f17ac74319661bd1a132448fef5344ad9a898a02265a2524997aa5dfa16b9b93b0fb8f1e257a4bd4278834752e21d0b3112f014d9492cca4af62f56212f7b44bd4a4883164952669499489a6c047e885254898e95a2b48946cc55311)
(br 157
(br 136
(k 7 10 0x4c4224ad46c5494902344896aa5c2b456985eaf114a454851de795389aa34f1518fd5687f0d598a6667135468f2a3549ac8088d988973c5ea295a23bcb5234f1569ec4c4653be6e3be521ec670f2854558e14d8ebd5e29b)
(k 7 10 0x2426b0d14f54a404bd4f66b2908d11aa9868a34f52a26478aa5ea2a449a8c5196c7b4483caa4fd16d72262814344ca6ef11fac74dc741fa5b5c8949e55a2b44bae63e27aa6d546a8ca971524d9e602f9))
(k 6 9 0x4d5290ea7c93d2263a0b32b51a9312e3bcf6bd94d2c23af53388ebd65e4bcf93bcb628c548b6c95e36b0a38fbe4435251e2a3b5c748e86b5487ac7525788792352542bfd3733)))
(br 120
(br 136
(k 7 11 0x2774f11a8aa529b1513e89d9f4ee1de992a4ca26f1b4cc184fa2a4b33b4d87b1fc99a6ca90d65ad361fcf7270fa54c6c77cbd130d13e5489a9533b26e2d73792a6e6608399a6e0fe830fb37bdaa453d37a6d0c8e8da3ecd636f51294bcb63bc3dc9449e1a77e1cde0f63f06f4d93f3b136a4a4b2909bb6897ceea277a1e6ead)
(br 142
(k 7 12 0x9b1ff1b11b1321a063cc5128d89a4c25ee914ab99884c5128d06b4f8fea989846d1c2251a544fa811d253d72a513e5493685038a947d234ee235124da4e1b3b1722d28924f1b26651ce61a2e43aa522a5028998853d4e7112e2f9fe2a4de7d126b90ff14f439bcfa38a6e4b030af8df33040a24e3039a881cec25d4620d6926a4b3fc6c1acde41ccd5246c818997fccc8d86f27e068aced36f5)
(k 7 12 0x49d0345427e8e52927130ac9533b8acbc1ab3109925e9b25046c0d762a4638ee4fa36972989829b3128f251fd2e4c6daa908d1d52e4294d7ad0c25e4a1b47d7acd636ff016ce29ea93290da4ecfa13f4b56c9626f9)))
(br 165
(k 6 9 0xb686a37011361dd1a9e89b5e8418eb1b7e94727aa586ca48f929898998d87ec6d3e47c94c6d36ff21a9294faf9fa93881c35360953b9eafd12a44a344390394a6e631d)
(k 7 10 0x11b43444d0314b0d9d9034dca440d36ff17a7ac743bd124a93e4d83e9a4991358d936894b8ad3be0627c9707f27e769b93c44889114da4e1dc814741e6622c461a4c467613626e3eff24b1126a938d54a5371d81898a1a81c74ff21a98c463741))))))))

set_option maxHeartbeats 0 in
theorem group3 : ClosedState 218 (0x40803200000000000000000000000, 0x200000000000000000000200803f0a0000000000000000000000000) :=
(br 130
(br 68
(br 119
(k 6 12 0x28ca72228194e4dbc45887f8ce47a8ca73a97a7905c9143a9334d5390317234cb546652221947353a0ca2a1a26e625687551a349391a4ed014d93b0b6369d54e6f)
(br 127
(k 6 8 0x3ec4592b31cd48686d989675687512a3191718e021b51d86d45468d0991bd4e1fd2a22f2346e022533f091d45f75715151c0e6e9b)
(k 7 11 0x8f464589e224d114051e8d1012e95f4fe464066a23cf1889fc57cfe478de4552b11f574993f4bc1fece3ac9c45d1e97d465a26e6f11a8f06f31cbd7afb2561e25ccd52b3f86f4dc652e5f64fcfb46636e70a38c9373789ba6c2693589a351f031234d4fe124a346851995d2194b6c6cb97385b1266ad5c8c88746a8e071f)))
(br 86
(k 7 9 0xfe93094cdcde8b126690f90db2973a540ca7f73847bbcde85116478479fe4e23d1f11efb23eb6bfd3617a52d7c9f91e578c8459744a48b959cc9088f22e2a5667b39779e451672545154a6264e491ca49ca26ff113a8a3ebe2bf311e5392ae7e84aa275f3fca48211398ca4949e5e28d)
(br 74
(br 143
(k 6 11 0x1d54e5290d2888ea8d2323b0d248732bea1c8cf32923a1ff231ccf2136ef41ba4f906d3c8e721cb7469060e691ada552034532a64778977e83f8bc3c87f4bcac939de7e9dd4ab9)
(br 127
(k 5 9 0xb12151b2530307f40c858990391dcc8094ed1222585ce49cac428fe4a496c04f29b)
(k 7 10 0x4dcfb1f68db9c55c9ba56e77d95748e275f12624d11898b73f48d81a3c989d23a61a1d33746c93ae62a1261b44da8e073905b7d87f89be67a4e5232a251c34e711b9ea6286bee533f08bac51a7e8b70a3689213ba4c688793bcb5f64a4b973cbc8b8e6272b74451e174a55c8990ee96a22832361a1cf370ee738f321137819118996e52ef)))
(k 7 10 0x9b12e751d20f2d143536434d1136368fee953a141fd7a36a1a2f47ec650d328652029b20642a9c8368a64418869fe59809031fe1e5de9b0ee8c90d44dde8374a943c88f20e3223c779fe9b1330d086a6f034d94719328809e48190a9911ea368a347e8ea21a7f0fed1428830d2464f2971de20dfa591034b93d4298c86a2c7e8fd178ef9087f22cea1265d3c8899fc8b429dd4ab9))))
(br 125
(br 148
(br 94
(k 5 6 0x3bc819199f96c8c9193588cd2e2745232fd07d8095b21)
(br 129
(k 5 7 0x3bcb5cfcaf9de6d26246419d1b5f479dea321afd)
(br 115
(k 6 10 0x5c9131d3f41dea3449b44853223a8ca647f9d45ca4a8ca05467d15258880ac48c9f5468d23612e41194208ca2da5896a376948562950b14a84a9fd1a46526ad)
(k 7 11 0x6d12afd1aa7d1fa57d2f8ea3419dfe2beb99588d1e4979790d12a5cc5ede48541162484f31793890c550d9f87fcac89dbd2721b3fa4a4c8b82dd46ff1d5de1ff17b19434667e2871b4fd690b92b5ff213f4d21524f52b17454ff498952c43453d8b85ba961b4113f51c54ef2d))))
(br 142
(br 151
(k 6 9 0x11939c93d241d57244d342f9ce42a6411e718caf42544aa266224d2d688a5a8ce72c32d215721326b071a5a8e335113754a333d)
(br 127
(k 5 7 0x139236afa6c17d468daa446cc62434b8bc5495846c5c28cafc869b2ba589b224d144eaf51)
(k 7 10 0x28f0d44c506b7171622362e45e7a2248190328d3446c5c99262bda3a3c9089945d360d7211324ba550a1c4a3a2e8921a214f58da55620d73d22a4dc842a24944ac4de1153ca6c4990246a8c2ddea204bd4487c9fd214aac51f4f095a4cf522e9b1132e8514aa149b9e2b13f89e9218a9e481ac4de0bd539367914e9510246a8c9c9ea2f5124aac51f5f)))
(br 124
(k 7 10 0x17a8087a9fc8f9ec94aa93d9c8b727f3d49e4b2d24616e8f2549217423c814dab5464f46a9ea4b52a5d0c608f7a9e62ead3fc548a85eaa64a1c4a49fe4f1313d3c8bd2b6262b547190ad4091953ca2c9c5ea5a7a92d3d50717478b713f8aa6dfe0f4ad4b57321)
(br 139
(br 63
(k 6 9 0x28c9548486a02b1151243414c91326f3d6a9612dd4a12ab749c34d45632d1414c8855291b27b2140562e72822b3154f54a494ba9073148562f5)
(k 7 11 0xa28e72354690d4428d3228d1b190a5418835385ea4c3aa94ee2052d2f49f2f101485322c51a3f4b14094a3c448682990eaa5968815ebbc2a2673d5464b43d5469099d361e451a34b749bfc588992c6067a97a29cb14194d3544b642b1242bd3c9453f43aa5a81a8d1a8f))
(k 7 10 0x26d474f1473f2022353d8c9130fea38ad7c3fa64bd2023f4265265ec0626051a4d3499868112a75e96caf97a718ccbc8a84cc84a38c9211193fcfe46132a089ec6d7b1997b9c4e64a2f60229b2d25b018994d1ea998689326c5e91e4992429428a369a4c4ea31a8c2569a2794d778c67f8a849d35012c412e3cd3602991378aaf642ff)))))
(br 115
(br 127
(br 68
(k 6 10 0x97ccc3d66b1b26e919358d86310253ab6ef15a8b99c543be52292a9256ef236b24cc77ca49997c441e446a555218d471d12b96831a8e6a4addf21)
(k 7 12 0x7aa02972029905ea949990899518a7161949294ca8e4a24c8d26523809f4298ca48656b91262224ce2a94cbd1611692c5511051c54ce3bcff2946ab43bc8ba68a916ef98a8f52b6223d63a29b3126e2c55999c9606474990f55bd36462b47ebd6361531d07b2de3af91494dea2a6c442de3a3f637219592308d8aa36651dea7a46ad25e4756e8dcae5295))
(br 128
(k 7 13 0x5c84192ab95288d3be6b17090a95731f04d68a732e63e2c452bbc26eef8aa8c2c2492953577a3f431469a94a1f89da7ab1294bd3b90e53cbe2f330de4551177c0c235525293352e3e0a93ba32f12e65f23)
(br 126
(k 7 10 0x47c8cc5d2b232958ba22e65222ad10e518e719a9a04538e211f51c64fa22f4f5694f47d2b290999092992a6207d2556594cf44c9114a52b218f8ad0e656cac39cc45188728ce71997c6c47c4ad0e4aca5218b8b2a7b212d3298d88108fa8e3a4c9f430921b291f9ea9632b9)
(k 7 10 0x6d1f458a541f6674522e91bc42333fac899c76431b2522544aa66228f9190b954a331f162528f5538f14a55a20491ca52a2574d0cb255c9fe2ef926a2556e0b22366aa38c85ba542a4b72d8db3d2f832cdc589199ebc4de0b29aa8c19d460fa4ad6653150224cf3751c45df03))))
(br 120
(br 127
(k 7 13 0x23e9e449373324b172da9ac6c4492945d3614e8923a8ba6e665b1164963a8b88bcc44dc96461731d95a4c4765645d1d4a6620978ed45299296274c0c4bcad92c4426d41528a98e824cf24ba942263a7523699a6546022d53333ac75d24743cab562f506d96881a22791113394e5b778408a33aa248b02f9d51256a4d52404d123c2048fa587f549628922294ab51b13)
(k 7 12 0x2345ad2e5b0b626e475716e54a7a7497c7c92b8e911475010b188a3a4dd23ab96c3a5014f5366d092ced36bf923abcce9e6f1d228ce213323058c8ccb174d8792c56e22e1c5599aa8c80ac51a8f0a5a687911ab19d8294ee3d5633b8689b8df2b24a2b33751c0e22ef0ee80a5a23e0611b2f40daa126a940e3a0a58ec64294feb90933fab5f2232869f43bc7d2a28d86a249b8b14bcef2dab62313))
(br 140
(k 7 10 0x6aa353d11c478a92949726a8d97c04479239f847d7c91cfd2ef90f2899134691388bbc89913b48a57e844889408934c9f41c45f57e7e1035f8fa946a93547e3a7551847b446540445d1e7788f11e9bd666a21e3ea31de12ea347c4d1b03)
(br 145
(k 7 12 0x2565e87f9ebe44d84a91e8fa6d47032563d4891466503ed44ea949c66a2943eca458af536ff2e62af1f689312532543492a1a4363e5b51d4c51ea32363561a80d9c475a223b4f988af8b1a7a3e4a2bea7a3e0359819250754a87509abd44cc4d112992c542262e4c892d46530d04b4d228d349ba64bda98bd59c9e47c26d62bd8bc05fe8d)
(k 7 10 0x4751f2b223d1f4da6aa308ea228fa78f93a63efd1fa2647ea3e231326e1fa4dc7dd22f5351492663e94bf63617ae90757ec847e8bd748fd90c7c255faac90d748a314f265fb4b58e43519592b0ca959124a501afa343f8e335256868658fbf626ff)))))))

set_option maxHeartbeats 0 in
theorem group4 : ClosedState 218 (0x40803010000000000000000000000, 0x200000000000000000000200803f0a0200000000000000000000000) :=
(br 125
(br 148
(br 86
(k 6 9 0x96b1c31d21939cc40dde40e4ea7036d1c5b81a6c46847c8ea239e860eee777a8c3988d51a4c4167650e5a46dce7f)
(br 68
(k 6 11 0x39d4e818b511e37c864e7325653cff8d8ff9f882a3b31436a20e6a3ad497c864e971364755223c5f468e740ddea30469be3a2f52d7fb1c2046f24e3a7fc3c1466939cda1fe479dc98b9d1a7f)
(k 7 11 0x40c5b91a12e6916a799e8632dc8da7849cf449d3d061a4791b536048d0e5b1b1175ac9c5ec3c3e5363bd5f47c0ccb010a5b089325a5ea3e9e25a5ec6d0f40d360b55ea6cf921e81c764a1268d09346c74a514a692a61a712a24fcc7a189731c93a374906395c7fa187193cb4ee0e64bc9d1b7390f498ef1de6d21a7ca4449cb747ad42d92e92c3e0695)))
(br 128
(k 7 13 0x29ca90de538469dc49c5d1f271de3bc479fe77b78ff278f107744bfc46a3eae0b782cb636a311e26c8d7f88f4bc90bfe9617aff8d92f20a929f28f93a5c17a46c5d1f032065e8a34984d92ebd7f92706548cb5f30f25a7792d246539234baf64ec726e9092d63849c5cf9879053e46922e9326ee793816c6982cb6367f)
(br 138
(k 7 11 0x650ea0fef92a50a23c52a6cb23e4caf513646ca1a37171178dc748bbfd52236abaa6721eaa4974a49eb1d25aff7ca543bc1aa9ce7242ff3c8594953b9c8539267320626e6551a6ca886f194823d4b223c8524ec27f7cab4237598b95917b497f92d1374aa363a829e22ab499088d4b50d276ad1167289)
(br 163
(k 6 9 0x1251318bbd49c8c70f13f98f279292789be47aa622633b9c9397fc349c836ce42a6727186847c0d1b7a9033e425c8fa79034d94d1c4ef394a8ff40cf110a435374c84a9dc8511f0331ce5131d)
(k 7 11 0x54a7226cb707f8daa5ea29c7f3d42f5ea991ea91926894e64317112126918be5bcc44a94356a9673050da136792429907998aa5ea4e41ce425aa64a94a84b98c25cde47a6c87aa4368ba7f44c7408f53a5c7311d429ce7f9b90343c4886339831a3d8f27127899278ba1e7f5690324296c3deaf9)))))
(br 135
(br 122
(br 77
(k 6 11 0x19c4b636152bd329fc4388acfca5102bd3f8f92254e3e63e97080d2d034c82c99c9740d12b50ba329125295af10e21fe5d4756a495112861fcba3c6471547d5a79)
(br 141
(k 6 9 0x12d2b4bd2671d23e99a92710a7989e23c4bd3fa66099a1c463f3513da48419fd32b70758e8538ff174766221c8697a7f28e664463e2f602a9)
(br 149
(k 6 10 0x35925498f9538a724e2a24d430e277a3e66671dec71433bcf223d6aa31152a4f25a8ad789fc789f22a62a44454a563e97)
(k 7 11 0x4051f23e35c0c3c88724d5a0be3ca4d6623e974a8a93bc99d0d120e3173bc8ba1a78c8d0647cb323f233d859aa4ef23b032ae4c91da6c8cd74b27a0bd888837c9966e3bd8e8684b8a549a0c49a25e23c49aaaef915b111e22d5155b8a7526a29ac74d64442ebe445511ac9f2811dec74348ebc4f73b))))
(br 128
(br 77
(k 7 10 0xf109732a5427a0624d05789b43c52616b1781cf448d1525e0b2d0938ba0b0d04d16e3e19d26435030ce93a58913fcbd90324e2f4daca344196a0af438d82c91238ad48d25d1e224717f93d12e691533126234d64cabd)
(k 7 11 0x20c6b1e229cd73b14d4b6871b129779523c6768d873c94869e33b46c5f3d24653606b089ac0c819ec1e4a9539065ba587b21cafa5c5ea5286a9c3d94f4a4f1434b6839d959264b70974a906a98d994319fe3c646818a90de9789724c7e451fe8b9ec4365ea69ae9615c5662294a1a6528af11e2329ac19622434f18b9ee764c47f8bd8bd0e3689))
(br 134
(k 5 6 0x3c51b23a90a647f91d78aa5491de2a28ec960729)
(br 86
(k 7 9 0x26b2915794bbc4289b8a89b22aa5cd652ff149888792924564b230b68994c0c4886516d1f0ce49cff2b7384dd0c4dc9cf2f90a5564214e744657498a8890a6c8e261131177d253d9489493c0d72394d164af1)
(k 7 10 0x4a537031112532d129495371d7f87faa43fe93111524953d9196b29819592dc8f14b1754f32d5c47d0c4f52b28a5b497ca5481882a3af19e9292522f51eef1119b85357b11476530308d254b58e8a72232b46c8da6629e2a9b5ebfe6289)))))
(br 129
(br 71
(k 7 12 0x17a9115a79077cac9b1ce6619546f104f489463be9605133867ab92477a4656244a38db9c4d86326d22970e24d8e757c278c74724c91a6e6b5183b0e6e71469b0e718d466b99a34236e98289b8b8e94950113580d1d33101889ad1a202929cc17a8e975e9472226b4cc25cc64d8e2bd1365264e1cd6e4d968b72bf2926657e52ff13244c461a2245269a953d49990d49527949c63ab5)
(br 75
(k 6 8 0x8dd1c4da9c3c6d24896a47493af9bc8d8f58e8998688d26e2a146a92d25196a710b50ea6e52ff0ea2351b26e4a28d2d2d63a26c51cb5f23a4254f64b537513e60b1f)
(br 90
(k 6 9 0x9a9dea307fd6cb62dcef43a545b9e247dfe48cff49d359487723e87518f126aaf9bc26f0188bbcff0d71f1259a91fafca4b69b)
(br 120
(k 7 10 0x1365b14e4dd5c11799cb444d1b297491d7a846a564a5373392bfc2b51a256ff498a7448a724aab9b443ccc3693c29d33a79fe5b4d9bc55cda25292aae6d4ccce29c99a4a446529b2d889ca488c9444a8e9987735c8d46ef)
(br 115
(k 5 9 0xd6a377cdc958de09135a9c8706ba5a8ddf29095ca495a4816e2b4b4ae624ae4aff15a4a9ff1b)
(k 7 10 0x2547791b3fc958ecc4e91d2136ff99874bfd378f8339229b15f3cab653250e94889b0ff4d99e6619cad225470d1674dd0d77a2f010bd77a7a3fd273bd5a1ff313a426a6b25619e26937f86d21a6b77ca41ff579889fa529aa1c1c4b64aaddd31f4691f0e986a364f48dc7ed26d0937f86d32d5c9ea622341ce3e8d9b5d22a33d2232986a44df05))))))
(br 127
(br 141
(k 7 11 0x9191eb5146e70a34491f3511e17c8f5184cacc2d95a47a8e6a8d0e7538a71dd46a90f539adc37849262928bd80d3c4a686ad16af59188911a2da545ebd414633a1ab5ce7f0b3132f58e9255e8950be891131f46896ca549474e24a4f5035195d225a7147dea7507acc57b259a8731ea4b25a44a8c5e8773d4a25b54a5c202f1416969188ba0a5b0c2405e282c8cfe17a7f12d5ec952e9b)
(br 153
(k 6 9 0xbd39c4695a4cbc4c7050ccf1744846bbcd663d2c15b298888f1de44a8d6a1ea359fca588ea226b9ba8de32b09cd44c22b49928717788b526e7abc5469b)
(k 7 12 0x82c4c9b0a61ece61fd2358e532b10d3b9268f85b898a389b8fad52195d2c23f574d8714040ee974d95b1fa58778ca4791d4d4ef2a4739268fa35122355b4b89896ad449a2329149949052d453936978fd2e56a31e23bc44a34789ae9624c9512a23512569ee462d43a9328bbc450e5a546731f12e3bd358296a78ca656c7)))
(br 119
(k 7 11 0x3c44697b231e211e4dc46470d06f39cd648c249bcf643478a53372026f4ac2b6223b97b234dc14434f14d90173ccc8696a7a89cad4f18890111f06b7891f2380d2dce2b5134fca5b9c91a2a86c7e0aa316a78847cf72315a2467b8fa7b3b1294ed5a23ca374cae0ac7)
(br 115
(k 6 9 0x80ccc55e4689a8c4fe3e405134b889a8cd74b2527887ca04f14b889cbc9fc7d461018fa8cd73b12722289a5df247c35c9e0b2b26a26a7f568891694e5293fab60b1b)
(k 7 11 0x1270c7a5a4eb511209797dce5a49e471112b3fa3ef908d8a8c714b2904b9c64e46cbf01979272348aa8c4687b14b1b38a5e3e2f42f66a630bd809c4498938a8a380a351e15a74cfc1ae76256e92b66ac707ca1b7b3da572708fa95d31b3fc148e89788a0a548a325c4461aa9146a8a4e3f9784b98c2149382a228d478a91648bc048ea0224e0ae911d8693f828a945c23a2f3388a24253054695f2dab4fef1)))))))

set_option maxHeartbeats 0 in
theorem group5 : ClosedState 218 (0x100040803000000000000000000000000, 0x200000000000000000000200803f0a0210000000000000000000000) :=
(br 141
(br 130
(k 7 12 0x5705b90cee24e5bbeeb72d1534a51a93a325bc7c136bd10eb6136b52cc8ca8cae444a1c3c4a686ff8fa2450d0d1366d0db11136123435bcb4b649c49d2e992957aa70a1c3cd221e528a578d0c29ccab71237d9437f9dc294de1be4e29536699689129487a0c1be864d9b463936348ee9988852d0c4bc3cff8f84694a6d12252a1e830b52ca657a7f)
(br 136
(k 6 8 0x47c3c25ca987a5426c478ca9787d644dc9f8cc4c40e322a452a5e1ea708d9182651f89c9d6a4b44ba3c63a7c28e9f038c8a7a5c97aa61e89)
(br 127
(k 7 9 0x23e9488fb56da7d1f65252e789322643d5e34336d341e4a9bd854d9d4ba189512ab7137434c889a923c4b5586cf4394cb43f899149a1ca65a2d63e8d12d48dd243c5ad8426d6a5252ee9a189711b133a552bd)
(k 7 11 0xf511253c0c7dafe49d3f290fe535ea2d4a781a945a9217d94b2a61ebd1e28c8f14652747e0627c4fc9c5ed3df62b252bf4b7879032f62e1fc4f451a255b81a7c3f97b0f9185ebed272dc5ea3f191f61324faf632890895ea9e5ed5))))
(br 125
(br 94
(k 6 9 0x4b224a9126418de9f242a7053a3e269782e9cc82b5427a3e4e9723223e27030ff4b8a7278d5136ff2ec3c23d4a4f89f294d609b3ea5c3288b9750699538ff2467f8ff27cbb131ad12c7)
(br 129
(k 7 11 0x45c5362ea51120b24da8c4896a26d473d91b54539262dc49a8d3e28d4b09ea55fa992948d478ef1463f4b54c8a346a3dce14a2967a7913f1316e9522e9b91e77a1ea36aca414a29d233d254de4dc2567ad516f4d8784a946489746d4f92d21e489467d27a4d9b51ef9)
(br 73
(k 7 10 0x25f191fe3c88f1053cbfcb2771fa4bcff3c93e06d2365e7f99e2e21a0777eb56332f4bd2c8ba0a1e5172183c4df2f27c3792f2a4ee4f9752e13ea72a4e7270a1bc54654894b54a5be6a620c4569a7e9e44a9468d14a7ccee2f0f)
(br 115
(k 6 9 0x1131de3bc7f5c86b2c27f225fe2951e22e173057797422e7547a941527789a2affa5a8c0eeb73f8b52952f27)
(k 7 9 0x21f290a75183fc8d8f05146246a56389da9e1ef921e26d4a50e520ff0f7c826d8ea51124bede3fa8e0a14a9b0f94dc3c549729713e3a89b3f94344a8e76690b22d47ca95363983c4eaa516a354ff3ad2d2e3e43bcb6d522a4149b96bfc355059786a9742665aff4492d1aa5d1e2a511396bfceb4b518b50f9938f91d646a52464156a1f23bceb2352cb58e77)))))
(br 129
(br 70
(br 53
(k 6 9 0x4dcf11de5ec644d54652c3c4fa1e13d6a528a54a98f1130f26e8f27d47230e61353ea8c9aa9aa57889aa8ca547b9c22533378d523c6faca2711)
(k 7 11 0x2474b4d49aa9614d94b545f470f13544f87d51d2cb652d351bd1733091a8e962523dd2dab1f12917a27ca394b54a6c5c14c4d53ea3a389aa8e673b2d89926a87a3ea33d84ce33591471728e23e67114da24ada1a1130f11287c5de229439a548fa8cf122651c648c9130f6a91e93))
(br 90
(k 7 10 0x4d50f26e939374794b8f8a5bf53d8789123c5ea6646d508f899355192a4dc4488851c343e89b3d6a86f22c9910e975ea2443c9625cde5b8a31de37cf6464d43f6972944dce1359e9faa314b45a3e2e75)
(br 75
(k 6 8 0x294bd17b3509387ca49b929538e65c91ef903ea4e1e1fa51c6449c3e52147191c49b91b542774f43e924ed3311)
(k 7 12 0x94bf494d349e92923e9af925226d1f112767e9293f69a4ec529de7ed2e7ad504d9b69a0faa32460b66905b9a9f5468929aa56abc45c8752f5160bda58f68929652cd69153888bbc29cf645c3d32126b9528732e41d5de37ca52a4d4f10753f6972914a9aa2252e52ef5187529443dde7ed2c399ec52a2d1ee7))))
(br 135
(br 157
(br 77
(k 5 7 0x45d4f5914f051fa3e4a9a230532ca482c34ac8529fc59a4e0af1)
(br 69
(k 7 12 0x172a51f327041b54b952889a3486a54b951c5451932f11f289aa43c56ea78a90faf1354ba39cbd5a9d411b153c5463c4f94c8106d134b544365e3ebc4434b6434d2b9529526b12e7886a9e27d2e6327aa4c379322d4388f13fa8e0a24daa4a4d5889293557a89)
(k 7 11 0x5ba548728c970f54a8975287ca5513549fc3c48c9c50d07d669322e948f94154f5c8bda5daa3550586a9c11a614a9111d494af41fe2a4bb554e2f5115486a89378c5d46890fa4a8a32b8978f8652cc4362a953f8f55e42e54a51c5cb34986ad945c97449c354e296ef0795394351c5d127b0d516f155394a54849a9420e6649a643ca22a9338f50d54aa9c2556ea5264a93f91109e5492978d4d466b)))
(br 165
(k 7 9 0x29d7a7f8bd9a91949de44a54629c9e47c7e96d8e1f294c7c8ca4d176b1f28f89aa94ff0a9a6be5ea29477a8c7c94a2cd1a5b26a7fa521c51e8b7388ca2c45c4c2cd164da1d7b331664d86aa6294a263e1dea329af5146356631f358449ea7129e8d286598d6a928654867598a563a6d2723)
(k 7 13 0x3d49909378a8c1fef629cb651c4c7c854be4f229a6b264a6a225eaa65e13488c9c2353752c5488aa52a45473bc4a91464c9523d50d498992f51227b5834c1441535978a9a6b9c354f98c8a944a4c448b5294a92eaf4232e7089a6a329a91b155188fcdc2ca6b195282754dae268b0f1a1ad651a3e31ca1a424a878cf4f235ded261f33d0f97a92711b15889155ed66669b)))
(br 137
(br 165
(k 7 10 0x13d527e88746a8c5ab1c172e7a390d20ad191a5c4147896a46a8cd60a6c731e3f48d8fa8cb60ca44a8d169f0bd28c539ecaa22449d8422d7b19388a346a3c25cb5949a228c973466a52433b9c4ca520ee8b73a8c975496122e153574fa24970bd1dec268a2d1aff)
(br 99
(k 6 9 0x24f0509a927b5af41328988cb56a4b5e24dc5ead64bef73515b47c9e0a17b1709322abd4fcbe328b)
(br 147
(k 6 10 0x23c1651fb595f45d2339ef61d53d2d52e7b1e21c60a3c452a3dce08f7389f49852a3d7b611ce4f8e74f51f35bd91f27c5e9f212ab52960b5f0f938a0c348529ec9f23d7b370a547b9ed68b)
(k 7 11 0x11525c528919b60af10e79090538d0c739e2a912d9d89edae5f190e70e293b095b22e3e8d1ce47c739ae763c44566ae71e24bd1f73ced460a927c8faf88ab565f1914a6a8ff356c2f10f19784452954994f13f8a323e8d0fa19cee688bd44aa5357f89aad4a547b9d1733))))
(br 115
(k 7 11 0x45d1ca58fa8c4b88fca4f145c9c2d63e1ed3b1324984a4ee5b1ecea47cd74b518971de7f93c8c2948f91f35cecfe4548ac7c77846bbe2e3bd1f35d2c8fced46294439351e2ef518224ce5f978a547c5c9bc7c4856e52d46296a914d3aa948d2f62a25b2f0d6a388bfd1733)
(br 127
(k 7 9 0x9f1d44b4eb1f13e931363d49b11a7aa4e96a3112498a56886512e59b44893d85296d7b1325ea243ca4d36c70254d69b51822cf297a94535468d45de21e247cea265128b11a4c97a48c74984f13fa6d6b33)
(k 7 10 0x64d6382936830529a4bd8284f8c30588cdc14b05888a9106a53b886972a53c4d28b1198f8f52f45ea348f9ea1fd7ab51123f852d35eaf18bccc23d362f5aa4d49692f5ed2c7b13b358f6294829a482c441960abd4d9fe4e1ea6aa6c47e0a234969ea674492d47cf53ad2d46112a30829d546529ec2656a5291144a6d8f23))))))))

set_option maxHeartbeats 0 in
theorem group6 : ClosedState 218 (0x40803000800000000000000000000, 0x200000000000000000000210803f0a0210000000000000000000000) :=
(br 125
(br 148
(br 94
(k 6 8 0x1cc1529f1ce32710791ce327d0de3c93e23c9339ab44b8338288290c4663a46e0a6f23a7fb1cf289)
(br 129
(k 6 10 0xef27e7796c416fe52d0524e39dbd3e49d199f9de911199f90577a8c2b50d2269b0f13f8c90f28c958e8399254f53e798b852cfe0afd)
(k 7 9 0x23222be4488da1133d4ab543bc77d25122267a244898c9d44f4ada19fa27e32a522e1ff2b4b83ca8e7e13e6f25e4e1127925c4a96c95ac20d4b7a5a8e1e930b291275205de2a4fd4b844c642062e2b62a8ca8e7e2de20b2b7fa7f43095a38b94c902b2bf49fc6636e7)))
(br 138
(br 130
(k 6 9 0x2e9645ba72abbe43ccc43c93731df2ad15ab91225e88f31d1b56c647fae255c51b541fcbb391aa8dc645ec86b289)
(k 7 11 0x90d343fb9c4e4f31711249a268bb5407990cac3c93940a6d2a1cd72102791e21f502a97a878aa478b548144c743aa9a9d887bc4879ce3d4ff373c85b2e49dc649c8f6ad8991d2e439ebe8b8b99d9f4a6a761fcf2ad908549d439d02ad16e26cb6499f54626c9743c2dd227389f45c9dd8cfe3d4e790a27374abe43c8c72b4f91f3198989b46642bd))
(br 124
(k 7 9 0x23c2df173fa32c740c8988988f8bab442a56de194730f2c72424658ebdafc9c2927f2a6261469b2a4739ea7f8b86115392c5e333f12e2b64e4ec9dd0e5a1055713647a563a1ab3b25a4eec631cad908f12dd0e330f)
(k 7 13 0x43519098cb5aa4657a4642f58f131ea528894657b214187ad34408f563a94909218caf4f3171179091b8cb9c45d5f9c824e853f9443d5064bc84f14c823d6e939048198e9b2427d21e43ebef53c87d273370799887578bd5521e451bc51225e7d10f2e8ea5ea26331d14a56849ef36b1ab594488186d3c88540e6e40c5b30a5419ab46a86510a49b54ba899c8ef57c244ca5684fc34d525f1b4496e3305))))
(br 130
(br 143
(br 141
(k 6 9 0x122b71ce3aa646893244c444c8755c8ff44c845b9123f5721ce571cf2d24e2ce7a6d6894356ca49aa764b440e52fd3aba44c8a99444cd0dcf19)
(k 7 12 0x6f31c4d4b751a96e71a24c9f24857227f6b1aab7b28d531c50cb6b9a7a1a0d52dbbd130f0b6518a31467bad825d473f1130f9d8b91de891065192ee91de93ca697130e618f4b7f85b90a49ae61e738de0e2b906897ebe37bf487a96e70eaff4bcac29439ade5224ca514b2dadd7216e4dba498bf5fe2965b0f6733783a96c7b49c96a6d2f03))
(br 148
(br 129
(k 6 11 0xdad12e486a9421ce23cab44c4ab9b4a321b515b87328c5b7790f93931132737ea54569fa4f50d10f9ea32fd2b9320b69f26239b9c8da1a6f36a443686f4b51d0b66d3a86721e36cc48cc757a89)
(k 7 11 0x83232bd157a791252d3f17335594296bd77a266286c3c222a32225eb1c3a9ce5ed2dfe55ce70f24baf449a8e1f2b0ef9c83be7357639354361e938ef1fe931dee718e4baf69713135899198890f5e89a93fa1cac9fc65cf1b))
(br 138
(k 7 12 0x25a757792712d39cbd77d2cd624e7f1dea5c3c499cea33d8528c79a98c6394a7f9dc4c224ea17a7f7c85bae456bc61e3c4510f3110f2bd7790f73cac43ed68b9317f9314acef464975c874a4489256b70ca9b4666f031398983fa14379370374873a0e331b)
(br 141
(k 5 9 0x43c2948cadc51cdc9f93e5b3c92e1fa8c9193ad3cdf031352dde22de724bc9b85d43cfe32e7)
(k 7 11 0x11945c7c877ae6630f025d7231cf236cc46a88e5689397572f91261fdcef187cac7387f4b87f10624cf2c728cd624c39e1e7f078bbdcea31fa39e9a2f66e973d89f98f5b0ef638f987cec465fa77d2cb7131192268ba326510a449e29b96dce1d47b4b8ef24c2dadc5b9de87a148c88f43c8ca3a5b5bd2c78a6cf2256f146478c74224da48c34df03)))))
(br 115
(br 141
(k 7 12 0x44c5b112a311329252438b74d4ea4ccf44d6de2dc569319ecd5199fc0c25713484fe5192b399212432b8f8750f2b722698aa62a4ac20547350f24a9474394bfc475fe88af62656e146a911f87a22899a9118cbd428d522432b132f5464e62cb2125e90cae3e4ac51a5f190ca2e47f949a39024ca56564be327394812a7394a04a096594a648ca967afd)
(br 129
(k 7 10 0x1253bd35465466b1de9d83fe6292c76965b119358f61ec9cd2dfe44ca39bc548789728cf63f51935889494a5276f94dc15244c74eaf12dcf49c877d845192f353d8b90ef8cbf4894e676224abaf434515779fa6b16e10315778737e9ee963bc87254ac91e6b0fd4b9ee5729)
(k 7 11 0x1133bc2dcec288ef040994514796eff35cac277217e9fe3fcfda5a5c3fe961df4b3e62622e8fbe4fd9da8c3bc5ea525b12978c4e9628c7b0a59891f0fe54cf5f2b901d4b74f7eca6762531508abe529898992267af11728a82a682f93f4f19e94b94a5e570f)))
(br 120
(br 129
(k 7 10 0x899651be3a2732b7c851cae226b1d2195469b0851f54a0d12de3b4b3a96ca68974c927464971bca396cea0fb1d05b54c4d197ccf49684496c449be3a5288ea24da0f2a556877a8c9aa4e77ce43aa24fb29)
(k 7 10 0x5ba58e9132a34dbfc499192a4ff7a852bd4b62929313251bd451c45370f08ea22a3052ab623297f9491f23e692931158bbd43e94d294f956c461f2b05b4a5d216d4621c265eaa312f25ef58ecf48cca61f1b09c9edf23e6924743dbe46a9f349498428892d856a962a94bfe5a13795a362dcce2313))
(br 135
(br 60
(br 148
(k 5 8 0x12b56bf424e56ff0ff95919a5c0c5297a45c8e4ed2b7c85297a92c6d2b7fd3c7f97a89)
(k 7 13 0x5297b19262ff0a917aff3d47aa076523646d7a89988f540e331d047174c2262ff13703152f5b28f52f5131115a21e327abe416f3b5c95f2a5ea464fd11b908a998bd62e4647a8c72d974a19ea9b4adf33d18e2e60631dea486221ea569199ea6e812764db1df31f2228b854a33377a80ca5d9da2f377c82f46b54d2c338fe31a6dff15))
(k 7 13 0x1170a5c663a8ba228fa7a4ec8794bf48698e8d919998a911298c6d154ce2e11b97cce22f511305d8985496c89d0c24d52fd9ec6455e7a90bd676f911b40e3a2a654e832b0a1cd481af895378f514719a0895a7cedf20a988bd41ee26ff2264da5631cd52e676f98a8f540d1105ccac9597ebe484def98f895a5e4352afd3e424a449d5463f4d14abfe5297))
(k 7 12 0xc74cc3fa7a18f3b7cc4c5244d9d31f444a7a528fc760640c529325e85b2f895bf4eb4b17a11275a49331b2961d5258d93989c541d47ba593618f4b898749d637297f89385d9fbe49e93ba487b4ca2244ca38eaa38ec0e3297))))))

set_option maxHeartbeats 0 in
theorem group7 : ClosedState 218 (0x40803000000000000000000000000, 0x200000000000000000000210803f0a0210800000000000000000000) :=
(br 138
(br 63
(br 125
(br 130
(k 6 8 0x9546c2e91a4aa8c8c9293e52aa5093a4c858eae44ed4a24ce724e94a6e63ceeea55caba8c9db1ebead)
(br 81
(k 6 9 0x1129b8f97ad5d1b0793a9aa126957c9644ba5a1f4794983cbfc2a4f3177a91b4fdcf61081295ea2947ccec7c8d5294f31727696ca4d29b1ce8d)
(k 7 11 0x14b4d0a563cec4748da6ed5549375687d529e41cf1d3e49f24d521ac5d10a8321ab90972da6e7d529290f22dbe55b130498f2f95681a5a23e94431d437cc64568fa7952c8439c98a429cc5d4a0a931a2f0f31c2e4a927ab72d89cd65eb1b8e91b43cc744c499ce9ca8721948a9028a166f270ff7a926286ff2ec3df295)))
(br 130
(k 7 12 0x15a51bbc1ecc777d6c778ef9e9d28ca6c53d724f48d2b5e24a4f173cec16d8e519573bcb317b93a7f5b3d9270bd9b83c61effa1dec1130f518b926f7b175395287ccdc894e55b6b459371663c55a5ca4644c3c78cfc33aaec79dc4c235463454a4dcc710a7390473a275f11a2533752bc55a44ce74752a0779bd4a4d06f52ab5732b13b2b4ba4ec9d96d4a789137f89529478ab5cf1b)
(br 127
(k 6 9 0x26ce71cf1b11a779eb2305d4d91a738a1ab43c92e9b918e71e29b48c78a4673c6eb2a309b91c8421f6b3d92d0a528cad99b9ca18ad166d70f45852d0c294a94bbc4524a6aaf2d54b9e3713)
(br 124
(k 7 11 0x26ced2d1369584f54ad59d9f416f4d4866ef513d9b94314b2b78ab49694f9da3e25e56b9042a5e56243377aa5423e8b999293c6762544aa944de7aad95b9c74852a5d1d5c84baa4a30f2789355ed2b2473b8ca94fa4ad0f152e74a919102f1022e6e5d7399499a4e878e7789e55b13)
(k 6 12 0x2342b4ef2e48e9ab3d08e9ce88a2d179d85b55b1195a8c29aa5738d12e63b1387bc428e2228c51bc51b739172f4565e31d29215995a76a378c461ef5)))))
(br 73
(br 125
(k 7 11 0x15b210b61729f48c0c1f54a548a5233213ca5c20cba0ff7aaa4f21731d0a926df27f8a92fcfc494f24ac5cb62a52f0f21e2534957caa1f43fcf2955b86a90d94d2443f06f103c9d572448f54ac75520f156d848689723cfa23c9f3c55a4ad2d1aa3)
(br 135
(k 7 12 0x7926a1a8354bd43563246894be48ca354a154b72328d519f43548d5188d1463c4ff2fd240ae33d2de283252788793c54b7fc4d52890f98c87d5b8475e23c4ff3c9350d54ae45b8a5bfd0d549052251a95095ca5ce1f31905b40aa5e228d13414a5bfc8290589bc51aad11a0ecf219cc7418871e64a0795bbfd0d31d2a9b)
(k 7 12 0x2a5e224e9f12e2b5533f8cbe411e320a34495af146c142b5059493328de2e71aa869d21467d8c874a341d51228d1b2d0a36ac652e11aa312a3791f2973846a8c2567f2911968b548fa324bae60b031e228dce098ccc2b65b1345b9c44d16079988ad89d2d46f1548ad44c31d2a4ccc744839e668b56d6c1032daa482a8d0d448c72252a28c99a268b56d2d1a254256630531d36ff)))
(br 130
(k 6 10 0x22c9a55c971fe8b5ea7c4651b3fcba237195e8ff9089b25e1eb305b0d66f318545230343c8b7791aad04d255360bad52b6321ce39eb639e3f5f17298bc5de47478a3a6b47d1aa3)
(br 70
(k 7 11 0x12e4d46a9ad1f8196c7f821d523f11e7319e07330b37f9f6c70ef3c4b64b89759878a1c8f56c3c7891111b98c76064c5117f891a8efb3fd1124635a6617cb70339e720eaef206789fe4093f330554f9acd223b030ea8bbfe3ea3)
(k 7 13 0xef51c65cf031e2ff0a33e9193c55a0d2a32324d07fcb5467d3aca4938a31745c47fc4d59989d32d15126ae294bc5521347d0faa340c742687fa5d661e43ecb65d08578ccc2150345c3d5204dc7e5a8c9fe9707d3c92d32bec1f4ee3492d7fa1ef151b5428e062b4a915277a8dce26c43a5ea90f2ad0a97a87977a8e1e1eb2f78c444d91b54889a5cff226fb968ef21ea93c82b91ead2a47db5632bd)))))
(br 143
(br 68
(br 130
(k 7 12 0x14b15a46d3e46cb54dc0c5be361071b428222d5779cf3b46e4e7f1511d48d8ee995988724d5a7316b779ce286ef878569ee0613f350e99acb42534b7fd0e368b1aa16d432862453196994d55991b50c4c5fed55a93549d31485195ca5c4985cbbe4615398d5d1b485fe4ad4b46ce6256ff4b846d4446e6a4ddfe8eca49a893b6a3b1923a4dc0beefb7aaeff36cc606a3)
(k 7 14 0x11a9c92f11aa38cb5451a32194915ac44146b51339ba36e78891b47463a431187bd48796a918a31279e947298c9198b851b543990d51a34aba1e0735f0bf2b26d469708b4c92e4d86a8e48151ad63b0318e51a1a11b1d1d27512a2641d63b314a5469790d898389d4a92f5d226e432d4b845c6ca588b8da8dce2544ca2c4a9d29726a22cfe1328b7784b96c7b46a8c8ea1a98a52748bd90a6d6aff))
(br 130
(k 7 11 0x40c2cc34818e71322ae8d94c0eb64a44ba8c4c88d94ace26d10a58990640d36e918e31c19939293e4c21ee0611a0ecac81a6d6621b0f04c6aeff354f3035b8d139c3b9e4739cc4a5fa252d146c0d46951ce869037f8e6ad04bd2e5625dce34430a4e4ec8b4b9de2612f3b0de4b8970f6790ecae1e0eeb726294bf44fc64232713a438bf54a978190f39d5ab9)
(br 135
(k 6 10 0x1727928e3b1929e465aa95ca51114b4ae522cb290b9a9c642e6336b8ec0c1e6a6869194458ef515a28cad15b29408528833ec65aa3d58e0a34bcaca585bcf487a78752773d2ec6495ab572f9)
(k 7 11 0xa303d9e5fa474f92535f518f99e8f974c0c5ca067fc4c2cd8e4ad46344951cca309b7fa1ae98181732da5bfc7488d4887d51c0d2f230e2749461fa9e87d51c744f5fa51b540e32b51ae52f1928a2b452e2729226b97c88ca04b915a399732b7e92b07928d134bd2dfee7))))
(br 125
(k 7 11 0x2327ed2c7884fd2d2e2a4ad39c9c16e8ba7d3f2d85ba7d220e25ca7a7915a5cc14957ec0c528ad46a064fd032d83e9734f224f20b7308b7818b75496d2b0f08fb09171722355a3e846c345b619f825cfa56d847890e1e44d6b2268ebfc4a943bc90f4aca1bfce2a91724a9033eadc1c4fa4a95afd0fabc89738c645be1e2dc977f8952b53e1ac53478ff1032491f832fa3696a3)
(br 135
(br 149
(k 6 10 0x29e7d1e2890a3469e2ad15a234b32b4a9448536068d86c4c519523c47ea0678a8cb73e8a3206e73c55b250a93792e3f4f2b92067384356eff20705af8b70c305435fa95)
(k 7 11 0xa93e4f126c78c8c4646fb3c0c225171320a9e905818ad788979c47cd24525e28927a7cd3e320c741bf61a1aa78a250d89cec2dc91a6d2a167053c512131468f1599528989a4a1124da344babeff10e4191afd868a4d3c5cb548bccc20d0e3cacaf9112f121a07923626d544c0e3240d0d1f282b9c9286fa9a0af1035c9546829054a87f99c8f89a355b4b))
(br 129
(br 140
(k 6 9 0x11722c1e34baba4e6b26c3d8714da3c28d1a26cf244d174ec8b26d3e5252737d7c39c972e60a25d0e0d61c5369f3c92b12e46d2c46cd5473f)
(k 7 10 0x1111d21d2ff51c3428e1a14674c351396a5c47549958adc766223a710a38eb447d2b64a22e7fd2c16d7c234ad4faa52789bc47f91e4fc4e63b2527247c4e962548ed7d3f95b9c4451d16e7ea54b9958ff0da4ac445b9fb1d989392dd230952d9225192f3f49e1a038d2dfe8d49e2705))
(k 7 12 0x1230e70e79ca3c2b5e29f7c92f09f45c9e0b1308eba48eb9c4158f1348eb620b234c4536470d0e715af125e8608b3b9a2a511744a8c45ab51a0f23c48d4495aa325d5313a584751652d2ee705cbf58e172a325e7f0515211288d254656bc656ff))))))

set_option maxHeartbeats 0 in
theorem group8 : ClosedState 218 (0x140802010000000000000000000000, 0x200000000000000000000000003f0a1000000000000000000000000) :=
(br 133
(br 90
(br 71
(k 7 10 0x1272ec2350d3b88d1230d4ac0c52d321fd2af51254caf4849ea889054de068b8673d503a5a24918ea46c86cbe0a10144cef4b5ea2252c91c6dea2b21d14d86a0a52e4a51132ff24e4e6469493952e4b5f81a5c0ea82d2d2e4a6227a846d29a5a5c4defe8b9fe06a5)
(k 7 12 0x1ee8d9dc8da1a871fc0cf0d2aaff0fe7fc6d3621ca7c6c86add2a6d10e19d3606fa5c3537328e61bd561ee978998da1c4d99eb62ac77a1c2992b399fc39956770ef4d99e46890b74184188d1dc343abfd36a50339d60252e4a194e20ff3aa0a471561d6074b44839a34545eb0d2ba0e655c969a5d4a83bc7ca58ea3987527cbc3abfd0697))
(br 105
(br 63
(k 7 10 0x890533ba5c15b495c92b9ca2e8fc144ee7a24ca4cf53336be42e4999e8a556897224a523f2946865032da67ab926e57d1fabca40fd2e4ad14da2bea0cad2347c3386d5bcde1b030ee6895a25ca58f88aa465305b81d6e9f1b)
(k 6 10 0x2074b2992b2576f93836a144f6369114991c042e4ba2e529534daf91025fe1a21e3703a79bc4ed57428488db2b49cbcabab62535791849c0d4a1dc4f636a286f4aeae6d0b91fa5e27b698da452f1f))
(br 130
(k 7 12 0xad234730ea2b54f1fc751de92296768fc6c868b72966e0ca47d7c23d4b49234328e66d37c0c214869b5261df0d4d9454780b4feab92310aa51cc7452923a2c3426646bd11b4d90d4990d529b50611f3525f2355aec476c2a784799d439ea562e5264bc97d2c9e875a79234bcef1ba496f23c46cff4f0b4a14b617cdb2f5e88f4dc4990d55d1b3789147d3e062e5272d2299372e6af0326a52c6e3e97)
(br 85
(k 7 9 0x14127ccc4cd1467246911ea2263a1133bbfc6f9984d62a850ad3291b112232348bdc17c8f8aa821cc97a1c772642f8a08ef0a8f91aec3b91e3d4ea1dd1b4bca5a3d7a3d48510b4f08d435413bbfc3d6be254a09de932f2d886a474923691c452297)
(br 75
(br 71
(k 5 7 0x289dd035645e929144c2106f5214774a9fc9ea1a91)
(br 94
(k 6 9 0x11b3ba0608303b4bfc2e65e0ca474a36923a8d1ee8dd55fe6d0b5a530329a86184548b930d3e367f12517d0219512106811d484a24ba554ce5048905e3bae45c8a91b9953345)
(k 7 11 0xa2329d419e0650df35f06e554da99067554db290952047310239d1480ae4ba1725120281994db4d0655060633a5e4be370d11b7a8672cd910958d877a5abe750fe36a65ff1d2062461a2971d0ee997f8f553c44a6636227571324da46528d)))
(k 6 7 0x21c99a067f1325ebfc3d6670d13221af50ef4f43c6c5995a938ad1df293fdee16e7f0cead0672ce529b8187fa6e3691))))))
(br 127
(br 75
(br 141
(k 7 12 0x5c53f17b2525a4b6de750a38e8994697a13513968f54943fa8f1d2f47b89a89cb6f6a90ee175061fe263891d1fca92521332d3f85d548849ea992ad1b7d2f846bc54148c4c9567b17b31928a91237ac74948789dd033d5ee8fa344252591af495a263d63f2d3acd407f2ebd67a3dc850bf1117e82c7c7ba3e496daf5468f54a4a0d1e3a0da8923491c94919d57a4a4bdaa644d29be97d25226949d65b43)
(br 149
(k 6 11 0x4ac7c254eea9094c0c7b25b351112f6b296d44fe54cdca1acc4356a24ab5818a198f1d7891d47e5af523e20b1fae84fe529cd7c949115ad461a4fe3a264475114cd1c8189a2bf6b5dc7e5a71)
(br 129
(k 6 10 0x23ea90711dc73196a2524ea8d10d289262f46d96896a3c719aaec2561a56c71368719a94b5cc4b53282a521d15b919d44febeadc951a7b105a48be905a4c8c2fe0a96c7c3a9b)
(k 7 10 0x4151d4d43a97aa90c78fa349a8c74fcfe265291ee52e3e750778fd451a7b0a37baac4fc1ed8e9fd44febb03bd460a3d482e243a416aa9b1663c68a2ec54aae721eeab26abb9f93f18e9f96ca918e9f976126773d9c6960fe9f96cb309fd7d1a54c345d8a59ecee2a2bbb99c65b13))))
(br 90
(br 77
(k 6 8 0x9fa470d0ce8d0de4b5233f97d33af41bc671dd1a2233340e1aa51257a89e0fe71129819438dbd6fa7b0919c4ee2d83888322d2c9fcb6de10122cb4262718daf6aa6d)
(k 7 11 0x4352d3d91f0dabb05f988bb919fd6e0f73bc8c7b55a542661a3697a4ac7b0da1b6fa670bb4ae6e1a6467f057a58f67751878a668d1ec6f073869dd56891561120bebd3d646992529691248dea955d8711fd430be296dea98da0c9991b14a44cce222663fa3491addea0bb91a657a46cbb0ea3b93289236a526a1febea38b79e9ee068f))
(br 85
(k 7 11 0x21421656bb22289a6291a8c7ba6c8494145d0d283099992d2f6460831ac9e0fd1b3bacc48dee7b4284188dafce6b31117b9ed2217c2fa3c3d4b23d51e8951a344a9494dd130de3390d1669f8fc673bccdee10a44bc416d67411ee7a91d4f50a5ec8c2ee4610a4d3dd672d8d8f52269f8aa8d21a731dd46a9)
(br 95
(k 5 7 0x47cea9b0939586b46894c9537031ee5986710692cd5371b0469231b419573dc3a99d36a9)
(br 120
(br 70
(k 6 10 0xb74b4ac59c6c1663d94b29819ee24a96d0c49567358da444dc5b8b88d97eee1449aa728986d96a2424e52ad26e46a322648c6ba58f628c3dace56c7)
(k 7 10 0x27a5b126c70a549aeca31235188f0f591a0d76b7044a86758d852a4c28e2e3aa263a2575f247172467596aa43d6668191340d5b3d84494b3312d44c4c4794a40c933695b235d8bb126519ec40d33529be561325d1b5430898ea5aa98d9fc0eaf52ccde418a5206969235d923519b4b69b))
(k 7 10 0x237332367f0eeac8ea1dd3246e2e52c86c0e529113294a7252d26c725619c8f26cea4c819d37332971f8b9030ce4d96c40e969394a8c24495a4d8e1129b5d94b48c4fcfe4fcb726e46bb036cd4fe245371b4184dc344dc7c96a6b1b126297378193946e0252ca5207238fa8c4e65624e468d9238fb1d1b05))))))
(br 129
(br 130
(br 143
(k 7 10 0x3da568d9fc91abe26c933b89b37aec4390d46c869d536b507b9191b3794b46d4e1b446d2d2b1f27b4991b4da44779362368729d1aa30d357ceaa887729ca89f271254e626f5712a9bbe4918de75328f95ca5c9584c92a655d94614b0d5a86f1472b26c29345869ed223e47b399452453d13d17737919944894b9b848c8e8a7314a57e8a48c34dab7)
(br 158
(k 7 10 0x12f2712ed326c2d522b70da4996a24c2da5d0a24c49b4c9b12695936b748afc91a3646d4e49c29d22b79b9bc4884d5a8b514645d6b35319360e69109ab55ba3c2655a2951e2447ca76851d442a957206f3ac6d3b45d4e7f1260d34986f9dc9e1a8a8518fe93049dad2251ca646ef)
(br 138
(k 6 8 0x7f28c10b493f8915f94f11e57d233737ab49685b9cc3f96e779966e29f2d8d9b44b8ef94a3612a7312e534da6523e6e8d)
(k 7 10 0x13193a468f24612f4593c343c4fe3795f48d1f370adcd6be86836af66215ad3222b74c41fe465c94928c7f52869c44aea942dadd230d9f8bb0bbafa3c235224bafc48cafd6d764d6562b4bb28c4aad6767f9b93f55c4485b89a1abb11aa311326f235695d468b2aba8d86a45df29))))
(br 124
(k 7 9 0x1b56928a8faf40da7f1ea22147290f651ae63f2d036a5a9b06736cad2e4957d27a57d5a2dc9b369941948f2e8b75689b2564dadcdb2d48afc4a88b89b699e85110294a6e650b9196d33d3693709736a2eb94a65ad3)
(br 139
(k 7 12 0x47c94a367f1368da3c224224a546a8d1e4b46d2b444d2526f3b358f68d25a226ad4896cfef102f52d4dc6cfe0fe8f16e5b0da92a6c26eb626cff1b48afc4288f97f693688dafd223c47b26c29ca60db31494408cb3d4dc6cfed31a62fe361ed6e1379d9fd4616e6512992bc4294ff1b4d84da249ea9457c92ab763919ed1eb5)
(br 95
(k 6 11 0x6723c5e96a48a7e4a53f4cea64a492af6469b17a4c6531b08d0f148ab69292cac234998af2d3c5220a9989c4536461371b96c051205b23504a4bc54b3b056a450e4792f37)
(br 105
(k 6 9 0x12b2d313099449292655b3713136894a6d4a10e4c6ae532464de7667448a2c9c24d1c48d41a2ad33b10f373dbbca296a29c87778990a712d6494cb4ff3f)
(br 90
(k 6 9 0x46c4bbc44bcb48697a3c499c351a49e53231367787f2b3234b56e4b81fd6f3f3da54808e22469bcecfe147373c5de890ae80a66779234dc97be894a5e4a2956e8f)
(k 7 12 0x529fc9f93f77a8c3fa7e4a5de910549fe7e2f499478851b65a971de29aef918a31fc8f9b89105ba455a434ad528a5a79fc9d89bab652ef2d8a514aa914e3da464a46352a44de16c9fa6c3f87f77acc358932cceea513b4d4f74a5de7b049522593f94a4ed12a914e2951e4a5dea34681b8cc42c952ef1)))))))
(br 123
(br 142
(k 7 11 0x28c26512c715f2e626102852e64697096a2b35266a997897266a926cde1472377aac5385f0a33d9073b9b9234ce4a0c79dcde2a504f52227accc9784da9489ad8a99fcee1a0de3faa49ca2249812761238f6899dbbe26f12d2a2a462631b4555f0a58d9fc2f53686ccd52bf)
(br 124
(k 4 6 0x949155c87f26d7b230deab15245455c4646bf)
(br 85
(k 6 9 0x136999bc4dc894cc7e235339a89183f99acc3b8de8954cbc8da662a407f1b3da3522bf1128985655a91214a928e46ef)
(br 95
(k 5 6 0xbd0710de669b11a25d7b1b12254926224a9245373b)
(k 7 12 0xef9dcdc4d9472946c42a2a25a7b456768db1c17e3625b2953442af6469711b1ed0e1952e18ebb1ec25e365d8f65ccd32d1524b5325ec8d12574a9236970c7a6838d061a96aed0646c99a372d237234dad477ab62b48956e46252ef48d760a92fcbc94d3e3624a77c8d363bcbb25e779ec28d1a21dde1ec5b3fab49f85daa65e2ec7b77a0c1fe7e77a6e76f1)))))
(br 119
(br 130
(br 93
(k 6 10 0x14b16f3b0b9a1832863a4cf74d4fc0ce3f9261a5ca9677271565281feb6894548a26244a4cb6445150ff1f12a568da93a6c4c499321ec699fd2a1dd1f3a9654e50a222f10de8f2ad132b)
(br 81
(k 6 11 0x2971f1a64fcf6559294d6971322210b1d9ea3e2fa3ab4cab10a49a362b2b23e429e22441a465a88be851e26d47449a362a18e8ba4e7323)
(k 7 11 0x20c2d8dead0f68d1e22f51eb527a444938f91f127158986f2deab22a8f07b9da4e561ec8f08d2cc8f3d9fd1f276277273da4e46c70c72ad6a0f7131124d89b3dced2b03bbc537233f891cfc10f294f676f10b6445234dc9d224ec9ea1c31e2aab4289198452bc4515e248c8d2964e910c78aa1484891246c7938c78a9b526d3)))
(br 136
(k 6 8 0x13f18f2714127f23519415daac918bb8489b23e4eb517655a261571511a9ba265645d2349e0248c94cfe1ad3093d1e264fca89562250f1595848e7e2767f93d1e1af1)
(k 7 10 0xb5202f110d5a93b78ccc21ab58fa8c2e6562e4a0a063e09b1ee971f133266a9a6cee02052a8c9b1ee971f102499339194b3b86b4ca0893788930bb52478a4e8695c55a61412ecc79dbc41033b2b26d9f8932154ad311f9fa6693c8e1b1d)))
(br 130
(br 63
(k 6 10 0x12b2de8ba3e1776f9ab1c56d3b8fb4c95a3f570b322f5b3da565dc9c15a6750d099184b277352929da962a1473b2eebb8fcfc27f1f9a91fb59111bc9fa96771b)
(k 7 11 0x50d310a569891a151b151350b69363821d0b1569855d449694a754b8d35d8972ec5d9114b91542b4cbf2f095a5cbb93846e4e9726a93b1c9693b4292d44652d32ee5e6f08ac6cc625cc710a49a8d1a12242b1c4ac96444f69718e5a97abb93a3c1bd22234830b69aa1ca5a4d8e5d84b54b1ec919dd0ad30ad4291b31e2a8d5182ed1ba99779f994b931d2f1f))
(k 7 11 0x9dd1c22666584afd1e771d052a246d9f81ec8f9fd4445c92a64ff27a394d2948f4bc3f8a514a8fa892f69cfe671105351a24f4d56d1c4fe9b3388c2447da64de661764bcbe5a34d239392705ac7e96a329655b1c8fb4e2f012be57e2a57e3e4fca949d7a2a5560ee42cfc3688899442cac25cca778e9fda6f9)))))))

set_option maxHeartbeats 0 in
theorem group9 : ClosedState 218 (0x10000040802010008000000000000000000, 0x200000000000000000000000013f0a1000000000000000000000000) :=
(br 133
(br 71
(k 6 8 0x43d1326e9192b48c46cbe1ef512f91a5b0d21a4a5ea610834261e3e4969a5093190925af91a55611a591a65295)
(k 7 11 0x2c3377cb1491bd426aaabe58a21dea6112f3fe6e2ae46156928e4631f23b23b43878693e65a950b31dcda4684dd7af940c43d7a44e3a43d2596bfd8a4bd2d25a77044b1c89996ae2ed59a1887af52d9791e022471b2ee0b63a1793c9941b923aa9cd7a19d411c51b0f7a8adcbc41a9ab515b979fe20c895acdc809fe1ef2fadcb48f8f597c8e1a99))
(br 135
(br 149
(k 6 9 0x1b494d247f9db250da14e6d9294d11e8d11eeda4a5447d1a969dad111a5ea3ef5078d35f22f61222431a9c24c7671519370a7a697af948c7697b094787aa9a8d0c2bd4b532c5)
(k 7 11 0xbf344f51298faf69b2ac4dc0c6898a253032f69490255bde6226e91bdc8e91a5593729d463dc5463c7dea0f27b4a43da041746d4d9464caae033b13506f9dd0cc57b94326ea7a1dea3d47ad0c54dee4fdeac58f826291a34bda494d29aa336933431369891e4cb16031b))
(br 129
(k 7 12 0x18a6d2448288909e29a6c999d8653c50a7f18a1f26598867204f19294734cc528a4154751868d113b3db144b48d96d8b1312a628e64a51b3e4cb310e2548733c65b252766987b628531eca3a8c34ff3f13b2dafc31428e530da88997c8f14dca326e5da56992f64aff21a968a8c360a5e8bb0bb86d444c9015ebe43feb65d9292f537251b85dbe50a8f)
(br 127
(k 7 10 0x26cab2528288f224d15d8b321a34eb73f55c4c8095b4fd1e1468d4b4ab08d80c1411b5b809ea992fc6c5185da371f20a94df4be1327b04c97ac59fd1c9fca64a2f4bb7c8f556c8925496dbcc718a949325ecfea32b)
(br 123
(br 141
(k 6 10 0x8fa641064d8f5a19fe9e28c8ab1537978549334116932c163e1ec13c32af4f7475fcec97a3e0f131a250a1eb2f47d325f)
(k 7 12 0x1ee8e92cfcbf0b25490228a5a9ec1b4911de0aa332c7c2348512d948639b9ecca408adc9ca907b1de1a9b889968dec5558a92243db15e32f0f62249d994bf2ae6e05fcecf6652ae5a17f0d17ec578c4c4397a20c6d28e5217a51d144fcf7374a4ca2fca1a555b398c528697bd5e20f592cbd5723))
(k 7 12 0x435332b095a3e522ed33231ea26af550e3e1434ccfc51ede8fb38f121b050992a61a2651af52fc6c157494a8ab6292f23d1f08949da28686523d06434d3a4bb60a47cb3a3c34d2d5d92f23cbfa66365f1766992f9687718b2f1a71f2fe373b808c52026289fbb4bd14d5423cab44a02792764fe5655995f20899f8591a693a25da17623e7f5113292c9e8f0d27623e5623c855f897a8c8f44b15e313))))))

set_option maxHeartbeats 0 in
theorem group10 : ClosedState 218 (0x10000040802010200000000000000000000, 0x200000000000000000000000013f0a1000008000000000000000000) :=
(br 85
(br 68
(k 7 12 0x3dc62c4c7ba26771397c96f3c65e5f07ca1431a3478b16268f035a34b213986ccd2b11a733687354881479132630d3bbfc3d9152a44d1ee5650ca9989154ac3d6575134c99d0e6e09997da66b0af4380c3c2aee717705242a6bc626454ed20a7a8f5ba9592a6b77d06d78d450f9588ac5ca923c9f9dd5b21b470da348f6988809ed313bbde46ef)
(k 6 12 0x7a97d1a428495fe48c6d77a14eec50d3488f91dcc534d0a1ef2f0f1339ef0f0ceff07a9e23fe722a9ecb21acf25f4684e4b25f27e4fe2651cacbde46871dddead1de628779e4be315f28f))
(br 105
(br 68
(k 7 10 0xf920a1a50578cbc3e50a45de21f2859f9fc4e6031f08ba6c78c6cfee720a7c91580c3c869e2265059186b0931343c4091378d6cf645ca3a1c32a1e674d88131d0522ef195bbc1de0a4cd3647d011018bcc636ff)
(k 7 10 0x829de8522a454f94281e62ad1434daa70f62363d996c2404ef688f11de789b478be6560f7231e32b236ff3bb148f9012a51587827301329e22a61b237783db147cc0480c6c4c886cfe53337fa6c45491c35de52486c7d3918e8dc560a12389cbc92923ad93695bbde246d051368dca5fead))
(br 135
(br 149
(k 7 10 0xdb4d3b4849f2ad1311da4155b4922b25a194d2b24fd4994a3ead3b5de791ea6292d3b512b515a3d62a5248abbe62206d1212c5368b747ca7073a49e2ad3d88f3441ee923cab54a062bd6a33720678a5eac94382d2432902b2a624d8f13d8639e23f35bbd128d)
(k 7 10 0x50c43bbc4a5dead1de3be7f0324a9f9fea9894c052581892a0329918f118a77ca454a2a78cced69b01b6633508d36b14763c452aa53639c11a99a4bd4a687f91c048bcc6871b20a31d03988897a898d0cf231c8d98f312666388d1123cab5e2f5a48a93e45aa873115229af7789691e48d5462af59b85298a44ad440ca9329332066d40a36033b))
(br 115
(k 7 9 0x1a2ef48c929ea45e6a5bccc4dd3f3f8ad2266a29421b3124a25df0322e36836c16069191f3fc3fc8c86a7e4c5fe4a5df0344aec9f84353146a24829018ba944dd23989fe1e4239022b994fe6d81a6c434da224869b6ca45c76a67312943fe62869b6ce23e40e62d13d56f1b)
(br 145
(k 7 12 0x82a3f5720a7ccfc314f63f846d1b0597821e7e63a34b58fbdc2d61a9b87b2d64a314405127f117545128fa7c0c7695a10e82824aaa87948224925bc0eb67b1059f92981cac414994a6069b46844c0d6a25303112ad9374dbdde2ef)
(br 155
(k 7 12 0x8920268cb4a19dead1a24484d84d206489655a7b0ad8a8d181a944786339a26924251540c7fa6c98a128936a3411b1511ea57a8912145350a48994779294262a8d629034543fe86a507f4289b7fbe44555195bbd5a0d30322e8f2068b91f4f09da867b7bcbc2b62eff15195bbd12f114a40cf611a7b2126d6291e3c4408979ede24c552f722e95bfc23d8a5266b033bd12b5)
(k 7 12 0x31481cb426d1a39856a358e1b489a068d32c148ba9e44e5e1ec4a55144881d358a5455b2b77bc421c2f9fe899691f2ae3fe7e4fe931313125b0d9fc0c081cee626d0ef689ed4e0be8d3bd5a3fcef44e1e0a4bc7abfc89bbde25b)))))))

set_option maxHeartbeats 0 in
theorem group11 : ClosedState 218 (0x10000040802010000000000000000000000, 0x200000000000000000000000013f0a1000208000000000000000000) :=
(br 71
(br 93
(k 7 12 0x27f5944c44e02a8a2444e464351244c112ef5696f373c88d26c1a50a3cab419c8577a24de34507052463bcde26ead1def51de0cf13a8a251af1115224f985889468f510a892174524a3090b2177aac25662254f53d842e468690b7adf47ad4512b5)
(br 99
(k 6 11 0x1fc3fa4e2d47abc4b1c15de1c424a29e92ad788a53c5157aa3476a2aef87cac2034387c6c1ea73112404717c9e61e0f594a956b0b)
(br 90
(k 7 9 0xa5101999e28914a2f42b217270eef144c6c21e7b4c87b3c8bd17a2b4cc5e857270aa32bc5127f17a3d8772f51246c9921e7b4a9cc869274a886ade8e22e4cc8d8a1594dc8e025285e8747317a39c3d1303)
(k 7 13 0xc53bd2342c316563e4a5226177b1f252a02628bd18d133314a0ac9b44c6c7c9122b48bbe48978892c3d211e33742cbd3c90644c15af195c3c80ccc80c6d7e7f1271f244c3e5643cf62247b8da1673096be489359367891b42c5ea6c2de363da1673379370f62a9360ca6f270f6b70f6ef42cbd3c81fc571b18a6b26d7f03))))
(br 61
(br 135
(br 149
(k 6 12 0x3b44ca53611231cd151d90348c7347c9b4925276c94909032cbbc9b8f12adde891569507938876dedde11293236a73d51ac71ea4492740d2ab5)
(br 161
(k 7 9 0x494f93bced20a77c7c234f30114e3d52623ead1eed14c85591a6d2152a14eab0c6698651eaf177a142f5ee8fa027944b1c4c88fbd5014d880c9c734a8733c512b509a2fd2a1ee8fcdd2511fa4a4a15749495de591495f95695568ad0aba4bbd3122a39c051291)
(k 7 12 0x3bd5a3bd124a5a62258e931de8728a47c5a9a76b9492578a6c26ca9bbdeeab20205a9ae533149493c06d703262948f58f90112ab55b90169c6c7baaa6884991329122f7076d1a49271f27bab46997ed18f91f0b581ca44d89177bde623bc792d5ea2b29b09b469e42ae46ac9ee4557e236572ad129124e2bb5981ad6033b)))
(br 105
(br 119
(br 68
(k 6 8 0x7f156bd31c5689186d444997c558791fd1a2adda4057a1223191a78a961a490912155623527809378188d122244c6214ef05868c5435e33b)
(k 7 10 0x52c3432933011264c8fe1dd22c50ee5291f45d0348c81ced261b532d11322ec990de9155925414ff24b0305fadc8c919e28184a52252964bda426986ced26ad26e2b646204f1436762073b48cde252813288d4044dd2191ab5225ec81a733b2523460a80c8cf29b))
(k 7 13 0x895da9445d769908997aac3fa7e2fab5936ad4b65226d324c501829475592926456d559485b55cc44553146a5b018d88b932bb0ee4c922ab89bfc8990144d258b852a242456ead059204d25ea6e6e494868931270d388ad21e260e632ab432a6e4a7f9f85b252712530d44c1e3292667f25132adcddff03))
(br 90
(k 7 10 0x2b63fc6c2acf14483bc052abb08912b2b5d8f1404f528296cc636ff12a2ad3231495b08a5264957a97e2fd1f14a49e631b2a2939e3234d93f14c5fc8c4a9026390e55aec27e9bde549869437abc512f709da24c59b849d2a62c8c496464d66e7f9f89b04a96d3794addff03)
(br 99
(k 6 9 0x2b64b234d48f9e34320a1bc94aa2ab95bfc9b824e1b2721b1f82927788255774112b0509d932bb5689490e55bd512f19585b24f0d2025992b0929db45270524a86bc48084955b59113017baae46ef)
(br 93
(k 7 10 0x496067ba047303c95c735690d1fe86a347344898c349920243512a54181dcda491cc869fe36a0d2b05024a35ea204a28ef1cdea8d449512dc8989a8d11216c6f49932ef56bc41b5de4c8788892b5ef2f3fc36bbd1aab)
(br 129
(k 6 8 0x4950d21aef05b9cd5a4a4949be1b0510d44c5ba4b2924e5252577bdd5a0df0d44877c8d371265b1bd8af1)
(k 7 10 0x7896478acc4360a28f0d78bbc31492093053c4fe11a4910182addff1b0c54d95a1124d89591924569018d94986cee0a1fe37a6c3fd3621d1a115acc8ddead0ef37a255626cc5077ced4986a24898431265b779f24bc55c4c77c8e4aad78855d241cd1346d667f17a9b3148a8f23f8794a63639a357ef7)))))))
(br 91
(br 93
(k 7 11 0x21a850ff689b5264c8a2a66594042cbd54a8308112946bd41332ca34cf0d528ff1ce949322b69fc14f12cc343fe0ad136a6c0da495e2810f28d4d8f10ff2f8dad3235263e532ad1fe4143fe0a6d469050ff36a3426c46bd63683738ff48c4c63613c81cae1a7f9b56a95)
(br 105
(k 6 8 0x14e6d132f909329d1b01099a1526252a73685fa0d4b0d0ff1fe91a34be20642dfe93246993694ad10f24c8a5488a5244993f88590a5f216959b526ad)
(br 90
(k 5 7 0x11b10d206c5469321da4c5fe7f0ee16d0e3fc0d2a6d20226deaa5)
(br 72
(k 7 12 0x65809e30f26e78878a0aad91882bbc3b94abf86c0c1ce072b0f1a78ed20359998f191829d33569e4ce26e310797f99c18a679590506e6280d945f9de266b282c8c2346f36c36069b2062b4ff26e15ab3a792991994569ce1f0b09b2cc735698a1667f1ce3e22eff0ad5fc0e623b40ff3b965668d80841c8cb31051a6924c9b61b1b)
(k 7 10 0xf11eb0f10d68a64a50869fe062527f0a53fc6dce2365b23a769fe1e952161fd0125473cc485c8e3610f9d96c194f1a6881994f19d8789643d45a65949fc185a221e991eb29329cd66085c6cce831fd4a8d)))))
(br 76
(br 105
(k 7 9 0x3fc78aca40cba40ce6ad252819fed1087a0665808ef1769b688931de7f56c8c26f03878f13fe263fe3e3448ba867f21462a52918bbad99dde1243988d3fce602891fe1febd0cb1d628731124dc3c96bfe02f9)
(br 135
(k 7 10 0x8563a547798ead344858d64995624cab46cad24a809229b36c8c2f5ea2f6020cb014890163be41df4143a024ac85a572510ead1eed14058e1cc7a9a28508739a3552b3206314f5a686d22ebd9185ac2c39aad8e89)
(br 145
(k 7 11 0x31c5d859c342eea325819ee216ab0f5859257bace5e31e3e4f1ee24b57a898a3de862ecc78f90b216f715285aee5e5f0ce0329b522678192b42cab63bbc81844ad61649819d6b0d15af14d8496a2a799c56a4a809eb435d881d3e367f)
(br 124
(k 5 7 0x1015ac4b7fcb44dcab56bc42b5221b43cab576e7)
(br 89
(k 6 8 0x12d2348da074526e9687fbd5e273ccc398ab7b8ef8188d80903156f71567356a4411a838d9e23dc1cdfe7ba341ce5f0b3bd56c7)
(k 7 11 0x3450d292689e43287956bc4b50ca5684a8ce9b5a90d11a952b576e705f398c73baac3c43d5e3370c6a8b9cfe1ccf1103a8b9d0e0678db9c733c5065592d15686bc58e10131d7687039cda9b2b8a6aed8e7f2363d6561b47731ca8aedfe8192d859cc8591b1df273c5363d50d5d99d6a89))))))
(br 86
(br 72
(br 85
(k 7 10 0x43c9394985c944dcc443de218f0b0f29b7b8d342dfe6d10e18d0b39acc21e639386f6992d85a244d90f2048798c899be4e3fd0f85be42de456b2c706929878d665ef74395950c890f79294387c54deef)
(br 141
(k 6 8 0x11a771cc6f21c3c4fe3c4b34d93542d0e1e29b224819e2b3be8cc40da64a47bd260a44de22cd7f3b0a553929a483993659d0cbf8f84dbde630f)
(br 133
(k 4 6 0x2f529294528874cc39d24f30f24a3b54ed3)
(br 77
(k 5 8 0x772049b8b6f10f778a76879e4213053c9b432873c94ee0c6f13fcf2b31ce3dca1cade2f9)
(k 7 12 0x3fcf149c53b4c34e7e938bfab9133e47f9a65fa6e34cbfb38d389c94cf0321e17e8117f0d3c6061f240cdc7b8f720607291de7b85fca6070d1133bcfe44c44bbd26224ef43bc4b73b24e3fd8e0e72d0e73f9fe67292bf8185399e1e29da61f210e6781cdc7c85fcde068131c1fc932fe0687bc6ae31cd397852b4c3bc9bc1606878a569a9c3c4da7ca1c772b)))))
(br 93
(k 7 11 0xa88be546264a52b77bc49d9133ca34414a546a5446a1c1026910278ced4a3c5f21e47fd641e502d30af05102f136a6ca49490ae399b48d828812570d3fdce216495ff330ae39d243fe5a0ec73829b5a60e6890b681044bbcb6379b5e2930ff859de21d1aab)
(k 7 10 0xa51e2891032da16930713688152a6c10537a254e434ff1e30920a5ea252685216398631dd123c478a94558e689538811e240a9446d026d4d9e4234fe4a839a350e22a0f12d90b359e54a8d1a678a254e2867307fa5e7321e7f9b61610a4bd0e3b9b5de95079398790c23c9cd6607ef12860fe5e7344a3556c7)))
(br 85
(k 7 10 0x43cef95b140f73b99487b1deab306754a445da5e8d8959a50936831c2cef07fc6c85c3ce62367321deea95993743d2d03baa5ee5dd5c14e7387977437ca5499896ccdee09a2d9be1e414ef5d8898ef0b1eaef638bf0f72a4d33be622bb3b869bd220c77783be626d699bd4e89)
(br 68
(k 7 12 0x21b2b0ff1b1ea86aec49c3c8dafc8d913bfbc45990d21a78a9486a36954198c329314997e2cc44cef2da4de21a64b61a638f2a510d31c7952cc45fa54c73b0a746cc73c4789b69a3fc7fc4c8d9f234dff3196819d1bbca72f186c5c45d262fc8dc3e62bd0ff9887bbbe1a21a9310d36a9da60de86a4c499cd7705)
(k 7 12 0x1311b43cb1c99853995ea6893b263331ee87898c6c87ceccaf50fe878f2d159aa418d3b277315486d62a44106a97a88368a9445dfe63869a2eff1612fe761b51795bc58a20aff14982b1da22768ba34bb10b8e8b3469e2c77a852b4c3c58e2932f699a43c50e166f134e76176a58baa61a9307346c7aced663e4598b337a36a91ea46d1741aedce13141ce4959770982817c9d90eb38daa57e95))))))))

set_option maxHeartbeats 0 in
theorem group12 : ClosedState 218 (0x200000040802010000000000000000000000, 0x200000000000000000001000013f0a1000000000000000000000000) :=
(br 122
(br 148
(br 91
(k 7 13 0x19c1cd1b450918e649247254696c3ee3a1cc9fc8c2fd578a88391944a51e291acd1a7f0fb8e95a1ff230f745073918f6529fd1abb0a7bece7329232949197d1aa314b7f8f13fd7e15aff4bd4f7d9ce29e9f9fc2b5e27397e4351e469d14b7f87fd0df655c3fbfc2743fa35fe5f9184d93a4abfcf611d249643fe86859c54ab5)
(br 86
(k 5 9 0xff2ce929097387131c47d1a55a8dff43028e468d0e65daacbf7f85da25cf351570b)
(br 76
(k 7 9 0x4fc4bcb58592c8e97a286b517a899f8ab5989288d274e36909aa751d38cfc908fe27f434956b5b4bbfc2d4e21ce719fa9e314b38e33509f2d7f8548fe38bfd4342d3a20673a168f0e29fa9e259fc4bbfd7b23)
(k 7 11 0x3bc5c0ff7f84b9c5a92e2d43ecf19fa56973fbfc819ce484969fc5e91abb12392a75ff35103a692d38844a5d6ac514d4b94a2d65a40c274fe5ad9c4cc7f13ab5b3d3e470b12512eb252a465852511a8e967969c5fe11b3f16f78c5c9689b4e8969c51aff9a92304b9c65a8e87146bfd8aa3))))
(br 133
(k 7 10 0x11a266470f13a47aac59887d344cd664612e6929a8929a7916ab71523c96a999e90f4bd4b96c046391e23c97881d2d32975a881cdc274b525e932f9189aacc2866523450d66ab9a945265355ec8c31d1231d6631c59a14994bd361f09)
(br 142
(k 7 12 0x28c26651d0cf3592a448ca7becbf818fb2b7237f87987d245a8ff50c48d461f65597aff4bb14f212a4d4c52ea14a1dd512246ab10f9f8bb91ad48795b4d5fe974cc8422a8f0feff43e861352529c24a4ab7169bc865b0a15522dc5bd643fc23d0fa690f9edeed3790a94b9676109712e1f97d1e5983fd2e7f1673313531bdd06594c85350a1fe8529a9bb688d9ada512f1)
(br 127
(k 7 14 0x44d0c9948417b310bb3d80825e922f4ad44b14b790d944953a44952494909e285c184d96f012461ed363c56e54a74ad11578cb4455e280a362e4cc9b12e5190ac52a5560ff43315212b57a13a46c8cf11365b92392c042f58a4056f214cd645489d2366215a156adaa91f96a244ba5a9990885294890ba4edc42955244c5c478a92250aab0594e95b46a65e335)
(br 115
(k 7 10 0x5396e112854b9434d54731096db420cff7bac8a32467fa4891ded2587bc44c85bd953547e1e2655986c844564648c71123a6a142674991a6442a2a456477b5489ed6523a1827f4d8ac8d6e4c4235462ed5a18c31974ad42a242250aa3a5e6b09)
(k 7 9 0x23c7f12326f314789ba3e12b508f8085184afc96a6af116e8a851cb492d1c4b6b315788a31354ccf642fb085418a94d54e2249990865287592645ba6b315361250c4d51291c24f1999592dc99c8ca508da198e224a554d36030f))))))
(br 128
(br 76
(k 7 11 0x43d0509712e779697aff0a3ab2892b29785a2e1b4aea345751a34c7c5992ebd7fd6c56616207591a69791f4725434d7a81826da67fa3c5cba5bd3455a5e8784d9b5fe6883fbfe9e04d9fe2f0f9d88f819031224b92d40c5ba070b3fd3c1228d5acb54b6172f0d3369092451a53e5aff3b8490ce0b3abc2d0e4bc3c3b92eff1064687126d6a3152e8f0b9aa90f3fe7a2d4834d8bfc2cff17717a79fd7b23)
(br 91
(k 7 10 0x3c4a913da6bb50b087c14c61ec5fa945f8eece1fea959852c3cff42cd32d0ffa987359c7c97966414b552882a344a50546d244e60a2ce532d7f88d22a5dc14978529e60a2527f7fcb5f67714a8f8d31a29ebec244b57da3c2d8e614a5b3fafe2f03)
(br 71
(k 7 10 0x3fd69a59d52e29a5d1564bc345d92e8d91c2ca1a4e315da314957f939346161d478bb476c4c4ce862ad8aff112528c54bc2cef2d08d1c53a49cc522e6290e2a43cf622eb51cc7f2451224e62bb41fe8662bfca38b5244ee63c2d2ebd24a08129662fb27b2393851c8d8a1fc9729e4b91252ad61703)
(k 6 9 0x12f2a60ff438bc3c87a5e43e0a2444f31dfe2e48921e7fa6cd32d25aa08d39491309ba6a770f76825ea7431fed382c7c53df7030a5828b3d3c8fc4dda524629220eaa90e2d344929252754dcb5fe77))))
(br 152
(br 127
(k 7 12 0x32ae5431c447a6c4a9a239cbf47c90cf572b7212a916a8793d525f618b2f73e0c2fe829192196c5c629a654890b14d32a4506667b9de9226a549363bc251509b4d5db217385b34cbd93669c865aab0c58e91d3893a5844758b2523a715189d45434e071d5b88f871225cf0956ca411297628c5848328e7a19fc21f214bb14d35c84eae426d127105d90922c54790917e69c84909672543d5abd)
(br 118
(k 5 7 0x113157151ce39c852fa4a4556efb1379788f2b45f14da1d9c2546da6addcf09)
(k 7 11 0x48416a8f21aa33a9095bb9d1d24e3466a23d4f8e85eae62f150ad5e93f48cb726a5bc55cf2927a5bcbf16e6d0b7a3cea5bcf612505370ba4ed13578a89ba7e7f13d73a3c3fab6bf07dcfc69d3cfe1477539d1e1375b2b2a785b26eb67f5fc562e2d45f92b5bb4c4fda61fd5b5fc5c4ed3d698b962d3e3b0310f5c93526c3fd3d46f7)))
(br 132
(br 143
(k 7 10 0x2b48aadc4b96a17ead12b4a9a22b495b797eb782c0c4c8a7568bd4162a50c2dce6bf598d32f50524a8a952a317295912994bbfc9598a254b7a5c6292a42d130f9e8d343c69a1ea951882cfcb34ac9b5b87b274d310f5e88982d0d5aed)
(br 115
(br 146
(k 6 9 0x12928e564ff06d51cd6529715328cad17a56d0e53232531509751e6a2dcd12b4819c6534b2524a60626446ca5fe95)
(br 134
(k 6 11 0x16f4d16efb45d4127ea68b77885fd3646a0d1c1374a95b4145c4795b8d3f84da3cad2dd2216f3f1a65bcbd47152724d8146d344d367a17c93a255aed)
(k 7 12 0xbf1358a8a6ca686d117e27f150a394d1da213f519b459cfe8956d544d5a22742fd1e958ad242f91e4c96e13a4ba148f28da21b55a0eb2714e2f8eb432a5133d10f698ce5950f51876a53672fd0f59487a54fe2fc8f056a06529a9feb61523fab681cf48793d42b452e23ca32541134d82a6a51b442fab62b13)))
(br 129
(k 7 11 0xd328e82bec2de0b370b978a2e828f124b2345c5bc14ff3f24a52d235a8892e5e25bcadc9df6226675be0a8ba168f0429d52e252568bd4dc8c4f4ad94bc64aff16e3fede27b0548d173f819cf4c505ec8dff2509292a1443ab6b6bf)
(br 94
(k 6 10 0x7fa24b9034d5b0f8988798ab97f8ff2b429d0a4ca0a29dfe897dcf44fe1e41469bfcb921e7f90f12eff4cb15f74917248c972d2b922a59ab5ff25)
(br 164
(k 7 10 0x25431a248acac95afc2de7b053c49e9322fcad5589fcf5f651c82956b321e4692e55cfc628bf2ae6b5b95bfc169a6d1c21caba3afc56ca9519764bcbc97c15f61324fd5723156f120a51d3355cac51d158e935132d39e87f46bedfe77)
(k 6 10 0x8aaca91bec8ede4858a3cd5ff551da28e0a3fcad887aae7ec52e6ca18afb42c4abb44a9a2ff2e853ab6fb42c87bb41feb6ff1a68594dbcc15133d0972ea46788c897e6897455c8dff25))))))
(br 120
(br 86
(k 7 11 0x22492bfc89c1427305899133bcec9c9ee2fc3ba3c2d9fe2e2e45c9b4b322634d72777fcb47f82e56f3d82c0c9ea5a8a93d4b5159587f3144dd3f3fb4c5cc9e1a4549c8369fd732392b9c10e6d1dd2221c633f891cf4b7a5b4781a1e34ce71ddfe122b71725b522d3454f782d2440c89b9d2229273a0691295a620a167497f9dc225fee7a1873c4e4f29)
(br 92
(br 91
(k 5 6 0x1171cf0f0ad9ee7b03051cb69e5fbec3b93b40c91b9e7a2957f0d)
(k 7 11 0x3ec43e2e225fec50e7978777fb4c2fa06225ce3b9fc1d4c62948ba0640cb29d3f855a8c9762a3c7384e9067f9a836a444b9544e9fe4e0ff032063bbfda69926e455234b53b8e93d1dcb31f6959669d0f643ce73fd2e6d1f6639a845d226320613c637d86f3dc89c560a73a2e7f9382cb4d86a5c40d471725aff62828e7ae722a8ebec51d3d3f97f0326a91a2b050a32d9254ebfda685))
(br 98
(k 6 8 0x9129c7fa1e18cab5fd12971232930d0f6b54dadc25b2f89a1e1fd0f40e2e4a426e4b232524962f157fa8ca4a5a898489e4699282452ee7878698694d45c92ca6068f)
(br 134
(k 7 10 0x14d624410a340e3a34ce4539662cd6e26d46a90ee16685b0a5a23e0611f4773a642fc9b1de761ec972a447a4e991ef058192328c5262a0ff274ba3c93a8e99739644c85f5b487d248e92db6a9285548245524ca0c81a9c5ace448d264e245332763fa8da689)
(k 6 9 0x18c4897473a06b507f818e78791db0a722071d2ea8c369133feda39d6d2a9038ea648ea4e20a916991d5483ac0cff43e563b45487581c75f685)))))
(br 144
(br 127
(k 7 12 0x314b6af52d09aaf52d94d545063a94d2442891c7532099a0d25a256855d2447646994a8adb14d344cf45e892b384ccf4ea2fd2d17252b9d6e1ce5acfc1dce72f52d3aa5d8b2b1ce96961344ad388b91124ba645e8eead69842cfc5e8e21d50a2f5329762c4c39d05b78b99696625ab9344ad2cc264be34426522c53aa5ed22dcb516ebfadc7c3d89b156955994947ca9cb455a552f25)
(br 125
(k 7 11 0xc50f244bb5052465ba864bcee286f782d244a4b7a7889768ed04d768c58ea16a6474ed9785bca48927aa58b92f2b650cb75dd3e472d0996287b1c55a123949ec87a0a975c8ad3142965dca62f5552426e3b3d44af489897b684adb4d2535175288f4fcaccbdda4fe52e7)
(k 6 10 0x47a5d0d0d39c90f21ead44c7c4361621aed12a689354b8b552852a8c9944c7dcf052261e442a261e4363a2922b72f96c36161db434d415aa55252d85c360a918c507f56c157ef7)))
(br 148
(br 130
(k 7 10 0x28d391fe8ea645ba7239c6996e919b5321c50b1439592316a4938adc6996e91a66929507f17e722aa9d3891d518bd0bd9a88969bfd234c8959471d0e795a3e9d5bae423a49b08c72dcb4a8ce22342d33d4b68a8e9b532d10e7a18adbfe6a25a73d0c294932712db3cd43f922b77d8a1a5e93ce49aa4e89898ff0735bcfc6393548acc7ba963ead)
(k 7 10 0x46ab43164656af4e7069a8d8e59c4c42e4af70a4b9e262b49718ae709162afcd392c0c4e922638e75192d39c73afc8bbfca4d3d6e44c63d54b0adc519a6a1c955afb13f4ae829690b24a995e9257b84fda72b17e0f6b769c960650d2716e146d116ec53bcb42fda656e4f0312747af5f71d))
(br 156
(k 6 12 0x26c971b49a9db6922e819eea35b4aa505350eeed5c83edce85d353b0e74b5f71752c54768a0a2e368b751bedcf0d091bfc3f9135198e1b4c729e97a8e92fb3b8fb1b4a0a47452467da8e071d)
(br 164
(k 7 11 0x50451bed0b156ff27e42e468995b03ad6ce2a68ff4c9ddf644c5353f4cb4c47afc85c8c23cea1e69a4cbee071d09a4752328cb7368790958fa651a1ec379fc34a3c8d1324691e7956897184062b9b4a24791720928952a9b2d0de23cf2ad05362ad342cd26d2350b05)
(k 6 10 0x1594ed2d4351f23eff0a30a554c55ce1cf0d4565afb14628e2a42e1af72568f88f15a950e686aea41a15722dc8fbfd33050a55497215c9942e1a15cbaae499829170f2b92464ba644a93251aa63b03))))))))))

set_option maxHeartbeats 0 in
theorem group13 : ClosedState 218 (0x40802090000000000000000000000, 0x200000000000000000021000013f0a1000000000000000000000000) :=
(br 129
(br 146
(br 124
(k 7 10 0x4f44ace4ca22e9b976de7f0f215a79195228f033ab4f229aad09156994a6a562ae703fa6485275720ba7f3fc9d1ff2d1fe23b393f9952ad318a535294cd5a4ce3a8bbc45488713623e65439b48ba567f4e9172531f4ac4f62efb26d22bf)
(br 89
(k 6 8 0x1150e7294ec194ce9b1e22b69b21b2b94bfc4050f46c2c1e33b4ae3a43e16a913613729202798797e2531d789294ac33a6dce9d)
(br 61
(k 7 10 0x1a657c62d64f227673012e43ca1e1fdf6698f55aca4878ad3f8bb2eb5b09d94d2d1ef10d1ac9092e4792135f3a878d6e2e12329dac0a28d2d6472b1e23d50d5a81b55a932748aa55a75b94bfc84a1e275f62747d929ada55a62b6b97884aca4acc256a2e4d11371f05a94c9b9892b9fca47f89e47d6cf31d)
(br 54
(k 7 13 0x4753b3ec1328d272989e63ad11fe23f238e838c8e17091fe8ba3a2b486ab69b91bc434efa2451d2e4993287dce45c95b233c89c8911f6a386a9c58576951a677469e206543a556a26428c9143e1a849328d272919e43feb6f11feb7931aca2eb54d88ba1c348f2930e2435225aa6d7f29)
(k 7 9 0x15b16c2be7f8bbec11eb2077ac91b714c9014269a07f4ab4c8693ab51261cd1e55cee3fa36530b15a2745212aa92e65a2a4b90915683f91e754eca4ca23cc51944a69aad0a932a74f20b4488a94a91e5d0a6ca522ad0ff8483d4ca4aaa6528d0b93291e1d46f0ca7f4aa74a315)))))
(br 156
(br 134
(k 6 9 0x49c95a2b595043696b290f6959324cc52ad652ff16b0b26228ad33c4b53d894a34b53c54a3c5671d12778852ad65305)
(br 128
(k 6 8 0x2a4a31318ba3e59e5a42c4797f179e974296162ed1523e479ec3c69aa58ba3447d36388b91c6da45cb99e9412d52a4f48bc54f91ecca9d)
(k 7 13 0x689fc68d2462a922a5171dd2a5c9372a4de2d4aca2e7f47d7c24e959eafc9193d253378a878cfc2cc8c68d263aef04a9733d42e0a15a6898a2fd7323848d14a4849a2628bb0ca7f4acdc82ae62b2b1a22541fd2a5ca757e45412b1d3fa94ad9eda618b095ac7c91a9a45cff8a85398a794b5f24b4c508fa99fed10ca12a2eda557699477dae63a28b091fe4dd457ca549da5a8e91d9eae60b31)))
(br 134
(k 6 8 0x73aa5312170120a2ec4ca6d0591859aa63af105dcfe464fca3a4e2d63e7b2ce3b0913634e160dae751a6626c53cac52df71d8793f254549c49387f36b9c52c2d6b29)
(br 128
(k 7 11 0xbb99c548a8bf8fbe426cf269c2c1ec5d8f2811cc2fd228f3c4ba1f66997f413c53a29423d0fac9ed1b170f199967968bb2043d8953f91f3722ef12e885d9c98ab64c9e255e6f59468254b399cf41c43a9da6c4dafd3b23)
(br 152
(k 6 12 0x11d4148fa468bc24525614dc23a560a26639cdc48a3e5a45d1f43cc53cbe42051a296b5c3c8fa1e793d51d11b652390f1ec87cace63d6463ecf54756b29)
(k 7 12 0x264a921648d1f490a9475eaf11ea4cd279e8ad344f59b9171a26d06f3da16730b54aa763f0902ec9e7a14948adb379584ec14bf8f8479054e87f9bcf44153b494a8fb3c58a11e9b994bf7abe47c8b58e82bda44748cb52667a2133d1f28fa4f49568a4c547ca3aa323ab56282363e9ec247d87369c75a23c4919fc7897ea91e22951aa307b0f717af8a585ad5eb29))))))
(br 135
(br 146
(k 7 11 0x4ad4b3c47dcc480896bb5174c5f62534d959ec978f2242fb4bdda7f8f58b895b9e531523e739363fe56b323a0289266b73bc424de28a9098fbd6961df299581e6022d6ff94c5410e33a7526f14dc8c778da14da4c84abca62a13a4a9fc96a3e7a9cd670b)
(br 166
(br 122
(k 5 7 0x22ef11f265234b50d617e59bc6769587ccde16a9)
(br 128
(k 6 10 0x12d39c45d234d9177d9171e48bae677151f67387b1fc8b9665b0ca5f9361372359a745c8e74da8e76f11cc418d64f56619616a9)
(br 120
(k 6 10 0x7b1265b28cc51332dab4a48e7137499183295a28d3699166a91231ecb3490931fca33593d3dae6770d1da2e45cced494287f28d26fb)
(k 7 11 0x98cec90caca4885c7e12ed0ad90a12988e75a95252c3da145c90b94c5452e1aa92d94b4ad46ef15926486d2485ae64242e124c48ac75492a72d94bec2ce9615a7385839d664dcce622e44c52d8ba4c9e95a4c52d32a15f624449d15a492a2fcd35ca4c398b92544e9acfee70915666e4b41b557699317399443a0a6f5ca1656f9))))
(br 151
(k 7 12 0xa4a474b0b39482e54999cfd1578cec4b485b4bec2a6d29193b8a9150b6a90f69d42d6701296153019d89dc5df73110b20aff2422ce12ed429ce314b906d35b4c538ff3b57267036ab6925c9cd272b091bc5099e93b808a32c2a98a8a52ce16f5)
(br 124
(k 7 10 0xad0632dc7c1fc7395b9c4acce3f8b90ed0b39a3a4c4b31235ccae0a4ad314062e93099b484a9fc835486299546f506f958fb1670545cca628329172d92b699742dc8d2a16c829bc9ea626513182a2e9d5684a994e72169ba0dea85)
(k 7 12 0x293053c496c045189e1c50a78c840f275416122169d909e2216732132b15a42d3b214b6d2b309ec16573f27a4263e3bc39a65058590b1669b2ea389ee03231219d8f1ac847c84c534432c04f2194d14055247c78cec96927610b649ab49088ebede2855cc547aa024ac4550a7aa5a757f8ff40480cec7d95f3d926f58b8a90bf195f6b98e8809e456c24166859eae60b31)))))
(br 133
(br 105
(k 6 8 0x1dc3fc8f97cef01139a79da968689397dd3cffa4c54769173b48bce4fe45d06a505ccacfe7f84e9727fc950a09e95a144a9de921732b3fe5af9)
(k 7 10 0x52ad42948ba74849f3252dea792b45d3b4d7d9093e49da3e9ca760a2956a101978f98fc143bad4e72715a4a88ba6c40a0e021dc4a9fc8092a7aa0e522527f4b46892b4926e7f8ff90d5c23da24a52b058a89d29f293fc47a3f057c8ab8ff25af527d9c2927ad3d1f948a94a61a770f54969e8fa5eabcae46bb))
(br 125
(br 93
(k 7 12 0xc6f520a869b48ea42a50739eaa7a54fe55ddf151478690d368252953fc854a425f229e4f1fc689219bd5e2b2b1258489d1a29590886aa3213688352cbc434fe4942795816509a6a5f0d2cf293bc9c4b5fea691592895c54689ff05ab90d93c8c1e4698a87f7c8ff1fcda48d4d2526d3c44a8f992bfd2f1f28f968454ff4d495eb17)
(br 105
(k 7 9 0x1a493c144aaa6254ef1d23a9387f9d92996c5c8b90a2530d29b1796a94a4a727f89cc8495c9e0a4852d8e9214ed2d8bcc44a927127a684ea56731749895a4f1d27b174284c69a92c5e5af90938db438b87f958499a213a935ccae922d26d28c20e2e4342fae6567f969371dc416d25189390cac1e5392deb93fc5e7715)
(k 7 11 0x2de214f76329e5b0957c94a255312956a277174ece48b917172ed8a85498c9945df3250952e5f22e60a1e294cb62e1cead84873c861a0b69dc5d3a414a495f4a5cf0d0774ac256b4d0b9908994163a3e52147498cbd2b05f979ff238489b3d4d11e27fb143442fcacf248c98caccab98a9371de13d397fcac84a0a52921426632f0d12e54a314f534432ae62a7cc5e96a3)))
(br 127
(br 105
(k 6 9 0x25f290773fc8c2791f1448ba0c42a8e734b2464c51547c1d6a627882d5cef23ad9054a49492d9cc343bc7e967b09d3d83b45d2617c91835c8e4a7f272919ed2a4fc68a1b39098c967e8bccd06bb)
(k 7 11 0x49473cac5c88fae69655d1f4d8868b99c9ac5a92d78a6e663141dd730507b62ad656a315a24b2d5a90110692a548a8fead73825602991a24255b05105988d14f603392122549eaf8b521278be46d4ca523d52d4fe2f25918b541456b9c24693829cf2f16a73c9656bb))
(k 7 12 0x9b76c24242bb49e7699c040b9a69de962cc8697268cfe762ed2710d909722ee867f95c142ee0a4250199be44bc13c20d767f9f93f928a69326b2ee5ef1868519ac9b12522b4d47deabb848d34ec9b09997aee032322e1395cc165626c4da7e4944db9e970d21a42a3e24d1f9fc164620299b9d0510178939828f199c5c25331242ad10ad182cad76ef))))))

set_option maxHeartbeats 0 in
theorem group14 : ClosedState 218 (0x40802014000000000000000000000, 0x200000000000000000021000013f0a1080000000000000000000000) :=
(br 146
(br 124
(br 120
(k 6 11 0xf73ec73c249d8f71345cc50ff3de2a122368baa6c0e128ba6c84a268b8e67ba0644d039ea9225a8f29313639032064ca768b9fd3b27)
(br 95
(k 4 5 0x55bdc8b9ee819fc49c9386d81994fe9d)
(k 7 11 0x1ee63c2c6286f2ec7fb1e172306f3fe172d2065d84d995460874eb1cbb40cde3d557126bb216c77f9270f2819469b20610a6563946634792d27e21493ab91542e5a1ec969b6066525a1edea5ad23819e4fefb13a44c6d9389b0914d8793fa76061273549c36a6c4a972454be7f5d9174ed031238a84e3fcdb6d12344c7f8ff89a3e6d32cd41e4da266858993f8bd0d46e7)))
(br 120
(k 7 12 0x14b253152524a61eb313b2e85cc350342435a564dc3c17c6dbf9fe9a4243589d959370f94c8c286b387848e925caae2a136b3079be8bb4e51b2308d8a9435991c7a82d2355b819ee52ff27210f2ad24f21ec498be3d9fd72ed08f236462b646c8cbe4b4f540cf60f5a3a6449ae69a047d2d4591c0c7f8a391bd65317)
(br 132
(k 7 11 0x11f085a4aac34e3e1234de52d38186d2cd7a650d347e522648f5e9e42471f1a703948d34ac5eaacbe1fc7331d668d0c73990a5d9ea40c79368ab18e36bec3fd26d38a8c72ac2f4f539c3d670b14d328ff4a4f2156d31fe91aecbe2faff09fd5546fb2469a923bec0c4e6527f89b919e4da08d359364ec0d66e7)
(br 148
(k 7 10 0x1cceeff4ec7fc7c2ec36a8e7e87b9c488a6c8c48df4ca1ecb3a089146c0c525fe52489a46246a37db9c91c0e9a5e8819f6e705ed0d66ff4e51b150aa468fb638ab235464e87fc547f90391c5c91c2cf2f5)
(k 7 11 0x11539c9a87f146beed0fef71a6ff40c9c90fa4939919664e5157790b10e456170f7b885a141373969c7c558d32ae2b490ab69b9dfe21639cb58f6d38ad0606d11663eed222afba0826f3b8abecf20969cd393d83cced2d36bee2e34cfb06917c51559a7410b97da1e699e43bcf755ace1642c2f4f2fb2925e8c5288ef3149b3c9493d68226e5aab2fc3d8bb988bd8ab4dff21)))))
(br 151
(br 135
(k 7 10 0x34c2e62a133410c23dd0b4982b448a8fb7b90d31495d25db210c629293c351a5258af112b435da434ab9991318a69cacfb9ec24739025287db4dfe2447d93b27146c51f6d349ca4526422ce122f5fe424a57d8b3275eb0b)
(br 133
(k 6 10 0x246fb1f622aef156b394833a1cab2cd3af71217da0a5292d24236c162a28a869dcabcae46bb212092ff10a2f559438eeef11594bd5564ec768deb311ea524284a5b2382b1c3b54e12176cad26d3)
(br 125
(k 7 9 0xb94b49d2422760af7109434de4b484a154ed310e26291c16ae226931267721cda0d34997a49069c5d122630536d4642bb0316730d6892d7892d4ed132a31794869bb436c1494c5e42414f517636b9e12a3)
(br 130
(k 7 11 0x3fce7388ff21af1468ab4ac55a4695cfd4b77a8c4682ae4ef1898bd4eca747ddec72623c45f3d95652c6f4dc24dde4351a5b2ae76f70932f91e16cab1e4ee17a8f50c933786f112a31ce37a4c723bcc60df1324694d9c3b627511da52ced1abb1fe399133784499c96a3e4691f1fe6b4297d4623e1ac639bd0b132a22f8dee75391f076ff0850ee5619c449bd76242672765f3dbbd26d3)
(k 7 10 0x129788ef34cbb0bb94877aeca35597e2aff1ee11778956a3628f79385da2ef17782f8dee71268b94190a52ef1334985f55bfda70d0525feab2927abc424751a5899c4d56e751848dfeab3c58e0bd7faacf111f4488791b9d7639c8f9cea70226a267738ab97d0aa304accf15778ef7fa4da709)))))
(br 161
(br 135
(br 124
(k 7 11 0x10ba487b18e260f29b9899c13c63378f2329fc42c7f5c876a93150fe859b8fb7896c8f8bd4b51f31837c14f1194fe730ce47817cb639a4ce21313ca6e3899d363ec78a6c2e4ca428797a9ec27a2e5996cfe9d01a96c731ed4e14e3d66a6342d5642d1ec70854cd567382ace68511e79628794dca74d87da14e71e4fe10a7939ce2a3)
(br 152
(k 4 6 0x5cc54f539c5c9ea84bfc5c8ff9e9ef05)
(k 7 10 0x48d47490d247d722548f11eb9105479e6931529248d267f89315977bd62e0fe77a7b2304ee92938a8b99ecae0af12921f76907b9dbc51229a8acec7bc8cf222a5ebecf58b8ed2929dbbc2e676274b93d9371f829051122248f428fb39aaca6a2a91ab27985c847689087b8fc15171230b4485d20a731da8f9ec9a92b82a267e4d495bb4e70eda4bfcac921a6c2d6624d5142ca0c7e4709)))
(br 124
(k 7 10 0x9113626d0b48bdc2f885d3cde1bce78f9332929b47aec3783298d1e23d137891349c48c7acb5ff0b55b1c558e72784dbec62c4d1e3ec89b9cab7f826ceee78fa8c7b8bb42cf78284997616cbb9dc4de249c91a0a254b98baedce48c91d5c31a7e79085ab917739eabb13b429eac72ae9d882d5dcf2722a85cb5f67f)
(br 130
(br 81
(k 7 10 0x2943b5df2b172a29e252a6b170edb2839e13314a51245d3f295359cc4c96afa2acbeff1499f8ffab8a4bbeb65d8ef7b89897259115699a427a143c9dcff23172a489fd2c73aee523b4d3908769fe8948e131f)
(br 93
(k 7 10 0x234ee34cbf3f0de455452525b0a5949b4224776992737c8526ef0e63bcb9378d31a721424be4dc7c44a463be8a112ef90a3c5ee764de26254da11f35448e75f535226ed2f889a5290ae489bc54a0eef142c47bee467f)
(k 7 11 0x14e585df290f6b92643be76f1049d8cda0b73b44d669d12d489cc5c91fa292148e621152dbbc8fa1761524f105b7790b3ecfe4dc843fe473148bdc7f848bbcae4d8e72268a8e68553837bec78929485221ed3aef3fd261e3234844ae72898f191cf43bc49bc6472922622e937789d7fc54fe1fe7b0b6a71157fa6e3ed3)))
(br 133
(k 6 9 0x94aec94a12c707aca5fe48c7777877c547ac8d76ab2ae0abab9bc8f1fe420df217b891a2a6f0e6a710a5d9fc918e6486fa48c89a8a3d8efb)
(k 7 10 0x3d49e8c72ed7a31cbb7ac840c778ca5eaff0275ff29788f115976bee431313b789232f4909e228d449b9e33b7d8f50da789295e9eb514ee2e56455d047a8f58b9599fca463a2e234c756e520f527652c7266a35597dff150890aba4c55a615689293350519de925ec8e261e247c8fc55a6ef8b89f9b4b30793c5460ce3fc5d768914617d77237391748d1f12991d9c69a5634ca35597dff09)))))
(br 81
(br 139
(k 7 10 0x47bc48693582891a6df2e711373a0a78c0c4d96717d1a23f4b69bfcb69722148d2054e0f1b39f32d7f89b2a28d4783c91b3f34c81a9ca3a52712a22149369ae4fefb1f60a7a5a671548dce4ace748e3eef)
(k 7 12 0x434f705cced238abec22606137a8a77038a929426464263e26a8f47c8aa46ef89b9c7d891bee1221c7dc551f81891bec7d956c50657393f55cd626f91a6468f103bd2dde9ab9c499ce8d0338ef4b248bed394886a26d30eeef55bfc4c62a3fc52c0e6e9d8f94ec9ac0cff1daef9589acfc4a4beff8993723c89cfc4c49234cbeff0778183bae5451733f49bbe4705))
(br 105
(br 61
(k 6 9 0x3ec137277d8436772748dde2ae270524240c9fc4cc7a88be34521226f19dc5cab9171de42638ab07f91a4cbeff)
(k 7 11 0x414528449245f9889b91d14c714a4da2645c82cb5f63c67685a467f126214949fc819ff1544d4a44c7f94e5289b91d1453b1c4b5294fd23529fca76b1217f93117c539e4558859fd4e534487fc4c90c2c7f92b85a27055288fa564d9566f1365391d5c2962e778ed1178abbe122568aa46ef0ff13828f14a448e0b57177450a744917529fe0621a7f053a6e7f95bb61645c9905f46aac85a4c52a6dfe67))
(br 99
(k 7 10 0x109095a6aff46891a5aff8592377aac435133b90d42bc44d49dbbe563fc7b8b9c2bbe461fd3549c94a46ef898b79fc91bbc48dde7ca3e1705242235518a9f245505544f92887cd64574a742885a2b591fd5c8a96f82a2e7b9d86f0a53e576539fcff07f216a27ca3e5afb)
(br 93
(k 7 12 0x113091fe1ee7fc55233e61642447c2c8ad05deab2d24fd693f9034b48a9f26d5a6d64851e54442c84858e249e26f9abbec9483bc5f33cce120ff3f97c8b9c5f2e72468b9178983fc4d1a45d0d4d90339d1777bc49b8be5c85f9f8a2a351e1243ca6dfe0929da6a85ae48597c4dede4d67e7fc4cfe0b990c543f8851b5262147947a242f9291db219d9eddf05)
(k 7 11 0x1f2e722677bc4738f1498ef3c4abbecf62770559847e62a4c25f239c9c86a168283dbecf121a7da63054987da0a71242ef1e2829fd0a8fbdc9888f8b822a6777a1c8f0b9848f20f2ef8a9f27f7388b9f27f5f894bbc849727f7887349c8499c9887b21cda21cb757166368f74521227aa4d5e2a4c5452c29ea635736913213455986d19d173d9fe0b03))))))))

set_option maxHeartbeats 0 in
theorem group15 : ClosedState 218 (0x40802010200000000000000000000, 0x200000000000000000021000013f0a1084000000000000000000000) :=
(br 146
(br 124
(br 143
(k 4 5 0x7fa6c4d9c52d0999966a22ea5c8d36e7)
(br 127
(k 6 9 0xfb4c49725655df7431f61ce659a9c4a9246d327a1233dcf52ba4836bc606c50f18182767efb7a93173a5a9b)
(k 7 13 0x42b4cf713d629727abec424a3a47177d8739f735316064f10344d5f91842a5c818f2c57885ca15a6194773d44d8f30320645513a381a68596d1c8124e2f6f1179ea524e8654ad733f7d8fb2c21acbb9eae448e2e1c6069b739fc4541ea752e93b097d94939e260e21966a629744da76060f2f513a274f29b3162e8f)))
(br 145
(br 77
(k 7 9 0x1ce65869d44ec32bd4d29d08d278d31de2a1e43bad4164ce8d8187a9fd5b0eef7789ec1530d3c50e11aff94846a1b2921ef1474ff3aa5c81a1a3b4991db392063fd0f73d660218a752661240c8791577b9c9e88d86bfe5221e5756ca5c3494b15e26d)
(k 7 12 0xef1de992143bda223469214fe1ff294ac40e1ad1388ab1a30d4a48bbc495bfceec51e2688ff454344a28d498ff3b8fb3feae1a2790ab629a65a0e221b2977944fb7392945d5b4ac77bec57d76978189d0e252cab7793324d1a5f176977aa3c3ecca3fcf73ee8640c81cf49486b165e28bcac25d76773f92b2566d0f75588b9e5e277628f113355bfda6b9))
(br 127
(k 7 11 0x44d030654acf553895b14ee4a5362645a9d48eca4e27b25689a125242d657033d6524a62f3f0ea18b0d274629ea8d94850eb2752ac819eb293d8f51eb4340e2f150ee7a8971ceb95d8b0c4c3b9ea1dcf5a1a1b335590312936ccd3612db5d844b6869b3d5f731)
(br 118
(k 6 8 0xb93bc2e49773c049691544de2f722a2430d978318eef189bec194d122a8ea6cf204d9e47162a5d52315730f)
(br 115
(k 7 11 0x4d6130313d84bec11f9d9730126a5cc0e9e6887daec9ac0d373120287a264a50d44df64ed2909b87cd606970195f6ef2123a8f2d30a7c34b27aa354e081a96658693aef2122c92e8d4791f3ec45eb30315981a2e8fced3715)
(k 7 12 0x404f525e968a77abc48fa1f032064a5eb3f12d7d9ea314fb43c879b607311528693a468b9a68275a6789748d1525cd342e8b9a6e8526a384e91af540eb31520640cd11f681c245cbc47b9ea81cfcf63dc4d49b2967b87c0c49972fb988f711e4265e3d61efb0e64790f1393526d0e2530f11ef1afc0d2f1d))))))
(br 156
(br 134
(br 157
(k 6 9 0x78bdc78c0c3f8f797bec1a72f7892f096d1da33f7dc5c2633f1522d58a29da72f7dbb4a89a676869a254b050a934e5e14b1757c4562f3f3fa3ee7)
(k 7 11 0x8e852ad43b905235271d97bec8e95182c4c8984c52659d4afb8b84ddf689c55317fcb41ff135a8a5bbcff69c7ca08a544de27d92927e94ad5fe0ff94d7c94d460b030a58b86b8f8a0c849f86d40ca427f2924cbc2246d4094b4994b177d83beb27fa2a52cac9267f29819171fea90a73fd124a62aef129779ff0311f3fe9647d2fadb4e26e7))
(br 128
(br 145
(k 7 10 0x6d779a6b90c547b445a9431fe2aedaef36a2473a3e1cf7d7790545dfe9b22e5a98a295da31d2f18e55bbc448594dbfcda771ce45e062a4c59783ba52e70db2d7f90331c4ec5e3e274b522a3b48adf492b3b9d0377994688e723eef0ef23dce2667897c8f49c5c77c0d121fe5b0da9db9d368d)
(k 7 10 0x4da744ea0a3bd0373899aadff151f6348ee414f9479059795331c369ddff1316a698768da77044d3666ef73c7c9a8ab3c4ef62a7a102651e27dbbcc50f19da6c779373d368ef22a3db4c81a3c8f9f29b4e8c519489131295ce81d9c3ed265f0fe2fced1b17))
(br 98
(k 6 9 0x76bbc4fc8f42a3ef90b93be462ac3c50af989bdc4f449cbc9bc8e3a4fc0c6859bc762a3bc9fbe6262e4f14ec3462a78cb62efb11f2d65a919297d87126efb11ef17c884ad4f11373fbee2f03)
(br 104
(k 7 9 0x11a8eb4c9991a2762a52c35cccdae73dc498ef91a3a738e7848930657794a771dea5b9e261cf5f1de6d2529ec8452c5cb4d271d8bbec1fc4ebbdce0ef3693a0751ae78491f48c2e69e478652352377bee3b03)
(br 92
(br 125
(k 7 10 0x4b417e628a838a5e9e44c748e8fe9a92d475a6a522a4569e3bc8ab4e569d0ed252ff4b8ff10a739fe861fd2d9a903112e7779b4968455ff2d369051ff154e9da07fa187fcc65a4c6768524c77c0e3a65)
(k 7 10 0xed10a45de2475a62266d73bbc8abdc96913738bb4acf139cfe13d89b9cab7783dd2c968ab8ea14a5a75a6ff12d8ea6a275ce246ef78c0c0f7989953d8e91d3b54a0d395d5410aef2fcf43f8863d93b2f9953b05))
(k 7 10 0xfb4147d86d8296b1d2daed22e22f4d4151a22f4d368ef0e791d0ddb090f296a0a474549a65d3b50a1fe4b4ff4314e9b36be4958ab5488fd2da61497fd44949fea922ed37d87daa450df647c738b6ff4d9b54e3ecf90813c4ff36d442eaa43e4bad38988b8f12f97482bb4425dab5212195ce195f63fd09559031038ed6de2123789575b829b5df3d))))))
(br 122
(k 7 13 0xf1848f14a62ae71ce43e9a1def11de791de43cbe8d8a8acc5d295288b8f12d5de892dd2cad88bc062aab149878a914f598b852c7c3594f0f73cec26a4554f0f8b9297fcac266ef31541525e20898aa1aef23ac59082eaac9929a264d6e78086b84c8c9f9218e8ffa890f3c5099e9ee4752b0f652c5cf70a78bcfe52fb)
(br 128
(br 59
(k 6 10 0x6d212ed0e64b9772d0ba76949424e3351da21c9915689be96a1e289264be45473bc4eaef14a05d9e91586bc4249572d3a9a2a9276156ff9189748df6c5)
(k 7 11 0x4bc4d0508d17e0b231093beaefb28622696195177dc3c5a8a5bbe471f0c616d4e4786329c8f3888994d87a47492e66a13c3cbb58a224ed54cb45393343847c8d151da9682ecceef368410c70946a249222e06744bbe474b27a454ca5349ac5d13333a9172ad4387b9c8a90f45517448e221eed45c408eaa754887a4c31bb58b3b))
(br 134
(br 119
(k 6 9 0x4fc468896997c5d9e20da54aac91ad4ee31ca942d24a596a52e5234e431f2c61dc6725248eb37d1233b8b945ca927923339d696242fb48e7ee7)
(k 7 10 0x1f7292570909339e128f0fb949e247ce784a2439d0a1f7291fe4fd5f7dc24a4bc5121db0f39cf11121cf099f90998bed4ea921e1ed2b25aab7f9ee48cf744c49c5de24854b21e4ee974d48c94a1290cfdf6c50d1428ce252ff388f12564b4cafb538ff3ec3d8a717d0af15c8829f70f21e78905242ed7d97c63bfd12d3))
(br 98
(k 6 10 0x788788ec3da1ddb0922af7109265292474b3d92147490a92854b5561c49f8ab4852987d251f95bfc31a2e9481e29396c5e424f61210f2b691d5d0a49c247f8ab1fe319e50a49c8449ca63afb)
(br 104
(k 6 10 0xd317d52cd655b9c42a264ecab95387c4dce24c99156891a6a5234a888f4489391a15df05047d1b3b82bdc43e4227f1317298c8c5c94a36c860a43c5c91e90a532d8e89bcf473ca612fb)
(br 92
(k 7 10 0x94bfc3fe3e769ef050b6c7479194be214e71949efb10573897195f61219fbecc73526e27f5f89a460ca857d850e92855590513d2ed13097389339c8ad5482d2482a3a8aa473d78bbc4542f89e853c61214b291cf1f1321de89bc50b3d828ab0ce224bf4b7f84986d96ca5f6d3)
(k 7 10 0x8abfd0543c23a9982a1f2910a739755496355c78ccc9911e5588ed5de2851f7757785f47ce70f12fa15a7090fb414b58e81ce93057687f9f71d0ff8ec1652214a69748f831d25ce8d0e29e8fba69b47f94ba6bb61331)))))))))

set_option maxHeartbeats 0 in
theorem group16 : ClosedState 218 (0x40802010000000000000000000000, 0x200000000000000000021000013f0a1084200000000000000000000) :=
(br 76
(br 151
(br 122
(k 6 10 0xf14049d9573316691c2c84a662d69a4cd0b919cc3c6460ce27c8c878ab33acd3a48cab5abdc1de1627e78c35014241de970b5a935094bec757fb16422a453b45091218ebdd012465352384c2e1e97)
(br 128
(br 145
(k 6 9 0x39c599dc8f05ac2e7a39cbd1669333c3c2760af72967d9561ff0f08f86d2e16970e27795625d1f20a4ba4c36897869dc43d254baf616c706d96838a16c7498970ec4f73817cca832257abb)
(k 7 11 0xf726621cda0c68339ccebb22e85b1c5ea264994724dce485137f89dc9c3b98e4705ea5b2525a753b8b0c958f4b85a5c43d2624e0a234bd10e6d20a4edce6731d123154724c898fb49c145649363890af67731e970b4bd3489893c4e0a27487aadce07755b1c23a4e1dc89a5a5c96889498895ec3e16b3))
(br 134
(k 7 12 0x449ceb52451e53bec4cde213d91c9ca92467db14e70f0ab9d894d35057d8b385bdc7ba4e2ac7b778b5156b32432385b1c20cce43891a0d2622493c8dcebb1ee3c4f71ce3b92d24ce2174c6fb9387db9cff5490f242e73dc948fb48e42ff62863a4c9c8c796bfc3ba0a9692d1749348df64945aa5a757fc861697)
(br 120
(k 6 9 0x1ff1d12644dcf0943c8291396a3a474e71a89dc752d3284ec8489cb6aa12f2714f7fb4e4a39c4ec1424da6ff43e7ab9)
(br 132
(k 7 11 0x22469a6e25d231dc6992e898f9f617a7fa5cd395ae425d8a5c82fa1e7fa5c9521e27e87bfd2ec595842c74bd18a8d2d44ac1513491de7d8d33bc9a891becef8ed2425e925caf657250b520ac706744b4dde4fc2f51f21e85d252ec510f859a6b91de859a6897f93f07fd252ec517a34cda0e69787a25f73d)
(br 144
(k 7 9 0x274bb1231561dd2f2585bdc47cef4d5235c86d68c141412ce5b0b8f81dd2f0b928ef18abd47656ff1121de4e0864f13a737b8a7698872161c5a323036cb5725263a895d8c51ee1b5a30512d62831b14d18ec3c2f58a59c9aa9b612244e97b2b5cc2d2efb)
(k 6 9 0xa6c3d26fb27e43d66ff1f63ec779a69d5c8bb4a85da549da1eb9b5859a547789769ae5ff051a63b84b9b4777d82267763a347f89ea3aff949b60ad1)))))))
(br 145
(br 71
(k 7 11 0x1ce3d4e7a583d656e73982e6564db9c1653af578c3c969260e3015eb1c3c526212fb212559f30b7a884bd484c057abb086cfd7f7d8969dcbd899ce878f93d616971de3c8ca42c7f1ed1a1e480a35763bcc51e46548880bbc95b147f90f0b26a629ed6a0ff3d9fcbb42d2f03)
(br 135
(k 6 9 0x34c4f25c4b97c959367f21226e0226de242cab26c2f43256558934acab2521e50f0b598f52ac7a9a30b419033c4b34d99c84881a6cf5808f747da21370308d2cbd5e27b)
(br 63
(k 6 12 0x36cb5724abe45c92b011038090342c977cd3c40ce23e481c252a25d732b01b5724b4b8ce7707b16a6d7fa1a9b1fe4e825d06511e5f2236521cc9d84bd47a90d4d84ad3a590d66d1dd72f1)
(k 7 11 0x14c7b9ec14c7b27c7c27bbc1564f7b8a395785aada62d41fe4f5abdc4890ad33d9dc689335496a20d431ed765f2067b8be2e43d5561ed768307ba34f63dcbb1a6591c4da9b7f901216f70911ed3659c0dde670f13450a2e57a1b485d2c7f99c779eceec72128690d44cbe106bb20608794a1a53a5c2c279ee3e47cf70da6750ca79ea2830baca27571f65ddfc41869389edfe97))))
(br 124
(br 127
(k 6 9 0x3c44793f1e4fe1dd8efb2065db9ca18f65498a3eeea3d51d39c36cb4e2970e210abd41841af4ca2e432a0c959e881c75172070ba791740c9999d3645d134cc99c2ceed3)
(k 7 12 0x1091e23ee1231c9789869d7e167f1e27da3a0fea9b9e2624efb85a3c2edcf1f0be8f83d4f2fb0bd4b4a6d339cf13f8f10795e8eefb226e7478f1216d30c7478853d4fefb25d1c34c47becca40de335216789171ec5e93a8f0972f84ac251345cff3f7d8c51366d0fe93a75ce23b030f71742da693))
(br 75
(br 127
(k 7 12 0x4ac96b0b0b2068991f4dc40d4e859772bb590b47d13ab8f5a1da44ace67b885c7d13ab8714f4f5a19134accf5b1767ddfc40e6e2ee3e207514a65647d134ac78a3e1646d9bc0eb624ca0a3b494b41b66e4e886ca50938c0c4e90f46bd67e7b)
(k 7 11 0x44cbb1eafb10923df74b08f7d8fb276f1898126d33ece27f0bbaf96b1f1e2253595aa3e063c5032acac95349ad2fb87c7429ea71034e92d36ae4fe55cf540e3e4245c83f32d5c3299c1c69b438785ae067ac7c404ca1e5097ac3c809ea819013d5032ea3e970b))
(br 89
(k 6 10 0x89a06f12264a426d26f1afc3c23480a425d1ea41887aba87350f29387c2c4b58e31d0378842d0639d0c639ee1eff09499e1e3bc9b8193ae7)
(k 7 10 0x434a3ca438a1a7b894b4e062e5e31d242818b978c5c4242ed1a5aca52aff0f19a90f34d261f63c6067acd41eb1d7889d2f5f6938b90f44c63bec87c0c499366386d3bb4dfe1f68f1a6ef1a284d7c81a130f1f678d1c0e7036990d1cd09878592e5e2932028f9ea404f1818fb2067db4c40e030f49c5e9a7b))))))
(br 129
(br 75
(k 7 11 0x2b35f949fc3b3ec179313fa6c2527f25894caca70a218b37acd6cf643484ad44de62969fd361fc94ad576ff1224051518abd274fef910f0bb84ad49197e24e7b3eca27f9e8513eea20f195ab65dd7e531d1093e4752134d2469ba1f292583b399374b50f3195b10187a6e970b)
(k 7 10 0x310ef092444f5f65451a4acfb77884a52b52724a6968d85a744d89b4e941379092ec739093aa74ca03abfd174da74f21749509e4692b21f0b22efb3fa74a3150f51e4f15d87f3ec13cf30f21e46bc53a4a49e93594bfc9c9233149c93b3594c5d6a7b0793f9e22543ed2a9a93685974bd488910933c9fc4acfe19536e70914d879144febf3c53af9))
(br 133
(k 7 11 0x1a2ab8bd515eb0f2ae55aecc70732161e4e54b63944212484e6fb938ab2423f9565f5d9091ea3287ac251afb6383d53b41093a497b211574e97b2987c543992b4842f9fd765fc7aa758e55be434a1249df2424f92de7f9f25c8d277a48771a44e64ef9969293e4274e234c25ea253494b4bd0c711a629dd7b0118ea4a5a5ebe4878b53b8f963bd69697)
(br 124
(k 6 9 0x11717699bfc5f89b8aa96137210ea95a2e7f5d8f51c53563839cbda3c243992a0e64da768f150fe5ea5b1793bec9394b78a461e327315264f52b17663a4c4a9de921fc713157a4cc1f67f93a5dcf13)
(br 75
(k 6 10 0x84909071849de925e9eafb03bd242e64f2d2f5f6ed202899134bdf62029087784bee4e4ae1ee715651c7f15685a4a5a475ea5e84fdf64f1294acac7da56a78789fc8d134ad76ff)
(k 7 12 0x11d176ff44c329297abec7d85aaf4e610d8e8f58bbed8e3fc78c4d76263273c495b1c2752673879ec17a26d3b3f879135d82ae66ff12a5cbedda43c2e57a565297abee2e0e7271563c6564dc3c1f6a0a2e7f93846cac9b87a75cf151ce4d846936e73d455937331369308d499cc3c65613b154d9fe1e3bcf11de7b10a4ebed8e1e31316a254fe3d51a4dbfd7723))))))

set_option maxHeartbeats 0 in
theorem group17 : ClosedState 218 (0x2000140802000000000000000000000000, 0x200000000000000000000000003f0a1010000000000000000000000) :=
(br 90
(br 68
(br 136
(k 6 9 0x12f47c47cf741a26515df191434beaa8684a9269a2272f47cefa2c8c4d5450d37d5685fea32914b4586825efb355e82a51a8724f3b28633a2e9b370899df51a3a9a4266e8f)
(k 7 11 0xf526a7fd6d2314a3488d4363e7a87a9ef1914b055e9c4528d22b7272b71b8f8d54148c84d94e06069105daad4b529392bb294d63e2b24bce491cf44f647292b691cd42b91ea581820735ad82aca33d0d735919f411f5b2b7371ff239ac244e636949562467f22d1ea55ec043bd4a3bd560ff4c9ce3e1325591f233dc5d92e30877a5bfd7b21))
(br 75
(br 58
(k 6 9 0x2ac3792f8290191b542794d52dfa4be0a8f106bd282354a0bfeae20b4f3fc38d04a7c06360a213cfa809c44da451f030ff488912e88d9dd3208dbed050d194a6b54e31f)
(k 7 12 0x2232350437d9c0fb5d129b5c36224a5ea5ed4420ce65c8b929901534bd415aa478874a452d0480c14e214a81ae481abe82a32d524e8f15f53e4614191d3e067a97a1db392350c828d5416ae47c9ea21222e91e8d2528c91923b54bd094a0c8e22323a4a664a7f1053e840ece5d52843b543185118e52a538838a3c185191957a7aa0d32bb))
(br 82
(br 71
(k 5 8 0x10304d603035c893c449ac0d221eb391372720294a6a4dc0ce27f17a4a54124622cb294c060675)
(k 7 11 0x17b5b1112f6d33340c27c77978833bccef71ea9196e0cf012027917a949c48f9fe435de834d8ef4042437720a0c339f45b8ce7745aec1bce23390d0774c8a3211364bc54da4ef01459031dd221ee4d96c2dd0469a4e1dd772108301419d4908839b8a9266821f40faa980a6c105321e62226479809228313226ab3488ff287292471b4d9c4ae1232926459a7b37465aa22c5da65727f))
(br 89
(k 7 12 0x3ba7c97a2c4fc0c11a77278677794b1223c90d3e20c7721c4390c2f5de6730bdc0de8b0436964f27dee1526f45d24ee1e57a2348da2c4fc042e9fe91819d446c82d24ff3b846e0a5d20a46d046ac06067a97a1091a606939e44251aa915a2b51a08649e6b372ea46227f)
(k 7 11 0x2ec234eeab0b94c881bdc7f0fe8faed2a871258184f64a90a526b7b8b749d390ca952e4fe4a482835c0e527d3aa7c698ea3f976888359d488ab49e9764f602998183fa65117a83f976995ea3c4452a2e45ec0c948c2f712a2dcf25c9fc3c9d53e23488905809013a9e5361845ec8427d4f47e52434c31113d8190926d7a424b93bc05326d)))))
(br 75
(br 94
(br 140
(k 5 6 0x3ad143291e7f0f22249923c448f92f2d82f88e993fa04478d523e9657c40a65ef21)
(br 130
(k 5 7 0x1568914a4993524c49be4c34107d4492f2534f296361126d1aa5ca36479fe4f01)
(k 7 11 0x3f68e8f1faaf9213d5094d5111faa5a4cbc8d87d22294a3a8da24b7371321d44c9868223e898884797c75153254083aa9426ceaa907d19526b915281901202ab4fa24b6424811763089f44c444f94a5cc04da26b09172b28a7a3eb930d04266828123e40e9f1105c94c44a648f8193523e4e2aeff2934f8dc04fe5551350c28779af9ff3d1f211f5580d3d2b26c979fe4055650d014fa264323)))
(br 92
(k 7 13 0x2af21a0a144291f40d4a23f032154e40c85206a53f81fd5c52cbd26d30993ba0613252d45411e4851295061a9ec0d1f3f9492069591b3ba95762527d214a6a521dd32a549c8c14a1850a5b0aa59cf2388f9309fe8213d93d5d1f8083ea4c24f3d5382ed3d1f49be52305)
(br 84
(k 7 13 0x2acba175aa891321585d9ea1a8e9d47a9121564f84181a248eaa2808a191b388ce7726e827591841c448ed2cf940e325b20626451234e6328a4c0ca6a1814d1b4d1026ac9eae4747121c998d911434869aa1f933031324444390499a78758fc6e327f11221a9340d112031f69892a033d1aa40e230d135445668d91843533033e632910eafd)
(k 5 9 0x80a0a6d48442a9c4850aab0949c499077909e43b877a6903948774c9fc4ca4e4640e32a5))))
(br 105
(br 82
(br 71
(k 6 9 0x12b8a89ef512b13dea819ac68a220da34b45ea8b26a3460a8e8f99989e8e305368f94146b3f9fa850a4c150a4a4ad1460691)
(br 63
(k 6 10 0x3ca424895c1478aa72f5ac8afbd54f33a2e811ea8190327e3641503207291eb1b2b91511b391114666e94a730340b448f88fd0606298ad25636b9)
(k 7 12 0x3a9062154e24c5ca1456bf449899a2516f52fcbc1faab29845c0e4e0b636922851729309356bf4548492ac8145bd65e2148189e4890a2710a255eaab0ab4a9728b12b4bd7293a79bc2d90a48868c0cde45d0617d17499053f43f5025c9bc1726f3aadd171f13b408f24885492224c352622c913d43d506a93a91b1212463657205129f)))
(br 86
(k 7 9 0x444235022df3788c0d052a246e224d529047a7e6f118182e9269182d6c4469a57e521b47f4c9290a341236a2a67117a8992aed104d2e5269182c8c8893713536a048d3f88107f4ce6f117a8689fe0b15)
(k 7 10 0x4541eb1d8aa9c7a91547aac4dcda29cab44a6413d819fdf241424a8fa792624e8bcf50af95381f475a49dc7ca1556b90de4f88d23a957a8aba5e9327c8d91baba668d2f888cce2a1f480a343e9572ae834cd1b11448b9254488b91721b9224d3acf44889f9e9f5f2a9)))
(br 85
(br 93
(k 7 12 0x2f47aa54991ea23c9791e774a88f4c944998abbbcb947856c45234152b1508fa785697b237fbe414babc74996892123291c455a1ea5f4642e90e1de4695548a723d7a890f2279fe2a5de46c34bbc8897b2f0fa5699d162e4ad1ea0f45151654d547948cab9ef1988a24de53cef2427e85d4a90544cbceea5)
(br 123
(k 7 10 0x2e45ea33212045ea2a19df26115a4f9112f632891354dc44dc50218441a26221f2611d68257c46cee33bfc232755296644cbe66214f9295faa90aa91b151154688da4c8c56c650a0a644aa43990a8aab43bd5b2310d54c662291)
(k 6 10 0x141152529bc8f2833503bace82ff06f08531a3eae3e423df3578ca24345ea5e89b11a493f4ce448734883466a379feb30b33b94f379fe56d1ea508ad5e2222b5768a028c868cecbd82a25171b)))
(br 130
(br 93
(k 5 7 0x172a72463ca64214216af236884596e2935791b44f2ad0b9b484185d3cae602a5)
(br 72
(k 7 9 0x2b49f0ad5c9fc9aa7a850de4f8b92b486a94ff3b15b5689eae45c55137ab5f252c7c2243aacda2454b35c88d08b8a9bd5a4346d0fe832343fab54b1b1a2454b35c87f0feb705d3fc8d5a528b335459ab4a5468a713d8da1a23652a510a24c89af839a9cda3e50d126a5a4ab4df03)
(k 6 8 0x166bd166b90932cda2ad0792f6024348f68a9416e79528c22e4e2126ad11aa568c0c8a92f5987517b0106f3a88344b454b1b)))
(br 140
(k 7 13 0x3547b9aaa51aa52945355f23e4a53e83dddeb31ef238e8bb13388bd446d2f52bde1aa92362ccf9459233e576bd0ad0ea99598931027f5283fcdc14a673fbbc9293329e1a2245bccc44d5c289124d62a425664354a7f9bc0c998b316673204fe1673386bdc20906454539eb692d94f99841c8c4494a59d3d1f3fc6d5222aad1115487f0feef56acc7b90d46c205a32981a95228d)
(k 7 12 0x126670758d8ff14d44a7c870513a8d54993544da6065b07a8ff224ee73599253550d4991b0cf0d43ccc5b9ee99a4e2cc3d56e104d651329025450328280ccdfe4d515445aa2f75149c8eaaa52cce1a224ff10a439674f8d9fc1d5666a81dce629b113facd5224c21ca1ca4feb35691522280d340cf03498ad3fca54a91)))))))

set_option maxHeartbeats 0 in
theorem group18 : ClosedState 218 (0x8140802000000000000000000000000, 0x200000000000000000000200003f0a1010000000000000000000000) :=
(br 145
(br 94
(k 7 11 0x510f521c7f359018da240c3114fb1c3593346d36bf08d26cc21cd125d844c44226233354aac548359c4ab2a51a3fd320fe992a4ab4484c913010b8db51f80a42ff2523d9325494530913114dad446919a2846d668d3683aaa455952895a84071e5f9ff1b3f87f4664249446eaa90c053697)
(br 86
(br 136
(k 7 10 0xa2c6448946a92269f9fc1ee76ef021cbb4977a6c25512488873555221d294d83baa4ef1e24f9fc8fa8677a6d32b50f646e521fca99dafc8d8a4d445fc6c77a6e524c8a891fad9ec9ba693726681115a4b5477bc477b1e768d13e5fa268c93653489d453b0d5266a29d985deab)
(k 6 10 0x14d089244b72d0efc3c8503122524ee4a53b498489fd7e2942f93f9dbc4ada928fa6f5146896d453b55c546aa522531b7aa42ff25224d039d956f9))
(br 84
(br 85
(k 6 9 0x1e451c55012028aa272d1aa8ed245192228e2644c59c75fe850124a2495e228d031d7fbd48085fa44a38a842a34529f6a25d86f26cc22343093398c743793659cb45ad351311)
(br 70
(k 6 11 0x1ea3c478d351f8887aa6a28e3f4d21c9a21d0a0677f9156ad3499a5881222f123ed59d9ac9d89a3fcbf12cfe21d12474eb1b)
(k 7 10 0x1010bb9b9e31114a40d156a8bf2ed3b7c901276d509b1fd7ef92ecf4789f216a27cb538cec2e6f189a2b4d6a84b9e25d4ccb425d3217e6b26df24b6227d09f03f5da4c1bdea9b7889f26d7e26cbf04dcfde25fc46660bf9d9ac8a9aa7fa6c888997fc6cfe2945da37531120d89f17ea6650751653697051529023aafd471d)))
(br 90
(k 7 10 0x1332d0a55fcd49ea86224f67f2064054a1772d47c96c0d329b1317a94b8992d52e3e47e068d046c7e020ab46927b99dc89899272029b2825b6031f81b54938d531cfe26cf530912132469dc4edaa63957732fc9882ec3729266869b9683c4ee7a97e4d09b136bba1a4f290f12863c6fe99368c746a269b11)
(k 7 14 0x90bbe26ab202948abb987d2ac9aa35121c44d63e88822481bca8c918aa341aca2949fd7e50c46a8c974d84da5cab9ea944d826c3aa528d7facd3209394a3446a8c52d269752b4455a9a8e8a52365da5cab157733b87f096c5556ef9e8529fd7eb9)))))
(br 136
(br 85
(br 153
(k 6 9 0x26c9697b1909959880cd49b448a5a0844cc244ad4a58cd744696a544a75290d44d1944bc410a8d3e497a96a253cbf4be0221d3711ab3308ff26ebf29e979bd12a9)
(k 7 10 0x31c850ad1dd4a0bb216b72d2b6f144bbc4dc918a8f126f2d44aa42f65a1ea4f89f2fd1b379a91526e5a87d13522610837889f2ce5a20c37db5359ba255229c5aa0e331b25a2b496d451a2c244cdd2d5481ed133b24b3f08529a6f1ee772d7789ba8e9f125a3cfe3313))
(br 90
(br 68
(br 157
(k 6 9 0x17b010ef0d25bb9931379015f869234992a5072d11f0a38f8cb35ada6247c549944cb1e9b370fa86935ad877c9e9a56cc217f4d44c97d6cf6f1)
(k 7 11 0xf11e2ad9ec18e69a690e4c97abb29a318774c84cd0c7b5ea2c465359f87b9387b0692faec17b35a9a2e6f0326e4bde25345298c78a644dd52bd459032a5193c5373321a46846acd319489b11b19137becd50e0ca97135adcdd3240489c6425ea72d116adcdd7b1b))
(br 48
(k 6 9 0x26c991324d9ec1eeba4ee5b3117a264f60bf46ca417d06992f6364ccbf4dacc0831f6b62f499b3c6c6621c992ecbe97)
(k 7 12 0x7b17f3f07b51eb737052dad163549fbc6b71317e17e8d5190e2fd2f458bf4dccc988831bcbf3d86ad04a8a52f11517a88d5fcdd4b3b2d615256de2ff5ad162cc41a02a54d8b59ec1e2ff3298e8b898a322c7b13380a529b81818cbe972f24d0ca17aa9a1a4f010715dd6646663298d896a533127e3c57e7b2822fe6e575aa21b514a5e2a59d9fc1069b5292a295524c47b294f212b3725c86a0d32bb)))
(br 95
(k 7 11 0x78ccd292b6809319b90d48cec9b92ed108b9991b94835692968a3147499ba34169fe76ad1374688b4fd2707e18d164dcce9a01ad1b3728c549bbe44da6226cfea5236969e255c5191620e37319ba2676a9030a253e08945c6d2e23a890ada26367f046ce2894dccd52bd)
(br 120
(k 7 11 0x1dc9b26e468f6894a425f5da183da266f3b16621d4d2684693b3ea96a223b3721c53cfe4bc8f3b8a817e368711a4388da6838d3d2f07fa6bbe764744aa422e66116ef9d92d49d134cd474bc899df3b2d943454b4a2b3b07b89a874d29ea1a768a8a4cec99d0e9b873784ca36264875d97c5dd449494d4390a21d2f2da2c978a553487778614f8a694aef3fcee6ead)
(k 6 8 0x4cb44a6932a908936a26265671128b8daf429497acd161bd034d8529bd378d899843a2636a941822636a90993faf52f19)))))
(br 124
(k 6 9 0xa9146b91531502a6632d9985eaa626ab14626f6925b278a8358a69105ea2d535709acc6b64da8c26ebe2e4a99dc5606bf20610a8b9b88ec4d562ad5a227211c57b19)
(br 142
(br 84
(k 7 11 0x17e27f138c89bafc44c66c2811fe469ea184afa8e166757f94423626979681dd125c4eb331fb1b5f84088555c4e333121a22c9b5f8b355a761feab0712cceabf8dd045987f8aa5a454a7aa6a328e7f7a82cd2d4283aa94b309b5ee62897a89b49bfe665049794f4be63159d8468beff2e6b0cecac8ab98859a365a9da141ff33a59610ef99946899da4e26f1)
(k 5 8 0x89aac9d97e4ede2a51565f93309da94ef1322b2778ae44b4bf8d92d17f337f840aac40c6626bd))
(br 127
(br 141
(k 7 12 0x26329025dfa52cd4ea1fab92b6524a47acc56b4b2423e91a25e063f498ca57e294215534955d0423682283255492921494bd686354b50b392aa498a966af11529a88d948f54842a54fa0a6a2a50626ab52a52eb34ccb4449012d69626b210b4a5e4280ace5abd)
(k 7 12 0xa314145936b509b5284daa54b5a9254bc94a24a555c34a6937a0899a6d51948b92f451afc488971ee821aa1d46146d06da9aad63f03116548bb22d7a098a355a2257a2f5532d558bd2534b0354b65ed84ca2065492e750f655984ee4a55a4052144cb56a15b2d242a525a4b6861132d54b5422e962d6a2a1ca5e313))
(k 7 12 0x5fad69a8b586c0c2d68b569562b56a206a3926f144c4c2074786cfc16a8d2b62731037a465a4dd7e2444ee8e7708b89a4de22fc48cb5731509dc351507148c0d7e21b1f40d6a1762b6cb13077c4ebb3b077d36270378a942d6361de54aac998779dad61a3c478cb4529524dca526e20d22a978cee2b2f))))))

set_option maxHeartbeats 0 in
theorem group19 : ClosedState 218 (0x140802000000000000000000000000, 0x200000000000000000000200803f0a1010000000000000000000000) :=
(br 129
(br 93
(br 90
(br 136
(k 7 11 0xda991e49483f9ff293692e710d53c9234cab4459232462467194a95364b9f499aca8092794a545e92a4cd2928c9b3c88ca4eac919a2ca491c05328f14a9995a4d4fa1fe8b2323fd3f9a97daa1dc8714a3bd014d9bc922f4a9a2d1e89)
(k 7 10 0x49d3524e47e6a971e34d0b7a09e33f0e28087d78a9423e9923365388993084cab4266333d7885e83393a5c5ea643c9124ca6e032312313d4cc95e21ec970fd4b93d91a6486a96821234d91ebd98889d7d3507146e82fd94bfc93a52294529e44aa663e25cc212a4dbfc8f12a4f4f23a8c2b92266215b4fe6b1b1372315a44ca5e305))
(br 75
(k 6 10 0x6d1f4829110d3055190544529224888fd7fa9d32d112a4d8949f5e21f632a51323f84ccb5fe4094abd0994a646354a51e296cd4fd7f91548c13238a8e3f2d7c927185313c60ab9)
(br 105
(k 7 11 0xf1131479e28913f78a644d9264345d0bf234788f4a8890da4ac8d32d107b4793245526539313c54ab9086a947d4fd5226e277474ddde1fc9b2267ef128e28b297787f9fa0422d12264793f8a8c9c48d6f3f16f471333736a3d5b11040c5572f9)
(br 120
(k 7 11 0x1053544cae44451205d44b547d91aa45460a2a27b1372d8de8988877c4d3f4c48c85b1bdde899490505b9e51e4985497d12d51452db4d88a52811373ca6646ad26e919014d81f66a8913f8c8ff91a6cb61b4a91232d91b48efe7d252811529322c1fc94bbd5a2a50586a24dea5)
(k 7 12 0x24c8f0db232142228f5694a891122de464de2a1239eb453221c4384768d7c6f04dcfd1f6a96c8c8ff08947c45de4c5155bcdc4784cadc9b6885bbfe63235684dd1e7fa9d7a4c5720b6464899bcc48ac454a79)))))
(br 83
(br 75
(k 6 10 0x49d1f4a61aa50b63dae494a3ebd136f91364fe37111058d8b9136bd2362a2d13d8bd4dc163e1ec9b1733517a82bf652ff)
(k 7 12 0x13323c1670d26e67111323bd5a5c889252d1468599d4d106d2e932ad29414b1f7fa3446d4a21b492366d569bd230500b28994a3481569722e45b912ad14b2da36a54891b1131744552f11364a44c55b3527aa58d8890b6790512da9a8fa52910894c91b52a2a14b1b8f852cfd3b11252a4652d113d52a2ab98287f2648aaa41ce7e16cfe2dca6d5ca6d14f24dc9b9fe2aad8889dae5f2d3))
(br 128
(br 90
(br 136
(k 7 10 0x26f3513727136ef1279190d52d3c5994abf0794697a26e4652a3c2f54a5752d3c85ecc47d2955217f2945c5994b3b48891a3d3204cd6e4a356764f4d9fc4cd7e6995d98852c368a0c29912e4d8ef3eaf65a2fc17eb698d4e6a89)
(br 139
(k 7 11 0xa3cf447d465b51f3513647d350ee7f1464d51e6b28223cd59adb51a1fc7b1364ca3d7a2969f26e43a642d92943a6e7b23099d751a1129b2a57b3111e46c8f5e9fa4c5232ab330fd23e977511f91ce66a0ff232526a96c9acde7aa5)
(k 7 10 0x51d3528eafa6a890de51c6f93a6ab327aa5099a4a8292a7a49c47bbc478ee245275fa34d61c45b51a7909f9da529111e3ba64fe1df3d4d5122f53b24a9925292a7a750fa488f21c5327f13d3a87f9da253723)))
(k 7 11 0x4cd124889b24d2e11e4d912534ff17789351fc79224970931fe768d846cd49dc9cd6915fa943f848a7b235f81b54652afcd38b8a32949734df2b917e7893226abf146894682366af11363f48d5189b46cfebf5282261b3b46c970893eb4c0e66b14645ccd1abf8884ccb44fb4c1732d27a9695ceabf7caa4448891129f236224a5889f2a95f8f9444266232d2be2349b36852a6c993fc8d2ebd))
(br 138
(br 63
(k 7 11 0x24494b4e2e1f469a525726e8f8293b12323465aaa509da0446c9a77a46464449ba044dd028b22e2528da1c9a915f88da952929214a6d5266f116988f11e45985111375262279116354de4a5a6d1116949aa4783497e8f3551ba4a460aad11b3544edaa8dc46460b326dab494b88d2941352240be4959169d88d15c9dd2637115faa47c929294a8b5440840ab522f95f9a6075144bf5ba460ab9)
(k 7 11 0x919de4446ad5c77a44de4b49bc657e20511468889026d69ab455c9137905444d5469331dc6897c915f88b69a942348da94d58b881355f246c34cae2f6bf99cde22a907d4344688d5fa32d5528911024591f20aef48a3422d0248afc4352936b4d5a1494bb555225c3ca2ebf34d7293))
(br 73
(br 143
(k 7 12 0x3fcd5a596c1ba441c4d12fa8c7f4642355a11aa53d96e0e2b93442dda28d518a51de14b4946ab4b948c145c8b95683e69212928be572ad0fea54881fa517cae416e9695a9546bf0a521a2b6b739ab44c55a1ed4ab982b4c15168bfc94a468cb554a5481dad72b15212e56a30e2529ed7297)
(k 7 13 0xb329455da252cf2262ad294df051665286f45c5bbfc8c8b637bbd5af10ad5bafc378b32943f9fe055529bc4396ddead7883facc4fa0a8c87f91a951a22e95927a4972ad0fea55fa4448d721dead78868a9448a467aab51a13d1feb7175fa8c22e7f22e915282fe9222d3b535df1145d5a22ead0f2a55cb4c93846d2ca5c8c51cadfe97))
(k 6 9 0x7b26a94a96a3054af52e5f8914c56aff16a2d5fe91923849518cb54137315a9311169156898ad4ad519451044d9165195d4b0514a294de0a9296ae519c57e07d20aa52ef9))))))
(br 127
(br 93
(br 145
(k 7 13 0x25678ae49581ed8e95a5c9996ad427a56a5172528449464ccb56a23eb5568a525ab538cd4344f22b5e22656ab71a2528d13c55a1a51f2524cbd56a9b04f5331d7a91359c9ecad2647cf55a80fa999ebd48555aa44c94a0614cad420d32719a84cad552135aa830a6b1b90ad536bd)
(br 141
(k 6 10 0x26296a82b53c4788f524296af56a4b60a9b0b92a4a5788268df1f4441c51252af56a0faa525a8914a44aa5564b45a9e247e5b213d4969c52f35045936a0ad5055285ead52d25a713d52efd)
(br 137
(k 7 9 0x44af44fe224a4fd06f44aa65aab0b9989319c8bd9f9574e53f3f9517ec14126b906f49ab5de0ad2ad131107544a4d52f1075449294c498d44d2415292663e18e890e3352625292d44bbc56912a9888651f4294de4b8a9264a53fa244ca3d7ab5)
(br 149
(k 7 10 0x2942f51f445de2b4a55b9e41731d9684f546a97a86f88bc482895a090588882c7c5b8de254a8a266f1134854652a0a94536a3117a88b26c4ca3d7ab50675192d2f42b4f61bd4a17b5144c45de23b313e482a95fa222a31bc6754aac4456a5297a2d45a94a5ed453629488ad4b92229696a719a88e97b2d4144cad5fa97)
(k 6 10 0x8ea9444cb496916fd0444bf698ea822631d4465aa900eaa99894a9309ba62a554bd63a031aa66e8926ea588bc48888f20c6d9881c5eb0d13711529210de9ba5b1f129486a27893596c4512b5)))))
(br 128
(br 141
(k 7 11 0x2824165ab50fe6385fa0a8945890906894baf45292d5c88d5744c6bb1109748e0a4c94b2a6973a88fc149944cb56a20a8b1364c8aaa6c99272a544ad42927f2d83fa249959a5d7b4309996a3e4b62205b4bcb4999713fc8d7aa9)
(k 7 10 0x1295aa1226d131f13e930a91dea19371fa5a8c1ed720f64dc7d6a1124ba969b5eb1c1e296aa42a5128d11a17a2ad332d54a5e9650c22ef6a5cd58f130bf3c54a47c55cb5722828b26c8fa6a2ce532d089aec456a17f1f5247ccb42266e96c445296a2957e4b444c45562228946a8c505113c5163c5367f54854a5ab512144956c7089968a91d42a696895a8449669b12f19d12a95fa2d7b33))
(br 83
(k 6 8 0x131518c74bd2c4c4a325e972918e4c4c7a5854a24a54d8f9344bd55ccc2445492127b255ea5e5a17b4325a5ecf44b8a53ac7e0a4b45f494969d52925a26aa97acf5e31b)
(br 73
(k 6 10 0x17c9fa5a8cc70215734b51afc2369663c14638a523496a0a5292d89bf44ad1396aa696970b714a1651111b1356bc5162fc226a1bc51b4b0a55fae5462e4bd638c717a484959f4fd5cd2d2f29)
(k 7 10 0xbd1595a09b5e9322b5aa2c50d6a9685a95b3510aa582c6c52ca594b90a6d6ac7052d53314151a23a715f84da573346c415292f8ef2a4ef4b5aa8c8d94611a4a5374b2869ac6d6a11a42445d7ca223b093a97b4b46d5297)))))
(br 119
(br 93
(br 130
(k 7 12 0xa69ec88c54bd06d98ad41a47b9f87d0fa5111e499a62a0933a9e41b67e9891124e2a694ab44535313d824cfaf18aae42d5a69b8889274d3da64558ab4c8932ad3f12922e565352b479571125244656f15692d47c3c4d3115a897c442ae235b157315ea2495a3e938b949c9895678caec64ad271015cc7e9a29b2722278cae6ea5)
(k 6 8 0x14ad30ab52c643c48fa2552455725ec24295a678878a95530d02f66f2b55852aa444844c4e1aad6992f1f495ab5e22945ea021331386a256b11))
(br 128
(k 7 11 0x10d5ac14524f124d162d88927c5a93e8b9bd6c0fea514a296a58f97ab58bccc49e22415119884563e9dc5d722771154b4c558a5a8d4a20b2728c3db1c96a3e55b4d721443c9fc16d124dc7c999a68f89d9fd1f829276a9dc11a9b93c456a08d4ee674d25a26e4f1154826daa2969f3995327044a6d6a55b1d7b23)
(br 138
(k 7 13 0x28c932a4d169849aa5e31d156548a91a655ab657110ab5c93347d4a1228d246ab6ac3411ed3539561068b28c47c93518fed3528d3078cb511ada3ea3135968574ae228fa2c89a9c8f88b8985f26e4611a52c4477959fc0de16e268b938f14a44ade28969a4d5a14a510564fb2d214fe117130c73dc8c5295b2b49bc424ca21e27d3aa457305)
(br 83
(k 6 10 0x435051664f60a3f424e5b52cf7058fb1c5198e31c41696a394c4c8696652852c351a435e33305d2b60a88a6221b1112a1573b56c15124348fc1494c454ad3)
(k 7 12 0x99ab51a2e5a70d226639a64c4639a7230b61ccc7919a75b0d3528f159a473b93c1412786a94838c8c714b2782891ab486aa45c8a986a95a60ad4dda71147427f11548a3222a94683d9192367711222a969851b544d91651c456b0d0e60dead286b54581267b1261a24ce6ad2d5a62147351c15131f)))))
(br 93
(br 130
(k 7 11 0x2d491929889a6ad0855187f49891b4c7f4ab4448c934a8d33c81ed5b1f309e215f3ba54b09f602b91a63f8791bc47b4d5a15698a032d11e34e5e1a67f1147d6a14e7f5ea243fa5e23cd31fe021a63fc9c42869ab6221fd7b3f17a569115acbea22b49ac042b58f1114e3c9a6d18fa643f5722ac821e48d956898885c9fe0234de2a5)
(k 6 9 0x54497a9a8956c4449844b4c9f94a4fd12a988c342956a7887197893a26461a6771564b56a69a2623010b9295a6fd15624f5f044ccc4b957515ecfe322aa32a149faa5a6f9))
(br 128
(br 68
(k 6 10 0x3c44ede2a525e1de5a3563e1335d1332713246a5e22b526a0d399c348110f1b2ae227caa423d6a24e54ad46a8b54795b8dc15162ad8e2a4ab52c82c6d2ebd)
(k 7 12 0x1723e55249d1f5296c1f4f14b57254a4cbd07f0d351c7c939a63fcb44fa4d7235425cff115a8f95488b156c725d7a16a3e5525b1e296952931f23e52ebdb0994146f1528633f446e0a789fc247058f956d35c88b20a975e9232cc3c54b45a94529aa24e6b14a4bc7e0a752d628f118d84c97422f6178a96767f5a8a5a9496c4469be55277))
(br 138
(k 7 11 0x97c244b853a149d94f3f558a969be418e3d90a6f24d4e11f45c9c51b4ca724ca48ae27f3b789fd4a24c7892b26852bc63a2949f244fa7f5c88f91f93a2ca323478a9ad323e28cc7468989a33b23f4d69a9c931a63c9514dcc21f49da247978849974499a4a56887c8536be5d45c9c37b1c2d94a47cdf1b489fd5b05)
(k 7 12 0x232f9063d2cafa9621b5f3f93e8b93c148c8a58b88545d0d21b11788d32adf224eaf8466369734c4b966c797c14156975ebe652a71a62e468b4e3a7c863af4518a517331698a334c8696d1b48ab4699aa26b3125d8ed118e234c717297a5827d8f4b08d56a2e4e93052a463615c6515a1254b1b458a51161ed2946caead2d5a61a6855188b4ba260b1f)))))))

set_option maxHeartbeats 0 in
theorem group20 : ClosedState 218 (0x10000040802001000000000000000000000, 0x200000000000000000000000013f0a1010000000000000000000000) :=
(br 123
(br 85
(br 68
(k 6 9 0x1ea4bc6f3343c91037945da21a96c74912ea542e84999a1e1bc7348cc41bc48cb61a16b0d16b1d4b44766f2310f0f98b549a9135f9de25c774a8408f42894a206a64d0d62066a8d1029c97662a3)
(k 7 11 0xb328c5190af51225192e28e024c4bb7a9648a9f22644c99d66264d5309943e4974c84310733264494ef3ba8c46e631511d3f63298be50ac514a43d667ca7e10f7f057bfccc45c3c529f2fd0ae91429013e44310121699c3d66670864bb14bb4c93b10f230479b8870d33762be44c9132ea5c4dc91bd4d6a5519f45f9ea3b848a1e518a9662c2988fdf24b5234c89726c7e9ddaa0ae07e51429dd4695))
(br 135
(br 141
(br 152
(k 6 9 0x955344a8a756a1c2c8ca254a53894701101255fa2446956ca409ad5e768b2f84ba2c5395b4d408b51029743b1420e3a2e91a5991d1741bc9a429451689)
(k 7 11 0x12f31543404a1901a98953194e2768110251a1c8c9497aa658a918a724647d0ec5a6a5c1329b308419373e8e3193d450c8326cae40c04fea510e568514c8852034d0e676a02870a53895b293f88553acc299064a4963544da942152b4d318855984d29a851ea42944a6af51689))
(br 157
(k 7 11 0x102235aaa7252789aab19013bed67f2f6405319999c1fd121ea20602a5202f9a984d663299fa8c295df0b1de4c4ef9483191cef78a6c2b89497d46295de4544566e8125e4be2af17a92905d33946818088d1a48e95a8115b2908544b56628b)
(k 7 11 0x4aa948ca02f90de7f8a7a6e812e2ff354ce97dec4486f528a30ed8ca4af1bb8a5224b37f8ef09792bc6469b25e50c952b4266a2b325e4a0954bc95aa056acefe2452b2515b1994843dec59ccc77865599fc264439e44ca3566730f929489378a1aaeff083abc74529f3592f89921d668b2de6aa5e6f0b)))
(br 95
(br 157
(k 7 10 0x3b4c52541fe6e1fc516282ec6d0d44cc418a6518a811f223bc516ad1238d92578889a031b053a0c3422e2692bc69a18a28c6c62a4af1262528693292329388970d6a57a82b98a2d0c58d91d2b62a474c596cc431a566ea3)
(k 7 13 0x9ba66a326e3c4ffab9378181fcde474d2f44dc7e8f13fd4624e76a24a212dbdcdeaf4d4a426ef950c56bd8983169b5b11a94acca68a6a14c61857a8999a2c051d0e6e78dc66646491a8e522157a9b1ea8a8692058a2547726285448692247e1c52d1162b912a31ea52662256fa1fc8145ab6521dc7325c9b22a44a2d7b1b))
(br 145
(k 7 12 0x1fdea68a348da76f12023c51b3b91d4a51b1065aaee324cda23147d2f43f8c223701186b68d7aa6423e77cc5126883ba5498a24d19497ad509e2ccfe2cd224fd2f13b7a9fc9178817eae9f1325fde247d0b46d22875aab423e512d66e3bde23c53216b1f9d84ccbd1f5d82f8c54ccbe36a30a34b8264cb2946c496525eb556a21d652324a64a4f1329f089b589d90c48c0cce51bbde29b)
(br 120
(k 7 10 0x9b4fc518a3458bfa25764dcdc0ef938ff96d0d163fd3f5dc4c3fe9a545323fc92a32f91eaa502698c8e894593f09f418df770a57abfd37330a39b84a4fef5528ff5987a8be7f10ec54b85269a3d65217d0e4744c6c418a33e66e4b8c514b0d0fe5292ef516814b0d11545bd4ff4f14a8a9132f0d544bbc8f3b)
(br 90
(k 7 11 0x12232c34d53fc10e5f226626f1124c98a9708786a02389252c24dc35321c498a25aa8314a598d5202a53784da94b34189b42c80c6c98a02610a326636c54bd043497a5d8970ca81a6cbb42e52136871470342e1a0b34ca0c458652fa5e37191aa116653fd5a26c61132c54b820ce29b2527d5289b0ca6b0fe1225743ab56607e568438fe62d51319a9318fa8d1337)
(k 7 10 0x1cc85a368eb54769254ca4428f0b18b3b868651331b808ff89bf42644cb16364da8c59976294de146892941fd5a42ace6e252a52369799c22636851291861623ea78d9377c8206ae48ca54a9941827ed31b2441174f14a7118a4fa6636fd05f8da8d2f19)))))))
(br 81
(br 68
(br 135
(k 7 10 0x812528f944564c64395921c969db29c5a6c7a98a4665276a3e1373325f4980c6c1e268c562e234ad3b6523d4bf102469db6d47e9b2b2629b92a809011e28597929454f93d6b33b2763b4f1959153b42ec04ae2329ba62a1a565f21e66ab)
(br 85
(k 6 8 0x4045fc6c4bd097887d3b5f226a9f2fe031313f42626164854fe4610246c5478c2656ef2362ee262ee5640435a949bce41ae629f272b69de66ff)
(br 127
(k 6 11 0x46c4dafd1325496cc481a668dace3148d98e264b65611b372032d4a899913bdcdc99cb6634d1019c9378f92a98ca43166e4cd2d5f89b46da6454c53d5e317)
(br 119
(k 5 9 0x13f25b1347d234ac9fa463c6563f24673865205a60bf532124778ca469c5c3553687)
(k 7 12 0x4a52311a4cc8d32902236bf2bc04698815fbe45fa6e23753978bf1f3374beca2db338bbc44de6608150d77338b87f26e461fe2608b4fcfe8fbd636e70c55a92e11a529a3370f143880c5d4a8e89b4d662e716a236464b88bc65cf3f05b66a8d5666e2769b4b85a90243a6e474f3f8973c53e1742b846cde631521a46c057f03)))))
(br 98
(k 7 11 0x8b38b4c42afcab12a22c7fa15a62368523686a2d7e559a48990f789de2448512ab50d2bf818d32fc768f135cec5aaec4ca1f1b2acbf2310a3bcff699561f5e21f43fd5a1ac433eb4c10cfaab34c54879fe27d7e3b4569da710bf9b90f9d90e17e638b887899f5e21fe87a14999fe899f556f92363f84396cfa53c9f266060faf125e8d9ccab8785590f4cc6c4ccadfe97)
(br 128
(k 7 10 0x559f48f8952e87a97f334687d0ab3e9745fa362a1327d25a76a3e950b28fa36465f0bf969da2ad33267133ebe424c732ae9229d32972364c8bf9985d8bf1dccd1b7f80d6bf26846aecfb33408e72d44ed227689b3fafcae0774a88bbfe66879ad56a5)
(br 118
(k 6 9 0x435232371f246ef21a0ab4ac264646d2e17f4747df243421e32fd2469503cd352aab9fc4c52a4a1fc973e44ad2f253e85f05f95a7653be55a6891b4a435aad2b0f)
(br 138
(k 7 10 0x9a8129425d4e8d0bf81b4448dde3d531738539445f878204bb27bc65e5fab47397e536062b47f9de7aa365247c95c0c91bd6361ce294f53e57e7f9b87755a547f95a235ea6885293b12e46964d2f5788e71feab1fef15d87892e8d2054e7d)
(k 7 9 0x9744c45a564d11a698f57c887a5cf98fa9c2554a21cf12acbe48c4abe472bb12a22697538f92321ff337a846a9eacc0e464d5dd441de2fc8d5a39d2a48c4a95724655cac78a6eff3ea95762342367f1e51a21b493c4991e2813ea5d4f29))))))
(br 95
(br 128
(k 5 7 0xa581ca44b94a2f6aa62c6c52852cce06898296a67f8d99c4584354a45c0e7643e36b7)
(br 118
(k 6 8 0x12307ca04998f993bc51625f334250a7ec4c2aaf19d8f19989b4ee3e26e4a42455613292043f50aab3c6570f)
(k 7 11 0x3451b17b8dbd4f1084a52f58da563c61e234d124a7d81adc879f2526064ac87a2de2ad11b17aff9888bbc422cb37fcc55a46c8da6ed3102ad3e63e8908b43dea089248bf1b1370f7f88902dd6e369f1128aa2e0627640c738da7c07f8da0606236813c5123d5038a83faaf031030f7ca2d5a2368b0ba9722695be5fac5)))
(br 137
(br 75
(k 5 7 0xc51fe710e3191261195e92d4e102a71c45e8ba651f58a99)
(br 68
(k 7 11 0x11b2361ff3345b9c2d94e1fe494584bc928b358ff194f2d30c631479bfa2ef113e3795713e7fccd162666f5daac8d89f698d31ce5ab14699ce3e633334084991b4f90e2b9542ba4448a5246c49aed0f7f2560bac545887205771778ab45d9031f2838c88b49cef40c8c9e477a06875a87690e948874a6fe8bab5e21df0b2ed56d5)
(br 85
(k 5 7 0x22daa1f4951ad0aed1f2c5078cfe461327d0ee95529f2bb)
(br 105
(k 5 8 0x43d447ca9c92a1a435a2ed21a7c8f90fa5d2365b4f922c509f3fdf29918a7fa46ad)
(k 7 12 0x29c4fe56a18e713b78cfc49bfcce0f1abcac5ac2e4e2028d202a526e3c4b6b38d9fc789ce1e2674a54e27e021e2f962c0c7f92b2b66e8c8f9126ff73897bb4c57892f08c9a32f3bd4a3c5f267938e72026299e060956a90a59bb473b16368b14a808fd3bd3f14a8d8c8ad25523038c6506a55a81a4fa9913f91ab5e2bb)))))
(br 151
(br 135
(br 68
(k 6 8 0x1194c4398b60e32b42d26538a49745f1bd16ad14a216933c8ba4c476a16a50ba4aa4cbe1e43c676559ac7aa54de1754e85)
(k 7 10 0x5994afd14a91a643460220d498588aa528b22a19c959cd668735bb442d1543898a2cbe246994bb142ce6629543b587abc48097676106971192b4ba8b1aa4b916b385878a17234544cacc2e8fd4bb1439a56569313b1e32b8a8792529d96c8da567359885a649511985a3631499959752ea7))
(br 133
(k 7 10 0x11b2ec48d7617644c8e36246bb0f31b41c64438e23b5662ed4a21c810f243b5512b504cc8d8a12a8b355121f42ea2495455235daac5290d448bd454a50e642a25da454a51163c90a897ab4c48c7914f1b80846c8925676ed6a8adaac30a7780cb5fa97)
(k 7 10 0x202ad8ab91c9c204f12ad4a44855bf656bb1220a72ede27956932d32328f95634e56040a2d5a891ea1328fa5dfac511245489398994ba9e362531b15a4cc8d15117264fa4aa943c55a895db9c39c2f956b55d8931ce8915a5290d44aee6647d2b1122eda4f15052d8d95b2ec4b8d6c51162625d42a25a6ff)))
(br 74
(br 172
(br 135
(k 6 10 0x46d512368907e9da5653ca49692bc193255aa23bc5bcae52214ad44c2ca19563fd5a0df295bc544ccd10ab84d265612ed52ae4aed)
(k 7 11 0x206e705dbfe66ad0fe5994a991de2ee16356061ab0306a9fe6f0b206ef26e858bb99bfc7f5727e859272edde1cf337fd0c819235a891aec3b61a7f9320b2bb40e532b73adc4349bbd5ce07f91bd4918df03a7898bf44294e8abd462a2a3f4bf039f84bcac95d0429f1598cb5ff1b))
(k 7 11 0x246b53f9cf3324648cb73f83fc8ddf271322cd6a7392e2d4e716a7396c9720239e526a8aeae39cb55bc0c4c5ce2063d480c0cff23a78c5252629dae79f880cb5ff1b1562ac89438ff11252ca4fe4b90b1332935491aac9587c9125b1aa7f25e163fab87f88539c2c51257172163fcfe45a64998c522616aba188921694a9cc5212ed14a2cca54cc06370f))
(br 135
(k 6 10 0x22a8522a5922a2dd4e3c455acc97495da7d0b35386a9570b25ddad10f129e52256f18a87ca6d252333b46c3c5667ccadda2d4599f27694e7985ab44cd02399194c5aa89)
(k 7 11 0x4fd7f012b2fd255abb9fc8c2255a5386297b5690af53f67f1b086a32a73e9334a5a246513031572331b10a56cdd3e247571f2918ed3e63248c7cc656f3309bb56af0312e40e6e91899c8dea5a5238cc6e9f0b0919125ac2d15819a6ef))))))))

set_option maxHeartbeats 0 in
theorem group21 : ClosedState 218 (0x10000040802000010000000000000000000, 0x200000000000000000000000013f0a1011000000000000000000000) :=
(br 98
(br 75
(br 123
(k 6 8 0x1dc6528c3982fcecca46d0b8791b42c858ca9c3b89f9faf50ba774083d8fcb8a467732ad4215fa879124fc9f3e8eeab)
(k 7 13 0xe73fc3fe3ab543cad8b58f9fe8792b4355b85bf423644b9d595aa1c29e562adf247c14e5ada63691bd4f9738ab3d61e10fa78ef0b16b2b12569a1e8d90f95975ff2105aa5b25958398cb3f53c96bfe0612f3fd4f2b08553c6cab87a8c4fa3e68a321763dcfe0611d1f54e8123cab7c885042aae575527e434ab42cb4237479f90f197e844d5455b9c2f8894adf33711295cb5ff13))
(br 145
(k 6 10 0x732b455a146996e568f6910fe2027b699099389b2124dd64f781ad42d4832acbe2031340d1e0d6e7234ab4292b39cf739903485133faec1cd76698bb11d84937035a85f0ef9c9dd56a3)
(br 124
(k 6 7 0x5db9c11e8b8987d26f1353946d309f7e8ad23313232f75d90f44cf7458ff43c42bf44289f9c9f546ab)
(br 68
(k 7 11 0x42916d307f9df210ff40cfe45c4da6ad2261cc8f5d890bbcf71ef4d45aac878ab12abb7785da55fe11f13818bb2adee11f4a9cc90840917038988b7bab69a42c55d2b5d9a6ef02faed2aff26e2128f89c0cbc89bac90d96bdeb6b5039a3447e6f0d5a87bce47f97c779dd56a3)
(k 7 10 0x1033dc8310d20c8d2b576e70fe39946d309bc744ad0d7f9ef215d88521aff3bc89bdd46ab25615669898877a8519cc1c65689aedfe2ad137b87bcde06b524220645c4d5a44ca3698519ee8d11651954778f77fa15564ad1f23f133d4226715dbfc7a93793bdc699ce1eead9bc0d6b4d)))))
(br 90
(br 68
(br 128
(k 7 11 0x1059c8ce30af48590b0be3e40dde1dc977f8c706ba29cc6725eeeb30e75751a14b390f689a363bc14e7869134dc52c157a514a514b3996d6c8691934d0b5e8bd4363e09530d65053dd361b4772f58f23)
(br 123
(k 6 8 0x1132aeef11a8e8c72ad5b490f67f867788692348f98e3f9b8ff1ee5b0d11f77a86f51164191f3d8ee5a53f23a5ec8c6e156ad194819ec32af4d719)
(k 7 10 0x10d50d1920a7ab9c408be47c0c39e1a7abfc44e764787aa1a5150d2d2f9494647fc36a2ef15a869432430f7a9130f6a1a5444e1aa37f90d26c3ba2c43642898a31eb432faeddf1f12a4b49586895818438879bc641ce5a5da070d778d343c34c9743e5e8724687a55eb0b)))
(br 128
(k 7 10 0x1eabb1768f03ba1a5ea0c829ee9b1761dd1e3dd375b38a943892a0ae399c47aa54d6b31ea3b87a8cabd15d5ea5a774d8f52064a90c436ba9cc7c256b22560a2adee9b3591320c4360a7ba6cf52b27aa54fe4bca52547bbd57723)
(br 123
(br 48
(k 6 9 0x91c7c1dd662cca2abb23a4ab41c46533893d8452a6e5a41493a172d9492d14c568ca670ad899eea30d0ba6387b09b9fa4677328b32bb2356c64569de418863bcaed0ec2177438f83299c41d0d36f5)
(k 7 10 0xb31f8558fe92ad06a0bf2356c645592327e7f78976f512a154711b55a3c4ca1957a3c44a95a7f12d44204e21663dc3519938ad789194dc466469f8183698e9b21e9f87b91ab44968a7aa54fe2469b27e91ab450e7e91a557729))
(k 7 10 0xf52067aa5487a067a9b444e1a7aa947aa5c4d91394885cbc48d1f138c91d226614a61a4848f0fd4a642717a8e72265510e693d4415ce8982ac6989ca69a7b20a97a2723569512ac15d368fb9c39e7e4a4545cf3f9592b23f437a9ec185298190b7ac8d2abb))))
(br 94
(br 128
(k 6 10 0xc797a27511669110f0f1762cd2263c1410b399ad66459768d1f244d0544b4c4b61643a0a23235224369227d196262047f244fd7b90b4ee1e08930d9c32cec44a2c4654a59c3e3697)
(br 68
(k 6 8 0x87b1c22e26818bb77b4c45d235d8bb3e5063e489c0da60c48d93f7f4bc645d887c852f6988721e8cbdd2ef5)
(k 7 10 0x12321e69889c0cf74b9f41fe1e2ee462070b2eda6ad166055539952e42c44d2ea718e4bbdc4b191ee878b3177234690b1133faeda60a747d2f0f2165db4c43dff797a984a494e3bd7624f49878b343c7b97723469131de35a4c4e54a91aeda63bc5d92ef725e25def0f07b56b4e4a3dc7b8be4fc8c698fd41a9449916b30ca978c8971764bc645db4deb29)))
(br 104
(br 68
(k 7 10 0x2ed0f18e5da345391f2cd16e71273b9013981de724ac2d161df3951885a0aff0d282935202c796bbd76ab26a8fa4243887cd54629c459777f7ba5c1b414d1e63a354e1746b5584291f45a5a5d1f54a2528fbd49cc0546d3)
(br 128
(k 6 8 0xa72268daac116e714eab9ca944cdce3492663acc40c55ce54628d2647c63cbd77230bb47cda14e5524663a3e6d9c9132cd2347c8fa345d9f4f297)
(k 7 10 0x47cf7069a9e3e7b8d35d9b463acc31d261065597d77230fd8f9ee970f64e54a3dc599a69345849bfcf763869a4c234739a66d9fa9d462acb2b4c69877aacd39f9ec23cd3819ef235d831cff52a4c1c43f9551a50ca336a9c3f8e2478a1946a7368ab3eaed2f29)))
(br 93
(br 145
(k 6 9 0x14f3c88f309133d44b210f79787ab4d1e2ac47b4cb223d368f9b4234ab7b88cbdcd2c71e29088f82869cfc933e6267f)
(k 7 12 0x20a8912b1ce0a3fc9dbbde2790949a60a31c47a7634a251b370f22832125ef72427fcac3be43133d817d5177cad0b398a4a333f149495193dca41b4be89349371fa77c84f77aaac7f8ff998ff8d91b438f14a51f82899ad2a505936cfe5ee7151b28ba3fce61de4e6272924a2a3133fcfcf61fe828a79783fd4626610ef4148e3fcf59cca54a24d551ac7a8d7211ce0e67f2926d77c1434c4d12d3))
(br 105
(k 6 9 0x15b4ad21103a4a32294529fddf0508cbf4f55291208e9ca948994a9c828409ac639fd4a1752f091cace705498ff4bd1324e39c15131f089a5a8bad836d6c8fc851352a470b)
(k 7 10 0x1cc818fee7206398792ad4a2adf2a711a55c2c4d8f11663d937293c830acc399ed1a29d56f707785899a063bc599965644e3ee74982f9def14dd0f0613baadee8b03fce6ab448f14dc3c8f6ab538610a79493743c4dc8cc27907b4487b1fc8991a344dc89cfc8cc8cc222c8c9de7344aadeec7)))))))

set_option maxHeartbeats 0 in
theorem group22 : ClosedState 218 (0x10000040802000000000000000000000000, 0x200000000000000000000000013f0a1011010000000000000000000) :=
(br 68
(br 94
(br 128
(br 71
(k 7 10 0x5ac0c5a95642d2f2f0fe4591a24e8b55899a2c9124698a069f698ab4c52f130d391869ce45d917278995b0e28bbfe37051a61cc4da2e6622c978989f2947c917311171781afc26d0e46e0a2062448b99a6d7f0f)
(k 7 10 0x9b2aac70ff4daec8caa230a5c1ee82a6d6a21e8709b91a1ef71367fa1f054b9f4939359ba4622727828a726a7789746aae1f310fa5547d4b88dc153e2aaf74151321e1de3f829b446d3182975569122629c24e9b5abde3e2ec123a48fd56f797853956bb31c49c9dbdd5691778136614547348bdd7e0bf52903262bf4dad42054a8b13620a5f90f6f136f755a461e7b))
(k 7 12 0x43ddf49226778ef4569305081c151687cc4c525a21662c4cf708f21d7185c8d2d5586283ca2c977ac84f7878f718b031370f11f38a629125d7e14c22e628f29490847b1626ab6988fa06bf28a818bb51ced9f820ebb7f99c4c6395631cab238ab3dbde32f9))
(br 86
(br 120
(br 137
(br 69
(k 6 9 0x34d2125e5b0d35d9ef771deb3121aaabaf90ed315ce50c94c9c40b157e1eeef315564b471485a75b1ee16cbf1c6865b491628bb699294adde3e43dd2455b14f74a64f4d)
(k 7 13 0x212ed3fa3c7698a818416368ca4eed314fe1846b0f92b9ecab7ba4427cfe4887b27eab27dda1042d9567953b4c1de464efbfaadeec705f8d95629c53666c58b83dd7e3e5fe57077965eeab1f29da04f6a312654434e125f9785f34dfe105a8a34c52a2d347836d343bb4c5194e4996dde13b468b6590b6c7045e0b514690243c24fe4bc84d34f90fe16d023ba94debb))
(br 119
(k 7 9 0x21f2b08b1a72b51a4c4590e17546c50a55260a56cab918a6c3d2f14609387d25170595c54456569d8a7cae4240d3b4ae0abb21e20aa3ad8469f4d54655617cbb26e8b81855a44ab88b2ad2247077488abad852a2c93a19ee76f7)
(k 7 9 0x20b03091628489c4a793bdc998ff948c58b8d343e4211651b14287297fb4e5e25f3313e46b1449863cec7f437bbd418b032530f5f8f52ee5767f0f979531763f1235d8b38da1c53aadef191ea8291b5f8bf8183e4e2c57f8a6bb4a698a71115a8a9b3712914aed90a5e5bd1582d246387b51a9e1f2b)))
(k 7 11 0x2ac43daa455032e9e4348ef93a06b51566a87345503198ed0d595a371f8786ac54ed45c14479aa38a4e23ea33de324ec878588b28c43a043151651a3dce2267b21e81a2f2b11540dab3b1156aa4439ec24ec3c98e9262a2d7e0a49e62643d1331c9c11ea317c5dc4eaac51133dd166394f91a1e96c2c5198a1ccbb14685a88f742d333c9270b2a748c6556f9))
(br 90
(br 128
(k 7 12 0x3b48d1da4d51aab21e46a6c2ec31d1f1fcd65fc9e1a4e431cf25fc9ddaa52b291927aa9397689155882bfc5f9ef271febb21b034d90f21f0511abf21aaebdd2ed50919988b45e2646d7e0ef1b22e0a11b054b84b98c9aa3444d0246b4d565450f354a8ce4bf2468dc15368f2668d8ff1027710f9d9198d98d2e22691d44aea331b1ff331ff2d5d93508daea1b1f226918d38fb9c98bfcef9c89b4d606a3)
(k 7 10 0x1cc971134690526c46aad76095afe330f0bf4bc4dda2aaed6a87f17eed1ea18e32f71135d90f44d0e1aa8344deeab0828d2b317e637ba6cf63d52b5945fa5e879ec868f77ad6c2048d7a8f58e8f711a9b86cdc8c9190ff194d2c521a13132a22b68d628657bbbd46f1))
(br 98
(k 7 12 0x89bbc971098988b925de8d7884cc24d343da3686cedee25a869a48b87a8d81b440ca450c49b944fa195198e88f76be41da71958398632fd361a3e44a5da3b65b5b1da214bb4d89bc57ea3116113789f26d0f989a5c1def19097e3e4e789a2d1e3bc4bc4c20dee13e99df46b8992af942846a12ef21e1138e9f487bb4a234be4a4a1e08f42c8c4790f2b778691f434a150989bc546ab)
(br 82
(k 7 11 0x9d956f796cc476c6428d5648c2da8d1a2345d91b23122bf8690f1173912245c9ddb0114e5d828eab0f76bc422a5fa0a8f69896a263fd1f82905359033fd7ed34288539c4b51323ca2077ca65e8f35b4c8088f8587b4aaac2b90d9887795c8aaac953d82f9df154051f05459013dc137317b9ce4150d20aed69a14808577b956738e73d5a610595a46ab77c544689cc557e1368d77c0d46d1)
(k 6 10 0x87b552ea70e65d8c72870f459013bdaaab12b5f8812fe1e40446e3e4292ee712e4c60a1a5315fbdc4ed174154e55c3e861091dd566d29a55c75dea3))))))
(br 104
(br 82
(br 140
(k 6 8 0xa720aed129829fc49e0a42c82bb50ac71da4e6024062647c8dbb50182a2c819013b45982a5c40e52237057682cce602a312e1ed46458c72d23b4924d52330c6e0a1033da2ca325e52f7)
(br 52
(k 7 10 0x699fc908318c782de4c2f70435a70b17ef79d88b24e28e36572368f21e77b1e0aed206a0c0444da64847f98e4ae37058a87ab1cff22b0549849db4618090b04565691bbd8f0576d2489889986ba4162a81847bb469a4c23d1a57515699fd8e10347c147bc3c47b4d161571540d4644cd33dc6aa4c819ee2f8d59d935879fd2f29)
(k 7 10 0x5752d05f9fcf740c54559eeed21a2fd024b5054e503388ab11ed308f699fd8e34c7ba05163dced1a67151ca4808f742dda1dab71dad3288f51567bbb451c06823dc7bbb448c9351c051a1564b88322da66d14643d164b8f47b90f4587b9b52e24d468d11a47886bb43dbdc3da4d1643453a3d2e10d368ae9351c165259)))
(br 86
(br 60
(br 138
(k 6 8 0xef3fc778ab7fcbc91a3e1fe563fe621b4458d34d849371a6a727e46dfe77aec479aa7fa4c144d9de26cefa489da2e1ef7)
(k 7 11 0x998da3da9c7fa4282aec91887878349b4a6d260af70ff4cd3f539057b90534c7b1ff3148d761fe998da3da9c428e643d4641516f71ee34dfebb26d944cc989ed4e1ed235d84587f0f07b48e93057b984899fa7b89ca0a8f1eea3149429767b887226ab8597e462362548f9fa1e57121177459f96f87d2489a1e98bf40c7a4cee461bc8da8b23177378292387bdcf6ed))
(br 85
(k 5 6 0x813b4164c22268162a2ca32167e84951e697f8591a47f8db3f12a45c55debb)
(k 7 12 0x23c34a544c5ee424598aa2c1b64642aec6298e3dd763dcc50c3051ee62c3c478f724c46d0ac551c8cbe177091094650f48cc3492267b8a391b14f60f794a0a9331d668d10d4ad2676a72204b38c894c4c8706194c14b2266938483da9c3dbb482c5546e708f5d9161ff29358930d27d908852469f898ef2268ba62fd5186929365165a49844fe3218e69a4bb4a493f38ca427749348ff3ec560ad3)))
(br 74
(br 75
(k 6 9 0x35462a8c3151a17662a345d98afd1cc245584563a810f67b92780a34ed539435d9e450cfd2ad7669)
(br 81
(k 7 12 0x1da4e51b290ba0e51b09156126522ca949ed1584a0484893738426064297c7b5f877aec62c25566914e3bd760fd057b8f740c819437b936ca47c7eafcef0bba19df238085f9a45d87e9de852ec8d9ccf73f1fa2dcc477c8dda205431ce4166eb70bb55bbe2a79)
(k 6 8 0x3b5150c20f66962aac949313c895a37090f67982876cc43ca432314e43dda7b55b1c0da7982826eed3d87b469e54e247091fa9fa16d50849a439a7279779ed56bb)))
(k 6 9 0x10a1ed761ecf74ba9c0bb8996c1ad392ca126d3daac206739c92384903232f702d9ed0a29cda6517e879ea77aacb20c5090934250a5f1b4d2a3))))
(br 72
(br 98
(br 132
(k 6 10 0x4c45f96a116b2ad078a62a736856c4cf643ca74bbb40d715518a309b3b65243adcda4bc92c4cff1cc9b17ea33d8a728d2e8d17e4689b23d3ebd)
(k 7 9 0x13748d468d086a545fd656e6909b5385f94703918f61ec39a8c19546594bca45191e2dca391c644b96e44c3796f3b07687ac8a31ee4f89b2fd474934881a8cbf0a31655aef12e538bf29a595683d9cd2351cac81c4e5221a7bab451486d655a1eead28cf72324a4794e51a5e32f1))
(br 86
(br 124
(k 7 12 0x7339c4d88cd95e24d5514adce119acd3cc71cd568fa9c3c69221f2153878c8487a06bf3fc5495a3243d5973927246ab1274651e9fbc626ed2928c847a1e5714339a9d570b1da8a85713b6ad257e1234da17251da4cd234dcc426d0a93c655649c53e77431da93c4c25b3355c65e2f7)
(br 120
(br 123
(k 7 10 0x1573f24e77af24d166611df1529226c7b92a4e09f2508d5f6d69dd242cd1a4571a236fa13e4a5977ca448c3fd2686b684583f3d9fc94c9e2626c2ab6b949eca7779e44593614ea5292b38d923236b3439332953f48d5719)
(k 7 9 0x44d190f6731de4ad2587c8c1e54aa70591279b9fc398f2a7878a1ca47fc2490a9c1e6427f9282cd24929fc31c934589090e7f2529387caddf1523291894a13554945296719878d32943d94a8f4bc464fe69cfe26ed))
(k 6 10 0x3bce70502cc154939c7c44e9aaa9214ace73bc45c4caeed0652a294c15266d16a469261cc2bd75dab3246738ab246e79782e96649c0d7e2568dadc9b8a49fe3681a2e0b15)))
(br 94
(k 7 11 0xed09a76c642fd3e1eeed5587baae327d07b3fd7e4b94a26c8a88f939ad56534b310647d3c5292e7708f87923206b30fe977ba6c26cf6408b3294e210f23c9b052cafe5209b55bdc478a223e5abf7c838acc3982ad5d91c9c97a4891c9c97419ec7c8a53f8732267cc9c2fd4b0335a3e3301)
(k 7 11 0x12d3b54943446cab1f8831c4a6234ee43487bf57f0112725dda43415d949c632ed788414f74d9ec0fad53f9069709b3dacc1ee461da7b59924a783dacc3d96648cb315c9c5994a4dc0cfe294b309b2fe4e819ecd67908d936710fa7b598479fb035287ebdc639064ec527f4bc6602b5))))
(br 120
(br 60
(br 86
(br 93
(k 6 8 0x4554334c7fa4250deef525e5b5ef2525e3e44da073f7bc649191624a7b116a5468f94fe324944864a8f22da713242116a5309ee2343dd1b3f08e22deea594845cae2aef)
(k 7 11 0x12743d1b1fe5f845d0d2b82b4c318bf4862e43a7621eef82a8c7c8c75287b25627da6a594895a4282a8e2aa724626c3f2462154a0ff43518739fd174949452c661e23c9f28e4165ea31f24fa2e26ed0ab4ed1a08733ccc778c3234d92508d538ff431f291c6421e7b3fbbd4649c529f3190f64bcc2ef077a94c251477a9452ced053fd0d16f7))
(k 3 3 0xbb21eed1da7d))
(br 86
(k 7 11 0xfb0d3d54d1eb230f57b97e2083de4a3ddeb233887b9ec1ed767d14621877b4d26544ef7bbd4499ee612cca424b132525f92589d34f61772591877d0c870f6bf126929662b0929ab68c540c90aec4da8eaa18a176c590d56260da519f48ac264af90d68997e7b877cbd130fa3da8c7793e0a3574392555bde462ec55bdd4a0ed519f4aaa95f319)
(k 6 9 0xbb13b5561eed14686a32207193e90d1eb2903eca4ab3dc65ee10e32c65dab50f5558bb3584ba9c42aae262ac465567b7b88ca3c91a7c3b48f8ca5d6ac5)))
(k 7 9 0x3d91eab13b5390b18c7b0c28f55a5c5f8bf2b8832fe2ea514e7b8f728e2a465da08b2ee66a3081a6d4645d76877387f3144ecfe2ba8d7e3b4f72ec5194e5d9b45194e18d773306d478466268f5db1556ad)))))

set_option maxHeartbeats 0 in
theorem group23 : ClosedState 218 (0x10040802004000000000000000000000, 0x200000000000000000001000013f0a1010000000000000000000000) :=
(br 120
(br 137
(br 161
(k 7 10 0x1461c516891fc38aec5d87f7bcec3ecc68295614a8b21e378a33c9ec3188962aae921467f18a769ee28cff0f9da141ee1e4248f2143b8c6891fc38a74a751b9c414b601f9c5225b7b93322e5b3f83b1f677267175193b16c6f5d80e2517ba4ebf13282a929dc3d1693)
(br 156
(k 6 8 0x17ea52649d9ce214de2d97e810f7458792648109f999c53b270de2ae3d96cba3c9313dc7f11e8b2ed02c5)
(k 7 13 0x55c9faa49f89193d241bc9ec9e528cc0c459024c88b20a3290537a464e4a44396c6f54a4c4f93213e7f29c3fa748113a993e828c8b38bb44ccf49d5c88193f4997481a92f7489532632352c7695fa6a143394b5189f1bd2619ca342ceca9a521fc7fccd3b03548511ce5d1269d89381aa43e849cec5fa970339e62816284ccc5a6a7b030b0a74bae72bea38eda9d264f25)))
(br 135
(k 7 11 0x4dc49d2c40e973304dd4b40ca60648bec9492b09f9172998a323deda71256a749b5455a0a3f9ee4cc55a8cf74169228c519fcf79d93114f3d414a37383dd41989447ba6473c5c215467bcec7b91595c152743)
(br 129
(k 7 11 0x2733d1318293d6ac8c0c551a673998c5c4e977190a38b862d2e664ccc51194ea1c5d98a8ca8c5ba322058a4fcc51231949afe525f52914e57e669f8a793d343149329d6d3e8855c845afa94a74a9a9d23199e8915b448ca5ef25)
(k 7 10 0x11f2b267431272512553d7651c8c524b914373c25219291712945cab51c964645e56ff2b622a369fe4a1fc92a328baec5d8bb8c8bb2245fa7a7f8a96e5a06f909fc7686b21e2ac707f3feaea3428bf0ba5f9cc43aec5fa467f892d2e2ea349bec2447e1e54d90a923149daa44fe761765a9b9182153b26cfe4fc8e0a50e32f7))))
(br 72
(br 123
(k 7 10 0x4ecc46ac54858e27314a0ff4391838c0d3123e85bf45c94e13d3649d0b45d0cdf050810e273262d5494f624c8a9ec4994b9497a8b8991306d3591725819271272a517431522a62681c9676bf10b89899c3d1924e4650b137e891a6d13247190853395737c2e4aab)
(br 129
(br 146
(k 6 9 0x13f22e1ce7f2911e3787b44cff1513a1272394a2ae70599fd1f05b1acf28cd241bcca3f4f26d4e9151162dca48a8fd949b526bf)
(k 7 10 0x414bf0ba9509982c2c82871253495fa4ca09512c85f96f82c7e925253398a743ee7a22a4e91e39cde0aa71230feb703f9067a2af1fa49be0a535157d949292931133fc54498ab9c4d71f5fb5429e324a49d9884eadc14e73948989b439a9e53c738fd253a6f82895a96466cb29739174641ce5649e3236a4c2d67382873368512965b0ff268d26b4ec7d7efd))
(br 135
(br 161
(k 7 10 0x2766f0de55a1437a4c39d569f855b9d3b3326a144799083caf473aac216be2a4af3b8cbb44d5124ec9dc1a6615637a154e20b2d214bd3f8b9354ff49c544a8734560a4b4bd1ccf30b2f25c8b9a48bf8c88b39c91a0aa6824ccb1546676bfa888b2aa7320ae71463f84f1cd3a42c27539e4525264eafe825544d676bf14ea7912399e6431f)
(br 126
(k 6 10 0xa5cd5db5514ba8cf45057e1cd334e93d53839c16174927699849d3c5e9ce53311da3b4b2ca6761274ed241cd56b929e671925298885a8951b28790710a25eae526bf4cc3cc2ce71f08cd46cb13)
(k 7 9 0x1311670b09d1fd0573894c7ce73c89d17294a2a935fcac4289996bec95895afe3e23eed2967d90b5ae3e732aea9aa893126bd12ba0aa31f2568f91549e4225afba0d5e7a1052766549ca53312b5fc7e62d5)))
(br 133
(k 5 8 0xbd06acf43cc94fe1bc3c86d37cf60a23d572725a3c8853786f82892bfd56c7)
(br 137
(k 6 11 0x4eaac429ce8f156ff22abf1337387b5fc7c5f83797e932e88cc9cab41482b55128b0a77d956c706f045d0d5f37c1420b155e898ab7058f87b22dce790ba918e7af9964e276fb63a667f)
(k 7 10 0x12392a6cfd11f95afc24b155f91f8282da566623e47e4b3b22e3f525a5ccd1611e7f88b52e3f3329647e7e2151592c8d46e71da2e4d507b929ab5f8a94d948ed24c319332d3988bafcff0632fcff8ad5c2b94e1b526455aa2748cbb45fa4e4b3f518a724aed07f0ff3b4b4ca2e4a737c558efb))))))
(br 64
(br 115
(br 81
(k 7 11 0x21c9bc54948a798c5c9993345ce253c7c1ecca5866a15c7fccd531310952d3389898aec91ca5338b889cce324ce1e4cc45e3294d4499d063f43053ccc478c93354453ce63efd22e40c8e3b515bd89d8bb81d7e723fd131466648ced9884a67e3f697172331517620c0e8325)
(k 7 10 0xb72124cc9c959134d55112b41a1c3c426c29e9fa5064b030932d8877e833a1d4387889a4efb0ca21a6cfea909bc0e2a8f81fe6e8f8b8652fcff24e7b13762a3e2621d397e93b2c29cc4c9c98a1762b0327a8991398cce4a8b081da6829c9fa16c2fa4b4b3c8fd07f8bd0d2a233253f50ebb))
(br 95
(k 7 13 0x43ca902bc3dda2a50f7ba8c1137b95d46771ee3f8b73986d518c545a4c3fc8b9ff1551943137a1c561ef50d650d132d89f548a1c3d1614b94aa25a444d564243e8243e6a7121e22c4f456267f02dd5512a915f9b9ab1951c7c28d3a4545b1728b3f88b1528913526b611aaa6d462a22dee7f209351ee0b6b749a2c3ca74da2329d26223f579c93192a2d8b03)
(br 85
(k 6 9 0x11943c3fccf0b176631131a6b22331343e62c5146316260ca2ee9e6f27e16217377b8466ca853dd4387cec518ff42d8e2544acce1ef5)
(br 125
(k 7 11 0x53463a1e873d48798f3b12a43a260cf135488744d770309c98d464aa9a1466d3150e21c994983fb1c43e5243dda4e49f10a54d062aa39d9131319e87f89aec3f91310a7b2eebe4d49b36a8e0665047aeca7af98a2a50f2167694ec728e76252c71213f8549fe52a37a89d2261466d9ea9c2dd1e09a36a1cfebb3160679)
(k 6 9 0xac8f5a6c5489c652913b40e3252c51b5453a9651d0e3e274c57ad046a83150b3b0c64c8b6bb6771f3d6872123e818baa74a57e853ced333de8731)))))
(br 56
(br 95
(k 7 12 0x252731fb03105a493e0864f1b4fe9d2969da8640d3a414872f4512a22ad2424f4949a763e44c39c3dda1bc9d96954692937ba2c414bd1cc7bc0c4e8e73913a5c85ec4dee24e1f43459174a51f2564c5fe730e64d5ff3951a241667f3484c4ba8b10f54686898f9270af0f7688706f4d6064dc9d89a1e8b6282f6261fabd4fa2deea9)
(br 115
(k 6 10 0x10f21f4b07f9fe73130de3389e4d4448f75120b418784c8f649c4d053fa749b9134e898c4dfe8b22e4cc8fc5e96bb27e4a4ee21cb91731f2781ed72653f96550e1e246319947e945fea3)
(k 7 9 0x15520729119a5933411da52933210b72f45d54cc44e850e63232951214949a2c42a4e9d07b599574f884b54b945a24df0510a28d0e498c74c90f1fc3fc4c94a8d521da27c3c6389b5d946ff0c7859da9f25a485ea14b29819fcf240c57dab0f0518790f316069d10a27c8744b1c57cff8988990aecdefb)))
(br 144
(k 7 12 0x9d18a639050f0bb7da1f6118e5d87aa74bb28c644e8ee2edeaab0855d820b1f34a757e47c42976fb12d21576ab2fc82b91fe9b87a8a3551ea797d893c4d7e3dd0b82896aec5110b2ec830509d3fa1614aa32ec5385ec4ca7bab1df617447af4a5879e45e8a20d31f4e93b4b44ee1e1735589c7d46bf18e519762333b18abd8994f858a518b6f29c3c92b0b87aae8689)
(br 152
(k 7 10 0xc72ed05176639e5350bf969433c88f1aabb829fc3cb147b8c50791fccb2923e89bfdce4a47fabebb7d9373dc21cba428f2a72261ea91aa3b4bb31c5d9da2ee8719318215465dc4d8a3b47ba2cbb28649cc68901ff2981afdfa1cd1f11f5fc0d6e9d5c88b224c5116f71fa10ebb1fe8b9991f3fd46e71135d946fb10a449462dd0e3ed261e55f45c3d5251)
(k 7 10 0x82a6624ae77ec0c8c87d9e87d82c3c8b13ac70698ca3e4cdeabb1155454617e7d17e934597649424df70b2ae99895c7d4387add3ab90819bcb65187ea1c43c0c8fa2c8fa8dce21c4ea2d7e146851aa4adfa872522e6322e5438fa2e1ea9)))))))

set_option maxHeartbeats 0 in
theorem group24 : ClosedState 218 (0x10040c02000000000000000000000000, 0x200000000000000000001000013f0a1014000000000000000000000) :=
(br 140
(br 78
(k 7 10 0x418694096481ac2146fb43e2a2ccab9e82891c529fd3224c2fc8e5ba171f17f03409f43e9360a576cec4cc2e4224af11e443d3f29a0e261f60a2057e710fe2ac9787851bec2bc3d7e3c455e7b31429051571ac872fea2695e89d932a526b3142e3e2035917f6d2663f97651dac405667d22e9ea960689)
(br 84
(k 7 10 0xfb40c538a77ec3c7e8f11e36d9e9e424d4e2e8a77e97b1307dcc52d3f54ea313d4c41075743984ea428fd106ed40ae45e9765b5da43d1f42cbb16d87bb50e2ec9488398af443d3f9d955abbb6267110a3c90e969313c52d2e9132042149f4fe2624e1ef176913157438a727ebb89cc57a89)
(br 94
(k 5 7 0x9f25c1052e850bb1883112479388bb10f20a5c45926028912e2ee4620c794844bc052699)
(br 76
(k 6 9 0x711e2650fe4058e47d46103859f67f0fe53926c7103a087952a8e7a7d1035d838a5ca59470f44d26fd)
(k 7 12 0x9f0a89c69247c9341a5c2d8ee4f64280a8c2ad76087809f45d4b876c0546890974f8ed0fa58ddabf25d468110314f0b4b890c2d0f1f55629cab28e5a29cb2a06bb7ea141dc89d55da10faabb4fa22c809460ba50e5b0b90a5c7d1fa25cc2852425d9c5723f4808fa2edfa17e2e54622ca32bcedda63408611e4319565faa21f4f33d09b2d0f13c8809e51621ef151bb512a5)))))
(br 128
(br 94
(k 7 12 0x8590b3fa5ca883f9867a2747d9c898a7b2343c1fe7b7d3284b9fc55c2c490bf9c9b6aa4c5270bb2fd0b9384fc8dee7f0fe274fb93a17570ab45898d0d2f0f82a240ff0f418438b324e0b0b4ba644f83ed4193a7c85aaca21134fd5c25d3e55d0e0a91)
(br 129
(k 6 10 0xb714a295761e5462ec48d044489128c7f45536794ebec2da7d4f43fa76461724cacca587a5c25c9126aa39e89152828d3649c9b5b9e41445ba547148d053abf)
(k 7 10 0x13a5d829fc485467b836c164ebf0b34b8975193207f4bd54795287117e7f4ec3c4883cc8c6d4c82ae4ef742c36a643ecbf9e9daa59d9dc0ff4c9e6160ee4fc9df648c7bced135f89f53c276575c9332782850d2e3c87936a648594a27506368654cd5c90a4e29516265673b87a4c2af0ba589b7b852a4444a745067685a5c5b889529e61e12e7d04ba4cfa991364553144a760a26aa32944da269da757f1f)))
(br 92
(br 95
(k 6 8 0x16d27032763f4d6f72ac7b847c4c89c0d3e8b1fe818937d876a530f4543dc7d4a9712244d0f768fd7b849adc499fe2a2243e9dab70196529149bf41aeb69d9fe3ea3)
(br 130
(k 6 11 0x12b12313226bb0bb10f37a4ed649e4624d6f2909ea464e1f56f153dc126aaa5e42253555253d48c2c5397627cbb3793b0937ecac91bdc7ec0c9095753c2d2f1f)
(br 125
(k 6 8 0x27f1525a85a2b0f0ed4b5534b176768224b3cae5b5185a540bbaa945122a4bb32c4c2530f0da3ec552e22b3b40c9893195cb4caa3)
(k 7 10 0x2da16a711f2da165851f11235cc676a90858985ec4d128b0245463dc7e064f443cac52e3e53a444967a2965721858ed4550322af71294aa430b918949ef3b103a587b5067648490d0d0385c7c42d1228d4e265272b87a5c51a461dafd2a61e49c7ec3c7ec4dee224872ed4323c9e97a23c5ecae5a9112b2f6aa96c8616ab))))
(br 74
(k 7 11 0x2ecbf3ec2ee4648def050a724abb7dc5c5d9393ed053f892df49ec164e23f057e93f146fb54c4c449022ae424b51f48848aac24552979289723e52a46930b0e223e7d91f82adca5489051534120407dc9d055ba7682919e8970b748afe4b031322950247c5bc0c47cb681a952250c29483412ae47e86910fd48ca552504fd1132d12217f1f2260a9d2761c52625e3e276f796aa6630f)
(br 68
(k 7 11 0x21e872fc2f6b2fb0998294b1f0ca8a89da8a04a19268f92d2171f4186521679287294162613a83a8a4487a2614e0fa53c9e267f4e89b94e7dc3d1354bc41667f8793d4286f23e4dcf60a10a2767f49ddaf104d87cb54a1f678c4c43c3c2adef2d2743ec3dc934ee26f19ea5a5d5490945cff2aa0a73d9165dc9e0b130e229cfe54c3d7b31)
(k 6 10 0x1361e293028afd6f03488b74097a0ff1340c55c2d321ee3e9d4bd2163c8f189885a5deea909b44df6226932267bc0de247cf71227ba3f035fa74e325))))))

set_option maxHeartbeats 0 in
theorem group25 : ClosedState 218 (0x10040802000000000000000000000000, 0x200000000000000000001000013f4a1014000000000000000000000) :=
(br 126
(br 92
(br 140
(br 123
(k 5 6 0x292499275ed4c5d88b5fd1c22c33d4e962149fa1e6728d5733)
(br 143
(k 6 10 0x4f451a5c94afc04f4e9527f25e561fc9faca972caa39d9274cd76e7126438f621c5d9c5464aca5244358ab9472b38a757f03)
(k 7 12 0x13d4a4bb27f331a60ab9fccd4e0d23090b3112721126816289713f3f49dda10b5f5dc4c9d852e7751768a8a633b9e85d4e72b4ee5245d3b277131562ad1e5ba1c2e8e6a399c3c828bb43843cb6855185d832a050aa728e2973f9493122e7a9d69828d272913a51b14a7aed2e1a4a529695a4d7f03)))
(br 95
(k 7 11 0x52ca514a484fa48a8c4949529451a4606105b29f482a96572910f4160645e4a04bc16925ec3c093b5c3ce703958a31468b10545821e6265a5c0c3f92e4588293107691329cd6e1cc82c0d472b8fa7412f1d7f84e8bd52ce351878a5aa2710e2186ab3189bb45584e8aca319d16f7)
(br 130
(k 7 12 0x85a449a8651f4a594853a172948a432b052cd4c294827f7d94a6a654e85b9619d9dc55ce74bcae420ef215543ba57490931bed65bcf5231f05d429225d881a7613a52cad3b5381ce576b2c33b49c3e521940f6934e94f1cd2f2b05ddacb795b9caf83d9469adbc2e93e93328b5a4cef1340e3e24c952948547def31)
(br 135
(k 7 11 0x3b67699d85271ee28c9db9c55451545024b522419e89aa647b2dc7ba9e4ec54ca535b09c45487ba5d4629c7ba8ea28129e25e7a9132c7c9da3e9689dcf47bcb4a63dc44ca345dac28d8a20d3a4a5263151faad2c7baac9e9ee638a32a63e96ceccb31051cd529032bb66a0a27394a06c234d4f09adbc274a232d2d0e2052a24cab519cea24d42f4e72912e07342cf54e4ed8b554b6632b)
(k 7 10 0x1ed4b8fc0c9e9211333d8f92195c2c95a2e2432b85aac4b63a92898a551781894a7a911fea7c849e88f53e432b8582150263842a9c7b5524ab494423881a9c48a74ba6589b4c146658e909928bb486561029512940c9496cc6064a53d29f2b8b87f25c486864acf6bb0a22ecca9da8e3ee7)))))
(br 98
(br 64
(k 7 9 0x4ed2b45c81903989032628589b4c958958192b07b5dc7e2ee722616f1f9488f274b713b2550aab055dbc7b9c4a61073d3dccea998c3c5396e2155629e8faec73aac47d177391381a9d3a0e72ad0a530b61ee534e8834399d5319)
(k 7 11 0x13347c89cad5516f191a68f8d339e56710ab858a75245e94b2f493a4c261e42e4a3dc7b94633411ce39d265b85eb4ce77fc8495894cae1e23b2b738b0c2c4f4a7878a799c645f887a5e8643d472ba088987955606bf13d2ad4589c648fb9c10a95a5a26274ba2756b0735ae52899c5261565365279257417fc3e62a9))
(br 84
(br 140
(k 7 9 0x1bc48bb47baf420c6aa504d9490a73106811664d89b8196128f3189889bb51f5f9337ba74949034e8811ae7a5188328aa72ee2629c4eaa6832ac2750a5ec4dee650a517f413885ba1d134089ed1529538558ab206a620ca794c3d13769ee7d)
(k 6 10 0x11376881d2d3abf1562457e7d16e424a215641488ab07181afe4a23eff2ac117572de3e7bafc8e828e66ff8fb9c3fc9d99a3e3fdee23b5728c4ae9eb794c3e6295))
(k 6 9 0x27444d7e1038f9eebf4fa440cb512429d389033b4f71454f9cc8f0f2379065f85fc3cf7a592547d3381a752319))))
(br 91
(br 92
(br 146
(k 7 9 0x1332fc809264eb4c95a4e264ff6992351b9c13abf2e93e4b48adeda655d4b51bec7d87d24e9d2144ed2453cb5a70b1e257d3f6989ba7c9ebc4809194eb9d4639c2453ad34a84a5469322e8a8699494b8fa757f03)
(br 166
(k 7 11 0x4054b22e9089d405a62971f739591cc96dec2ce3f4b87ccc7f81ec39d2d3a54b9c99a528ab4c07139c7d3abf87cac1b52243c3fc9ce74e849c5d2b5194f3150afb0852760a20a6f06545a0e1e27496c0442949a7cada70b)
(k 6 9 0x4ea02d313a499a6bf080b4cf695b9c1ee964042394733459171a69909ea763e8ac16570f07bb184ec14b64b61e20a32a2a94a4da6297174a4e70e24ccb48551bec22e9512d2568537c161f0b)))
(br 98
(k 7 11 0x1190fe99c9426e4a6d10392c248786d81cc47383d4a2438f2fb087cc52681bc49e82f9285194b9c39e4e23f4d8787886c4fc5c16e4a5181afd3a811014592b4e89b22e8643d061fea309e9d0ff8ea0c43d46657d88ca0687cf481a1f4b1f64757645c85ce99)
(br 74
(k 7 11 0x13d29c206fb39cba7f023c0c2ee134373a1e2032d474cb290ae8094e1f6a322ed31330f498fb3f87f11d32a8c7aa624b602d32fe72244f50d22ecc44f66685c069a0cabb25a584cad32fe4aff1338583796e06145458ff035f880d35ce21c819fdf64c5171331c66280d361e9d)
(k 7 9 0x2744293a9294620640cfe24b0345a757e710439350a21c1fc8b38afd3af50a34667a2cc3d51f8b9173fafd3a652825f946274a37a8a3809034550b0699cf611be7b019c87f9012fb4c1fe0629c7f51bec768814eafe4a7d))))
(br 146
(br 81
(br 98
(k 7 10 0x1011c52112b91a5420a143fd2642a46d30ee3e90aab1f67f8ff2ad0a26280aae760e67fa5c2e8fabf8187fafe3ea91fe40c475f691ae491bfd2e1267f27d13292ff69923292ff55a64818b216c45513a491327e76819f44793d7fa15721fe1ff3d9ba148a8858987d8bcec5167a3ec0d52f1)
(br 84
(k 7 12 0xb9095949c5313c43c67a80cb410318d23011a63dd1f5f91f8e82fe3e91969c4789a65fae4ea47480cf41ccff3aa5c7fb4c474eabf4a9745f8fba593b4b51f0f189d2ce24289147513246202695fc7d2aed0751fc8bbfe022968acfc081bbcfe77133fdda3c49ea0689cfc81bfd4e4b43c6273b0be3c92e1fc755fc0dee136754b48eafe3e7d)
(k 7 13 0x854ac4991f3a94b42413d171f4eafc27485789ce4f52b4b90928290c7d7e7f1da95903a0876a3f134cd091f64f5ce2757f033284cdfe73c2418e7b0378cd410cba1ee73a45da0fe6927e930ee2fc4ba2b3f49c4c9fb9caca964066b03156f73e87bcf51542881a7c24d0316d3e2069fafbc4e70693e8fe4a4f738afd3b190ff99a028a89d4047fc5646d3)))
(br 76
(br 98
(k 6 8 0x7f1ce3ec9d3c8f78ca04a59ee0e79ec5cff4114520673cce967bc0425cd35c8b9a6873db43fdced33e8fb2ac46572932568cb9d3a39c699f69312e7389b69bfd7b21)
(br 94
(k 7 10 0x7b972910c73fcfa2169734d73211f6739a6a088ca4d232927a7ba4234c69907194889131c49d841747da4ec3133dc859f6739a72138a745492224c99c8c1a66b2ee4623d1f49d2d0e12e699f69321669bfe42485ef01)
(br 84
(k 6 9 0xe2f109580cb41c4953a871256025d122206699ae021233d44d4e3c4ab156125e3331064b956917b894bc42f9fe830e6973f9f478834c4cf738834c04f1124899ee404f17f9fcfa9d)
(k 7 12 0xdaf10da2468225cab34c5db9e4240c55bdc539766d7889434c69c84699e28cc4d4e485130da908ff99aad7620c5daacd38588313e7faadee750c7244fa3029136ca47b92a34c952e8c72427ba4490a5cfa23e655552d36c04348e27d8f14648541878c4cf71260fe939da3f214b82ec9d197383fd23031e2e711e11f0342e7a8713378c4c498ff73c85a69d))))
(br 92
(k 7 12 0x31c5ea2c789ce42da61377d97f85b4d0e4b4bd39e42464739a68c9749f89a9c4ac90ccdfe52476af616122bd4f842d2a9721689b4e46ab081a45a60d329946d21fe14e16d339c1248a945a64bc0e823fc3f9271306924ca75711795b9c998d39ec0de224c49d242974f6992e485f62452189af41764e9989ee705d6992f038c8349272712634c0c769c43fd135e92981b4d7e9d)
(k 5 7 0x1bc404e2bf103808797688c9c53ad3113768d380aac1b57625d02c5))))
(k 7 10 0x194a55448e902f502ad12854b63a028cf4794b5fe892ecc4264ba7692d3b54a22e9f09989a2eff13273c7cfb0107a3c913556423ec174c68bafce20931a6522065d9b9c4174fa76c05520f227ccafb226d30ab8bc842ad3e8fc053229a6d22e2fc4517e5d89a25e2c5))))

set_option maxHeartbeats 0 in
theorem group26 : ClosedState 218 (0x1040c02000000000000000000000000, 0x200000000000000000001001013f0a1010000000000000000000000) :=
(br 129
(br 128
(k 7 10 0x1227d9ead44489aaecb7a6879044d5cd2bf2324f64f1359a743beee9a91b1130fa6a9423d3a44817f77b6ce4898f22729d5fd354b1721e528bb132b514d4eeda4c9e67a7b8778999a9f43f87946a3c52875479de9b07d4256a0b73552a254723)
(br 93
(k 6 10 0x9aad48ea74226478eaa425295a6d3a2528493d44e3a8954b4494a564a496a52a989ab412945ebead26f3f3d95117cf70f73d91838a74994bc942d54644d4a1e415a4ea3ebea7a8e462b28744e7f19)
(br 123
(k 6 9 0x4dda63a44e52b5094c4c32929abbbe3aa901bd3789ca54a08989ca552d12462733d5260a46c48877a2cf612277d554b1394ab45a92915a9fad4f60e31d4b89b136a92b64725)
(br 78
(br 153
(k 6 9 0x24414b4d89b4424e68ca627092261df51bc9139c85fcac225531368c741ff132fc2663a2de52795989b035ab49b3cd2d3d91c949593617eb5cfd4a4fc89aae92ca566474b6cf477a764da8e4719)
(k 7 11 0x26c166b72457e711462cd322fd1d38c642cb1317e368afc4cff5743d66072bf52946d12b63f8b6498b334491a7f258485ba7e7b1055ba4e77c8d22ad04da3889d1d23a49132fca3688a54763248c3e9233511da6891919be7a89))
(k 6 7 0x1b487a5c3be2647632a523228da24652d28a28e3b3d23512a9087778b5a261e21d521ac872fd221de46a24912a546ad)))))
(br 123
(br 86
(br 73
(k 6 11 0xef1294493d525df23026e92ef4964625254c9677150fbb2894bbe770f1527f9594ec9991844d342ec8b3897e3fd0c3f93a5ad17270f67da76ef0be44aa65313)
(k 7 11 0x9109f28a2414a8ba6a472911297848d26531509191a630513209144c8c1134991bbe0a24b23247492621e529122a992cee2a485254c42a48da6bfc4fa9a22557230a69ed31a3a47290949568926491918997fcb44f9de2a5da0593fd7cef94cee2677))
(br 68
(br 157
(k 7 10 0x5250f3bca4a5a50d4994c4c8782161e4faa6262d494a1ea977cf41fcbf27e369783bd6b238294304d52bbca58ba468874992342aa62624c77c8c94cd61f3109aa2d3a18c8b5284f932a549891ad446a94ef01)
(k 7 10 0x5dca499040c75299e92998aa4bca0a5e5399e828c749d0518eaa662850a35a9238a9010ff98aa491a0a858d854bfc1455280c8c3b55227a7549ca6274904d2531327331528fb4f531236ff05113d3a95731918afcf5fe94c4d532d))
(k 7 10 0x25b1b0a7b097f1343c17f132d6921df23137159d9f42fd3a2fc9b52816b234c87d52cecee2ec990fa1c57e4da952701093538bb2153a2033b2269798d392021f52d41a648991396887cdd011de31e87139dca54a083918135072d52c4c42c3c418a690f2d3b848c8c4388319653134984d3fd2f48d0a0fe4d0f29b07f9693a495da839dc5552d1)))
(br 128
(br 73
(k 6 9 0x84cbd273bca6a424164622b3348eaeff1761fd2759c4c5997e2ce770f14e3fc25e770f59a649d92f49c51bbe322ae388ff430a331e5f191164cc9e260f3192fc45a261ea5)
(k 7 10 0x1f4769059191394a2497a2a29b159192f3fe3646ca1bfc5dcbc9192fb3c9c7f9192365e8b89a94518891fcbf899de156890ed44ace1e09759977234c8d1224454fa4bd1377089879de5fd2c1130f5197f351de9b5288ca0451a245989728e46991467791946cbb89a94ef3b))
(br 135
(br 73
(k 7 10 0x1131193b53d898a959d2c2263a24b3f768929ff3f8abec24ead2744a5664a512a9a58a5112a94b8455298c9f47790254ab4769058a8a994a25472b1da4f4469db19448a1a5f1322644d176b10527b2989d2c2a652fb56d9445497ca55223b2910294aa662252769c41754a7d08b528a52052954a26324c476c644c5192fdb4a1965224a3276324a553133bd5b3b)
(k 7 9 0xd12a48ca2477a5227b29989151668a9134488b38cce329d094aa5a2166a90fa9d0fa4488322e9663a9632ed13254912043a7552d10fb3f9195287f54a262a04d54a42d10895494b197681ccc426a891cadb19152152d14e898a32a50a32f8fea944c545e5216887d16644aa453ea2a58cbb67685))
(br 127
(k 7 11 0x52b4446cf2ad2624f6468921289bb40a31d5488aa94a99887f3b49a93a54c55a20ed3489ec55521138aaa4794eb448da0a22c98a9489a7aa98aa2692850549e5a22a55a448d12927d05f25da22629ec7512a93a8bb4c844e7abb11356c560a9311354889d351714da58214a33389aa44be268d913af9333d448a90be45a248a93211b1582a4d5b2d)
(br 125
(br 138
(k 7 12 0xb73f8d113e8951a142ecfa932763b44ec645f86907f9da25464d6894918e3fcec2265fa488ca8c899fe76d13ea94948a30fe5b21c77a9648e7a9b2264ed239ea0da23b446d0e252ef51d2c1da514b64624d2d94849a5b318ea771303fcee3b3d44aa444d1244cfe1de89a24176793f93b4496e5a0ff3b0a39dc8c51ca526ad)
(k 7 11 0x147190a3448a949c7493a2614b1914a9fab54e44d2f4fc3fa1289c9d27290ad1269d9883faa4b54bca3918979e4bf292a35284ed6a9731c5f9fc9329e7e129939fc8d88ccb48cc6e5ea389bb44ae462255207176c654a4bc55e5e2ae799fc644786555e5e3b67f134993f11950e5f130da1fd1252c5e5abb))
(k 7 9 0x2367e97aec4bd5256bb4535238a826aa5da850225527526646256a322cb2aee5e152a1a8c1169d68d965293176116ad8a88b0fea3093569324551abba182b527291164ec564e44c1469356856a4d3b291574487711222d229356c55df05)))))))

set_option maxHeartbeats 0 in
theorem group27 : ClosedState 218 (0x1040802004000000000000000000000, 0x200000000000000000001001013f4a1010000000000000000000000) :=
(br 130
(br 141
(k 6 9 0xa573bb4d31da4b5ef2710f53a522729f94a4a512e776a2b2b08929cbb468ed4a4fe4a476924768e78aa2e4e2ec4bcbe9dc549da7aed14a4eca5a713)
(br 161
(br 123
(k 5 8 0x45c3c51887ced2624ca32ed1a4ecfe252910ee794dc8c87828e927b4ee46ef)
(br 93
(k 4 6 0x8aa2eef052a243ca34ee234469752713)
(k 7 11 0x1cf0f133130937f893c852377873a9c52d469389ca424c49a8dfe0fe53a145ca4e1e4f452e62948a724d1aa313f4f50a146891464895ceed32969d893b4cae235268b093a4d169d9fe26ed22644c518d328cae8909b5288b469fcee0ef34ca2890a24e9da5721e2354669a9c52909469fd0a1730f1732b10f518b912728a2516292ac96496a2e56ef14645887916914693b24e8b3fc4d2715)))
(br 151
(k 7 12 0x27aef234428a373b4c6993f0bb1573a7443c524a313428898459a713b790c44e4e147131f5a66b73bb41a6e708d8a9da858990f5244a6fae795a9c7788d0a590bbe76f711a448afc4cb716e2254aef3b93b22f2b73aec05cade1f3127aef9d87b873313be4643c45576ef11577b4e561da8b0224b7575dbbc4ed0f5190f458895da362693)
(k 6 10 0x87ced030995dc8c49d178192745e76434ed4a6561a699099a8aec598d349d4a2267b29898f7093768bb0f64b5594da4e797bcc477945699723b4f240c934ccf64739))))
(br 118
(br 115
(br 135
(k 6 10 0x2367b48caaa5715051d06360f6931265b28c1534d89a928b97c344ec3dcfc53c565f190a79588946e27291158c859d3d239489189d09e91a69ed725241769a7b29a94c8cf325)
(k 7 12 0x8b93cbc0a95da1e5f231222a4a71728f2767f8992f518c525e5667f1943c6c28d56156899487b16a69a668b9791321c113298990e4a6fe8f2524650f2f0f24650f3f8d92905daa65e8791c24247258a84a4713c9473107b51c96364bc26679a4973250a346d6a50d1b44ca626ff))
(br 73
(br 135
(k 6 10 0xb33ec51cac9ea2c5985b5488aaa492d5c95d24a34d1499182396e54c548997a1c52e262472595a9329119252204898c91554c4c8cae4b4d265e4ac20513212428ac66873b)
(k 7 10 0x449275ccbc93cec21d3baba4e1a73b9fc645f834e77259fc5459646112875965e24b3b8693b1494ee4b2324a2e6772f8abdc4a4fb15294a93258abfc4c5ee7fa522be510a3234a692152f79d85d9472305dc8e934d17e52dfe2eeaf290529febe14a7f5fcee862623dc253322a93a2c5485a8494d4ecba48d1543aee5f13))
(br 66
(br 157
(k 6 8 0x48a92acaa42332f51892c351544cfefb0819c9524dd1252626564a9287498abdc14b493c9122a549868a1d262a2ca5662a7f27b1b14999cbe330f)
(k 7 9 0x29c91c94a896e48e4b15123929234be2af71094566292bfc4265e5454d248f729b092f87bc643190ea992c4c479463188acbd234392555925a6c3c97a1208b8a92392c4dfe1258ac8c2ae8e0f3319188d53687137b8ab0919e4fb2524695d349192baf92ba6cbe1f49))
(k 7 9 0x91c944ae470912f86a46f72467b88b297297f87923421cf2469fed192893a2cbb97c4c1a71b9f8a99795b246868bf1fe2b2544df624f2f46d250895491a3fc4c0de87548fe50c5596c48a1d1a2be7f4dc55ef3b))))
(br 148
(br 82
(k 6 8 0x12f27f438a9438dbd43f9137b9dca1a4c2274b5197e0a34989b5bbee5a127346273946e06286bb31deb17)
(br 76
(k 6 9 0x24c928a73ca2703036912bb7da06f5089ce4899ef251de06125699ad260f7a1c6deaff23212ba6c3e5e23c7f0f6a722e4e4f691aecf222481a1e9323277c8d0e20444bfc69a1f2329c32a4e26e7)
(br 70
(k 7 11 0x3ee5f0f1a28ccb492862c95094c54689c0c226662ecc70f6a37da06f508b94e79112a3166a38a349c4e0624c9194e5d9267b2cc51d23a6923455ea898482f912c516ea7912a711644d469387b9c34d8a5d94e29cbb0e7878d3cb9ae5e1764f4e5460778dd0dee0ef230d15487f4e4f25f1a2488f74e4f27b224498be09e591e4f6449c5371ee49ace26ff)
(br 115
(k 6 9 0x9ca871724b1b27f232464cd258a83d6cb438dbfc49d2b466362d53127a3bd472392c0c4663653cb527a51c8e4b0f07d425121a6ff43e4713)
(k 7 11 0x4fd235653128a98add0f26244e724c6360da910b739a464d92c0c16e660ff43296a331df609d29e972546e06f51528d913b28b70f792d7cefa691b3dcee14db3a4b230e3132723be9b0334c2068b5b98a69afd262672f14b8bd0c56e871b236287658a92591e342fca38b9438dd35eaff)))))
(br 82
(k 7 11 0x12d0f746e5a90a245d879145722876d44c5497a425d82ad0ab98ad0440d0d5d83c88b44c6c43cf22ecb78ccbe2ae709e4e463cbcd6184893c877d2cc712f564c244c45ae5191e6ca1dcc744ccc89d45762db690b743eb2792369783fc3e7649ae62b17)
(k 7 10 0x2ec879ea29c9354c546290f8a97c869038487db145bc54f27b12d1ed7611b969e509628f528c2a6c22ed572f8abfc4e9033d576495030d6484899ae667ba244264a6990981cf5fe494979129ea9c22523848a8a1c9ecbe1abb738a71fe3fc97a7ae791aee8299)))))

set_option maxHeartbeats 0 in
theorem group28 : ClosedState 218 (0x1040802000000000000000000000000, 0x200000000000000000001001013f4a1014000000000000000000000) :=
(br 76
(br 92
(br 123
(k 6 9 0x97a9513232236973f86577a148d92392c0c43c7f9287dc665e9324625c9312786a95239784fad47f0ef438dc140718dcb686ff)
(br 93
(k 6 9 0x77c1448ea28292f46d257fcb43fe4a1fe713bcd397a4c1df5b8e9fe3fe464053d4644667b358d89ecd40db3d18c764b032067fa461a6ff48e4a4ac84d0d198d8d306d448a313cf6ef4665ee7)
(br 128
(k 7 11 0x48cca69a8c699fc4be267710f9da4c4d53b0314634cd603f9de9b1b96bfc978438d8a31fe763fc698ff134ecee2dc91cbd270512fad8848d31a677a5d064628cb71fc91b4e9a2252529b2f55891bbc91bfc51a9b2529a91cbcf6e7)
(k 7 10 0x1fe9da14878a58b9fe932465b91d92c0c2dc89a332f2964293d3fc95c3e9b25359092123b8db9c3fe5a2cd2b49a0624a32a326b2ac439471b7390f1de89c152d077c4e0a7fa4c12e8592869a1636829ff0316655877a8d033d92f958a33fcb78db9e7aa7))))
(br 104
(br 123
(k 5 9 0xf5027ca4a1cd5eb1b02cd3a13e5248e9b1b7aa072514a9192d1dc93c363705)
(br 93
(k 7 9 0x11b1132f41446e0b3b06d0db2d15b97c75f6105779532f8992323a2a626919e5fe9328e236fb8b9232dc27b1d8d9e41a71d0fa4e8bb358dc85fef523a43427a6d47c8d6e0ff5a4da3fb4d198d87b25c9ec8e4b03)
(br 128
(k 7 12 0x13925a86cbc82c6c31e5e8d8ff2a52e4e4968e786cbc7aa5b1b52d6c46dfeb3022e6663cbe264bc6394e7b044aad46a58b9171393cbfe374d10348aae9098e31ce7a39211e6661ea52a8d122368bbd459b9d3a1ce9e87751c9451cbcd606731d46ef3fc63cbd2723)
(k 7 12 0x1aca949424ad336adc2dcda3ea8c1230fe3af511346e3a92b9e1e23b25818565eb2f25f2115659c95fe0b3898d64961ee72361adfef51668d9470394a747aa063d481a4e3a43dce24a6b7f89f87e12e6d49c0c43e822044b9d45653981a1e6d8eb9c8690a2dcdb050ef4e88ece4da40cd6ff9e9133fc89a367f88dcfe1ee73d49c89ea1ca30f713928a38dc0e52a7))))
(br 90
(br 122
(k 7 9 0x2dd43207192362cd2992943464ef97ccc465f626c8981889425ce57d4310647c6c28e53258b89293c44a8dfebb01fa962e27b290b74e87146d064701152137032461fc3e4a3bd19274612265e137234bc9e9531b1298dd0dfef7)
(k 6 10 0x105869232944888952c1602771767b8f782a32465332cc44d1ebb1367fbde4a28ca58090121a8ca031b44c0c59a1a3bd0d4483fc343be1a895d84bd135b252b324a9792f3d976253254dc8e02e7))
(br 128
(k 6 10 0xf58dbfc3d50d418a35dc94c6cfaa511b7facc978753b9ea3289d4b94a3fd664d8ff2831b0e7a0cbcfb23)
(br 122
(k 7 9 0xf2b38ec9420e472f10f3fe4a8d92b07d51c6d2ea70aca4b330ff418fb3d91aec4e9177d84bc9517818a29c46b0a74b94aa37fca41fe0627b238787f43452a9a91c3e3627e91c3e5e2af330fb234bc92c3c4e89d1f67a94c6dfef7)
(k 7 10 0x27681a74818777b97640c4ae06ff4b881c3c53826e06f7bfbfd667d14a21f2973859887995269d89b25ca5ace072521e9f87b9f54a3de472f8ec649184cd3a1d49d81c764a3dc7740d1739e362771d39e5f0d))))))
(br 91
(br 82
(br 92
(k 6 10 0x8e91786afc39e1e81c644653aa703ecff2d24846e62ff2770f1434b62efb1070d42c541ce26b39819fd3a1ff2d40d170104f739064792d43d16ed)
(k 7 11 0x8c976809c4466029112f122bfa68bb0b2a161eed43446d7e97c04e2047487a3717429fe2a80afdeaa91175f834bec8ed0e42829031058da454e464174bf3f9a482a2c234fea30915fa5ea98082433346e62ff0d35f946fb0e20a338c65ce4351942c3ddad1))
(br 92
(k 7 9 0x81cf519207311b4368f640c6d99a9c24c864e9314f50b150869ee028a853c550a40d1b10f9d9cf014553b051224e83ac7492c541dca996c6dfe2cce727f1b15246497a9b0d4ecee1e11548cb487a4df6ed)
(br 84
(k 7 11 0x2748d11b099c0d7f174e8a722f2546ca41fc81ccd3a2067d8a38d9d4436668d53853906755dc74809762ec5d9450723045cbc7da1cea1297aa04ed1ce7a88dbd4be8d53821d1b293b44f91a5f4187aa743463a753b57f1511b52d1a125a5a770f46ddab3)
(k 7 13 0xf60f3033ec22e9f28d3626cf2137039ec94da02fe074d36ca42fe2e45e728c8f517f031ea136bf81bfc9e8a2e794a750245c8707b689fea30a32f8ef3d9314bca37fd044e848976a714f2f3c90e2332d263030e2f50da3d8f2ff51ca51a1ff311fe46e7e28cf69176b14819fe48e025186b02527f8197e62bf4e84d9ed22b5))))
(br 81
(br 82
(br 156
(k 7 9 0x8c9767d3d50113522e660be631dd761dce717dda2068b8c63b9c6028922680913117afc0c4ec647b9da493890d11380b9c81a271d2520e47b80c5d12d11fe81a76233038b87f8fe895d943465ee26a6305a416c21ff2345e6a7f8090d23a8dd0c7b8937dc65dab9)
(br 141
(br 92
(k 6 10 0xbb10af710a5d87bcc496bb41dca34d44aa4214898ab4c0fa3ad847176c642762a112ff5dcd41dc8c90eee39ec207b5f92f15428bb22e7fc566a7f)
(br 68
(k 7 11 0x4550110d8ab9c1ee80cc552ff16154d152c23dd1598db55226315a1c7446531739013465a1fc8cc3e76ed286202404fe7bd0da3051335d8d18a87fcc5197bcd47a9011a7132067a9269a34c2ee874b15231a6c27d3a46cd4e329)
(k 7 12 0x1294648091d404e20ea5d07522a81a690af50ff7b976768ed202769d5171db293f9c53621aed07a99c5fbfbdc4daec475ea0714df077f3a8e73b676455018b84d9c6527f3eaa447a7673873c653a4144d90aed52473c6445e2a1c5daa914d2493538ca4fed1)))
(br 92
(k 7 12 0x4eced0da464fa39c6b6112b22cea449de69d341dc935d893769c44583cbbcd325a82a1a71498b4405de1fe9369887bb5178cb1c3fd055d8969262a39d2d21eacd36033521a262ff43c55c362a1ddee85)
(br 104
(k 7 10 0x113232fb43c29335348718c91754c0482bdc214e720317414d2549052a49da2f1911d7d8fb8b8c789ca4e2930739c4858ca7447531288ed477122a31708582d5c4ce2e87a26e71da226d32360b3bb4844d0f82c0425a8589a1eeda4882b4c77a1f4b09238b1e5289)
(k 6 9 0x3889d7ac64468f58c8ed05d99dce7abbc869aa2412d489c46b8084bc047aafef713b869ee52d35809acbb3e873c348bcd52907748d638ca1aed07a9ad3e21494bd4be1ce7ad2d3533d4d12a9)))))
(br 118
(br 92
(br 141
(k 6 8 0x14d2329aa1c10dee5344ba0a717f9dca7935979352a44b91255b15fe5b28689a1f3b0479c47fa190925d0d5492f43e32e7)
(k 7 12 0x29a20b499191d44e62109416632343e6a71115438895a94b2be21b4ba6c8d153aaa4898959169387b148a85d274a48a239e6271af83ecba4c4e2934b4e7438c79dc64266f78c9193dce70773fbfe473921a7b89d9a44fa4df639c1f553157f87f256c528e9d899bfc48d269dbdeee431fe4edef6152e2608b3e93b4939e1f25))
(br 84
(br 146
(k 6 8 0x1fe3a90a770b69a545628968ee8710e853e97c8794928234cb53b25a9d97cfb150348fa77a4821cab3e90c9b96823bde7697)
(k 7 11 0x9356c388b73b10fa6cac3452b1ac43a9a776282ecbe873ec8c8687d68c547f9267385d07bdd652492048621c8ca066a23a514291329a42c3c45b9e12890853887d23486a3268a14be3dc8b2770d3462a3443bb14226e74ecba7d2321d65a48e76714b813efb3fcb72d1091767a43e3243d2f86b9c1dcab28a15131b))
(k 6 9 0x7b9e443cf244a141168986a1ee707f88589cc5233c8429269748887909216272f0ee21626ab44b142129cc05ce2968d9c5391ee899194d6767711b4d9019a9312021fe1277a1b9d12b5)))
(br 130
(k 6 10 0xff13263037f9171ee3f9de7740e46b52469a915089456af1320224d8e7bc8dde2763bd2715698474beef29c8ba2634cef91c040ef23a1bde720854ba2a7fa467f14e534fe8acd48a93b80b4e36b9)
(br 142
(br 92
(k 6 12 0x8511991ccc86aa61de9ebfc24dde7ba6a622a646bb2269ea6284a1f1510da99de8cbdc8a9154f5319a8a72ec4b5ff15a189dc55a71b07ba1662152bb3de4725)
(br 84
(k 7 12 0xe2f53abdcbb0d18a84acea714ba9c38976215135392343c7925c4369a8d14e851ee94bd6a668a247a84da6a757b87d26d762147fa347ac547a8e2975392f27c98bfc988859ecd453aa74326a869ea56c5f44cba8d0fb819ce86a7a1c5ea8144c6c7a8a713cea3de46252a73dd2f25)
(k 6 9 0x1f73148d1524c77a2a91b9c77a362533148e4b0327220689a690f24c135025dc0e6210347aee468d07d5d9ee1c49c8e33307199a343bcc646cea435133bd02bb07791af597bdd12b5)))
(br 148
(k 7 10 0x7b48c4ba6253bfc389fe3fe36892d48789a9a6ff8da4a22e89d344d5437a89748ce31b9684b9c425dff253eaa481923495ea455237392527a7d548f54f41fc39eaa5f5ea7144a74ada467d5aa047a923738a72247a88dcc43fe36f544d344b8ff53c95521767d12ea90fa2adea895a9392732d23648e4b03236f51267a891124819ea718d90392bfd8a8d)
(k 7 10 0x8dc543d9013d513172023d484a248510ae79e85d1ce971cf153eaa4203178189893991c05ceb511b4496a25ca72368954889112b5053c6d12a9738538c54c5a25f0c5689ec969ce315ea4c4f58d8b531672898b8c518b1504ec8da2454a75497c5a89cbbd8a7b0fa5a88a82163731454c67962bfe828d))))))
(br 71
(br 141
(br 82
(k 6 9 0x40901829015fa244049d9981c60269176424a48c913154057e1da4050d3f9a43b52245a260ad1042a068b318ed38933698ff4047f8d38ec4c405158bafc80c14feb9)
(k 7 11 0x11a39dda7911a81aec2ad1225cbb21c1e5ff41468792241f51281079538c4a26ff5da36521cea711344aaddac517e4f9ce7a840a0b031dae74884a58a09d899048776b9c5f90e82c0cf544ad4998c629cfe1231fe069d6983aa9c3ac0449cd389c560a1dc0f2450daab2d52e2274d4147f4eb9ddab9))
(k 6 11 0x3b43cbd49987995b9d032ae3fdea81aec01ee96e7949da7953839da65d9e556c50fa4e89497e973d46287f3152ee740ad429e0627c3fd133baac2adce910fe43c7f73a75dab9))
(br 98
(k 5 7 0x9294eab2760b69d2faa4a083b94eff205568d2263c84fc4d122454e17c28a2552ed)
(br 92
(k 6 10 0x8929c17e3c9cea934cbe3da740d3138a9ef0507545d064591734d4e414fb06989bfe2a43c3fc9c43e624c686ff415eea5)
(br 84
(br 118
(k 7 10 0x5845050e55d5d3b1eeb09c4528abab9577ba1e4d4e3190a58994148d0e10e7f4ccc0c3e770d115ab8a726ce71fe63b88ff3dcb4aaf4ba691343cf79db448694d378458b66f559197b82ad719ec4cba464a6c3cf289)
(k 7 11 0x8687fafd13b4a9417f257f90d39cb4bd61e21f6989c7497889898892067aa722e3fcae1f68e17f5b3387abfe662ceae0ff978ff898675fa95120ce8d0877ac754e39c8ec4c295ce3ee2ebf3fc5422486998f5227575fc52d3c99afcfe14b31031cc6ae7f14e4489dcc4ff81878d10923fbd455c9427af508b52a269a1248955cc5fef7))
(k 6 8 0x1ee8d10fabbb476acc998f77687bbb476c6492414f707d26c9e4ee32ed3488991382c54f722a7bafd12a5))))))))

set_option maxHeartbeats 0 in
theorem group29 : ClosedState 218 (0x400040902000000000000000000000000, 0x200000000000000000001001113f0a1010000000000000000000000) :=
(br 76
(br 93
(k 7 12 0x1032ad0112f3fe36546023ec5590b1b908ff0b4aa32d51a432f2d2216431bada24428f2419560fead6992f46c2ac8d5191b3fca48dc85124f51b47d1d1a7210d249ca4db3f10a8183ea8c859a87f3f52640cab7fa5c949ee818b72f8930b24dc0d1e24d037f90110d3fd6e932165e12e2fa5ea30f2ad1fe81ade3f23)
(br 75
(k 7 10 0x10d10afd2266d07fcbd2729127ad890d6d12538639c5261dc936a87f1123f9de3701049a2cfb5c9aa7e85ca143ba1b3b0a53f94f2d40e36f71ce909ee4ac7b6a8a734d3506d4354ea58d83dd669310a1ec5f49a9dfb1f)
(br 129
(k 6 9 0x79236d324659859a454e2251a3f51b69c7c569198dbdc46859a352246da70b051c8d1a28c29d1a9110b3fb4e3729)
(br 66
(k 5 8 0x5bb4c34d270b3dc2cd063c869a9e3e106a548e162cc7920dee7524289)
(br 57
(k 5 8 0xb31fc8911b1e5671f11b8091b48dee3dc44c2e921fc898f9dc23ea78db9c15a5bb4e7e2de4693)
(k 7 10 0x29c498934a4dac7055cbcee8f91f498e753a8c3b9ce4b47739c1570b3b9cf1b4485f49a2c46e027b83fc6c8dc2c45bdcee29dce12351cbc45bdc6a87747e3611677858777b9d4a7a593c09ef75993d2ad4a20323126a5101919e5a61fc368fe771fa93638ab25e2acee499ce3de9aa50ea13e3e87acd1727))))))
(br 86
(br 93
(br 60
(k 7 9 0x4bc3dc34cf6626d06139890bfeca465ee16e9522c619e890a268da15da7b11e9d9164ec8b2e92f4dc9dc6dda11f3746cd55b86d26e7f485ff15081a3c4797c4a91e7baf9432875925b21368a30f68d1fe50cda9b1fe81a3e9323)
(k 7 10 0x24c570ee49ca48515f104f68d10a212410835f5251a2526d0c709e5b469ee7e0be3dd7c4a9b47ba5e8dd26466111e1a7230a315498af994614a90ab91364bd265951e11ed39f869a4c8f26e4613635b4c479bd0a2b2919feab1492366d3b86d47b4d2a5251a69))
(br 73
(k 7 12 0xb31cc1245ccecde464b346bdc1ec6d6a9fb031da40e52277438a91310b4373840e533b0e74946a8c2e5299791585889d7c849b64e22b2b3f6061ff1323284d251a24e95cbdce8b0e62474924e86c65da4344f612ff10a0e64d3d94a91a06b98f92385848dff4b49c1b4369869693cbe52172116b912b297786d7fd0c36cbe2ad3)
(br 63
(k 7 11 0x215031ee0f2f79f9b43c98e1cc34a15da0d2851ab037b9ec40cf24f8a4935131e522b308fb4c5ca1445c9e8648549282a4ae449caea4c644fa4e81ca636a51225281ddfe5d17210ab969a94a4a527f94621eff699a686244b7a765b8879ec8b7f9e41ed226f6a89b97d130d24d63229e53c64528d2b9a08a52766994dd4949b4488611a5a614a6114a911a4de3cd263715)
(br 83
(k 6 10 0xb92628a9e41e48d63887235462952231c4391aa322a52a44b71f22a22a796988dc5546e711e469462dc6d29523030591e41e58e7b46834cb7989e498c64a20598d8d7192e54a85)
(br 123
(k 6 8 0x215166f2764ec3dd0e927911f4c67623e9b42d276a8b91b42350b49979ac1ecde46d8e1e437a153e26c8d10377848d0e32484f3151fa2151a81cc51661)
(k 7 10 0x4a50b13e4d9171f045c7e52411365591e2168f4292f6388fcc487c5517490fd17294cbca089194dd48207747e963fd0afd04fa951622c9e42cbe926b24e6989f9ecb37e847ede4ed1f8ab4c0b98f87942d262b0f08b52c9e86465291154891f4591942cec3ca3294b9e3657))))))
(br 82
(br 141
(k 7 11 0x9f4648aae4206752c8ed4548d39cc28b08fa063b4ae711265214e5d0e7769c632910fea683fe0285d24ee232ed292897391929d0b81a3c8a839e931540d1212417f1524cdc5cc842fe0623d2e713fa8c7b883768f71fcb4a9d7242ced1ee85ae41bca32fcae4350689908309f43fc2c9e85720c9e51bb42460610483abbdc2b8e741a9e32224ff0bf34d131f29eaea767f89b34d123fd4f1529e8fc2e9285)
(k 7 10 0x639734b454852461ea2b013dc44d8e434428e2c78c838a5c851a63bd0b155c8d322a49172899ee7194a4c34d7234c49948ef2bed38a88f2e54942a2424f0d8c88f924699467111f69849459472f948952168510aa31da3eac21d69a42a2d72b7))
(br 74
(br 91
(k 6 9 0x8aa9c0ba6d53c0c3d9fc1fe1248d153c8988f28f53b4c1db1b8aa2c29ced8d9aa29cd58488540c3fc550114d8abb5723547194a8c848a311c51c8cf2bb)
(br 81
(k 7 12 0x46aecb9424538ee40daa8da2411b9fa6f035da02404bb5915f1a4e73edde214959cf156991a15181a268d172ef6a82ecd3510f234cf5fa9321e13f98ae62609798ae63e292c70e32922a4c5fab99789e8891f75990a526d8dbb45c9a65351a388879a7018d8398da891e49b23a55bbdab23)
(k 6 9 0x524fb3b9ceab1fe73a9c112849454e85076a3e621311e5daab0733ca9cf62ecf70852acf25cbb52efd0974f891cec91c2c2e8fb12d97c2e46bb5595924c4991f7fc24244978f92642a254ed5)))
(br 66
(k 6 10 0x8ab54599120899e88386c6cea2ec225766f09e976aa9c2d8f2b28792f87925d656a92325dee46cd51a498bdd121e43c9ec890f257d2ed50f24b912699e89892f237493e9a62aa3)
(br 62
(k 7 12 0x3b446cfe49b543b9ce1ddaa0eeed7eaac5b87712e45a4daa1da47daa977ea7c39c7ec7ca243cf747cd23b41c65e6aca67e06924cbc5bb562a4ec4b3b4505da7b8d594cfc6ac8c1a65e1272fb0877a4dab15af834a4ced0ef5da0644c7ea6a76c7d2f5b12925e5f499da4a4bb1264bbb4f63bcd344cfc24ce247dab230fe8d83f9de930feb76ac569224644c7c91aec2483c8feb76ac563aa3)
(k 5 8 0x23f310ef57e632d14e5197413e9340c7b2ea44459aa39c59881974e753adc18c7b2eb552275)))))))

set_option maxHeartbeats 0 in
theorem group30 : ClosedState 218 (0x40d02000000000000000000000000, 0x200000000000000000001041113f0a1010000000000000000000000) :=
(br 129
(br 75
(k 7 13 0x9b49c45692a911553cbbafe9226cdb3b12651c938084a9363dd2c8ccf63e153157b836a745ca8d775f0892ed467ba6417f1f84a1a47e2a1669b1eea992bfc4653a2554626ca94ae2a43d1948cbf94c529ec5d8992a52644a8e3f1d051c35239f93f4dd7e2fe3e2767f8787b2ec5990d52a349186952a6c51a3e28cf791a1ea9af852d7c29a9186bdc2ed1b1f91e959389307f52afc295365d91f49a8e3329)
(br 95
(k 7 10 0x409271548c9ba2448c4a6128ea2546951794de7626cb7a689b47e3a22a7f2262e1fca8a2652234ff4ed1721a46ca522a51198b92645c45d29848949ac5f8cc8d1a425150ce49c8c8c8de1c47949c741fcde5ad5749ca56611a890ff1547428e768e9239487f8bc654a9d)
(br 70
(k 6 10 0x51889a6a7e4354b292022030d94c3c9494a0fe872272959c642de3e27632808a94a82551ebb2132908f2ca130108f499124653b4b20217e764c877d345dcdc52a765359519ef23)
(k 7 11 0x1670b1669d1462cd3b4116e59c040febb569014542262b1d14d265df230fe918ef1fd265bca54617c49c54895485bc5427451cb743926a98ac7480901ac88aa8c49a025da6e7a7bc8cf227444d224e89154c544993a3dd22a503fa1ea98ac748085b126919e95f7bc8cdefb))))
(br 125
(br 73
(br 81
(k 6 10 0x874342333f9dc4c5c93f8981f52e87266332f101849199d9194cc8ca594f0f32f5dc744ae967b90d11a54c667f292464ad0e52cf74fe5255cf74fe7715)
(k 7 11 0x44cbf1b45fa9422552731155690143494c554a253152b53a44c1c54a98c341e69241c5552f72764ecfa127a5cec93ca4f75289d9e48754a5c2335705bd5e5e27a9836ab444a2aa93b82246525e5e46515aba1c369e484a565607fa091a96c34a4c24548ff1512f43c667ebb))
(br 150
(k 7 11 0x9f14b77a8c26a9446c91a3aa3ada8ea927a4ee267f21e6390f31cff0b0a35b88742d5627ea31a57212ac725ca19de8ca8c18f199d9152333f949fd4a20c4569294a244551d51a1e6b12e4ee2a4ee7e7f54bb4519522a4a587851ae44baa5fa14b298689f0899c92712e4d94a944a522ad0a594885a48874a53b41aa62af7043a15464546d569234548aa3a895484bbf45b8b71d4a844a1532bb)
(br 157
(k 7 11 0x3dc7baa48595a52b1c297013dd1535912a323243e0228e2a43d157ba5c8ba4e42c9749e3249d3f50e5212f3526cc727e8ba8e2a7f14a5491529486a2aa97b87b6387bc8c8ccbd2e2333f297010a989bdc22672489135683ca247f54c55467721627254bb4f7868a918e4b90f518fea542e3203f946d2a08a32747f8ca9451ae47b9463faa62a85)
(k 7 12 0x1da85aacb71565baec31e4685a644ba944751291891c6493a7f13769ee1767bc8ca58588e9da7511242d0e5d8aaa4899ee2a5da85821d021fca510ea928ce45c95f21d53418a90b8488305f54820d76519447b4e90b2167f52d7c85a6632262bb44d0b051a3a170913d918a9295da29617190ed1e4d211248d06a928923a0c569285))))
(br 135
(br 143
(k 6 9 0x2a49fa62870b394c4c4a53143bdc4667e1ef3f9486b91a8c4ec4691329518a321d3abf2828e91d8a901598a0a8e46791ee8e92b2027ecedda4064697)
(br 66
(k 6 8 0x454465faed11b98a2a90bdc908ed8cc2c42dfa42dda11685d7c85a1c997bcb42963213321778ed13d539db194c5fa4345cc8491cc5ef3b)
(k 7 10 0x294f7156c70b721dda7baa47b901b490159a6205f41a947baa62a8b08ac04d644a8c28ca92c8a52a4bf14a59a366a7f0fe1fc468fea52a5ee971fa15252c2dda25c5188da0d524bca5317b852c64286ab91bbc998a953a16fd246436ba2b42868b41a962a29ca54bbdcb72d)))
(br 123
(k 7 10 0x24e5b52cbc97c548f9412261a29f3b4a5438ac6c2949d2a4bb28e52244a32ee0223f0113628d53154bc8c2162610b134553a247273f47ea8d724347123e5118c869278a84bc051591cec11b3b89851cee1a26f3b8aca54abf)
(br 133
(k 6 9 0x46c288dabb21a779dac709d17cef8a824d3aed598ed10a7f1db1b5285118e80acc949012ea36266ef6387f31e26a546c643b4b32943bd8e23d015dc8cee1dc8f3f43c94e4751544bbe5aab)
(k 7 11 0x1471f08b46d2d7e2721bd768d918a314a77045a757e2951a938cc047688b09576cb57e3b44e8f731013a85999268b97ace32fd2620a389bb5561472380bbc3b484c7d8e0ea932271f5d8bb152930754f6be0549d697094ac7d2e2745ba4c9722a2aa891d692101aaa24758fc6d7eff))))))

set_option maxHeartbeats 0 in
theorem group31 : ClosedState 218 (0x40902000000000000000000000000, 0x200000000000000000001041113f4a1010000000000000000000000) :=
(br 76
(br 115
(br 128
(k 7 10 0x2332f0a34b893ab72f2dd6611f51ce4489472591ca48f89cddd4a49499cbd6612287c9443d2f2f047cfb393593aa391d049791f4948b9de235433be3ea3a59212dc8f91a5bce5a629628e724f1ccab16e0a554cbe268b999252de074d)
(br 127
(k 6 11 0x4a44e62643e5f0d2068fa26978c58d847a75a65148dccd0f1fd5214b97a7499a4d1613c52ca5d058a52e3e794bc7418b2f8791652da6314a715669a763623ed32364bd2555b152f21)
(k 7 10 0x14628e7e486364cd1d0d34e98b4187bd45193f49c40a471b4e83fc6c9762beca0891a751b948c504ee7ea39c887c4c26cfea392ca61a1de9d27ea70a73169ab71664e83dcfcb325d4e0f6972dd8b2511e29cc59fc6e3b03)))
(br 127
(br 75
(k 7 10 0x4843bd2487c0c4f8bb9ca471f2065a5238f8852026288da469d5dbd43e8ef1f9093c4e9fa47e024f50f9083d637010a733c869a1a6bb090d6ec20c50324c77a5b151f8e9e47a90f1222ce1f0148646f7)
(br 105
(k 7 10 0x859b53d2748587f1b52b2909cd34f6fd07ac6c89a693d2dc0da797ac6e4701296948b908daedeaab06d1fd773f3d8f524c46e7b415290b505392969ec0c2a58a7712f3592a2dcf29391c744067248c8939833ce4bb4743ca3b494984ec8cb708da7672a50511e636bb7a89cab4892963f21)
(k 7 10 0xf50753c99c4ac0c2f9522a602f731c7aa66638b736aec3a98a31e46484672a48593a44a2c4491727b2591aedeaab25e48cf20f321476ae2ae3cc850a7a98e4f42a6023150b491294e82dca2558f3215dbd636fb083a089aacdfa1419e93a3cc86ae2cc5987e73214428a5b4a2c11b0b4fe3a80aa5ea2473d4747ea36070f)))
(br 142
(k 7 11 0x1231569762bec06563a32970f685b4dfa3bca51a6519774d24f230fe2e45f97a5df6930bb0958d976ab09552b4e1622e17d8aaba8cd307ea5c51d352362c6c25e9a91aedf647c8f8c48fa1642d21504632387bd49181889d91c3cf213ab33ec92c3c27552565762ed1f13a3151c8d1a29cbb0f2b74a45c9ec8da944a91fa583c9b50f9ec8da652c8744ca7a7e87a8c4657648e4a21d13172a37ec7d2f03)
(br 133
(br 145
(k 6 12 0xa93b9eb1b0fa26e8da153a7d848a14f546bdc4e9230304ce9ef5278f595a06bb0ee4fa3e16e8ca3e0613a8f4cc92a02949b5ead309abd636496530f0e65da3e1d4ee3ecef42926c7)
(k 7 10 0x3d243352027a9f669d34116f503fbd52ad3a6c6c26e857ba0626a49bdd0608b31e5e773f48dbd5563d49792c21deb350f53aadc5b8929fa85116f59adde1eb30ef0ef1b12d97bde322a4853d47a90a404f58ddde1e0893bd1677096a6687cbd16f5558934650311b5067a94bd5a6a5))
(k 7 12 0x879a65d8a53f9191fcd33b891b4e3e34d27010ab698d343c1733b1571369d34f6fd27e698fe34c7f0a5519a677809232464488942aee5a294731291e67ea31123c88996aec949de294fed349bec3f4bb559290549948d94a8c46e424a4da44aedf650491c061ef5176948fd4069a2034d43cf21ec892728d91f0dabb92c8d1a24b193f5a703)))))
(br 82
(br 141
(br 123
(k 5 8 0x24e8cca51aad0a0afe2a90a161f7412352d7694711f769d63285)
(br 128
(k 5 7 0x14d10b969dca189585bd45fc0c87887a54bf5488d2fd22b708d818ab21f3b47ddaa3)
(br 133
(k 5 6 0x69956a4bd447c2154f1976c84908d325234a3dea95)
(k 7 11 0xbf42894df54611e51b9d3a29a8bb9cff1522a8f88e8bf13a3fa8e53157d8a489553ccd1f87bd44e45197f410fe0fed3a0c5c174fba0c762a8f869c5e530326a0e2bf94899afca78e87390a9d21e73a9e423d53926a9493d17f492072928da444a9240c4eafe53550a74a899b4c9b23d7f418abfc2543f956a3738950852b94d3fa8e5a13990b9c9089506d4aca52169c7dfeed))))
(br 91
(k 7 14 0x2e4f5535398bbec35a867d8e73ee42ff1a6a7013928a3a8b73ccc95c3c4281ad174b8fb4dfe43c9690d1ad0ad3087cee1a5ca8df6ed266879331f70f4890f05d5353973ccd164cced09c9ac7f9db9d470111a3ee4e2e454a54175172f8788f90a7a9d4548750ed459ae5e47cf54a8458fe6990d348f90a27a7f7ace5a70b0e78097e17ea921b293f94e2528ea2ad328c8ba02bf29e7303)
(br 86
(k 7 10 0x45451ca5264552123294dd5dafb03f9174144e2aff076a531946bdc4a5f6252d37f8ff53834e52ff149465a70b08551bedda2524a6328d7bcbc5592a31c2548b4980f4d71542b4dfe252a311951bb4465da1733b8a93b949fdf6455414a60621a8ca35ef39)
(br 156
(k 7 11 0x2261eb378abec5f89311a9da59154d91957c9713a8d8fc0c8a89dc55199f8a4ced0a91869c3442c665e12f152770d7bbb4455f64649bc56061b45112f89aac464d64cd0244a5e8f8ff3b80b9c39c9697c5ccee2a27426d294ea3f1d14b9b9cf15818bf26ee72ac27436a36060da38d45cf4b3ec55a4636cee0317)
(k 6 10 0x9d87bd47a952296938e8a921e1c6334b14d4ed2143e1a8576beca68973894b1443bcec448d6ab738fb1b439c5ba59199d9152a557338bc04f7)))))
(br 118
(br 126
(br 75
(k 7 10 0x24e2e65e27e4eae6771904fa5e5f96c6c0a92e69a9dcb636f7236ff236348b342a3e3dc3d9464049ec649b1f1a459a16770f1723483faa4ee3fd261734d09d3d92da6d963e21eff51c96cedee2a4b91f68d956a32153f13)
(k 7 12 0x2429ca8ca70eeab1a6042a75f67bd4e32146952b41f669a14f28ca762614d69c7d3b4b63613a428b951c4c4ed4652cf25cc6cdb3112f8c85f89d69dec5fbde264ed2d8d8d32fe3e0fb2acf25cc6c1e52a4e8bb5cc4e9a09187a1ca722631cb9438d3232fb43e76a32329c92629d0a9d0eeab9f9ec2372f418b910a9d236265591307f9ee8b89aa57e11aa917f1f15255c4ecbc275073b8ca161eb3))
(br 86
(br 135
(k 6 11 0x10b2f2ad3b0f7978f7a5ca41ed0b08528d7caba4a1a25f49908a946e5323034d7e928f9ce282852ac45cec9d9ee860f33b39e5f1521a18e8dc2e3247e5273956b3)
(br 125
(k 6 7 0x146e728615e72934eca89215b85cce67624c51b9c90adc31cdf3b28c545b8b9315294984bea2a373869aa30d049ce67f19456767b)
(k 7 12 0x928818ca1af72521265f125349ec8d8f646d498a98c5251e22a8529a7745890c5526512922367b8fca5a621a8ab4c8a84bca218cf31599a2c9c94d8aa531b7391307969916e755bfc17679a4851079288d349093978ff3b6991b31cab5993917663a1a870be0ef4924ca2d314f3caae470b)))
(br 81
(br 125
(k 7 10 0x5350f2324ee2a4550a1531518e5cc66473905dec29cca4ab0c5a7d365a4a55723c3fcfdcf1b18a4e9525244a6274d16873a74b92a41f55243b081de7673c341c52e98c66960a9a285dc650f27572875366a16e7388cb14a99dc350b2f)
(k 6 10 0x898e744d1b13973a268dd351223e9dc3c8f896d347197c4d2e1cf4d46c999de47e1f251cf3991c048688dc4d191722e62b234b88cc8d0d13b4a64686896cee27255f891dad2f46e1ef7))
(k 7 11 0x9b4653b1a673885d5ce73a8f79da9c9dacc59a2a5353b9c82cd237bdc53b8caa41cf238088aa1f49266e77f896aec2e5214ac561629c7d8ab85cb41fc97539722e5f6e78da3c29c7b4883693e915c93f11f39e373110f4da36698d3858bb27df7154a8fb2928d9724e5fe791722da517fa5443487ae616116e77fcbc1e451459f6bf008e755fbfd0b99a360e73a86b42a2c2fce68d87acd52b7))))
(br 142
(br 70
(br 81
(k 7 9 0x13f23e1129d47c44b161ef509754887c7d3afd0f54094d4e454b4d2622e45ea25be52935d84ed27390939ca243c9134d26e8dc8d8afb21227e7116138c26522047346d1214e5f25c538e68da2552113390594b8bf46d123123e4251e79628e743c39d0f9f9ec17cb21fb0f2fcf3311f64edce3ee36892b24cd1f5fc8d3b03)
(k 7 10 0x314739ea1e41be969d0f69781a9c12f093884ebd5033caec5d90953853b9c3cbd5036287acbc81aed3b1b03aa3c7b5391f84823e622330359ccd0b0bb4b90f465661670f464f71f4e89321e5fbfc9754bf43c9161c4791ed76628185fe952067fa9c4ce1723097a970f40d4e4354b85acd52b7))
(br 64
(k 7 10 0x2365b86d7e88a9133903ed765b819ce6d51ae43d5034b8f539e361ec3d91e977e8a713e7f2ed6e3ec919f70320729049c55f648e0640c3ecf51e996537d1fa7d84f4f27b0f25da5e0627303272fb8ad0546951a651632425195d95624ca8891bee73411039889b24aef3f61226cd33f43f9ceef9c9e439e06988ef24b0391c65469d)
(k 7 10 0xa72e47aa16791ce1e4bb7a8d31bcff1a6bb17e42cf2b981a74a08bb7d8a713ab93edce2ec2c9593ca747f8d33ca55ea2543f87fa0ae4315cea781c6c1a65d9e52a12aa6d042f691d052a24b41465265f21639d26b354adc24e123d49323d0b47cf24c6321ecb727f094a824cce53a3e43e16b31198f87333a5d52fd)))
(br 148
(br 70
(br 86
(k 6 8 0x103184a924b0d10d7f9ee126a928e465f11b40dce28cfb10f89bfcf7869033fc0ad26e7849ec81849a4686c2deeb3)
(k 7 10 0x2ac38c24bf073c3459538f512b035dc949294e3d91629d7622cbb4a9394949c86b24e4a9897c9c8879cd2f17eff92acd52b70ef5da72212ef8f862bee5a12f24cbb38bedea07162c6c31603390be922bf368f657cc591c96061130116e1cd2392c240e6899caa4929ea4261a27ea73da4643cf544a75cea3))
(k 7 10 0x1b44ac6c5c92ab71033692a47cf5233034e84e61a6d25450486c667e4e6463bd1b4e4779eb258aa75cea3156276fb08b9792a255694363eff07b4552a45e27036994f24b0d087206a386cfc5198a26c8728d3b2312fb2a6b1573ab439e1a217573d45cb9c5ca1a91c0d3a0a773a7434dea29d238192373a5440d72bf8d84fae436a542ce4a2ccfa26687cbc20d3385a1cbf86aa56e75))
(br 70
(br 160
(k 7 10 0x92c0d0d3d451c0440552404c592831547019ca363ed039897c6287da033b47c8fabf038c8c52069c89cb1647013c9ec4e4a986887bd51b0a99187559ade02236b32ec8dbddfaff0ab478a95b90d3155a11b4cd52b72b4be0ca2b28739adc9d2b5670b)
(k 7 10 0x9cb15010f562cc48c8f5849ec3d50151a2411b4ec244953a8f98b0f7a8b711254a8e02e723616ea9928b7808ab123a69566b24a8098abf8491316647d2e9d11f3d93ad3021552757bc3dfaff15a4e8b72b5524491b2dc7b9fa9d0877bab5670b))
(k 6 9 0x3fd0a534ba147193e8657eae43dd4e425417e8bf11246d398ab9d469d1ce91919424f64e4ef3dc5f1f7171a655bfc46df67fb9e2aad)))))))

set_option maxHeartbeats 0 in
theorem group32 : ClosedState 218 (0x100040802000010000000000000000000, 0x200000000000000000001001113f1a1010000000000000000000000) :=
(br 145
(br 94
(br 141
(k 7 11 0x7fa6c7b833a3d0f4383d1846d6389f1ee334ec85c3d2e8910e4f88ca5cd35c839a5d660b32793f0b418731ec8d10f90a0a7147a741cc832453e3d9213fd2ec522e1260a4869e26c7320dfe12427a316324f41d9e5ebb1764196a4b88321e40a5c9e12e90c2d0e1369f12eff7b95b13a590ee53ca641b1c5292243da641a6e0a7f)
(br 151
(k 6 12 0x10539c4e8b5275aafb42c1667385c3c1254e9527d8f76b4696af70f77d882c9c279670f85a5c21d12274894b89d3db1c8c919a98b1a0c20d6ad50a92d4ca2d53348633532787d16a551195a9c58ebb)
(k 7 11 0x26d6b0313647b4c7faec2d557699570d6b58190b9987b26e1e2970b639330ca38ad4c75da1c2d53687bdc4684ec3cc74183fc4c244ff053dc224739389b7b848cf6066b5a847c1dd7e1687c147dbdd2e25c90a0c44d214782fc4d064dad576d5)))
(br 106
(k 7 11 0x7f4ead4953dc5289b5d9e41b57b2466e0f6894ea8c28c9787825c9ea53f83e9e48d18e59a5e3e14659a3451a5e066909d31cbb41887a94b33c87928d2e9308da070d0d63f9128d5a847e1ab52ad8e3fc4be162d48663a3f051e4534da46bdd2e1565a92e2f16a4bc854677)
(br 84
(k 7 10 0x2aca539c7a94a3e936ff21a3e8a187fa6a56ce21f435367ab707d8189340e323fcab3b83e91b350fe35d35ea1eeff5994b1467bbfd2f2513d1945da4c519ee777f9ce0ca7a913294eeff9a8969eaab0f587c2c32aee9b2f04352c52a6e5a27e0653c1374996a7aff1663fd35ea4bd170792965a2347b8f7b3cb6520fe8da6bfcef1b)
(br 90
(br 59
(k 7 9 0x2ad293fc1451a7f8ffa1adc25e5a7b90d8190d1d4ac86ba59ee8d9486d9ac945c8973ddfe1c58e2dd414161b2f04d9a614aff969b44385f4a9ee8d9484fa9e97c2cff3de8221b4b4f44dd0d4f4ec42e5e7bd260b1b)
(k 7 12 0x9e937436b32529f1b136518a5cf49b929272ec449367f8dc5c0bb1fdff2d139b688fbfe5a8d0a5c952f4790659a768245c28e3692afa9d14a294db3d2172d9484e485cb64a97d04a593a2767a3fcb796ca446f51394be7a8689d10da5c94a5cbc2cdea9e9ec8687f2c92f6290d4aaec96a1a9ba088fa863fd1f5bce428d3d3a8a5a6cf546c9652e7))
(br 98
(k 6 11 0x13e9d1032065f4eadc3b93aab11e1ea9d2f92f1ea8c97e663d642090bd4a2b73faec87a3e1e4358be3da36064991b7a87d434ee1ed4b12646deabb7fa8c499ce3b97648487bd55697)
(k 7 11 0x51cb451a4d0307f4e87f639768305b9cc7f4e90306d3dce443d1f0f74b77995461fd76e707796aac4a87f146892e83fd1f9ca8cfa4153d23ec74e8732ed0325b1b36b4c24277828aa15469a8d265d87727cfe0ab2f0aabb1843b9fd4a2070b34c4f9fd3a4b469b9c81a5a43c2cda97))))))
(br 166
(br 115
(k 7 11 0x1131de548773fd1347d2f4b24214f2f5285ca94b78f8226432f45df6bb0938b8bb4ec4488b4bd2e3e89b4c3d5764588b898b91742a4ef398b92f44cbd5986d11f45d772f44ccc8ba4b030ef34d564ecf6628a53fd7a3fc49acc4da95530f)
(br 130
(k 5 9 0xff390a525e9f2107b2d47c20c9797a4c1de51aac8db4c971e9dc166777f9210979dc7d26d5)
(br 127
(k 7 12 0x3163631452aa4ef2d3d406d44aed723b8abaed2631c52aed7afb1522a5267a890a26832357b0f1722751b0bb2eaf512d3096c3c7921e2e52596c86160f32f485f61f70f89824e1efb049c3e5f13bf83bbec62c4cf60bd9e6820c590af5f72f35696282d317afb155409eb0f242899ee33cb4314ee7a9ec18a779697a7ad2e3697)
(br 139
(k 6 8 0xa51dcf5126244c72ed7a224a581bec5e845952831e54a2f45e9cd0344c3c5591f24d720cab95e89d46c43af512d3)
(br 133
(k 7 10 0xa908d2e8b9ac93d2e56e49c3c34e360e70f1561dda71b5c849a070f6aa24548933c8797d92d3d44598e7755a943b9ea26b1f27a9091fa5c94a5ab31b69827c77a5cbdf60b92ecbc5cd723d497470a1bf63e2e45cb1e5e930b93b9eaa59687e9ab571523c8bb2f2423f4a59fb2f43cd45cd6496a423ca961e97)
(k 6 7 0x14357e2653e36fb2065ac8996bac92d7a1fb4b0fda5bed270f0a5c345dc4d1b7d87ea4c44af61f2f))))))
(br 89
(br 115
(k 5 8 0x8fc9ca5c3c56d1687c4c8784ec4d1f16eff2268fd6d17331fa92a1f03)
(br 130
(k 6 10 0x97499fed503b97a4fc9d0f0ee49b1e1617b2789cbc4e9aa23e7fa2c9125c7fa24ee5645aa94a1bfd7b1b)
(br 127
(k 5 8 0x3d43d682b515218f2f1412f5071b5a85ac2c3a8a9c2c6d2f2d22612f2f858f52f6370f)
(k 7 11 0x1ccbd12f9a92f49ae44a65e8d82caa51a2f52e1cd1f2344898e4863e97bbc643d4773bd52ab05d8d91bad9de2829a974a58f8c70b99acb435974a5236f505d398a54eaf65eb51ea2e4d24989d294935ec3c47c8fad606779190bd5a90331e32ef85811342eb7355ead44b893639330934e97b0b1274598f13c2c665e25c2766a529a49aa7a44af44ba4e1ed5))))
(br 173
(br 75
(br 127
(k 5 7 0x44c628bd17afb85c84d51f617a6991e172515220a778f9255e9eb1b)
(k 7 11 0x14f51bec8d92724a93c245ec6df72f16a9394b49d038692f8984bca340927295063ee72266a817b3590bec939277dc4e5e11659eeebd05ecbe4ea58dc1453d1f9a8ce13e8fb1e8614a969dd030895a94abd4784857b4716a819eb5911fa3a96362d4a916aa516a890ab7d96a96b145c94a6916a8dbd44b5525ca4c2e94a49844cb68e4945aa5a82c9c42512c79aaf65f0b))
(br 82
(k 7 14 0x45c690a36a9dc3f8895da0c46e2e1744791711f0ba591b20717a0bf49da0647d03a5851c7d03526830d28247d2f94cb4ee4844191f2f46c97a370b1168dbfd7a282ff7aad42fa5a18e506370b4ec6392f8dcb4ee42deaab16e20c930bb41af423e1651890aadee639de5e1494b56a771364788b1fcbb41af6370511f9c89e94199c5d1f7e889a3f3311f9c89354a8c49d335062e8faee5ee7)
(k 7 12 0x2167f8ff82c6c849057390b7acbc44e0a099a8dceef42c31e5b350bb9ac165e4b48fc1636b91de1c48b9fe8d5d8c74f9173d43590f095a87b85d6993d7dbfc48445a7c7fac87dd0c24b4dff058daf40ff3691a772f45ecdd6a40cbd27427d7ac717a49aec86a5e8ba8df6236ff24e0ad5)))
(br 141
(k 6 9 0x3bcf48ca063bbf447e332f0f52f61f171062d497909191ddaa0ee79256521e503acc2c43d7a18e42c5a8a955d0ecf290713bd065aff08985a3225c96ad4ee2728f07f5da0c2747f8ca5d7b05)
(k 7 12 0x2f616b539c282e7998ff1fe73ccd524647a9cf1715313a5a8c6aa0af717a26cab1e69609b5ead4ab9cb1c19e5e42dea50485cb4f555893090a0e5ebd7d8bd8291747dcebb1ee1fb210bd909ab197d8ff4bcfd8987da5afd27a1de9663cbe169725a549ea498830c6fb1ed7a2ac7906b99b9c3cc2dfa2329712f1f12e936ac3c5a8949e6167391739e721dc7925dab03))))))

set_option maxHeartbeats 0 in
theorem group33 : ClosedState 218 (0x100040802000000000000000000000000, 0x200000000000000000001001113f1a1010010000000000000000000) :=
(br 106
(br 68
(br 129
(br 145
(k 7 9 0x7d97a9f2941fc3f9ee8d52aec16d3e2cc9b13ef75ea5c4b88faec4553ea5468b311ebb3c835acc9d94a9b5fa7477ad65745653b3d3c9ee096970ea9b5fad49db1e4ee6e425170598c85a9fc8a8f68d9a835afd373b4e809b15468814dafc3c84fc547b46a969aa3)
(k 7 10 0xb92f43d922a51f647d779a8599bc7ba96beb513614b5b9389d9171347e6abf27a12e5facd7b1929a26b3b5996b11b4d52c3c4e92e0fc8f09d9e9e44d93546d2e875a8b5094d76aeb31699ea9aa587c2c5184d9468dad68e13f132fc1769d4696a8f08d4e96aa39a85a97f6d17f1b07b46d354b17))
(br 94
(br 135
(k 6 9 0x611cd230fe37acc20a832366244e122268363a9c0e68d4e8ef2667b91e63488ef06f4898d8e0de4798d16ab105466361ee3dd4e637d88b1029a98e764149aa1e1697)
(br 75
(k 6 8 0x2ec82a6ca1c6c48e2a1d63618c9dc144fafe4efb2724bc4fc8e2a26c4dc8e3e09f91c9c4ee0a91a53438dbdc4666a4251b438b324e0b0b)
(br 93
(k 5 8 0x1053dc37a1c4385f3fd0611e43c5d1a20a8b37a74236ff2632f7da0aa70633782e98c8d9791eab)
(k 7 11 0xbf17e2fce7270b3339052fcff1b11a34bdc2adee17e9f1eeab2886f1cc52c93ca64618e2af71672473b9ea531b82a444d8ab1664d9fe4e0f637acc872ac9b8d9277bad424e9f7d87b0c28724e9b5a91945d0b48c42e6e9189d1ce332f55b1c4d5ee44cf75a91746cf71565aa5e8b8b59ac4d7e42c4ec56325649313998a2a6f42cf709fa58ff4d89ca5f1537c6e0a8b))))
(br 143
(k 7 11 0x41482a9cbb23620ab3858f729c87accba9721e4d5195f887cd5194ba8c488bf2354646576a517627d4642c63aed2e27cb345d7e07f598f22cd1b29878ef1668ac3e321df154a51982a743d85f9ecbb528bb4d8bb518c713685acc28dda634b8778ef98a1c3dacc5da94939175da6c8b9dea32369898e59a5cb61fcbb17e46cbb7ba5c5da8ceeb5)
(k 7 10 0xfe42d5d87a5c1b50f4baac4ce3243e6aa307f5d85551893a527694522a51662ceae8a88797d560ed87acd2e43c59d5c915fa74146463d9461d5052448da46f742d2e1572310ba790b3ee5ebb5288c9df2310c8ccd4518c246576a503fa957642cf74bad6767704315e0a17ea33ec459670f8c8fb27679778b38591343c519221473b18f0f3c8fd4a93))))
(br 92
(br 75
(k 7 11 0x7f21f5f1774b21f351fa21a16770f721f570b387cec2ce0b0baf8465f73b48d0f1670b41a4c7d885c66427b91942c85a367f3e8ab48af416c5a97f1b48dee535232423cace1e2cc3b9665d85c7c1e6ae478f6246bb1232e90b86852ca5fa7f208bb216848659a9fcdb03)
(k 7 11 0xa514a8b29e9783dcca8b8797ea30ab295ee295762d43fafcda0b27f2ecf7419dc5f97648dee123051667d9e4bf9393324499a8c52aeeae28caf8a37d933879e48313351afe769322a3dd7e538f71ee5b46ca55a97615c77c3c43ad4295260f6fd4a922bf51c7c409051fabf08f3a8f735aad22bd146574fd12351c3cf227b2311ea31171ed161239a9fd1ea55a85a835cdd47230b61fe6e5aa957f03))
(k 7 11 0xbf17e2fcd31f24c9190f0bf28c8d155bc0c23c4a4fa9f818ee0f73b87ba6e07233d85fc0d094bad44ecee24f3b4982369a9dc8e06234254a2206bf1c51b49348974544ed2638afc76a7a953c84d6a6bf10f45c5b5fc7c93887afce2932960fda0afcb53089312b3b4b9dc2ca7a4f52a234b72542de9a7e9c57f0394a941473de4e81c8d364b813d2591a34974253e216289369d073939ac1ac97949f556bd)))
(br 84
(br 91
(br 82
(k 7 9 0x919dcf50b98ca2e246ff8d8b508ca2ceae7baa8c458957d83feb68b5a88b10d7ea9a957391b53443d2a3d4d6fd41cf44643ab9e661d4919cf33518673fcfb8d873a2c951173592a835d91905d45c2c96883275ea6b87cbc47c87bb44ec5c6b9d84a8d6a31179c9fdf60ce419d4b0c5e36bf)
(k 7 11 0x8b87d8fb8d9d65222f3b3ec4a5ff1b468ff39c97a362a10d5197e9ec94256168dd345f91b2fe52810773d52a46c6b5fa5e8d9197c0f33b7397e11b399193d61f2f081ca51646dfebf469191297fafc7f17e85886cbd3d9dc3c2332f46c6ddab3))
(br 81
(br 118
(k 7 10 0x4edcf1f099b9e3e17f3389cbc7dc6c558e743c4b6971b3ad347d87ec3e764be262322dc7c7f9de36972322e439e9b333f6264b499a772909316cbe1e2e239c87afe9b3321f3b8f90f10f2ae662d4ab2bcb489a1f1f8da9417f4b2ee9a4b50f09b87a5e4a2ad091297fc7e722247752c9b4ee3723)
(br 82
(br 139
(k 6 9 0x434a0adb1b0a5c0d7e73a1efd0559f67217e573d636204ab7edd438a3617e8d4367256dfa3d65211b39296506b6fd9a88d39c879ce225eaab1564d9122448113940a34d626d1b3fafe9b33)
(k 7 10 0x16153575094c4eaea5a1f4911a4a56a1026b5f82ea9b2d3d5573323e8989b9193325b1348d564d65339115b08713195627238cb65223e5d156292972ae872d2369b1b1fa2e67644d0f559494ccfd2665da727ecec999fa5daae82139a095ca59769cbfc22676b921e89aae9ae7))
(k 7 10 0x43486bfc968ffa6a4b231ce7f80f5a6ff8da2421efda488d8fa9f7fa5c3e92e07fcccfa1fe21d3d73cce5e891fe979aa04918412fc94bd5fe1fea72523d5ff494b88ad8445e674d0ab45dff391331ff1ba6873ab656e47339cca5128d)))
(br 51
(k 7 11 0x43c97813687beca4bd25e43e9b35858fb42c97c4c53a9e2f47797c6dda9716a24dce227331ce49c3c978ef1b76acc8d86924c2e5266b2fe1e12637cb4a4cbe2617e97c6426cab3cc3dce1f74f116505565986b41cbc978418ab4d9e4559ae7b0f8584d9262acd73d0935c87a9ad072f44e2ea5)
(k 6 9 0x20440c8b7390f1295056b1b76acc858a0ca443b9d021092e8d29d08397a044663e96c6dda9712a7b97e4a494c648b92f3dcfb414e92925f418684f92f2f4090f12aed0bf94c5e36a5))))
(br 92
(br 91
(k 7 11 0x34c9f28c9890328e460e739d343989ea75312ce07253aca487a363ec9d2367b98966ed22a3d96645445a7ca33e8a34a90f12f87d7c45523afd5ca1a36456c2a688d9cd272ec7ce74ec143ecbf47ce717f033f8fb39c9cc5473c0d4614f3cc3c2d9393bc1516a5)
(br 81
(br 130
(k 4 6 0x1214546311f91bbc73ce49a8e78c9a657)
(br 118
(k 7 9 0x8cbeca6a4a277199cc8c5d9fb130fb7ea3248cb52ac9762a771b097a46730da979694b738fd2964bd34a6a2e770f0e646c52d84fd4e56a4cc3b93377d2dce2773946499bf57e2274b10f62c6c62ced2f1f)
(k 7 9 0x4cc8fa066d23eff27247d2e0657e9b66249436ce646e705ab4e1a3e89ccd4ef34cda08f9b52ee77e8a598a4b6374d0e63166223262c0e47253aca4969393f8ab779192768fa06fd1fa3ba3e3f6066d07edce1e2fe3e3f607338b87711799d2d1922e22f6f47e768cce44ce9a9a86d29b338b835a549d23e7f9dbf5cea5)))
(br 126
(br 82
(k 7 10 0xfb46c0a737cb65f130979684b9e6770f23225e1ee70bd418bd4587949c5c465f616b471772f8997b2d61e0774bcec4667703738b523e7388b49a06798b9ec89a1e116bd40e2e17a81c3cb512eb0a7b2d85881ad481a5c7d9fdce8f)
(k 7 10 0x4b99c25dce7b02ad2ee73687b3288fb9c4bcc56b3509755835aacb34890b08f4b9193db9d3abd14e4e8be275661e44ed4d87bec87c6c9789acbe5a1270f9dc4d2e44c8d94d2f62644c34cb61697478ef236fb0c21568b939762fc4653b2f47d2f1314b398a797a7626b134ed661742ea5c73a6c3cf6ed))
(k 7 11 0x4bb9c4bc0c25c879a675738970952fcd34ea627581ca47d97e42e5a25dceed12e25d563fd2325cfa4ccd327d224649097e7f1fe85b4d3abd18e55863c2d4a41455bb442cfe99a94ee1d485a960617e9f1f65352ea70415128b5592e631561ff2144d2ec50c59092248c37c14ff4eb4c528a58c87b6982ebfd134152e5f9fd7b1b))))
(br 68
(br 81
(k 7 11 0x4d5053b4528ed295de26abb24d849490948d3343ce60eefb4b88bcd576710b09a6ff94852c7c3fcea529de0a1171f23e3992e7776c6c9e9a60ff998da1a65b4ec8e6a1ead323e204555fe6d91cd51a4d4ab02051a3999c5c9abfd4a14a7714ae78291f1de7f9dc919291173b8fb9ddb39)
(k 7 12 0x13985a5f051a64152e52cb4f521652c0c34dfe45d2706355c2c25b217fa16d31a67109785c64ba3b45584e91a5326e4619c73adc2d0e22c9734d175f8671fc971567727c9cc5c529564fa2f6728626c9f3e9224912f0f12e139a1bfc4bc2eb650d198aa2e0abd))
(br 94
(k 7 10 0x7b2469b0fe972120a303918bf8aa7c12f191f4ea35aac4d8b2629051c4c5166922ac7b0bf38a9497948559444bad61248d1510338a96331b25239e624a51910646d03479654a44c418e64dc3c43e522accf0b2664a606e75991910f0f11f1311f9090ee7034c851347c2d2efd)
(k 7 10 0x970df0320414b05a4881296071b12594892c0d3a10391a74f602dca4e32740d4ab713620dda39c20eb6ed4b84d5ce8d252ed598ed42d3b45c1ac573ba0729282949c54afd17e0735fa8cf62dc5fa8e463f4a34b8b70b57e9031ed6f294091509f94afc8a8949b47b5fc5c8a8a33dadd1a48c7b039c9493519fa262fd5aa5ddac5))))))

set_option maxHeartbeats 0 in
theorem group34 : ClosedState 218 (0x400040802100000000000000000000000, 0x200000000000000000001011113f1a1010000000000000000000000) :=
(br 152
(br 91
(k 7 11 0x4d0c26aab42154617c1ed2251568750797e8c295122ad9492d474244a2ad8aa4c215a64ac3555b1548a9c2927fcac8ca2afb51bb4939273a92776828ab43ecff28ce62a0a530c550a52cd3146ef0184599cca32b0c33b7ec3e3e454296570e70f296523fd6b8fbf6069d)
(br 126
(br 143
(k 7 11 0x10317697a944e9ec8197c81903a595f0972d6bf5707925d35296bea314e5253a28d4a1475f207494bdae570f0b57f90f21e730ff288ee1c4d2b5958a50d2b527e2625a499eca381a2c25e9e5252197876a5c5d8d349a954643c44e9643d3a5dad4f73b)
(k 7 13 0x4ec4e90b5f0f683106215669123222e264ec6512d4ed0989d7c8328aec9388ecedf67f8932945295c29c9d9fc76060e72b16f3092f3b0871a4a55a96b39c0c2f6569da06a72060e7526be9a897b59ce56184979da4e1f29022ebf2b276fb8c84b4835252e4b5776705acfd2e4bd773b05a93effa584fd164e8b89bb497852c744b8ad52c3e76f7))
(br 106
(k 5 7 0x49cfd270ad3fc548abfc48837a4e522d63e214918abbc97a7610aa391a4e2525dc8e86f7)
(br 86
(k 7 13 0x454739ee571f67bd7c59c8bafc9c39ebe0d2612067f9462ad318e4584994ee76988b49dee484635d88fb4e932f1fe7385db9cae1a73b3fe2a48c42d5c3fcedee0949c4fe538aea322ad31a68ac3c3ed3b22ce21154fcec8b3fbdc7d917739eebbaf82eddb1311545bfd0f2463fbde9343)
(k 7 11 0x1def71ef0d1ee8fa747b877bdd3a8685d974919e8b0bbc4ba44a59c5db5f0f74e8d3868849c5db4908abbc8ab4ca243d1f3dce31d13a40c8b23a4ec545d891bbc7f7d9169dbdc48c8b525de15e32ed2887da769d23291bb4e339)))))
(br 144
(br 143
(br 91
(k 4 9 0x398b6948ea459374eacc539374ea9515)
(br 141
(k 6 8 0x256275169708ba4acc4492ed310a568ad2090616aff4ccd49aa9a1fcfd2b6ea146e71a6ffa489d26e8541842a2c8caecd32d495a323ba5d32a5)
(k 7 12 0x498995b66a890d39a9ec518de225a6a53dc95a7621a5d5f4a54d6be224973fc739dea5a490b14ab50a553b4c295ce34dfe974c89d1323dc31aecd3ada2434c547b9763797e3fda6a556cbc454ef499fed5073a4e7e1ef2f13a9ad0d662ed491769aa74286ad1ee529a8bb22e92615282f815d2dff2b0ee2af2f50e570b0a54d5ce7bced2efd)))
(br 138
(k 6 10 0x161245264283ea154ab717a3eb549d9414284598526244936a8fb5e8932ac430c3c8e923de329597d0f1437dcecd2ad)
(br 123
(k 7 11 0x26f2f52bbc0974994b0d12656c665f0b1467e84ba4c5694618d0aa597bec2b65e245de4be332329e529fa246852924caf6331b0de48a3225c5e90a264c2a57d86ac2cbd097499de5912e6a8a5569bc7da16b22b4590bb569bc3beb6bca164743)
(br 133
(k 6 11 0x699564a4dea510a3492f52848cbd2697023e9e2765ed30fd47b1c55cfe97aed4a34c4bda65dab51213c5f4ec4be562973ba7bf52efb06f5b9aa6389914356a9576ef)
(k 7 11 0x10d1fe46cfd7daf4868fd9583f52eff4d4b79f966e70ea5285b9f4757392b5ea9c12efd7f93986893c8c93cec39a732b778971fa14a9751cfc272a313b95bf4ad9fb4cb0c9df69307ecac56985264fdce4d4fd7f834ab45186956a247ea95debb)))))
(br 72
(br 140
(k 7 12 0xf7076d86771b1264d4b724e3e1cc49b068fdd4837691f1472f1358f875585db1b4489347c7ebb52f3f1ee9a897498a73dc7ba163647c24bdc7b93b9fa4ca58e64ed2eed7e91b13a0fa32ca51f7ec0d6eb31275e96e3de5e3b50b10af78d83abdc2660676a167bc6f032313a7690313a76a8c206654e8fb40cfab7b08bd42849a3ea08639785b86f7bd263651282127419d87bd0d2f45af55b15)
(br 132
(k 7 13 0x4ba072b25e95bb42b5da5bc7c59889c9d2b49a067685bacc978591b16f3f2249710a4c96eb38fcf41cdda1cd2624ced4fd1211f7ec3d2e2f47f926fd0e74eadd67291da17a8b568ad5bc549191312f494de16216932dc5bcdd238f9131130b9a94325cb311b5bcfc569ab5594dc4534939fe206955ba763e2b48dcadda2f442c6c76add6643d2e16efb16e81c7e2b41)
(br 126
(k 6 8 0x8fcf4878ed2d4b74ee3f61093093b0c7e1e47c8fceeb69720643d1b21f3d0a740c9387d8656264b716b2b08b43cf65bcf4328f60e6515bd863eb3)
(k 7 11 0x1274fd2307717e932f54145c54939233d9662b62ab702d9d56e5e859adce243c9fa244fd2bb0c555a0b793acc2f526974ccbc5b86f16e5b3aaba5e896d24ed2f4e20e34342c5ecd42f66a48eab752160c29fa96894557b495689713ab348d331b045d262a11f81a7e892169712b43d5a3bd0ba4c552612628bbca4a1b0b91856c556ed5))))
(br 160
(br 56
(k 7 12 0x46c97bdc20e371f1772f49f4e9ce25daa47dda7bcfc2d4ea4ea167b9dab31264ac5bc0d3a2749785873c6cb325ddb090e74e8d329dfe28dda31ca3498519aa933fc51bb52e3bd0f3fc49b54233451fd0f4eadd660f231cd330a4e4352e25d472f081b4c29c2e1b391553b97e569037d943958ed8cc6d4b29)
(br 48
(k 7 9 0x16c9d3fcb713aed16e4c9ab1f09ac7ced8d9aa264d52366ac26b6972165b87f274bd17a774c90b29e39569293b51f132f71ee9489d39e3f3f8ca944b98e15a8b31dde22c3bd164915a7f31e121aa56a2c9713e3b4ad459249e9da0a53ca2d5a7f0a5428fb56b1e3315)
(k 7 10 0x13d0fb1b35456a5a3bc3996b2b9e84ccbe1b691de95aaa4b5715561b392561de539692d556726a91522a96a921d569e41aa455471d0bb4bcf451bb52a12f2ecf53224f1b42c9592b8fadd3b09296818ed9c87b8fe63ddd660b73d9ce6ac7cf72c256a72146e78dbb67e079aabb53d0a3769f43e88b1daa33cab408bbabb4923ed0356a762b19)))
(br 148
(k 7 11 0x1fc56ad4768e681a8c53839a8d260b67d31c32af53a2d41155aa344cfc1327d6396a2065ac9cbb4fa1e49f1bc818f29332bf487add3ab303ebf5261f4b72d8499e4279fda634c21727499e58e5a84f51a947e9aa2766a14e7d7f83ea8c1ec5b3ebf5da0c23ec7ca31dd4a12f3ea8c7d90f2ce567681ec8ecacfa329453a3ed2b52bf43f4fab5b552697)
(k 7 9 0x236a50978da07690ea276ad4489dbf473c6d3b3f1035992f0b12e2cd3f4991b42d4af723642e722dd662771f9fbb4308ea27e611d5260ba4cab5125ac95a5e932dd3a53424d3ab30195fa934ea5e1629a9d16eb323651a24256fd4ea5ddb09))))))

set_option maxHeartbeats 0 in
theorem group35 : ClosedState 218 (0x1000000040802100000000000000000000000, 0x200000000000000000001051113f1a1010000000000000000000000) :=
(br 126
(br 75
(k 7 11 0x14f12996c6c17f2f0852fc6df651c2f65af789c744ad764365223284cbc4ed7a8eb153d257298d884d2d2b4eca394a9ac6e3ee70bd2663e14c771eebf8986a8ef1f1319693a4b5768b09d5ec96362fc4769649636e70d55d94d4ccb656ff0a68f8c53b9551e5a60d397caca88792d6774f7d847daa5e90d5292f44d1f227854c9dc94cf47f94d34cae5b0b)
(br 82
(k 7 13 0x252fb39c42c47e2685da42fd274b698638ff0b7d89ea75ce790a3184a7a58a742c7d97ef742cb48d9a67d830885ca6971f39d3a49deeb51ce184bd29d1f8bc64499514f5ce27a959a422c85368d2410774598422cd20fe9549b4c4acbefb036a550da88c29eb9e5a0fee72743ba2d6a4bd1735632bb)
(k 7 11 0x16b1d1337faf47bb54518f75f8c57d83ca74a3738205cea7315a639c699cebd1031d0c23fd7ed5989b41cebd628d339e3e23e95b9cfb0d3a5cb41568162ad65239cbd3545dc76621ce5eb149e9f67397e79039d26522658b2d0ff2058a2647120576b5a69ec7b96a8c9ceb3)))
(br 123
(k 7 13 0xbd8ca9444a1e25ea58c8851dd564b4775a941564868bd8cc6c4f83bd052d868bb92852af6332f4ba644983bad53243cab5e87906f45aad4aad0970a0a5b1b4ba658a1565aab40ef2d559414b52e31c775aa6616ff040a5d8a3eca4889a5d8b1b4c825c774cb14ef51c74116ad3c92310b4ed23779b4938a377a955645491d0d275f8a52ec47d4b275a92722b4312d92c2d2ed5)
(br 125
(br 94
(k 5 9 0x56d8a52c204ba7385a5c42d3ad308ca570b4cc9449a2a34e16ad11234cc51559aa9e531b)
(br 148
(k 6 9 0x518ad528a1ab4858a1d3e363fd5abb34cb49a93f3fca1c6d32264811fe8d9d54624e7548d6ee712e1cc294f2bb18a9723a73a773951840c556e15ca52655a93)
(k 7 11 0x389031d04adfe979288ea248ca5e5e9916e408892ac8ea5c5d9a623aa34ba4c1132f5d895bfd2f4bb9d3226a28e3a89adb145b88956a3a24c6985aaecd3a6cbc5d98f230d24992d0c68524e5e974c85f34c31a5c698935dab43f86969add4b0b15a45c4994345e76ad10ab752824e768114649ade3b15)))
(br 119
(k 7 11 0x84a7629616bb23e6283bb1e163fce75dad47fb4c9997647cab8a8d32742d5771d848a596b3322b2386824d168116a991cf0d9ca8c126ff699561265596aff42e6a21c771fed30ff5d8eeab4c85daac518abc2d76126ff69cbd4aad02d8ad45d361612ba6a7453a8dceb710b558969fc34c3d6ad5)
(br 141
(k 7 10 0xc524a42cc53c8ab0fe85c3cbfaba14949412dd4e34d7610aab1d48989795a658ae71256289d34d0b1124952ec5097628f6aa42c4b89742b14f2bd085a1497539292f44952e9962853cad34adad342d355dcb425d8a42e96314a9cd47d738a525da60bd9aa757e26a85d3485b542b54b29066bd0975aa665b1f)
(br 133
(k 6 9 0x11685494494894592d5daac47d250a55db565ab508f49492a3f2f5688fa956ed317a53c5ea5a41126629dc96a3c8fa1e2764a184bb2569d27cbd322572d52c95c3daa97)
(k 7 11 0x95a5cbd25a91b549185db552525a2729d25abb5aa8e27350ab2d57621f2b4b8b516a4ba65462f5350995dccc5a85d25b4d4b97b2b92b143b85353a6b03ba4e2a8b5f81ad474b918a6a530f1462953abf95adc4e8932971f8a94b2dc49ab45ecc429a4c97b6da5c7e5e07d4596e24d5a811ce1ac49ab4b78fa94297178fa644549356af6721ec972b655af64ad3)))))))

set_option maxHeartbeats 0 in
theorem group36 : ClosedState 218 (0x100000000040802100000000000000000000000, 0x200000000000000000101051113f1a1010000000000000000000000) :=
(br 118
(br 126
(br 141
(k 6 8 0x5f41a273b2767bc64fb14d4b94d558778ea772d1462ec9129c1dcdaa32e897a4495398954ad330954bb156ae7)
(k 7 12 0xe7071a59dc22ce2bf16a2edce96cac4ce3f0927614a59ccca5cadde49c8e8972ed072f7d84a69655ccdef191f622c7dabaf73089d1669123e47e761ea8c0f32d558ff0f56a1ed7e8ba587f16a5f93555a2e4e3ec3baac9688b52ad57617e2fc5457f4d21eae9308e47af45fc7c3c895308e24ad250e28b7fcb42e9ee47c77116a49063eede695aced2f13))
(br 125
(k 7 10 0x17a739d425d7f2512e23297106911a65a224812ec4fa4526d526a8c8899c410ea29dc643de76739febead22a22a9cd7e323bd190e2699684f9fc3ca92ef4991b1239cbbc8dcfdcea317e8d9151199c92b8ad2c8ec6d46b7)
(k 7 12 0x4ecab39c8c9460894bd16bf2d55a47c49d7e936a91f2adde1c47f0935dab4b72260ee711fe4650cb74ce36a373c244b63a868156a384d5c50cef315474b9186acb45acfe260fead17ed508b5f9ce55a8c0932889d36a2d7eb79983caf428d8a5bcb43f95a5b9432dd46e78dbfc44d8a9196a3bd5650d7e46e32146bf07777aac24f298993b86ad5aa22686ad44ed7e7f4655af7)))
(br 106
(br 123
(k 7 10 0x27725226ff10f3bcb59dcbc569fe4ed0f97c549190f9d9f60e293126428ef410ee12a873084b974e32d14989ad552194a311348cee42aacb577c742d4a3cb4c2a8a5e1442ed1b9698dfe5a452ad652fd)
(k 7 10 0x47d3d04bcec57d2f2b9491f2772f1232953c3c5abbc4b8a329649636978f8972fe2a48c2da268fad576ff05ec3c9117e9728d2643d1b2364bd2c24e1e21cfe48c4c4bafc214934888ea4d3b40a8e2a22a8cd5c8990d9f8951d6569329689cb576fb))
(br 142
(br 126
(k 7 11 0x4aca49d2321453a0bf3c8d6527109da53190799494c6a1dd2a6110a9492d1c54e0c285628c52fc0e28b57da622c7b879945f8a3690f238c653abd0875d824d198fa9c21cc21474f1cc9abb276f7a88e710ebd1524aa4c3694a398e740d6abb276f79487b8f7b9994699dc819ef191567b0f73b9a644cf78c832d6c439c5ce1c43dcca8b87a5d8a81)
(br 91
(k 6 10 0x17e308698f2615284d126296d38f8a37399434e3e1ed267940bfc28dce295a614a9d2057f032060a5994bf42a062afb)
(br 81
(k 7 11 0x23eff23ef73149fbbc1755240d8b1b08724d2354c94819263fc7fc8c4596d6a236897392947cfb40c54a36f75f9c447d4f7f9f67b8d38d844c645d93a7da06b59c8ff43c7dbdc23e5d4493b391ef1b38a947382eeae93031c6d4e46d76e714b9cc7dfe455f61264293b2ec5ad463ea93bd197b91510aa90b5549de47c5d8cce4a8951a78f75fc960681)
(k 6 9 0x3145d1a625d8a79254bf0c5738a56997f033ec4084ba058af710f62976999f64a4772fe061fd3513ad30ea13a389e57ac50812f62afb1a61fcb562c0e368f))))
(br 127
(br 94
(k 6 7 0x169125b4a3c3cab43c97e13b5913b1b4781feca9acdd5b1511622e364a61e34d0f9790f18b2d899290f25566622c858fa757efd)
(k 7 10 0xa313d2e95abb0da0cb3756c542ed56fd073cbc9fa0725868d317686b9c46da71f13536c0d5a0f651915350da9a8ca5a9c54d7e8bb17f0346c434e2315158d83b97f0d92a8c4ea2a24b4186adceb29087907412d65e17e46c814295b4127b358a847ca29d4d4388f25a91f6990387ca5faa5))
(k 7 11 0xb722a1fca320e524a5155285fc557afb02dd7e295a7153163617b5992c0c4096e2de1a05bc34eaa315a930ad94aedf6109369199493f5d98b1b03ac36525ec9606146712dc0f26d53887629145d84a61e8fe44ca5acd407994d2c8dcbd8abd07925d4e535355da95fae7)))))

set_option maxHeartbeats 0 in
theorem group37 : ClosedState 218 (0x40802100000000000000000000000, 0x200000000000000010101051113f1a1010000000000000000000000) :=
(br 140
(br 123
(k 7 11 0xab25c43e82a51235e95152ab4b297a0bb5910a5ed1c93598a8a1a5465b2f52813e9da0db49491b4be833d2f6469910b2f471b48499c56650551918fb9792f17647d02974fcab9571c6a2a0c8d462942536952aa2712269f87d52a05fb1d10214b97acd2225afb09724e529fa942d9165752f8dacce227e919c422d7a48e668125e24cab918578aa455a1c4246437da4c1767ecfce32d0978dc7d46ed)
(br 118
(br 72
(k 7 10 0x10f39cf65b91f2f4e797856af497a464bb9e370915aa38ad0e6a33d92746e462b42dca349c962a20ca34bbec1e62a22a4baf51e5bc2c9396a4a561544e6043d65f72923eaccec1c50e89d8420d0e87a27514b88da1f4b2369710f292962970fa8cbd66fd)
(br 64
(k 7 10 0xbd17afb12e73c6c85863cedf692887bed0ba188aa470922a91c2e66ad17e25d0e2d4978f822d4a236834bc2c4bbee76d512644c33a1c3c91f39cfb43a273f4b93d1ce2f6967944d4afd10eab84bc3ca093f49bee762eea52367dcfc9aa1a84c8dce1ceef0977ec3e3ea3)
(br 56
(k 7 10 0x89c6c24d530f31c3be527da8c8793b899297da16971fa0877ec3d0b0bd24e1f779789343c5a92efd89acc47c959de89a4c8db9e1244c7391b52e9f290e751a273b02d6774b8794b25e27517e85f893126a951d849797aa0d1c4e893518e7106934bd45f73f063a8df685827d0ead35431df684a8ea323)
(k 7 13 0x45cbd6124e99ce4358fb5fab45f9151f50ed511359897226b34e85fc3d1352bf49c8d51aa751ce9d848971462fc794bd8c3198e1e55a2b4919d552871ce4997a9d7d8871e5232dc91a3e162167d8144872fec22ea745994aa987adc24ca59f8792fe2a24e46ad0877db54c341))))
(br 126
(k 7 12 0x1173541474b2fcc5a8c74739aa09d24ce35112681244e623a9d5aca424e3a127296a894b9c2eea240c97a770f94887a8e3f1d4092f0c54097b29038a4e52d520621ca38f8499c443a2681a8c767e9711d4e8930fa8ba8cbf9488558458e7a94aed020bfb193b171174747d1ed3b3f1635da0452c8bafd2f8f84bc3d03948a344d7671a8a948792f7395115181a5f1f8e88b0933ea1c6aa5e7124652b3)
(br 129
(br 106
(k 6 8 0x115146bb14194a2a24c8112949d061e7905dcfc5dd8502a0ad428e3e20427cc28b8aafc9d97a9482dc7d124ad234542fce329498870fa40a8d7611b40a1e1697)
(br 141
(k 5 7 0x5da833d17e15a872fca39fca447e82488b3a585ed3d0f0b)
(k 7 11 0x54666b8a042fd03352165fd042063a4381fd3aa55fadc14a9d8b845a2a819a84e891d454a710879e9234fd12818ea8c48e7a1ce814cc43c2e6a27a99b9c4b847d06970b5e90b2162dc5dc8ea271216a882eea2979f93d5045f9475191a063a0434e9d49307549a7ca5c8c132934b8b7598bf1de467115a2cd3a4f459a469d3a8932962dc8d7a9116a2fca34f42fd265dab4bd91a2a42c9fc74bd4ba065325)))
(k 7 12 0x133245410b38ec248a8995ac2c8e91d86a173916a10e3cc3e16d5097408e710e13ce28bb567e09997d064625b2f1ab3f102264a38e9ab23a8873cfc5b9472312539e7e474bd91d1d8a43d25236e7126d525e24daa24cbd206d2a505fb9e37231254bd7a4bc3fab49287b3aa8dce0792fce2936acfe524bc43e5e9912f40b5443e5ebb902a0a944be5663c8e160f20ae8143ab4b70499868212f0b40b562afb)))))
(br 132
(br 160
(br 118
(k 6 9 0x1532321e931768db9cef2464b86aa5c87afd26246ad5ecac21f433d83d9664b97f0f6a93f2cc8db9cbf5b91b454a690fa198b2321e62a5d471f)
(br 125
(k 6 9 0x52c95adc39d3a86ca42561a296b712a42a8e3a1ed5a811ce4998a28c42d2673cbd2e256a3176429cf2f91a640e30349881a5d7615b4b2fe2ad52564397e48c85a5e5ebd)
(k 7 10 0x1aa97d2491b9c12e99356932b1a634c8da46a394886a8c43646ad2c248d155bc750234cb325e51c8c51a5d322fdab1f16da58bd5fa5645473a661a23f4b16622d2f3d13abf8d8bd2d447d26bf6ac0c978bba6820546d38a873add66ef)))
(br 64
(br 176
(k 7 12 0xb57fc7c0937fc7c3fd7e5ac0c11512e75689312ee77eca48f9f622e85ab606185fad504bed247d6b5b4487da06286bb5ad6c959a67e90385da52e47d030d3779f77d8ac744b8ad8a8e71fb1712f7dc2efa454ab29c1128f55c2ed2bd0efa5a7e87887d0d7e25cbf3b83fafd262fd7a12952e373f25dceed)
(br 168
(k 7 13 0x6a8db0d4f46a9393f69647e5e28c739db2f9e9944752a45455e571d518bb47515978d53f61a0de56becab39e4a2ac224cad339e7a146891157da06933b57e2565f8bf7d89597f1d2f6072512ad51359e87395bf52f69103246e75689cab44bbf66a1ff0f216fb2fdaa246e776d5428e3a6a85da8c7b3b87ea6a28cfd8eaec9c95a7ebb5ceb5)
(k 6 10 0x2aa226971db2323e89891944b586dccee1ce5a8e736cfc24cbb948a597ddb235682b56a97c7c1dce740d6b0d135253032531f8d9ab55448ad0a5a4dff1f10d50d5a6abb57f71)))
(br 72
(k 7 11 0x1037f90d73a8c738f2b713d7f9032d66a34d23091c7cca9313d858b58dc0c48c7da4ccae794a6417e85dc64a7e885c9497a66d23fc7e94424cbf7e95b290c542e4a3fd0b7e95b713caf48790b47d157f89321642cf2bd7d894bec86ad40cb2949afe06d5095a5e1e1e57a4dd232e656ca44b84b9dd6b618f86b47d23021f55a19ed5b1311256929b0c6dceed)
(br 56
(k 7 13 0x12334c879a67da4c4b9a7031231234e9274b47cf6224ad7d92f5db9c4ae4a0b595c765e751037d8fb9797ed51232887fa26bf4991373bb416eb38e873a74ad126175cf4d09d1b4a23287fb9c51c0d6b1d4c849c3c92bfca597f03081ca526fb6a84fe96b5226bf05192e514a63e253135f9dc4ad2e44d7e93059d2e3e28e364bd2989b9ddb61)
(k 6 10 0x34d324e9ac768756aa1c4eafc7687ec7daa3f6521fe9fc3cd323ae748d322b45e90a47532fd11f9797ed5be9943f66a2dcfd768fb132948fb43d2c4bafdab55)))))
(br 126
(br 72
(k 7 10 0xed06ac7d6e45c73c7efa6524e27e067911fb0cb476876926733c88f9cc43ce761968ed5a8fb23f1716b0d1f61267395c3e9a7b1aa2d492bed2d8d87fa6449b561a1eeff24a959618fbb47da56931f629c32a4e574d878b3bec5ac3487cac389321e51f5b85a5c969fe21dce4b57a12647c5acad0e23eb53dc3ddab3)
(br 64
(k 7 9 0x3ece731c8198ad312614e7963893518ed5a91f0d343e3f61a69ec879032d61a176d31dcbdb0a9451a1646cfb29f0f929691feb5868f721d0b1ceb510b2990b3b8a395c36a239c7393f81c3c7b8a6a54f634d0f51c7c73a1f2b0674390f518bd7bbeec297)
(k 7 11 0x11727efb27e3e8e74fd4b4a97f2b0fa3552a7b8a55fc7c878ad8f8957d82fe3ea51deb39691f14b0b5ad249697d5a9aa4b4f72fd4b0d23a858c5879f62b57e23ea52ce5a4ac52c2d6a23a7fa6a992f48ead64a3544b86996aff52a8c96896bfd6af78687d8fb96c6c28dce2a254945270f0b53e8fb1530f3c849a3e977b97ed50f659af47d92e0a70f4988ba1e935191f3edee24d1f1272b5fa96c271)))
(br 129
(br 146
(k 7 9 0x12a6a8a5cac91afceb0d4742d566354ff4b8ad0f46ad5428cef41869c4868a32d4f62d4bf918fb0a35b94b54afe2a44c85c748e9529aa8c5d98a53a3d2e811ce6996a2d46aa5e5648d5a48c975f8ac9cc2a4b732bec5ea5c5695213a755bafe2a91)
(k 7 10 0x4fca5141698815fc548e93a738474fe956988107f4ea957eb711d868a5062a5d3252c34e21de8f8e79ec745f9fe52dcf0d40a8c5ba26958958fb40d8434e57418ec6c29425d669e9868203ea4d2f613884b97e912823ec972fd23618a89110f42e968fa5c9396ebf061a0ce61ad5))
(br 123
(br 106
(k 7 9 0x115554b5c3429e1a2a50b1270f12f6914a1529387bb6c27124a549de0fe610ee711f697868869dc618ad045492591893878a8a9a890b624df685a5e1a2f496c3424cbd7dcfc5e95a12ebda08ad96d262a91)
(k 7 10 0x24f1b1f625e17250b53b8b52441de174197c347da4a3ecb0c7486ce45862a23eed91c949c91f92d455217e525137dbb68612f96becab77a8c8688aaa47dbbc52a1e71b0887c8c2765740c56a22a50f21a87a2455c55221163896b437f840a1aa4c5616ad))
(br 125
(br 81
(k 7 11 0xe2a0bb4438ed388532b43b6c20f6ed4b9c4455aa554add85da912dcb4455a65250d44d154ac23a818a87196c5e9610249523151252892b34cbfa0869a5d230d9f8952a429525549c425d52912061e9310db185361aef11317a58ed45e361dea8c367ee7)
(k 7 11 0x69944389a6bd39c43ec25061a43c8ecae4a9925a2edce1fc9143d2639d130a94957b0f7692d07f244ae9318e92af62aad21e5150f4b9764352d5a85ec3d2f2fc9389387849c3ddb613894517e7f0294e29354c3e8221a971065694f0f112bd1154364e2f4a987a4d22d52ce5f8274a949c54a5878a509395c55a6b714109f76a44b62045390e9797f410ad76a457a49ca39fe992dc2b52a89bb5cf1b))
(br 127
(br 81
(k 7 10 0x13986d2c4be1b332869c8772ae4b231ce8fc6c49a3f2b10d1a6adb292b2fcd348d1b8f892a1b3f0ef76c8dce810ef97a4a156a911f92a5dda1db2d24e2a911258785ac7c92b9e361f49711f52e820f46db0d34a5cfe3a1390f696d30d34b63eb529695a5e1a71)
(k 7 10 0x1492f487a66e70769c6c225c5fc55222c2c513973bb6562265faf4e792c6c2f6c2496a21776124b5127823da72f3588592739236614a92b2547792d85cbe1a991165283fb9d358d8b0cd61e25e9112f69896ce434d4b2f4a97f41868d324c77a5e5fd042acbf5ea462aad0933c819e570f46dce46d7e494494ea388e724d0248c35a6b7))
(k 5 7 0x97a7243c97a4491a8d562b44cca340ce5a63545daae16ef))))))))

set_option maxHeartbeats 0 in
theorem group38 : ClosedState 218 (0x40802000000000000000000000000, 0x200000000000000000001011113f1a1110000000000000000000000) :=
(br 84
(br 132
(br 106
(br 68
(k 6 9 0x2049115a206330b126245138fc3c9881fd7731468a35a93187bfc8691a20442d0e51a5e32146812456b0310298851c8cff071a497b2fa891328e2a49d0f858194b598af4aa95186c0e52fb)
(k 7 10 0x292fb0b3a5c0c8597a1673347dfa81885a75030b399a3efd0872d5664bbb4e31907f28e2a283154894998851bfd033287f9f72f16b1338c34204f248c87946ff40cbe23e8d3fd0359ab47d849a3f0f5991f40d2e42c145464bc7c8590a49bec5051a42d2f0310fa0bb64695))
(br 118
(br 141
(k 6 11 0x133b895719113b09712de6e42e821023ad351525da68c8972964aa26b387c7c4284fb4d5abd1391168929a8ac4d5a2b4979c4a2a4428e2a4bd061a2832f48c20d0e51cfe32e7)
(k 7 14 0xb321751112712462f499a46e733a042fd0224e464a491205121418fd352959d0c498935d821a8c97e83332462a0bd0bd99a05a7614496624cb0a249994da4ace1f2f256488ff1fec5464e221443a52ad46566fd0bf184914a80d2ff5fa33330931ce9685a570f59adc48899c3486c7c914a83f61f2b08197c4d2e1cc97a441d50f8f877ccd1373919b8a05121fe1774186cbc73ce646a3))
(br 81
(k 7 11 0xff48c315fe18b0d918236658197c4ad4e4548f9452a56bfd1b411ea16a5fc6e0611256c5421e8144a35ce2b4c5225ff351fa8f898a360617f1b3bdea12f411e48d55c2d61a5690d09191c951b0308d4487523662234ad91c7dfe13556c543d43ecfd3a91b0d53a5c3a91a8973ca446e1a214fd6291548d2a14e972471908d5385d0bb3977a250220486849a075b6292b8fa5c225761f74162c8ce31d)
(br 126
(k 6 9 0xc52d54117b0f17a10d46a9c9394b9c1ce9d29d0ba089d47c73ca50b46824e1eff10e22c734ab9c3d61f0b3aacc282c57d893ca42654f1b7389517ac511f38cadfe3d4a09ea9912f7d94d879c61697)
(br 91
(k 7 10 0x5dcd41eabf4e8b5568e72d4ea2568dab51b2925246d1f4cd3a1a6ad282958584cab48e8b54ca5576434bf10d4c89d24b0d94a54a32301451abf3f879233352663fa355a4748d4ac540f2e7474ea3fc86a0ce74c895216ef3d44abfd1ab3)
(br 86
(k 7 11 0x22c2d533819ea5f0f539ca7318e743a24a08bf2fa43e9a792d4be2fca8a1e8717eb544ca43fd4e4d43fe6329308a714e8b9610ff33cc6533340848c2c93599290c3310a7319132fe528144a34879133f966990f211646bfc468ff1fe8d988939198446a3240ce73fe6224e46812f8469cc1a65d8ca0512bd)
(k 7 11 0x1ff311c4811417fccc408ff55cbd988e73ec4a97e5fa09fc9a8f53150b918ff598bd44c3c4697a911268fa1609ec6dcf192270d09385bd54e1230b0f2ff0797fcfd8a40c495de7ac2c49b9c868a74abfd663d47aa1c952264894b256a32521a3b90f2ee5654462a45f67acbe4699)))))))
(br 106
(br 129
(k 6 7 0x971c40f3413284e9e494c4ce2b3093275668aab4b4a7e4cd298988728ea212e8744c91a2677a8d0289)
(br 126
(k 6 8 0x53ca4a5094bed4e29d2e21493599945992e499da1270f10f76a5d0e14b41049a1e528fcc65e14a59ccc59bb62671)
(k 7 12 0x8794a4b887a89c48e94a8121e27ea39196b296874bc9896aa399838acd150e2409fc1c56652c3e16ef1125a8a09e49d1cc44c4cfe1312da9c969fe3655d2728243a267f13d3fd3c139a8a7b5798cbc278be3f89897c8b9fe26454409268943cfd761fc871695390e5acbd2e1fd0b0e2932b49488317e2a4ba9c0cf3142d7a14f314285b1cca9a0c77c75268987853a3a08d42a9c8331099498a79da0546fb)))
(br 126
(br 118
(k 7 10 0x19d3f2041370fa09021f6f743e522da9b8d8a0883b0a743dd072946e7e71102488fa244c55194920440834d0452d853a29c8fa0e373f38a5c46e763de52126f70b6ccd3a55c3d1b09d2ae1e7ba373fa092b1ee5710e215ee4ee271b2ad22b3)
(br 142
(k 7 10 0x2529d2729d86728ec28125209329e07293de833f25216d023dc3ed067ea52522754a297293de82b30657b98a0878785999627332065fc7c99a8ef74e82fe073347c43ada266f5558c540bdea63ecf72dc2052e529c44d8f759bbc5e91a3dd022356628d3b4ba9e5331)
(k 6 8 0x41ca4949021f42fe66712673fa0a744ac7140aec5d848a632f5e899acc4baf45f8fa5da96820ea93132388934389da9d46972824992b53ace52e7)))
(br 118
(k 7 13 0xf714a51204598248ff5743df61067f43def4110e157130a2877d88d2ac837ba4497817687946bf15122897d90f48c4be1a1f4919bc56162467122a3ea042cd1a917b8b31155c4fa81246455f7411ce62846a1e162f5ee918dab4086d7d5b157d95910e911f4a5106b385adc506469c9254d48e9ce81276a390a4ece24ee962161e9cc34ab13f48ce262c6df623e81156912363ee7e919c5eea3)
(br 123
(k 7 10 0x5042350253e8357102419fc59c3c2cd1a5e88352a444e97a2453e1c4a0cbca097486a4d660bea5ca44f65f1b9187d28248a0c1fc5f9bc6d4a9916a2451a1228d8a894d645abd494d448d8ef94a4646ad26e3f93e9f84e88e71598a0cde4621aa516a52bed2397828cc4710a744a0491c9448d317dcbd471d)
(br 129
(k 7 10 0x2167318ab88bf5c4ce8150444d0335053c76964d51d4f50e2668ba3a9d5fadc8a8819aa2e2630d08d5d94e818ea8c3ec5194840941a59e42744a62aad21eb7a5a1e16204510e240a524e8c54a5469709938ace3b251154f50e4dc7113d2bcc5464a4283578a9131c6527f5f82cd6b4116b4b22a27d7a296b38fa1e171b)
(br 125
(k 7 12 0x42d2325212985c3c91b485aaed2791824cbb9490f85a0d4b2f0875d8d343ce78a87325262a043165ebd44ab449e4621f0b106bb5290f39e2ab70a55d98a246bb455ce296bb3163a08ea4e1e39e7f2f49652a327a94845527949fd7e147154f428ca67f1b)
(k 6 8 0x47449d33529ce4cd318ecbc598b32ee5e12946c5523568b32ec52d670f5bc2c9791b73851cd421e672f12f99c5c99c761e4a456a0446d022368aa069687123389512372310f5b95b1540cbe16f5))))))))
(br 76
(br 98
(br 145
(k 6 10 0x15195895498973bd24bd2964745dd065f1f24e2d52e5049123b2116f5742957498bb5ebec4de5e8ba42f5125256a303)
(k 7 11 0x16aff12f9a9fe26ab5388bb1eaab34c7aad6423fc3fd6a71176215563d56b219fa2443cfd484710bd4f85e8ef2197d6df681849a7487af48eaae5ec94f540c4ae9224ce21c642fd0917d92f3ed4e28efd1fa3ed0b21558fd3d5035ad6e1610a49a3f41156791221dc3ba4ce2a30878798ed250a49a3e0419297443d4e795ec85fe97))
(br 86
(br 145
(k 6 8 0x40c82913739ea2447aa4ad349ca42f5fe10f4ed05ea416070b20669a5e89a0b1f0bd7fa0610b50e525fa0882c0ea23d642bb)
(k 7 13 0x8198ea7206738e7328715a9569d0796392521cf540c63a9c9394882b9e3e2d4ab16ae75d824e1f414855115640cff699ce5384ab4d27290f27789339ce29da69ec3da067a90322dce2528fa2d26b31034693524c1fd773f828255feb520a4a69ad316a69d44e2464ab117356065f49ecfdceb54091f3d4ab0ef47e0a3bd1fa6b4e4289))
(br 106
(k 6 9 0xa89271f2ac85bec5dc8c7da063ed034ac9425df62ee923fe3e176b581c348993f25f2327e91d1d0b7d828ea2652268908f4e89f47d665d9c60719)
(br 94
(k 6 9 0x16691a744f50653a042469d166539865e043c830b4ba9d0217625d1953b9e42f5087328933fe0a29c368efb0ad442d6af506b5a89753c65023d64221d130e73fe7a39ca77ac863689)
(k 7 10 0x29293a06953d47aa5c8192b4b8978c9d47f88c9c42464ab38190d738e721e4b9670b0812c92320ce3297aa74819ea40cf59f8f520d2e39c256830304a9456e90bd646bb07739ea239c6d4084e8e722f03b0a042edce7a8ff8fc86361ff1f0ef9e8ef86b9c90bd65e89)))))
(br 106
(k 7 9 0x2069d0ed5a97a8913626ddb0d17e2dcd2246246bf92ade0695089c5549498931258abfd7a1413dc3c5f8b782bfe3e20a30a4c8296a4990524e3e7b1137d8b71b57e2574982c545f88b5a9272570b82a2606ad)
(br 94
(k 7 12 0x40c6f27aed29a4f9348a9ce2ac9776c4c27e262e97e850bf17e77226363fc28b4d1ec50f20bf2688ea1a2c779ff258a93542cff2067fc8d8a1b485a04494ef39ca447d1582bfd2639d1b1de34c8b899134fd19879ec55acdda46d151cd032267d8ef978ac93589bb63719116878779ccab23da61cc76a3ed3216acc3c34dfe8ba18aca2c7f1498ca424d0d350ec3138dc1512ad)
(br 98
(k 6 9 0x16f3d23e92c3434e3efd23e81836c5497858ad2532f1032b6528bafc98a8240c4bc7e52a37fa347fa366992e21a8755d2610e7ea9cb708b3dab4469a64ba8e3eed)
(br 90
(k 6 10 0x1fe732520ff8d9cd2782856c3c449cc4365327739252b424b5f12b1f3dade069d09782811ab339ab63e2dcad81c2c4b887a54f624e7b02ba2cf652d67435696e3f4b72245bc344588993ab5ceed)
(br 118
(k 7 10 0x34cab21698c8c558a1aae0a892be8791a69a4c15cf61a67b398ee0e6b7121a6c3cb308b3781bd170569a26860f70f2342b90544b4d271f099a2e5e2268b8d88f102308f250d554371641131564678da86573d9294653108533c6c98a322acc343448898ab99c3d66e7)
(k 7 10 0x12317f032464662ae70ff3d8bf8188a9961a07b7394b8fbfc9289517f25a5c0e4729226454898bfafca5262270b0bf94a4d668d22a42e0648e3e2cd0b454fe2072323e818cc8fc3d121661b4e76f1467e93d97ca4819de8fa2aff49844a070b1314e853cc67a1bc4e8e6933d92740d131f29a498634485b23303236e724d163bc9307f29e36e72aa3f94ea6c0d6f152e87331c930a6d262a49acd1b05))))))))

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (startR, startB) :=
(br 96
(br 133
(br 75
group0
group1)
(br 123
group2
(br 93
group3
(br 88
group4
(br 128
group5
(br 83
group6
group7))))))
(br 88
(br 116
group8
(br 136
(br 75
group9
(br 81
group10
group11))
(br 141
group12
(br 91
group13
(br 86
group14
(br 81
group15
group16))))))
(br 116
(br 133
group17
(br 123
group18
group19))
(br 136
(br 84
group20
(br 76
group21
group22))
(br 124
(br 86
group23
(br 106
group24
group25))
(br 120
(br 106
group26
(br 86
group27
group28))
(br 104
(br 130
group29
(br 106
group30
group31))
(br 128
(br 76
group32
group33)
(br 92
(br 130
group34
(br 144
group35
(br 152
group36
group37)))
group38)))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e0 e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 97] [103, 101] (by decide)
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

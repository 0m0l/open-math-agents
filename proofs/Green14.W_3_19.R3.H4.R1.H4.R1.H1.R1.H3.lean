import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1

/-!
# A branch of the W(3,19) upper bound

The search tree assigns colors to points on the 349-point board with residue
mask 52286. Each leaf is contradicted by propagation from red 3-term and blue
19-term arithmetic progressions.

Reference: Ahmed, Kullmann and Snevily, arXiv:1102.5433.
The kernel checker is adapted from @n1stal's merged proof of
Green14.W_3_19.R3.H4.R1.H1.R1.H1, which credits @nijv and @romius.
-/

namespace OMA.Green14Board52286CaseH3


private def Goal (c : Nat → Bool) :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 18)*d < 349 ∧
    ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → c (a+t.val*d) = b

private def Bit (m i : Nat) := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_and {a b i} : Bit (a &&& b) i ↔ Bit a i ∧ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_down {a k i} : Bit (a >>> k) i ↔ Bit a (i+k) := by
  simp [Bit, Nat.add_comm]
private lemma bit_up {a k i} : Bit (a <<< k) i ↔ k ≤ i ∧ Bit a (i-k) := by
  simp [Bit]
private def low (n : Nat) := (1 <<< n) - 1
@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  simp [Bit, low, Nat.shiftLeft_eq]

private def joinBits (k a b : Nat) := (a &&& low k) ||| (b <<< k)
private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  simp [joinBits, bit_up, hi, Nat.not_le_of_gt hi]
private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i-k) := by
  simp [joinBits, bit_up, hi, Nat.not_lt_of_ge hi]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := tiles n m
    v ||| (v <<< (512 * 2^n))

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2^512) : tiles n m < 2^(512*2^n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512*(2^n*2) = 512*2^n+512*2^n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2^512) (hj : j < 2^n) (hx : x < 512) :
    Bit (tiles n m) (512*j+x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, bit_or, bit_up]
    by_cases h : j < 2^n
    · have hlt : 512*j+x < 512*2^n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2^n < 2^n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512*2^n ≤ 512*j+x := by omega
      have hzero : ¬ Bit (tiles n m) (512*j+x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512*j+x - 512*2^n = 512*(j-2^n)+x by omega]
      exact ih hh

private def AtBit (j m x : Nat) := Bit m (512*j+x)
private def Fact (c : Nat → Bool) (b : Bool) (j m : Nat) :=
  ∀ x, x < 349 → AtBit j m x → c x = b

private lemma fact_or {c b j a d} (fa : Fact c b j a) (fd : Fact c b j d) :
    Fact c b j (a ||| d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {c b j a d} (fa : Fact c b j a) : Fact c b j (a &&& d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (g m : Nat) := ∀ j x, j < 2^g → 349 ≤ x → x < 512 → ¬ AtBit j m x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma masked_M (g : Nat) : Masked g (tiles g (low 349)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (by decide +kernel : low 349 < 2^512) hj hhi).mp h)
  omega

private lemma masked_and_M {g m : Nat} : Masked g (m &&& tiles g (low 349)) :=
  fun j x hj hlo hhi h => masked_M g j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {g a b : Nat} (ha : Masked g a) : Masked g (a &&& b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {g a b : Nat} (ha : Masked g a) (hb : Masked g b) : Masked g (a ||| b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := (m >>> k) &&& M
private def shL1 (M k m : Nat) : Nat := (m <<< k) &&& M
private def shR (M k m : Nat) : Nat :=
  if k ≤ 163 then shR1 M k m else shR1 M (k - 163) (shR1 M 163 m)
private def shL (M k m : Nat) : Nat :=
  if k ≤ 163 then shL1 M k m else shL1 M (k - 163) (shL1 M 163 m)

private lemma masked_shR1 {g k m : Nat} : Masked g (shR1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shL1 {g k m : Nat} : Masked g (shL1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shR {g k m : Nat} : Masked g (shR (tiles g (low 349)) k m) := by
  unfold shR; split_ifs <;> exact masked_and_M
private lemma masked_shL {g k m : Nat} : Masked g (shL (tiles g (low 349)) k m) := by
  unfold shL; split_ifs <;> exact masked_and_M

private lemma shR1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shR1 (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512*j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < 349
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shL1 (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512*j + x - k = 512*j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private lemma shR_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shR (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  unfold shR at h
  split_ifs at h with h74
  · exact shR1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shR1_at hj hx (by omega) masked_shR1 h
    obtain ⟨h2, hb2⟩ := shR1_at hj h1 (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x + (k - 163) + 163 = x + k by omega] using hb2⟩

private lemma shL_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shL (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  unfold shL at h
  split_ifs at h with h74
  · exact shL1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shL1_at hj hx (by omega) masked_shL1 h
    obtain ⟨h2, hb2⟩ := shL1_at hj (by omega) (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x - (k - 163) - 163 = x - k by omega] using hb2⟩

private def force3 (M d r : Nat) : Nat :=
  let r1 := shR M d r
  let r2 := shR M d r1
  (r1 &&& r2) ||| shL M d (r &&& r2) ||| shL M d (shL M d (r &&& r1))

private lemma force3_sound {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 174)
    (hm : Masked g r) (fr : Fact c true j r) :
    Fact c false j (force3 (tiles g (low 349)) d r) := by
  intro x hx hh
  unfold force3 at hh
  have no3 (a : Nat) (hb : a + 2*d < 349) (h0 : c a = true) (h1 : c (a+d) = true) (h2 : c (a+2*d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    have hv : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases hv with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := shR_at hj hx (by omega) hm h1
      obtain ⟨hx1', br1'⟩ := shR_at hj hx (by omega) masked_shR h2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1' (by omega) hm br1'
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x (by omega) hc c1 (by simpa [show x + d + d = x + 2*d by omega] using c2))
    · obtain ⟨hdx, h'⟩ := shL_at hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) masked_shR b2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1 (by omega) hm br1
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        exact False.elim (no3 (x - d) (by omega) c0
          (by simpa [show x - d + d = x by omega] using hc)
          (by simpa [show x - d + 2*d = x - d + d + d by omega] using c2))
  · obtain ⟨hdx1, h1⟩ := shL_at hj hx (by omega) masked_shL h
    obtain ⟨hdx2, h2⟩ := shL_at hj (by omega) (by omega) (masked_and_left hm) h1
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      exact False.elim (no3 (x - d - d) (by omega) c0 c1
        (by simpa [show x - d - d + 2*d = x by omega] using hc))

private def Need (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∃ t < n, c (a + t * d) = true

private def Run (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {c j d b} (fb : Fact c false j b) : Run c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {c j g d p q m1 m2}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hm2 : Masked g m2)
    (h1 : Run c j d p m1) (h2 : Run c j d q m2) :
    Run c j d (p + q) (m1 &&& shR1 (tiles g (low 349)) (p * d) m2) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := shR1_at hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

private lemma st19_need {c j g d} (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19) :
    Need c j d 19
      (shR1 (tiles g (low 349)) (6*d)
        (shR1 (tiles g (low 349)) (6*d)
          (shR1 (tiles g (low 349)) (6*d) (tiles g (low 349))))) := by
  intro a ha h
  obtain ⟨h1, b1⟩ := shR1_at hj ha (by omega) masked_shR1 h
  obtain ⟨h2, b2⟩ := shR1_at hj h1 (by omega) masked_shR1 b1
  obtain ⟨h3, _⟩ := shR1_at hj h2 (by omega) (masked_M g) b2
  have hbound : a + 18 * d < 349 := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

private lemma need_or {c j d n m1 m2} (h1 : Need c j d n m1) (h2 : Need c j d n m2) :
    Need c j d n (m1 ||| m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR (tiles g (low 349)) (p * d) r) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := shR_at hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

private lemma need_right {c j g d p q st r}
    (hj : j < 2^g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL (tiles g (low 349)) (p * d) (st &&& r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL_at hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

private lemma need_left1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR1 (tiles g (low 349)) (p * d) r) := by
  have h := need_left hj hp hq (by omega) hmr hs hr
  simpa [shR, hpd] using h

private lemma need_right1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL1 (tiles g (low 349)) (p * d) (st &&& r)) := by
  have h := need_right hj hp hq (by omega) hmst hs hr
  simpa [shL, hpd] using h

private lemma force2_ok {c j g d st b}
    (hj : j < 2^g) (hd : d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 2 st) (fb : Fact c false j b) :
    Fact c true j
      ((st &&& shR1 (tiles g (low 349)) d b) ||| shL1 (tiles g (low 349)) d (st &&& b)) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {c j g d st b}
    (hj : j < 2^g) (hd : 2 * d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 3 st) (fb : Fact c false j b) :
    Fact c true j
      (((st &&& shR1 (tiles g (low 349)) d b &&& shR1 (tiles g (low 349)) (2 * d) b) |||
        shL1 (tiles g (low 349)) d (st &&& b &&& shR1 (tiles g (low 349)) (2 * d) b)) |||
       shL1 (tiles g (low 349)) (2 * d) (st &&& b &&& shR1 (tiles g (low 349)) d b)) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hv with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force19 (M d b : Nat) : Nat :=
  let b1 := b
  let b2 := b1 &&& shR1 M (1*d) b1
  let b3 := b2 &&& shR1 M (2*d) b1
  let b4 := b2 &&& shR1 M (2*d) b2
  let b5 := b3 &&& shR1 M (3*d) b2
  let b9 := b5 &&& shR1 M (5*d) b4
  let b10 := b5 &&& shR1 M (5*d) b5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  let l19 := st19 &&& shR M (10*d) b9
  let r19 := shL M (10*d) (st19 &&& b10)
  let st10 := l19
  let l10 := st10 &&& shR1 M (5*d) b5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  let st9 := r19
  let l9 := st9 &&& shR1 M (5*d) b4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  let st5 := l10 ||| r10 ||| l9
  let l5 := st5 &&& shR1 M (3*d) b2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  let st4 := r9
  let l4 := st4 &&& shR1 M (2*d) b2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  let st2 := r5 ||| l4 ||| r4
  let st3 := l5
  let f2 := (st2 &&& shR1 M d b) ||| shL1 M d (st2 &&& b)
  let f3 := (st3 &&& shR1 M d b &&& shR1 M (2*d) b) |||
            shL1 M d (st3 &&& b &&& shR1 M (2*d) b) |||
            shL1 M (2*d) (st3 &&& b &&& shR1 M d b)
  f2 ||| f3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma force19_sound {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19)
    (hmb : Masked g b) (fb : Fact c false j b) :
    Fact c true j (force19 (tiles g (low 349)) d b) := by
  let M := tiles g (low 349)
  let b1 := b
  have hr1 : Run c j d 1 b1 := run1_ok fb
  have hm1 : Masked g b1 := hmb
  let b2 := b1 &&& shR1 M (1*d) b1
  have hr2 : Run c j d 2 b2 := run_join (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr1 hr1
  have hm2 : Masked g b2 := masked_and_left hm1
  let b3 := b2 &&& shR1 M (2*d) b1
  have hr3 : Run c j d 3 b3 := run_join (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr2 hr1
  have hm3 : Masked g b3 := masked_and_left hm2
  let b4 := b2 &&& shR1 M (2*d) b2
  have hr4 : Run c j d 4 b4 := run_join (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr2 hr2
  have hm4 : Masked g b4 := masked_and_left hm2
  let b5 := b3 &&& shR1 M (3*d) b2
  have hr5 : Run c j d 5 b5 := run_join (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr3 hr2
  have hm5 : Masked g b5 := masked_and_left hm3
  let b9 := b5 &&& shR1 M (5*d) b4
  have hr9 : Run c j d 9 b9 := run_join (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 hr5 hr4
  have hm9 : Masked g b9 := masked_and_left hm5
  let b10 := b5 &&& shR1 M (5*d) b5
  have hr10 : Run c j d 10 b10 := run_join (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 hr5 hr5
  have hm10 : Masked g b10 := masked_and_left hm5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  have h19 : Need c j d 19 st19 := st19_need hj hn hd hd'
  have ms19 : Masked g st19 := masked_shR1
  let l19 := st19 &&& shR M (10*d) b9
  have hl19 : Need c j d 10 l19 := need_left (p:=10) (q:=9) hj (by decide) (by decide) (by omega) hm9 h19 hr9
  let r19 := shL M (10*d) (st19 &&& b10)
  have hr19 : Need c j d 9 r19 := need_right (p:=10) (q:=9) hj (by decide) (by decide) (by omega) ms19 h19 hr10
  let st10 := l19
  have h10 : Need c j d 10 st10 := hl19
  have ms10 : Masked g st10 := (masked_and_left ms19)
  let l10 := st10 &&& shR1 M (5*d) b5
  have hl10 : Need c j d 5 l10 := need_left1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 h10 hr5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  have hr10 : Need c j d 5 r10 := need_right1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) ms10 h10 hr5
  let st9 := r19
  have h9 : Need c j d 9 st9 := hr19
  have ms9 : Masked g st9 := masked_shL
  let l9 := st9 &&& shR1 M (5*d) b4
  have hl9 : Need c j d 5 l9 := need_left1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 h9 hr4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  have hr9 : Need c j d 4 r9 := need_right1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) ms9 h9 hr5
  let st5 := l10 ||| r10 ||| l9
  have h5 : Need c j d 5 st5 := need_or (need_or hl10 hr10) hl9
  have ms5 : Masked g st5 := masked_or (masked_or (masked_and_left ms10) masked_shL1) (masked_and_left ms9)
  let l5 := st5 &&& shR1 M (3*d) b2
  have hl5 : Need c j d 3 l5 := need_left1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 h5 hr2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  have hr5 : Need c j d 2 r5 := need_right1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) ms5 h5 hr3
  let st4 := r9
  have h4 : Need c j d 4 st4 := hr9
  have ms4 : Masked g st4 := masked_shL1
  let l4 := st4 &&& shR1 M (2*d) b2
  have hl4 : Need c j d 2 l4 := need_left1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 h4 hr2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  have hr4 : Need c j d 2 r4 := need_right1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) ms4 h4 hr2
  let st2 := r5 ||| l4 ||| r4
  have h2 : Need c j d 2 st2 := (need_or (need_or hr5 hl4) hr4)
  have ms2 : Masked g st2 := (masked_or (masked_or masked_shL1 (masked_and_left ms4)) masked_shL1)
  let st3 := l5
  have h3 : Need c j d 3 st3 := hl5
  have ms3 : Masked g st3 := (masked_and_left ms5)
  exact fact_or (force2_ok hj (by omega) ms2 hmb h2 fb) (force3_need_ok hj (by omega) ms3 hmb h3 fb)

private def gather (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gather f n ||| f (n+1)

private lemma gather_ok {c b j n f} (h : ∀ d, 0 < d → d ≤ n → Fact c b j (f d)) :
    Fact c b j (gather f n) := by
  induction n with
  | zero => intro x _ hh; simp [gather, AtBit, Bit] at hh
  | succ n ih =>
    exact fact_or (ih (fun d hd hb => h d hd (by omega))) (h (n+1) (by omega) (by omega))

private def State := Nat × Nat
private def Valid (c : Nat → Bool) (j : Nat) (s : State) :=
  Fact c true j s.1 ∧ Fact c false j s.2

private def ValidM (c : Nat → Bool) (g j : Nat) (s : State) :=
  Valid c j s ∧ Masked g s.1 ∧ Masked g s.2

private def step (M : Nat) (s : State) : State :=
  let b := (s.2 ||| gather (fun d => force3 M d s.1) 174) &&& M
  ((s.1 ||| gather (fun d => force19 M d b) 19) &&& M, b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma step_sound {c j g s} (hj : j < 2^g) (hn : ¬ Goal c) (hs : ValidM c g j s) :
    ValidM c g j (step (tiles g (low 349)) s) := by
  unfold step
  let b := (s.2 ||| gather (fun d => force3 (tiles g (low 349)) d s.1) 174) &&& tiles g (low 349)
  have fb : Fact c false j b :=
    fact_and_left (fact_or hs.1.2 (gather_ok (n := 174) fun d hd hb => force3_sound hj hn hd hb hs.2.1 hs.1.1))
  have fr : Fact c true j ((s.1 ||| gather (fun d => force19 (tiles g (low 349)) d b) 19) &&& tiles g (low 349)) :=
    fact_and_left (fact_or hs.1.1 (gather_ok (n := 19) fun d hd hb => force19_sound hj hn hd hb masked_and_M fb))
  exact ⟨⟨fr, fb⟩, masked_and_M, masked_and_M⟩

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n+1, s => advance M n (step M s)

private lemma advance_sound {c j g} (hj : j < 2^g) (hn : ¬ Goal c) (n : Nat) (s : State)
    (hs : ValidM c g j s) : ValidM c g j (advance (tiles g (low 349)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (step_sound hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := diffuse n m
    v ||| (v >>> (2^n))

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2^n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2^n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := s.1 &&& s.2 &&& M
  let roots := tiles g 1 &&& low (512 * size)
  (diffuse 9 clashes &&& roots) == roots

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma closed_false {c j g n s} (hj : j < 2^g) (hj' : j < n) (hs : Valid c j s) :
    closed g n (tiles g (low 349)) s ≠ true := by
  intro h
  have hh := beq_iff_eq.mp h
  have hroot : Bit (tiles g 1 &&& low (512 * n)) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by omega)⟩
    exact (tile_bit g (m := 1) (x := 0) (by decide +kernel) hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (by decide +kernel : low 349 < 2^512) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h+1, code, s =>
    if code % 2 = 0 then leaf s (code >>> 1) else
    let p := (code >>> 1) % 512
    let bit := 1 <<< p
    let l := collect h (code >>> 10) (s.1 ||| bit, s.2)
    let r := collect h l.tailCode (s.1, s.2 ||| bit)
    ⟨l.size + r.size, joinBits (512 * l.size) l.red r.red,
      joinBits (512 * l.size) l.blue r.blue, r.tailCode⟩

private lemma set_color {c b p m} (h : Fact c b 0 m) (hp : c p = b) :
    Fact c b 0 (m ||| (1 <<< p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by simpa [AtBit, Bit, Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma join_left {c b j n a d} (hj : j < n) (h : Fact c b j a) :
    Fact c b j (joinBits (512 * n) a d) :=
  fun x hx hb => h x hx ((join_lo (by omega : 512 * j + x < 512 * n)).mp hb)

private lemma join_right {c b j n a d} (h : Fact c b j d) :
    Fact c b (n + j) (joinBits (512 * n) a d) := by
  intro x hx hb
  have he := (join_hi (by omega : 512 * n ≤ 512 * (n + j) + x)).mp hb
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma collect_cover {c} (h code s) (hs : Valid c 0 s) :
    let z := collect h code s
    ∃ j < z.size, Valid c j (z.red, z.blue) := by
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    simp only [collect]
    split
    · exact ⟨0, Nat.zero_lt_succ _, hs⟩
    · let p := (code >>> 1) % 512
      let l := collect h (code >>> 10) (s.1 ||| (1 <<< p), s.2)
      cases hp : c p with
      | true =>
        obtain ⟨j, hj, hv⟩ := ih (code >>> 10) (s.1 ||| (1 <<< p), s.2) ⟨set_color hs.1 hp, hs.2⟩
        exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left hj hv.1, join_left hj hv.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, s.2 ||| (1 <<< p)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right hv.1, join_right hv.2⟩

private def reject (g rounds height code : Nat) (s : State) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low 349)
  decide (z.size ≤ 2^g) && closed g z.size M (advance M rounds (z.red &&& M, z.blue &&& M))

private def Impossible (s : State) := ∀ c, ¬ Goal c → Valid c 0 s → False

private lemma of_check {g rounds height code : Nat} {s} (h : reject g rounds height code s = true) :
    Impossible s := by
  intro c hn hs
  obtain ⟨j, hj, hv⟩ := collect_cover (height + 1) code s hs
  simp only [reject, Bool.and_eq_true, decide_eq_true_eq] at h
  have hj' := lt_of_lt_of_le hj h.1
  have hvm : ValidM c g j ( (collect (height + 1) code s).red &&& tiles g (low 349),
                            (collect (height + 1) code s).blue &&& tiles g (low 349) ) :=
    ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M, masked_and_M⟩
  exact closed_false hj' hj (advance_sound hj' hn rounds _ hvm).1 h.2

private lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (r ||| (1 <<< p), b)) (hr : Impossible (r, b ||| (1 <<< p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩


private theorem replay (g rounds height code : ℕ) {s : State}
    (ok : reject g rounds height code s = true) : Impossible s := of_check ok

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem boardClosed : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
  have branchBlock0 : Impossible (0x1000000000000000000000000000400000000000040110000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 5 9 0x3be73d5f30e39a8790e93b74c1476644edb77342768788795f1ab61d4770451c9d95f15b28e86d8774d130d38a38c56adcd53c39c8882bc61c9f21ee0887b9ad38e68ed6dc21d704ed0ed0ed27dcd6ad37 (by decide +kernel))
      (replay 8 6 14 0x2662294e4d28c3a4e2e63824458769d5b1131ab30e74cdb864c6958760449d7320674d3956c09b3e47449f1b639d731cd356695d34cd5f1a50ccb9a20543cdfb82b98d287595b3a6d399357c39adb8dbb5634e444d5ba61156ad0eb82c3a8e00f974d5f6dd8118734e88ab60e9abe22ac38c3879315cd6ad4f0db987326758df84fb269981d6b9b7e1b743632661c1e5b727d0369c186315b70c369d1156c18a888758ef95e0c136c63b7e40a206a78af2264f9da0e09dac99ced5a6e3266953b (by decide +kernel))
  have branchBlock1 : Impossible (0x1000000000000000000000000000400000000000040010000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 8 8 14 0xd583e55b69c9d81d3815ab3e4c183bf059e769cc757c39a1d664c9f0db0e6b6e81b4eaf864c818eb69c0b73b5456adbf51c6ac0b72be1827d4c3ad6d59daa281b75ad5b57ca3b3216e27c8a86d87360b40d4769c28ecc882d0dbce27701b4ec1a1e28a2d60f3a1b36c4f93b34c8a8c51131134369c91127627639c7c89f49c1d4c5875871391ab49c3b50dab6c1b4e3ce18e18e44cb53eea38769031d624313e74d05b5624ef99e74e40a143e2aa0b7350f69c3ea27227e1f3b5b76651f (by decide +kernel))
      (replay 6 8 11 0xdb91130602d68fb32f386190351dab19319330c4ed6b6dc11f2064461d86c6ddf10c9a263ac1113e2db9ab8750351da714760d5f087d476ac6ac226d5be2a284ec8991f5141031f24461d44cf887c51386d4769d87 (by decide +kernel))
  have branchBlock2 : Impossible (0x1000000000000000000000000000400000000000040010000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 7 10 13 0xd3a061935ac9da1e2763ac69cd59cd30e81a8e10351c61cc99b730c7349f44430e0e76ac226d593ec98df80c127d938c5a743c0630db1d6279422bda71a72d661cc993edb83564f8d5936df82ddab436462d396b43d393b428e6dc9c89f3b4284af93b0a12764f98a88ae61f13b421ee6a22093a1e34e27db70c54e4ed5cd83 (by decide +kernel))
      branchBlock1
  have branchBlock3 : Impossible (0x1000000000000000000000000000400000000000040010000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock0
      branchBlock2
  have branchBlock4 : Impossible (0x1000000000000000000000000000400000000000040000000001000010004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df1ff3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 9 12 0x21f69c44c44d8718757c31cc3a7660dd1191102b2203ac0adf8816317359951c1d2d5991336026c693b5c16dce886fc31c90d274cdf511f19b14726626dbf8159104ce0547c28f059b740c4db9accabe04db32af98760d810226dfa8e0af4ed8719928e0e6b0263b6e0735811cd86db764c4ec6dd0369c2062bd73082da736e87dcd3edab4e460451dab61d5f70545 (by decide +kernel))
      (replay 6 9 12 0x1b7306a2823edbb32c08e88df8c19f61f33ce6dcaf18e40a314814fab4e1da314fabce40adb9aa6db024ec6fcd38b5515c106190323143687dcd073e19665736040ed64c6061f77c7461b4ed91 (by decide +kernel))
  have branchBlock5 : Impossible (0x1000000000000000000000000000400000000000040000000001000010004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1ff3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 8 7 14 0x4cc0c536cc1a4eadb0211360c49c34ecc8c0b6e8986acdb8db9da61d0f7055b514322c0864c61dab7043be61dab60c49cdb8dbb0639e4068799b08916ac1b5619330e6dd05b4e0ed16a4787693e40687847b0ed5b82a28705871c157c326df9871cd21974db756c1dac88c8b0ed5902919816ed5bbe6dc6de1b8c48ce297359b077df96ac8c50cb82c1b0289a8e0648e0b02afa662e67e4c890f0d39b7192e89f91c136ec0abead8c886ddcd604226af90f089c52c0b82a3887947076a1e7358160d3b (by decide +kernel))
      branchBlock4
  have branchBlock6 : Impossible (0x1000000000000000000000000000400000000000040000000001000010004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 8 8 16 0x10f98728e6dc7e443640686cdb514fcae6147266b9879da70f2c36db8735b76055b0ad85cc99b4e2e64cde74169c9b708918a47cada8e2e62b6db81f582cfca064495b23e31547605cd6ad5f6645cc21f0d88790d89b44c7e5036ad470cc91f18a11e912cc91f199315476ad8160c20b17386c82d3369d8103a8d398a0ea1121d5993b5816ac6053b04ed8169c2195842c23d8aa1d43c886c1a62a8c543681857ae60630c50aa6d857a3ead8df8316031bf86da71df40686dcf40d5f2245cc3150da2626686c36c8fab6af89b1d599605ab51d91 (by decide +kernel))
      branchBlock5
  have branchBlock7 : Impossible (0x1000000000000000000000000000400000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 124
      branchBlock6
      (replay 7 13 13 0x27c27ddf04fa1ed3ae658460c51440cc1a4ec3881849c75ad624e04fb5693ad660d034e57315b1275cc34cb9c36c8a3e43660c08fad626e0b1bf13624ef99cf40d996454f00f989f5cd0f64d6b10302bc4fc627d5735ad39705370c898311e1877050f18358419330628e60d0f0c561d5b1835cd6b47c6454f4e53b (by decide +kernel))
  have branchBlock8 : Impossible (0x1000000000000000000000000000400000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 7 8 13 0x1d68f95f049d6b276b989d8eb57c5cd8311361c61cc18f2ad849c62ad657c0f2adb069b99105aabe0c557cc1ab64dcc8b0229e35666ca783a64d8eb2b6a7bf2081936a79370e9a9e758df889b0e40c75ab603c9d2898eb66d8151c24e6dc99abe29e64547063abe51d9b1a733621e3161960426651da57e53b1471cd60413b1a71a786d4f0794dd0f735f960d61 (by decide +kernel))
      branchBlock7
  have branchBlock9 : Impossible (0x1000000000000000000000000000400000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock3
      branchBlock8
  have branchBlock10 : Impossible (0x1000000000000000000000000400000000000000040080000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 7 13 0x1f1077c77c62ae65849bb6ecd84dd9b2d623351c39e5ad1f5ccbf94f26ed588191f19b2d70db7eccb9a1930e696186cf8b0ead81b764e1b6fd731bf2663a287d871bf5cc6fc745875fdab1d306dd99735390c99994cc874cca72b9ad61736fc37eccad620639d931bf0df9cf40439a75a8e9982bcdb1a63ad6b6ad377046dc61c5adb76fc37e37f0dae63be3330db36f39d303b4ef23ea29990ed4ddab05acd5b32df9b77c5a9 (by decide +kernel))
      (replay 6 10 12 0x11f074d02a8f198382b9bce6a4e99b787d5b0d491eb32ad8d4a670d83326054709b5ccbfa0247c51cc388f8c549d330cca023154f6ac6659b0d4b8226979c349ab26609c9a93161f23d86d5b0c553c53d1f6656b (by decide +kernel))
  have branchBlock11 : Impossible (0x1000000000000000000000000400000000000000040080000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 6 8 10 0x382ac8e889cb021bf1732664ddab1395ad99336acb9a3562722b69b96b356e08ad9ab1473ac44c9bad6db8cd8c5735a9 (by decide +kernel))
      branchBlock10
  have branchBlock12 : Impossible (0x1000000000000000000000000400000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock11
      (replay 8 9 14 0x2b68fa9e18756cb98ef9991393330db366ac77ce088797386c4c686dab2b64166dce7ae6cc8ccb36f89a940c436d590d8eb5fc44c272579d6e09a94dc081c36c8a9e173664c8b560d31d349c34c74d2739e81ae63a640d8756c49c644b09a98759b3e4644734c8b321131de3ad7326e069b0ead90e8eb5cc9ba72e088757326ed4820520527dc1322939135cc3828a4314e78cca3e3bd7349d5b1871de0cca263bd0eb82b9a8a21d5cda91733226a54f3e56b1610b5ba2a78fcb9a33639a7596b6a511 (by decide +kernel))
  have branchBlock13 : Impossible (0x1000000000000000000000000400000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 9 12 0x1b7745911590f91d1444acb6ee68b988798756cbf89ca1d3e47e42fe9cba2888a384f97361cbf8c997f2053e2c38c9b7e6ad393a628e1dad59d34dd5970470462818756c8fad62d69bb82768af937018ad5b0e5fdd12c234a9bb6e2fe21d745870ed4ddc15640bfab25ad1f29e2d653d157443b5370e68eb69ccd8a7ab61f369c3bed394f79d3337e74d61445a9 (by decide +kernel))
      branchBlock12
  have branchBlock14 : Impossible (0x1000000000000000000000000400000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 8 7 14 0x3323f30d961061d1f26e9cb820a7874e1b49c9bb322be5fc436cca9e4ddab0b728e4ec21940cc521b47c9d93e74c74c62a6edbb9a39a4e4878e68691cd1e49c8879df2729db0e39abf90e83bec39b72fe4e5ab7443a63adcd2723ee73d33665731cd2724ec999875845fc77d01a7213b6adcd4ddc156486c23ec394f21d47aa38d39bf36e1876fc3bdb73bead94f1c14dd6b3b436e6ac6961b744f886390d9ab2664edcd1bf3a621e9dac20f8c56914ed4ddc1565a9 (by decide +kernel))
      branchBlock13
  have branchBlock15 : Impossible (0x1000000000000000000000000000010000000002040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      (replay 8 7 14 0x40a3566050dc7a34a706191b75ac32462a223823e224e3e28191f87420306979d736961909994f26e56da586d010ef2fe0f2ad94f27629e33669cdbab70da2a2664dca787d14f1e4c55644ec58477d5b1735fd471994dc6654f0d292769c69d0f1c161c24e40c88b7e9b877c9bb56a38b9861c93b7ead893a6ecd849df1356bf9028c3be23e2445376dc86ca38ad97323d86d0f11eab626651c93ae644451c87a76778d593b031b8227d735fc28e86da553c2bc6953b2229bbceac8f3a056a4ed (by decide +kernel))
      (replay 6 8 10 0xb0b0e27228e3bc6fc4e5cf36e8fab2b9851c9d89cab2b9afe0b9b7e5fd594ddc1061cef23e5fc5fd470a3bbea78db9df23d79d37695a9 (by decide +kernel))
  have branchBlock16 : Impossible (0x1000000000000000000000000000010000000000040000002001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      (replay 7 8 14 0xefb4ebf94726e2fef8b4a0f889b6dd5b34a73c66cf96445fc51c2b4ef2fe61d5b087ab65fc47c356e6afec38c9ae6ac8a3873d3928e37e6dd0f0df9cf36eb981a69ca8e15a1a6a3b4e6ddcd1597c4ef56c10f734c3ab61f36fcf39cf5cc61c87ab28fad618751c64d7f4ddc116b2e661ccd8d3a050dfab6b59370db9cf5ac39ead8ac881a8ebf91f61c30e5ad474de1d70451cbf94f2222d6f89610a3c3a8f537695a9 (by decide +kernel))
      (replay 6 9 12 0x5655b23edb8c891f16b1732b647cb593374da72b2e08206ad93729e34e6acdbad6336998aa16129e7c8c22b23e816b3bcbf94f2b64ccd33e4793147040f2c397f56515 (by decide +kernel))
  have branchBlock17 : Impossible (0x1000000000000000000000000000010000000000040080000001000010004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 6 8 9 0x1848f9ab5cc36ee986ddd335681ab653c69ccd8e0ba66ad3311f0c31a626d5b29e1b7604d582aae6644a78f6b588191f1b756c1de26d5b23eb594f14f4cc79 (by decide +kernel))
      (replay 7 9 15 0x938b5b6e74d7320606458144db70b5b3293ab617f3a6e0a660c320329e3365ad272031b753c36ee996b49d8134d5b04d8cca9e69ae647a33674c6650d9c11c16dd4734c2b66fc664432b5b82f39b734d7344c22956ca7973436df8436a3bca41686c24eb595902d461704cca8f0191e0796dcc393653dab0c0bf2875d340c0f2b994f17f17f7045fca7b5647a66808332332b5a06938665015651f (by decide +kernel))
  have branchBlock18 : Impossible (0x1000000000000000000000000000010000000000040080000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 124
      branchBlock17
      (replay 6 8 8 0xf39b730ead9ab0aa38235670470533404690eb1a736e34e6dd8756c186ad93314f0c356d1518ad584cd0117f2b68a8c566c79 (by decide +kernel))
  have branchBlock19 : Impossible (0x1000000000000000000000000000010000000000040080000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 4 6 6 0xef08f94f1e4eb4541f4c5 (by decide +kernel))
      branchBlock18
  have branchBlock20 : Impossible (0x1000000000000000000000000000010000000000040010000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de8f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      (replay 7 8 12 0x382c38bf874d61074d471deadb6e2662b61da89a8ee0b0e1bf3be86c2bc51a1b79c28e0336c314207019da4fa6ed586954f11f1df1f16dcef61c6acdb8d593e6a46a5114dd6b15b0a38ef26e86d61694d4b3638219b51c66d3349c1a42b666c79d6b49c16acd905a66d294234a3ea020f21f4c50e0b562036ac77e0b69429e3bd271ab0ef6fd0326edb818a8fad613e436578eb4dc2d6e09a949c66444537695e73b573 (by decide +kernel))
      (replay 7 8 12 0x3e230e5fc61cbfa6e1871b6a3899861dab1b6a39de2721cf3ce9cad64060af4e5e761d1f0779822dc61cdb1d630e578c986dbce6fc9f4dc18749c9bb563ce6dafeb9b822b65accd9371bf0999de30e8fad64dc7c5cf5cda9 (by decide +kernel))
  have branchBlock21 : Impossible (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679fe9f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      (replay 7 10 11 0x47c53c53cbf8e0b0e89b5614f1c134a899b6b98382938705ab35289b0e1a544c22673c77b826a5275cd5b093ab63326a51366c24e3ad4f17f0c553dab2b629e56d871ab4363567c475c163ca3e6e08d29c16fcd48ccbe30eae61bf794b0889be21b73be938db99944c66456da53f30db9a6a59b40c0cc9b6e0ae610db9ae0a0644c33236dab53c16ee685cd0d96ebf856caf704eb19b6a537 (by decide +kernel))
      (replay 7 8 14 0x1de53c22222ac387c9a64dcef14f1733e2938a781ecf89f95cd2786d030664349f23bc3cae09a518a7c443213a699f2315f940d7308f9031ed8744d5b0c52b618aa7933062b56c387794f1a510e9f940dc11a53f30d8c544d7336c7583be7c5b710366434a7c47986d271d61a56dc1a59944d9b (by decide +kernel))
  have branchBlock22 : Impossible (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de9f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 8 13 0xc887c5870a38665473bd455cc34c34c5789f66475a6ee08d2881877ae630e5cd1f0d31d69bb822261a649d0319b3bc79d01a3e069142d5a9e40647d371f11131d669486c1a49f49de75cd9903be578ef19947d5b0695cd270cca4e3bc15e8990f09c9b744cef0ef15b35679c9f03bdab87443c285ab8159949d735146654f3e449c7594f445cd0f886de0507cd473bc3ad1f875730f99a62bc75a6e73ced0c5445a9 (by decide +kernel))
      branchBlock21
  have branchBlock23 : Impossible (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de8f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock20
      branchBlock22
  have branchBlock24 : Impossible (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock19
      branchBlock23
  have branchBlock25 : Impossible (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock16
      branchBlock24
  have branchBlock26 : Impossible (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      branchBlock15
      branchBlock25
  have branchBlock27 : Impossible (0x1000000000000000000000000000000000080000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      (replay 8 9 16 0x1131aa016e76a8e898ef09f4ddab5842d628e20240c75a6e3bc879b60a24fc0609f4dd3b5cc44ce99731734ed7f865c108788f8fc816af8b7f01a062022024f87d8ef5843bc3bc9f28ea7a66af826644cc127d376ac28e4cd1311343673cfc889c6244449cfcbe2ad8e98eb1ab44c818899f149d7f0999037c488a6ecd8cd86acf957c66c2663ac51b567c488abf019371f153d6b1df0f2b4ad583549f49cdb901b9e4064063ac1f5f951ce988083496b26e76bce8784488f8f3a6605a887ad6e0c06768d27cae6cc81de6fd736dc2230cb9e24e1c15cd3779da9 (by decide +kernel))
      (replay 7 8 13 0x7c41ab276af97f13311351d8715b17f11315e4fb569bac20ef51c2dc698eb0c11a64fa6e5fc28c51c8f06298e27240c1469cad6cca3e3e277836c7596e3bc3bc818db1d647a6e20626647c9cad64dc9f0ef073834ad6cca3e11340d4714713e9b861d0324e3ac9b93b10324e4ddab5fde5865737040c57c5cf16b13b2d6c38818999cf5ad7307389f64d37705a9 (by decide +kernel))
  have branchBlock28 : Impossible (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock27
      (replay 8 9 16 0x3321df26ed5afe1010e75146acb58eb4dd935cdc111ea8a28abf91e8808ef4cd6115b2e64dc1474cdab2e674d616941f9585151f11f15ccb08f8a6edbb3640a093853d0351c9bc56f9a1b7e426f158a7ad605ab024dd9b44c4e50c8fca1940482ca3a9e99bce23e0dbc628f440447a80a8e5aab61472d54f2fe13e445376ac7c47c63d11328e4456110311321940cb55fc40c88a6ecd83e30ca0253d6b80d9973440cb993719926eb59a51f18f5a91f934a0a3b26b98c397339abf96117f32627d377045847c63d6a53b (by decide +kernel))
  have branchBlock29 : Impossible (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 9 10 0x35221f049d5b29e4dd81405f914514f276b08f88c911f2064fa6f188d28349df436fc9c1865cd (by decide +kernel))
      branchBlock28
  have branchBlock30 : Impossible (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      branchBlock26
      branchBlock29
  have branchBlock31 : Impossible (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock14
      branchBlock30
  have branchBlock32 : Impossible (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      branchBlock9
      branchBlock31
  have branchBlock33 : Impossible (0x1000000000000000000000000000002000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0ff3c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 7 11 0x1ce28a4389f57c252814814e8a3d10e778819ceb0a76d5840c88a4e0835393ed275646acdb906bce27239e44527814faabe36e2263bc88bce30249c39e7da7302a76ad8e78875d11f77d4e7ae6069a263ade739e1823ae0557c2c2818eb1931d673d1339d47 (by decide +kernel))
      (replay 8 8 13 0x89a8e3564cc44d4773c1456dce7933122a52515e744d5f13315f16b51db70ac91e93b4a48649a61d3ea8f54557de713328ee79de080a66af9470d5879d594cd5f1cf13321c79ce7a76a39deb08cd84ec51d035cc87b6e33636e2e6445e73bda71a70c889f49c8f4fa911815ab0b5c327d422634c81c3228cac9f53bdb711322222302a3d0c0a53069f51b90a112769e0d11324f1e9114cde757c3a2819111113bc33277d5f3367460d0b595f1d151d9112727211149d3366e3d73d5b (by decide +kernel))
  have branchBlock34 : Impossible (0x1000000000000000000000000000002000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 7 8 12 0x56c47a7d5451d173c6dc5cda707461d5cdcf56d6b044c81c3a73d4504fa0622251a1e07e63d6ace7a064cc64ce7a2673a8e2c22c2faabe18e2263a2e79ce57c57d3310f2be1f50f24d91339d473ac5fc3248cc63beacc86ac9998e7d8226356758c78342263adf17d59957d59 (by decide +kernel))
      branchBlock33
  have branchBlock35 : Impossible (0x1000000000000000000000000000000000180000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67c3ecf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 6 12 0xafb262768158704a58780c80c88c0a1a6fab6e0509f5705730698eb43e253069f557c6655947c6dc31d4f0e8c1a8f81ed330e0ab2699de9d84a49f0d31f51179c48a446031b9222745e7086d4713e69bf223d3a2c38dbae644605079d731df61dd1835cf (by decide +kernel))
      (replay 7 9 10 0x7ccc983e51307cae677b9e36e1f2834e89f57cc2e630289c06e7ad63e673c14273d1f5aceb089b0e3e63e675bea64c2b23ad9373d33044c875069f68fabe2be3ed4f094ab2252266ac9b6b9839d4f10ea0321d86d5f47c1b629e44cbfc3ae0ae6758af9cf29e06d8c7875c11d6bf8af9cd29e1593e434cc10285933047b5ccef4ede7 (by decide +kernel))
  have branchBlock36 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67cbecf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 7 10 0xdc95f6addf15b2263bc28aadbbe21d77dd161c1dee8874427d453bcafb561f31d67c5ab3a23e63acaf9ab7d54f09f21977c4ec1de53d03695d10c39393bc276445d153c874afbbefaab6db853cd590eab6a28d28c98ccab6b98adb0e2e60d31cea3b2228e47c80c6e49da0577d5b61e1d745cf (by decide +kernel))
      (replay 7 8 11 0xc99912fe53c584a79131cf20639ea79f223e5fcc894f3adab0e08a2887ac2a7bce6dc29e69b9e11ebf2ef90eb821a6e7b0ead85854f1591d625956ca7b0eef8b09912fe0fb21d34cc8c3ead94f6dc29e738b998729e7cb9e9d87d44fab618627cb99de1b627d4f2c203e57387c6ac31d932063ae1d5146ac3bd5b1d60f934c75869a76f3ac2db820d8a4f980cf8853e337d40b71cef3ac21824fa66ef8f39f173d5f (by decide +kernel))
  have branchBlock37 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67c3ecf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock35
      branchBlock36
  have branchBlock38 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67c3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 9 13 0x34e47a69c5fd3b11327647a4461b57de77341336e4266f3a1d1ab13675beaaf8af93315f06961d26d871d6a3afe3723acfa839abfbce9d85fcafbce7d5330d326640c75a8eb09068afbea3563eac38af9871292be99a3d79db90c3a521d640d4714730e9dba2adbbe3be7e43a30e9597c409993b1d68f89d9df0eac244c1f144c949d187573089b728f44a49dba2bfbce0a3bbe3a28161b8f4088bbed393b7460d56dcf (by decide +kernel))
      branchBlock37
  have branchBlock39 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      branchBlock34
      branchBlock38
  have branchBlock40 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 8 7 12 0x3961a729e3d8d394f21c4f8fcb368adcd0f8bbe3e2e5c7a2530686dc3ec73aff0e8e59e70a398777c15e3ad4723d4ede756c13f02afe1ce0fb1ceef9cb0e779cc753da574444c69c18e75b6e8f8d3831d5928adb8afbce77840c56533087b829d9deb08d38705df61c47c27d0f6dc38249cef09db82c3bcead83ad5f04a4b0bce1d6efabe99afe1f71ab16b276778c98878e76ad7f2b61ce75bbe2be43c758e779cc71e71e743c7dcf3abe39dcb53df5 (by decide +kernel))
      branchBlock39
  have branchBlock41 : Impossible (0x1000000000000000000000000000000000100000040000000801000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      (replay 7 7 11 0x25215b2d63ea22ef8948c9ac23ce88b96fc85ac7d16a2d65685ac8a95e2525acc115925275942d28808e91ab113133326a7b963ac51ca7a7628e4ece5ab25aca116b2518ad0f8808e98ccc1879cefc560c98eb51d018cd0f9839143a511735c1 (by decide +kernel))
      (replay 8 7 14 0xf2ae660b4e326e5901888b7e222e5b9a1d60c11d6b0b96d28705470778eb39ea395a19b1d6a39835846447c5cf3be322585cb113326585c130430672df90c1705cd6e410f9cf51cb586e4e5a8e4ecb59363e8ac8ac94713ee094260819b34e2fee5ab234a9d983584c173456ba23f237237e1423ade71bf3ce77dab3723be9d983745a515f2b23a23a54773c7e41612d651dd13066086ad6128e28e509d6d2b971e82b42b6f99cf3ce39e7dc88b9657b4a7e416e5fda505acc993673cc115a8f9d639e57c6955944e0d (by decide +kernel))
  have branchBlock42 : Impossible (0x1000000000000000000000000400000000100000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 7 7 13 0x37e326f3843c69c3e80db712961d4734e37e0a130c704ef9a60ad22269c36f38508569a6dbabead840c9988fd737cd470df97f5ccafab2e586fc34de757c30ed2844c9451f206445cd7e5470ef8d2afea387ddcb3be86d5f15f5653366c326a3864df93e6d38f9b7e1cb34c324878748a115a69ab63e6dfb6e34e43ac9864cc115f4cc3a4304a12692b4d35fc2851179d3b (by decide +kernel))
      (replay 7 6 10 0x6e547039d7f79d3b14f72c72c1a6d397f08790e9a70f9a756c64c43d5b1131d6bfb96a38878d3887b26a3873a9e1bf29e87ab60ad1113a47cd0da3e698e75fd3b70464c77d871bf0a11a6adb6e15b4ec899289ce1934ec2230db362b64cc2fe4463d44dcb34c1f4eb79d5f (by decide +kernel))
  have branchBlock43 : Impossible (0x1000000000000000000000000400000000100000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 4 6 7 0x3be61cf39cb7e415b1d702a8e0b71de87a76875c1 (by decide +kernel))
      branchBlock42
  have branchBlock44 : Impossible (0x1000000000000000000000000000000000100000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6787ccf0799e4f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 270
      (replay 7 8 14 0x51cbf95b1de0e0a26a3834ad59f6a78888a394f284ef72c64c77dab087d476acefb0e0a7b56af8c8927ab69d82b6e0c32a3b6e23e3bc66cc3ab62763e680c47ceb51e1973c1a63ac4cc61d131b721f6ace59a614247ceb51c2fe7d8d34ecf909cabe22614275a8ecd89d9471821f4e779c285836e451c47c778f3869d131d68f869df30c179cef51d87079cfb1d639d7f60c0ef51d871471e74ed7f6940ad51d7f0ad47c2b4ef73dd1 (by decide +kernel))
      (replay 7 7 13 0x1d6a39132b64ee05087a76142304eb60dc13f30f83bc898eb27660e297442066dca793357c40ca78d3840dcb34eaf99b1a733657c77b0e99ab20fca0680857d0311534d1f089129564ef1b944c7e4f3847c77c0615934c77c36e7ab63becd8405731f940c40d4f0f3ae622a998fca06778fc8c91f934d1372c1a61152dc69942898508d347ceb51c1dec98ac8eb6dc2be3bcb98eb6fc57ca78ef72c28e3bdcb66da54ee19 (by decide +kernel))
  have branchBlock45 : Impossible (0x1000000000000000000000000000000000100000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 286
      (replay 5 6 7 0xdc86dd3b1131dea3ba22be0c144c182509dea3b96d286ac53d3330679c3054772df9 (by decide +kernel))
      branchBlock44
  have branchBlock46 : Impossible (0x1000000000000000000000000000000000100000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock43
      branchBlock45
  have branchBlock47 : Impossible (0x1000000000000000000000000000000000100000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 9 12 0x43c7388766939e818c0a2636e28ae7ae61229f939e89a8ad58db9cf1cf3f27cd2711143c6dcd387461d73d7356c9d88347e63d1f37d5030f9bea7489d906a3d1f37d5033bc898fa83bdd1694744404898749df0eb9eb981456e4b9982372748515733bc7d39d47028e899d6faabe1f65cc7d4356e69f65cc7c55f66559 (by decide +kernel))
      (replay 7 7 12 0xe68f8abe1931f2226758c98875c187c2b470456b261422b5ab3acada8e1f11b76ace7b26b5a8adc85ccc9b4e32261c73d730e0b562fe3e647af39cf64e1b6e5471a517334a645cf5ac9dba217335621d87d4551c1f4569455ac70487573088b82ad8416874914eb5ccadb82b5b4e1d215a564ef4ec21f2270ea8a2336fd9957df5 (by decide +kernel))
  have branchBlock48 : Impossible (0x1000000000000000000000000000000000100000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 4 6 4 0x515b911eb4ae887e5cd21d705f5 (by decide +kernel))
      branchBlock47
  have branchBlock49 : Impossible (0x1000000000000000000000000000000000100000040020080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccf479df0ff3cde6f87ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 7 7 12 0x645f36fc7c4c8b6e14227269bcedc869ba220669c5ce1f1e73571986fdf33562bedbad6fa8372a2b8216b705d11d10dba26a2beac381f31f340dbf21f284c3b4af2c1a2518ac57cc38a11a53f281c661a56dc5ccfcbe648a8184a5a52861f1d1306433198698699430f869cc1c8afab82e6874864c28cc311134ca11031df30e72ce932432661da50d5987306ef9cb7e4c11f63d (by decide +kernel))
      (replay 7 7 11 0xfc9a677d0f0c39f369472c57c87a3d30eefbf28181cd8650357c3971498343c34c75afe21f187875031df3ac87beae0848afaa3d7e4664bf86dd5f30eefb4a21e2be30e79db934c34d7f15f34efab828986e48359b13b2223ead598357d1e98777c83477cf39838f5cb02270fb0ea29f5704e9 (by decide +kernel))
  have branchBlock50 : Impossible (0x1000000000000000000000000000000000100000040020080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 7 10 0xe887e58715f3eadb874bced39831f51df0d3382f39b769c34dd11b71f577d838a457c1456e5c112930efa81b627c3195ac3ba269834c6959b2be15a26c69b0e60ddf17330ee8c1a0f38eb57d990fab827e4d330615f1d6cc8fc8fab82383229a660cad7361f (by decide +kernel))
      branchBlock49
  have branchBlock51 : Impossible (0x1000000000000000000000000000000000100000040020080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 5 7 8 0xad47c644ef0c8c062263be33864e8c3a2be915198e9834694c39911cb3a63d (by decide +kernel))
      branchBlock50
  have branchBlock52 : Impossible (0x1000000000000000000000000000000000100000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ffbcde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      (replay 7 7 12 0x15f1df1e739e8fb4e074bce6dcc3b4a7e44370e919c1a323228f2c7ae7a5208cd0dabe60c1bf86d2721b79da730efa90f85acc1bea8f52772df91cb2be3a2c38df877b0e09f15adcbced3857db70eb69c4ecaf875b4ec3beae083a256c3a1d23be3d73d45 (by decide +kernel))
      (replay 7 9 11 0x34e61c9152739e2fe382d3ab20ef61c28a382d3c5228a38273da7915271870eb19949ce7b4e8fad611f80d0d8c111f26d5f30620d66ce92291d11992be4a60d10ead6332af9837d5270af9a75acc19d61a73ea33706a4e24531c915cf43c1b7834c71d10eb1991f969ce8c3706a4e7d866c57df577cd3a3e3ce60c60db71cf69cef4ecad (by decide +kernel))
  have branchBlock53 : Impossible (0x1000000000000000000000000000000000100000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock51
      branchBlock52
  have branchBlock54 : Impossible (0x1000000000000000000000000000000000100000060000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4f9df2ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 7 7 11 0x21f37e1bf734fa9d16dc1117cdbf12907d7461f72c7444a4875d186c664875d180dcf0266fab4ee58f888993b7d5b709da52f3abe3e239a48afab82ac843e57ce5b56182565e71f315979dbf0e5a1f51c7c95916b7461d20b4663ce2bed59bf87d0ebeae085643a2b59cb51c6ac9a5473e61d73d45 (by decide +kernel))
      (replay 7 7 11 0x999835645144a4a293673d5f1a51f51b930672e1d70466ce5b9ea38ac8d58c3b7e565c107c53337e60dcb1f11f172c4a43ad456fcc1b6e047a52d28182dc9f5515c179d5f1e53a256437e6aca3c3aa2b9e8981a6e69d139e39a0c726dd139e75a8e2be3eac18af9d6ac8fa8e89cd3ace7a8a34a04fb727449150ebeaa2b822520eb875453a2e7a2639e0dcbce7d4dfb6e73d5f6451f (by decide +kernel))
  have branchBlock55 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4f9df2ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock54
      (replay 5 6 7 0x1f5734e89df1d173c4cc25286cefc1ac9864c89bbe3326ac735930c13ae1b7d55f (by decide +kernel))
  have branchBlock56 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df2ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 7 13 0x89b9660c1cb3064da025149d819b79d9336e60d4544cc1036dcd3eab986da666fc515ab0a2b9a7d40d379ce7a8e89b963f21362b61d41a3ce77cccbeacd844ca2beac19f237e28ee59831296e470437e60d4544c1a724f27cd33330da3efa9d60f8b3672d470899f557c1d6b98e58c3b2605a98ee59872bed5c3aa398370559 (by decide +kernel))
      branchBlock55
  have branchBlock57 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock53
      branchBlock56
  have branchBlock58 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock48
      branchBlock57
  have branchBlock59 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock46
      branchBlock58
  have branchBlock60 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      branchBlock41
      branchBlock59
  have branchBlock61 : Impossible (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock40
      branchBlock60
  have branchBlock62 : Impossible (0x1000000000000000000000000000004000000002040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 7 9 0x1f6adb6e08ad5b47db739ea38a38ef9c11e786c77df92dc704dbab68783a2336fcb26878fa9d11452b22b244a1edb8604fc9f2044a1ee0ba210f73c43db710f705f551cef0e88879477e59307cba20893bd596dd7f (by decide +kernel))
      (replay 8 9 12 0x1bf6ad5f0fa91357c30e79cfcabe77b3630e30e6dd1f18736e8791111f3564443ec3270d86e61b61d1318747d9b1f55fc40c40c9f372dbabea28744faa3e1cf36e8fab61df7442b6dbbea77834d930e79de406ada1e1de56cbfa06a2822a73d7f1cf09b61c6990f56d1f0a11ab2064483248910322a6dca126cef56477cf39b70dba3e77c56472c6e4d5bbf01a1eee8fa9591f18adcf0c39cf35618772d9334c3be8f8455df6ad0f7e40878d327e2b774fa83e4d306a8d22250f744acb828982bc15e5090f7051309b13e43c18ad389f2851f3ad47 (by decide +kernel))
  have branchBlock63 : Impossible (0x1000000000000000000000000000004000000002040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 7 8 11 0xd5abe0ef6ac888d38c50c090e564ef4ed0f1cf32623d564112ac9ded581f240c86df92b2e0b4e0b75643e45ba263a2112ac9ded5b0e0ef18ae58ac8455df16e898508ac91277b5608abf30d8759f92b22b277b82d384fe8adc17d5cf43d471f50e0a1ee8851d035657f (by decide +kernel))
      branchBlock62
  have branchBlock64 : Impossible (0x1000000000000000000000000000004000000002040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 6 6 10 0xc113ec9b721f6705d10888c118adbab22222062063ee1b0d3c36a78396a3a063724fa264a48887445fdf52b53b64df9 (by decide +kernel))
      branchBlock63
  have branchBlock65 : Impossible (0x1000000000000000000000000000000000000002040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock64
      (replay 6 6 11 0x62ab23e2e79f90c574456c9bbba1b72722729bab228e4e45649dafe4ddd114714761c9d809f6dcc56e5812b221d51d131594dddd1471f928ea78c090f4ec315591f90c5565377d5c1 (by decide +kernel))
  have branchBlock66 : Impossible (0x1000000000000000000000000000004000000000840100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 6 7 9 0x3e4d35ce1f069a3e314eb2051d61f30fb020eb57c2038659920369d0f0e5a1f604d37d45cc69ba2072cb76650f1a734c40c432cc8c120634ca13bc5cc47cd331559 (by decide +kernel))
      (replay 8 6 14 0x56420b31d93032687b72fbb56e08c985b8564fb1a62b4c70c70744fcc3e6990e206ac9de51dab77c66c19b34dd13eaa3be618e222778ac8fca0351db919b1f33bea3beae783a27d51f1d107d1a5745f33ecc70b706e4cdb02694af1ec32632660a1e0a1564564cdba27d8448c09426990e102a1f47adf9f5604d28e8b263becd93677bce2b62b21d13f281b4ed58898284449a63a27e5933bd470ef1c1372744949f60c743c8cce89f547a87cd31d6c085b87d98e10f14734dd13bd9379dcb (by decide +kernel))
  have branchBlock67 : Impossible (0x1000000000000000000000000000000000000000840100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock66
      (replay 6 8 11 0x29e73ce08d28698e7705f519314f19339dab03e5330ad3ada514f64de7057c7c9a6ad873b560d347ceb6dc39c4cde70a7bcec9bf20fa1033bc7d8e7315596e43726ddcf3821a70cd98e3ade73ec64ce7695d1 (by decide +kernel))
  have branchBlock68 : Impossible (0x1000000000000000000000000000000000000000040100002001000000c00000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      (replay 8 7 14 0x326f38142664610ad1423da1ed3843d731391922255f1731a6e8832643e43f01b567c90e21e40c18a439a6445f5605b70faabe36e7441d13967c4d36dce7b02b9834dbf0c721e1f16dd813f2fa8444c721e0a1112e09a6e8b26a38d38d585cc8969d0f0999030896ad5f1a739eb9a8e0c50e5881c06d5912af8508895cdb7564694c990336e0d33e426c698f8a0644a8e03593a2be87c9b04e8a11ed470db9e73570f9cf3f2744873e423d7e5472243f2df8f8b6e445f56043e434c8198a27240c3e287b6e39e7e5471ab1ab4327c5b757c895659b (by decide +kernel))
      (replay 6 8 9 0x1a709998a64d590f3abe5cc57c39da56ac39ce88fbb960e7704e8bce2e63ee73b9ec9a8e0afb561ce57d936e453dd10b998aacb6e1cb39e998db9477459b (by decide +kernel))
  have branchBlock69 : Impossible (0x1000000000000000000000000000000008000000040120002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      (replay 7 8 10 0x14f69487c2b59b0df8fa75abe39e0c97340c97348f31c3be5b8438c787cd3bcaafa8a47ac08e7840cb7695d10304225812dc6e4d2b4e8f8f890fb320fa3142dc4395adc8cc8e68694b70a318e4395a10e28cc54e58157c1f2dc87dcd3436e8862915b9a6958153ddd (by decide +kernel))
      (replay 7 7 16 0xeb0efb9a3baa7a0621940cc957c332564c10dcb2253cb709b16e31d1f0ccbea14653db934a7487498a878c88cca1e1b91bf222faa1ec083323326e5a72bde50ac8af9cf795a73bee682bde539ec88fa9cd1e51e573d9143d130d39911a744db93a207c8c539aee85b8e918afaabec085b9f51a77355953c0c11428ac4e4c8beaaf99b37e336d38e0c3edc86e5dd10cbbafab020c118adcba239e66cd38c55643151147cd3 (by decide +kernel))
  have branchBlock70 : Impossible (0x1000000000000000000000000000000000000000040120002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fd3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 9 12 0x6e59b32215e3ee77c7361b73c7d4dc9a5066cd29132b8cc8b777dcd04d8c99f319386cd36fc694d5bbe73d9143d131cf1ab19370457c694c9a1e1ab326dc99134dbf7741d6af866cdfb32878d599b3263369c9a6e6a3e073e1b734142315cd7050f07c9f92b23ca8181f269903775816ac73c79431df91f518a4461b7340f973462a1e39a638e78e7a1e7e5f57059357d4f (by decide +kernel))
      (replay 7 8 12 0x64c5b9f6f3abe0dfa7253c18eafb4a1cd05689b705f553d9379d0f06e51f31d9b1593ca1b9063b4a73dd10ccb4a1823e8c5564fb53c06298f058252564e8b4a63bce2e6e79f634d1f10db4a1e52b43ec628ad77d1f66da7 (by decide +kernel))
  have branchBlock71 : Impossible (0x1000000000000000000000000000000000000000040120002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock69
      branchBlock70
  have branchBlock72 : Impossible (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de2f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      (replay 8 7 13 0x4cdcb57c3564cc6ac72cd59f6a78ee9d10fa8fa720a13ec326f29d2105bba1df0e91130db9afcb268f88f8e89f90890e69a6314f97754f6ad0f69c47c53c1f4795dd57cfb0e5b7e3ca47c89840aafbbaef8a7b96d5a1e06fd137950d899beeaf8734fb8fca1d86d9347d9b73c1813a2a7b561bf794e8888bea8fb6e0896ac302ee888c361bf7746fdf534d930f9b021f3605cb3560c1356e5b4a34a7e4332c087dc26dbf22474a1b7e5dd64c2053e5cd0c11f2f28fab4adb9cf44c694e7875b6e1e56dc3f2df9b70e89f9445cf86d9347d47 (by decide +kernel))
      (replay 8 9 12 0x6fd9308fbea23e95db9102a3ed28ac993735a7040c2dda5735a723e39d9b15f0ee834f0da1f43287b9ac9a3edb80d37e4356fc96ee68e68305ab2ddb764d4f0e6a0660415934da739e0d339ed3b02b9840e1b1cb0e59cf2bd335cda51f339e3cadb872de56941b780d0c90cc368786dc8934dcd66c774d29cf0faa1e2656fd0e8875f708947df534c694e77041991c17d50c9121f2694225c1744fca1e0b536c744d347dcd10f21d1cf304e71dd2457d4d30b53f20a3604e88b70d51d22ddf943c0f9774705f5604e8856a197e4d37354f64d47 (by decide +kernel))
  have branchBlock73 : Impossible (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock71
      branchBlock72
  have branchBlock74 : Impossible (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      branchBlock68
      branchBlock73
  have branchBlock75 : Impossible (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock67
      branchBlock74
  have branchBlock76 : Impossible (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 8 8 13 0x2b6e78e69c13a21cd564e8b9ed58735ab10f1f53a2564d310c8744ad7c415af8be6e68e79c17d466ddd40d5b04798a75b6e1732b68781cf57e193a2432ac82b55f7e5ab0e89596ac2259b56d030285ab314744ad3ada50ee9ab37e568e087389e508c50a118a9483bc608c71ab3826fce76e54504498e1f63e28187d8ef21d28e4d89e6082b4704e7982dc9a615a75ba20608eb285e517f1d61d6a798aac83a54f39e734628314744897350f04a5cd744ad7e593 (by decide +kernel))
      branchBlock75
  have branchBlock77 : Impossible (0x1000000000000000000000000000000000000000040110000001000000400004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 5 6 8 0x875cc75b4e39ecd8d5a9e0d36ac758704a78758f9735ab19b3961d67043bc3be1d72dab61c735cf40d47 (by decide +kernel))
      (replay 8 6 12 0xb987db960e777d470e69a539e36e66df55cd1f29e0e5a06a38c986d9b951c64c734dcb56af8af99366c0fb2bd5f0b995ec3b9699872d33035b0e6e4734dcabe72dab53cef02023262b2bda70e5b0e0ef21da71b932661c815a727c1816641d443b72f2b36af87355f39e2be0afbca7d5b739e619de0ef9cf3f27d4c33bd8751c57c3821a6dbb0ed38e89b739e15f1b769c897359b47c23e444819931933eac0abe11f21b40da70d31ab3ba81a8e72d8753d5b (by decide +kernel))
  have branchBlock78 : Impossible (0x1000000000000000000000000000000000000000040130000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73ede6787cef87d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 6 7 10 0xd59cf37e2190db9a702942d386fdab10169c34e1a734dbf734fa8d38d3bba50b6eaf8df8509c11ab26d5f15f1477742841d5c169cd361c0b757c57d0f1cf34c57c6dcb70d3b9e4f8d395f15f39e5b91151ca17359b (by decide +kernel))
      (replay 7 8 13 0x15f19b1f161ce7a1e818cd840ce7b9adb8d58af9cb705871e5077d871f143ce7a0615f456db834b0fa1e57e571870b5694af9cf86c16a5b840ca3222afbbe50b9a32673c578dc877d0fb9ae599343c6dc86502b4e64d5f1b91bf24587c5b90eb4ae58eeabe1f934c7e61b1d640c57b4ec3b82a38326a3abe1a506991e2ddab2221a7356698dc9cb7d5c151d8753d13 (by decide +kernel))
  have branchBlock79 : Impossible (0x1000000000000000000000000000000000000000040130000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73ede6787ccf87d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      (replay 6 7 9 0x1ab3ce73d391e739ecd8e686d84e5b943dc11df33639a1f5cb2dd870a11120795b9305390c927c7d57c1c119330e73cb74e5a70a11a71a761dcd57c206af98772d4f (by decide +kernel))
      branchBlock78
  have branchBlock80 : Impossible (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73ede6787ccf87d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock79
      (replay 7 9 13 0x80d470e5b0e28e1f6cd823c1f4b73edcb57d33057c75a3ee6ae62e647c1e573d9b0e5b4e64ccdabe39666d874cca783be72ca3794111284eb1dd1d645434c2dd1561dab088b4a0fab6e86488b32af8af8d396e21b2dc648b56958772c2dc4783ade711172caf877e1f3eae7942cdb9a0f2c36758206699b93bac3b561871ce57e57073c3aa7b260ef90ca1ee6ae610369cc9abe1a63044372296e2bc304874af0c9c366acb753d8772dc151d13 (by decide +kernel))
  have branchBlock81 : Impossible (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf87d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 9 11 0x72c53dab3263e8a16e461cb99cb1b9396af86ac6e59361d4770439687889b0e66c5cda729e1cb22a898cd9ab40c3ced39ab39eb9a8e4560a13ced3ae61f63e680ca39b6d58818db9873ce3025cdbf18751d130d59736fcfb72c2061aa3049b4059b57dcd (by decide +kernel))
      branchBlock80
  have branchBlock82 : Impossible (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 8 8 15 0x53c6e4d2a8e3a21331ab51dcf66c695cb2240d36dd1f2e6336998ada0635639669caf9475cc998d38865bf3eaafa3e064b56d38d38dbabecd832487be2e5a06448af881b4e53c35635628c2791566c37213d9b3561462bc64b964558744c69c69db722b3966dc8ab5622b43ee59b703d4559b34c66cd584db6e15ed2857a2ab988adb734e22ad584490ca2acd8d58af94f6dc7c4fa8fcc32c3b9681a8e1150af72d7308ab5622ae5b0e1f969c57c73d1551c4543a2d29f972d8766d33285cd (by decide +kernel))
      branchBlock81
  have branchBlock83 : Impossible (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock77
      branchBlock82
  have branchBlock84 : Impossible (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 7 7 12 0x818c3a66081a8ec38f39bf5fd730af26644c794e09cd3ba2befca06d5840dcb1116fcfa8775bf1330af36e698eea06e583ecaf0d36dc704fca06d3853dab1f6d2b0e043d7326640c9b07c50380c897345cc3ec88a6615e2be4d9cf40cc566d5b0b99ab15f66c2067db96448d2942142629d6032477457c875cb6acc11f50307d39c09f1ce7d98209e75942f288886adcb25209f30ca7bba8186ad4f39c284eb31593 (by decide +kernel))
      branchBlock83
  have branchBlock85 : Impossible (0x1000000000000000000000000000000000000000040100880001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67d3ccf679de1f73e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 7 15 0x23e4447e50361c3ea81a6e21e0fa3147cdf561c30c6acd32223567cce7a069bb7218a1823e888beaaf811f87d0c9a643210c9a650c3ee082192b413e3e8872866534e1b1c18a462a1e039e77d81645ab36c0f936d931a68f838269830c5b89f34d1f222c9a2634e18177dab36e436e7a06af8f98efc0635664e1b06189b18ac98d347c1d11f2d59cf7ccfc8fcc360d318adb9f339ec0a061b93a440c6acaf3e440cc90db9f340686d21b7243669c4561813f30fa2b7348f1361d5ab3e4d344d87064e0318a698d58dbb4e3567ccc521b73d034dddd (by decide +kernel))
      (replay 7 7 13 0x1b911f6fc6048f816a605c143c73839a2b5a730ee0856b6e69a26ee862862a6e0c14048643e4fc83e50323f01c3a568c50739823e83047d18b1e877df93a22fee0828462a6630e34d1322ae6c3edc864d030d339e8f87e46e6292dc7387ca291150893e5cd0f9644d31150d31367cb0e8981368191364d37775ab (by decide +kernel))
  have branchBlock86 : Impossible (0x1000000000000000000000000000000000000000040100880001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 10 12 0x51b26372775ab43c15e7c8c90ef6ac34a6acaf192dc91161c9b83e8372f2946c99ce8987398739a1ab1f462c7a1de315d10f9b0e1b757ce7be2fa8af9870734e09f23255f44c57c64cc54dddd40c44c3046287d6e44041ce6ad0d9218d2c36dc96e898dc9dec38c98c918a284285f90c5326e89114dd33 (by decide +kernel))
      branchBlock85
  have branchBlock87 : Impossible (0x10000000000000000000000000000000000000000401000c0001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff3e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      (replay 6 6 10 0x3ea0e798aad9133e5b90285c16dce782beadb6e34e6ddcb7c420239e899f2382e8b56e6864cd5ae666c396db9cf1b76ac21edb9cf64c36e44b36e6877c57db739e1b743d1f7355b0284c56dce7818adb9cf735934dddd (by decide +kernel))
      (replay 8 8 12 0x35673c43ae7880a1e37277b261f311273cef3e44dc0fa20234b72372315dd43c64cd59111932229b9861b970426ee0c3610f0e7a6e775ab2bc0fa182349cf136dca3e9c81a48f9116e41364451f7758134d5b0d3b9666c69ce599b73c0891cb11269b9acdb0e0479f2dc856db90479cf1991d2879873e444b9aeeb560f9182d38795b96446e4eeb561b90e7b4ed59f22b66addd43db70fcb7237272dc10e0ba25a8fa92bb7223e1d30d8b5735dd1bf39a39a3726ae1d21d39b0db9e1bf39e5fde5034b56445cd72c6e46e5d1704d364d13 (by decide +kernel))
  have branchBlock88 : Impossible (0x1000000000000000000000000000000000000001040100080001020000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff7e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 7 12 0x199027d1f34db97943e469df50b511f37e61cd319330ead90da1f45223169c8c51489f2b4d36adb970464cd5a2b1b772c47c4168ac34e1b3e48f12b8d33e49f1f94528f4891df25121b08f23ed593f02c064459b7344326ad0f1cf39c30ead843269a1e222e7b360ad2b60ea7c83e8890ea4f9a6d5bbe21934c864e772d91 (by decide +kernel))
      (replay 7 7 11 0xfa9f90efa1b1116dd9b57c0f934dab0db11e9f57ccef9a70586dc361b71b739eb990f0ad9116dcd364434c8ab570f8fa846215b0f9a6dbc0a1921e58c48fe1f43669bce73c34c77d0fa1b2b5f966db91f916a20215a2850db368f4382445bf2053f2cdc3e698c90c908a96e8787c85a912324ef19b38269ba236e40afc9c17d5cb (by decide +kernel))
  have branchBlock89 : Impossible (0x1000000000000000000000000000000000000001040100080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff7e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      branchBlock88
      (replay 7 8 11 0xfa8fab9e2bf158d587d60366cee839ecdbea46273db911120b40ad5bbab9a3e1b95cc3ea9482b450a2a7d4fcc06cd9de1f53badb8eebbe3bae78fa86dc6dce7ae616a28462b0f0f9188dbc3ecdb723be79ce78c990357c4064d8c561c73cdb91134ddd47c57c3247d46ac32450b6f0f9f966db93bd5b (by decide +kernel))
  have branchBlock90 : Impossible (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff7e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock89
      (replay 6 9 8 0xad9ab11515acdb6e322e78d59b9704436d38d59114a43bce097f6e45cc70477b0e6e488b96d2864ccdb7269461ccd8e0b263269b8ef97f1c164cd3735f9 (by decide +kernel))
  have branchBlock91 : Impossible (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff3e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock87
      branchBlock90
  have branchBlock92 : Impossible (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock86
      branchBlock91
  have branchBlock93 : Impossible (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 7 9 13 0x14f1cedc8f89d10bf89b745a51ab19113c4f8889ab53ddd0b714521c4f97f15b35636e694e795f86c57dcb53db90d2b963ba1148ccbea50bba87b4e1a61a61a63054f285b9705131a715f7d413913e6995a18212913c3049f34ca118adc840c6dce79ab33610e6fd9313c4f9820c993634d810a789f57c69a26568ad98aeea3e0dcba2568206a286acaf16ea7b724a4a112931537 (by decide +kernel))
      branchBlock92
  have branchBlock94 : Impossible (0x1000000000000000000000000000000000000000040180040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      (replay 5 7 7 0x4444dceb13722643c734e79f140c21edb8568c54e5c10818eb1a6e68c54455b (by decide +kernel))
      (replay 8 7 14 0xdb882d1f64c1a43051326ecd81829ca3e0ad47d373ac3048182b42b61b1ac629d641687c40473c3a18275a3e075304ef193073b2621b1a4ad0c5324509d69bb5632639e64cc3a7223e4dd9b0ad02b63123c43bca325b7119a1f03eb4e4de036acc39cf1c10fc9cf27e1b64c23ec088fb263261bf0f939e8191e1823ea72d383481f4d34e4c9b0e21b64d3782c1f30fa2b062c7a87c8c50f88992ba1e1929bc7a3ec06db834e0317386c348b99d61991b769e3143e8f8c9864b6e61cd3a263ca80d0da6e3ca2022b5f921d9b7355b (by decide +kernel))
  have branchBlock95 : Impossible (0x1000000000000000000000000000000000000000040180040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 8 12 0x305933362e664c64d871732062e67345cdb92067d861cc147d3907dae618a8f8dc9cd18ac0b362e640c43c43a618878eb5ccfb0c5142818608c944db9040c7596e31cfb0d518e878c905b9f631c7590c9f540cc5605b756c37ead9ab36e2063ad9b09c9d613e6091164d37 (by decide +kernel))
      branchBlock94
  have branchBlock96 : Impossible (0x1000000000000000000000000000000000000000040180000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7fe5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      (replay 7 9 13 0x4060322a1f479e1f19b7d4ee88087d43e37e66c08980e1f6ddf51870fb6dddd56c1ce8f9d63ea07d47ddd0ad18a1f41a61a6c390585a8c53230c8568c57d41a62d5cd8a59347c0f9734fab6e1f38a58740ddd56d4f10283eb7e3965fccdc3ec38315012fe66de71bf1bf5fc3159b7d42b43edcb0a78d587547de703e8c553c40dcb61d5b08f8fb56d9b77533 (by decide +kernel))
      (replay 7 9 12 0x1a7332ad8d39996ac1d68f8e703e6c3c625688f860886db7182619cb40c7d56c1a764d5b0d3073b96818739d6d5a6e075bcec99ab1bf3ce0eb79d931198fac3b96356bfa66dc8e59371330ef26e39d931bf2b6fa81f6638eb64dcb5fdf9 (by decide +kernel))
  have branchBlock97 : Impossible (0x1000000000000000000000000000000000000000040180000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock95
      branchBlock96
  have branchBlock98 : Impossible (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock97
      (replay 3 8 4 0xef069bba8f937 (by decide +kernel))
  have branchBlock99 : Impossible (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock93
      branchBlock98
  have branchBlock100 : Impossible (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock84
      branchBlock99
  have branchBlock101 : Impossible (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock76
      branchBlock100
  have branchBlock102 : Impossible (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      branchBlock65
      branchBlock101
  have branchBlock103 : Impossible (0x1000000000000000000000000000000000000100040080040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      (replay 7 7 14 0x47dab11f6fc6ac9d80e751dcb33693a26444c10c98db47c9b8f88e694f6646e462ae687837ecc9b943c664c38665bf06d9d2dca4e372db95e898e59cf0e923edf8e7b560e91cf315272694e5b934c7dc436fc8ef8ef9c180dab0ef96e27c7348726ef9b7e1d22b462a9e3f2874a7b9e2192847c4796dd030c54455b1df1c15cc1e54f0a10f2818f88f8b6e332df9cf0c115adca261828f828451cd5921ab64d233690c9b47ca78f2dc98a4dceb (by decide +kernel))
      (replay 8 8 13 0x44b32142db89f56c6aceb0ad1e54043326dc4f9121990518cd0126cf2ab63adbf04dab63ac01426189f40e196dcd59bf56c75bcae58568c506982b462c1a3cab613e13e3c856cdfbbe7347347966d1307955b2764389d8a128e39c7d1ab1e56dce799b1e70b76ac73b9627c795cc47c9d8405bf1e7119bca7e5bf66d131e539c4168fa1d1ce3e9068e7a3e2b4462f2a1b66c4f84fa0d2e6738f2c981ab326f29f634c7d064ccda3e13627d732767486195a1d6628f203c98a1f57339d39305b9 (by decide +kernel))
  have branchBlock104 : Impossible (0x10000000000000000000000000000000000001000400000c0001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df8f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 8 14 0x73d731cf1993f269a061a639e758fc9cf40d370d31d61d2e7a221de39eb99130d34dc3ee5b8c510f1ab3e67e4d326e26e77b7e73d030e798a88b961ab36ef283bc77d0da3e6986dd1f1df0c547d0f66cdfb9a3a248b0cb9e9481e547c53d0ec366983bde55ccc10c3bbe72c0d321ddf66c72c797e415edf887de53a21f343e779132062020af4e61f3a2698eb6fd7339a43afab8273db9 (by decide +kernel))
      (replay 6 8 10 0x779cf2b50322224e39c2336fe1d3f273dab6e43149b82b4628f2dc9d61cf43c0b9a4edc91130418a23c3ea4e73a261de8186e5130c126c628629ce0793142dca113939d373adcb (by decide +kernel))
  have branchBlock105 : Impossible (0x1000000000000000000000000000000000000100040000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df8f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock104
      (replay 5 9 7 0x6fcaf13e5cde510f97f2b42243c98ae68795731e54324368642249f07943cc5735cf (by decide +kernel))
  have branchBlock106 : Impossible (0x1000000000000000000000000000000000000100040000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df8f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 8 13 0x3becd8b98ef8fab829cb4e1474e451c9b9f33bc4447d877c7d112778a3be693b7e21e077dab66c6fdf349cfb0b9b7e2e63eda73bc665371ab2fe32611f1de7d9376ada70bfb96272efb0e62ba21bf3a41f37441df1d70eb4e87db92b4fb1bf39a1f6875d13eae088191f1d11d1814ef04db368798a3323ca2b4e90e91b91e4c54ddb71391b75cc4321e4c573430e62ba21a621e4167cd0eae6778e92190d39a70298a1d2445377d5cf (by decide +kernel))
      branchBlock105
  have branchBlock107 : Impossible (0x1000000000000000000000000000000000000100040000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock103
      branchBlock106
  have branchBlock108 : Impossible (0x1000000000000000000000000000010000000100040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f77c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 8 14 0x3edcb09b8e73047d0ef20d39e3bd0f0945c169ce78ef34c326d381dec998e49dbf0b724ed59e739e7d9372b41029dd1d6878fa9a64dd472b6d38ee80ea279dd1d6878609031d6738d351c3ba1f475a1e3ec1f47583e93e738578e710e7d4f989f34da70d34ddab0eb1f21f6888d384d89f64c875cb39c4453779c43a4ddf573cc5 (by decide +kernel))
      (replay 7 7 12 0x1a6ad83823830d95b34c8f40c73d370e088f56c60b720864f891e81a1e266136818eb4dc73b961a734c99877ae61de73c864e78ef43c1f56ac6fce7ab6d39a67750310da069b95a1cf56cd58eb088a6640c20669ab63ac206ad8eb4dda707590343c40c75a6e39dcb3141b90ad93382c4cdf331ddd39e7d877856cfb1ce18e39c439a61aa77b4e43a445cf3153b (by decide +kernel))
  have branchBlock109 : Impossible (0x1000000000000000000000000000000000000100040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f77c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      branchBlock108
      (replay 7 10 12 0xeb2b616b40d470ccab69d8c5020662ab66a9bf0ef3329d947099bce37e4cca3b96193396a3946739821d21151d61f541adfa0641aadabe0ef56d3b1a715b3e5dd2b41f23c98a0d39cf3966ad5f224206af8f990339e4ecfb0f908737e81830830a06ad87cad610c9f55cd0f2193ea3ba7ce0d40d471bf1cf56c7d47ccef51d3b6e4ad0890897d4c566581 (by decide +kernel))
  have branchBlock110 : Impossible (0x1000000000000000000000000000010000000100040020002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 7 13 0xeb1462d669b561f6814fb9475fc3bc07d77d1f19b3bc66477dab5fcfb17f07d15e1ab2bc87111814ef02bd3977d1f34da7034d7f72c23e43cbf86ad1f51cd377d8717f1029de56821e47ca30ef31c2845fca3814fb66430e3360a39de31c7b10f1de43c3ee6c321a75cc47c1f43c83c8a11ec439df0f97f14726e0534db70cd947436ee91173c40c3c888b362222b5b711173d37 (by decide +kernel))
      (replay 7 8 13 0x1bf0b777ce7a8e1df77506831cfcbbe66ce796e0876dc416d39b71f33f28159b77c4167cccd8f9b6e578878efb361d67ccc9b6e63b7e3be86cf980eb8660b3e6f29f2bf90eb9e939f61f95fcdb81f2639f624e7e4d369c37e7c50f10e9f340ae09f934d4739e778db99b1de73d37 (by decide +kernel))
  have branchBlock111 : Impossible (0x1000000000000000000000000000000000000100040020002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      branchBlock110
      (replay 7 7 14 0xcc861d390c751ddf1df66c3bed598769c12977de50f91de4a418e7db324dcad6fc252c0b9e21b21e47c3043c9de6a847c2bcef39e7d8509f50354f995a2061e4c52bc7346e43ec3c98aef9461cf3be578eb2861957c28456a6e1931d67d87591ebbeaf856a6edfa52111336fa906b7237e23d7d4285b973599605b7 (by decide +kernel))
  have branchBlock112 : Impossible (0x1000000000000000000000000000000000000100040000002001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock111
      (replay 7 8 13 0x30e08a95af2b6e39c5fd33044a7220d3ba7d44e5e564c7d1f51dd0eb7d5813151f0eb4dc0b76ddcd3ba34ae88f98d39cb37e8a9a53265fc2bc698a36dde50dba1b734865e53a2e78744cd86287d6acf88745f373475bea3a23a2e6b261d632622a3adb737edc83161f1bf8346fc665b70ccb6ee686661f73df51f31df82c6290db9eeeb021d664ce7ba2b9a3e1d622a3add14dd47 (by decide +kernel))
  have branchBlock113 : Impossible (0x1000000000000000000000000000000000000101040000080001800000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 8 11 0x10d8315e51d66661f1991b73320fa1e4db98a94bea09b34c7588ce1f3ea1f305179e311f586c1f43cc3e3acc56e5d10cdb723a2d3869d99694111735bf34e1f2ef8cd8cdb9accabe07915f3725198a75c1a3ce87d028226f390db9ecc8f9082dab77c31c5184449f0a269bce3e686dcf56c1e4eb315dd (by decide +kernel))
      (replay 7 7 11 0x9b226af8898cd9a63360a318e34c7d6fd5f56c146629d607966c40c89b5656c0f27582243cb363561e58756cc5774f8862862bba23166446273d9986c77cad8ef9cf66cdb8eb8cc6fc9161f39e1df66cdf9dd19b37ee79118ccd34a4112cc8448dbc52452fa81e4c53ad2957dcd (by decide +kernel))
  have branchBlock114 : Impossible (0x1000000000000000000000000000000000000101040020080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6f87ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 7 8 13 0x8650321e3ac77c41af2abe73cd30d29cf734694af9cf2fe21e57ddf7943be699068db9991bf05ba06dbbbef2abe436e783cedfa1f7944cadf98739f0d8cd9cf30e11f9a65bb56efbba56a261992b41df57cdf9cf2b4d30518734af146af97366473cd3284ef1df05ccd5b966fd5f794ee9d215f6acc38b59877442d6b98b996b57cc3b9640a39666c50bce1e5cd1ab30e0f240c88bbeee9028819111de86dcd73cc5 (by decide +kernel))
      (replay 6 8 11 0x6fcbfb8273cd31b92becc8ef8e09cf332dc95f40c0e09362243e9a62e637273d031b934cad7441a644b32778ee9d201f2dc9cf3bdd134c758eea06444c5 (by decide +kernel))
  have branchBlock115 : Impossible (0x1000000000000000000000000000000000000101040000080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6f87ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock114
      (replay 7 8 15 0x1bf0eb40a3159b0f38eb735cb1c139e0dcc1a37273df53a4629f23ea7446fcf39df39e1cf6643cf06bbeaf9f24d8e89cb0dbb7e1156de050a10f2f3b9a1a71b979c79dbf39621f3ea834ad432dbabe69477c6adcb315e50afb4e08957de70c39e726dcb18715f21c4f8b7072cb77961977ddd1dd1e587d0c8815dd86dcf44c44c1e4c53ad73 (by decide +kernel))
  have branchBlock116 : Impossible (0x1000000000000000000000000000000000000101040000080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock113
      branchBlock115
  have branchBlock117 : Impossible (0x1000000000000000000000000000000000000100040000080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf579df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      (replay 7 8 14 0x73c8f0f8815a7d5ab5addf23ce7a06ad823cd35fc1c1734d30ef9f139e87a065cc39e699730e790c9f139e87ab68195a77873c9b01f2dc9de73cd30ef0ef1363c9cf40c88ab662825269912112b5835673ddf4a4b59361030c134c4f8891cf36e20622294bbe4db363e226c0f6818eb5cc738f8875a1d5cdcf5acc547c6dc355ab39e4540f239cc53ad13 (by decide +kernel))
      (replay 6 9 12 0x35664cb5ab6182738ef8e788fb7e77d5b1cb0e787d5ab77d031dd03acd58cdcd0db9cf40ddf2855b0c52b63ac44c39efaa0628c75bbe8fabe2d636ead9cb1d62d672c454ad9863aca15cc6ac72d7339d29 (by decide +kernel))
  have branchBlock118 : Impossible (0x1000000000000000000000000000000000000100040000080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock116
      branchBlock117
  have branchBlock119 : Impossible (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fffe5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      (replay 7 8 17 0x3ec3550356c5ad1f1ce6088f8628629f6ad8eb17339673a52077c793e49b0e79cb15b1cb3ec82d0d99b47dcd4a4890fa0fb3ce73cf91d607940c1e4f90449f2cc8f2a1f3ea3be356332f3b963cadf83ec6990c9bf40de56de0d0d59bf3eddd4a55b2b47d4ee847ddd03967ccf39b756c56c876e472c9b39e47d291e4f90793acc56041363ec30c6ac99b966fd031ce608759154a537 (by decide +kernel))
      (replay 7 9 12 0x4489b15a0f262b9e1d22241d23ba7d87d9b739e69e311bf34e81bca56877479315270c539e6fc8783bc46273d293ecad0814ef39e6998ae883e8818d30ef919b9a949f65681e4c53ba15a12777c779cf315d107d15a079774834fa9dd72ce798a94b0ec0ad605b9cb13e73cdf8f228422273c4459b315d14a537 (by decide +kernel))
  have branchBlock120 : Impossible (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock118
      branchBlock119
  have branchBlock121 : Impossible (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock112
      branchBlock120
  have branchBlock122 : Impossible (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f77c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock109
      branchBlock121
  have branchBlock123 : Impossible (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock107
      branchBlock122
  have branchBlock124 : Impossible (0x1000000000000000000000000000000100000000040010000801000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 4 5 6 0x3f218237e64cbfba30e8508d59b7735f5 (by decide +kernel))
      (replay 8 7 12 0xb9818a3ade769d5b0eb37230e5fdd16ac1b934d871d6df8bf93317f0f8a8e6fd8740c31573060b0e20618a75afed5b963e25cc0eb51c7b09b3543bc7955f1131d653d472fe5b86093ed58b98dfabe2e6dc9cec9816e27dab5acaf86acb98c53ada70c3a062e675b7e37e8643be99875a8e1a6d586acc143cdfb0e1aa27cb9afee5b9a3560c99ab8754f51c356a78db9ab32662ad616b6640c573cb59d6d586282256b0c53ace764d5f08186093e285ab069b56c3844c1ed031d6a7b260dfa0628e75b2614f40c3548ac9f44c73462864d4f284eb6ad7f72df5 (by decide +kernel))
  have branchBlock125 : Impossible (0x1000000000000000000000000000000100000000040000000801000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock124
      (replay 7 8 15 0x28e31410109f04fb561d6a3a9ec9826d9304d8fab5826c7d51d393041369c83ad5f2b618228439c7951d4f13e62b720c1142315470c527c10f0274d343c508e764c819d2a3a9e4e418aa7a22faa8a1a653c057a3e73d3934c794fa9cf40c40d4f56c314eb0b99033263adcd72c0f26294f03c98a7589c97f29e60b7260dd1 (by decide +kernel))
  have branchBlock126 : Impossible (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37d1e67d3cdf6f9df1f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      (replay 7 8 13 0x326665812192e6436759228eb15b1d6c3c3e43e61e1d1134363ac6ac75b0e21d44c36d0e9de3ad731ab3ce73c34d8756da7245199193865cb0eb69c48b0c8a390f8c556e1d0f3c323270eb9606990e96edca2635643aa39de13e758938ef18a73c698eb56da75cd6b1bf08990351dcb2d66ac9146fe1d3ac91427240456b266dcc390fc864d262c3a4455b57d45 (by decide +kernel))
      (replay 7 7 13 0x9996b332332c08665813bc0ef0e5a0273c13e8fc16899820c10b71e473c3a75b260f2c6239d9307d86b3145cc9b3e4304629d618277b563323e248b0c82b55f2e639e1d64c0fa6081f4c14048747795a0793e47598ad5ad6118c1686d0f88f193206508b9847b0e30e50c3a8090c8818b99de3563966ad8744e1d3145cc778e58d5b0e64d13304284284628f213e09b64dbf187326738c385b8e764ca1874eb51d45 (by decide +kernel))
  have branchBlock127 : Impossible (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3cdf6f9df1f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      (replay 4 6 6 0x43ab98dc9991995cc3ace5b0e87547 (by decide +kernel))
      branchBlock126
  have branchBlock128 : Impossible (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 9 13 0xb58d383144db0ed586d95f30e39c27c4d90c8e72dc62a1e1b923e61da72d60c3bca26cf907927dab34d9351c64c1f22d57310361da704789b0fa34f0f93b28e5adb93eacc8dc8348628f2fa8dc9f56658107c824ec9905b4e5aa06332396c38ccbea8782dcfaa1e0fa4f98aaf8c992719912769d031bf35632682cd5905bead39a622632669cdba06af86fdb93ea8787d50f18e34c44da761d475155b (by decide +kernel))
      branchBlock127
  have branchBlock129 : Impossible (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 6 8 9 0xaf857d9330ee5864c8798772dd10f90f90478c557cb98e764e1d69c2be72dcd3722e628e43dcb10e96e3ad5f7d599 (by decide +kernel))
      branchBlock128
  have branchBlock130 : Impossible (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 4 7 5 0xdc9f56647e46661d21d332faab221e39dd1 (by decide +kernel))
      branchBlock129
  have branchBlock131 : Impossible (0x1000000000000000000000000000000100000000040020080001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1ff3ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 8 7 14 0x3320f26983c9d646693e034e5b973449e432df9a7332e68356b5a1f6e5dd03549b15a37262a7222647c874db9cf3f281b4e445f557c3ea1de794fa877ba30eb72272ee823c36c436df9a63047593e898875f51dd21d7d4e947c794875f53bc2d701a1b73da70e69e58648650eba2372ee8d5857ca16dce78899cf08896a1d650a3e1e539eb59ded3beaccae61a611f34da70e689b0d5c061deb991f21d7d460a7269b72028b7e698df9a744c36c23f0fbcab98d3a3343efa88f9189f543ddd3a587 (by decide +kernel))
      (replay 5 9 10 0x193034e5ad1f64c77c9b735730ad136c3ba21996e4354ccbea0dc9f55cd9977581 (by decide +kernel))
  have branchBlock132 : Impossible (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1ff3ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock131
      (replay 8 8 12 0x6ac87b9a61c27c4dae6e88eeb0200ad18a9cbea77b4e135bead3b9eb98eea1e1365cc8888749f1110d31d6b9b4ee78b983eab9b4e5789b222778eea1ec3a8a0fb0d540cc11dd0dcbba20211262beaccb021bf4e4db8df93e16a37e0c110edbc3ef2ae61038ccfca03101b56406df807936c9f80da78c433240647d87864dbc3ee68b9843a27d031867c41829c8608dcc5669c9f5cde56dddd073d9321d61c3ac938df9cf40cb9b4e808d38758b5a1eccb6e1122024d8ad0db9cf40c0ae818f2444c54e5f55155f (by decide +kernel))
  have branchBlock133 : Impossible (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 9 9 0x1935ccc3a8e16b1f6cc8406569f6a2a7217323e77d8721e0fb21eb5843d7377c99502c3ecc8665b96041873ed390dfae60f2628315397d50f515dd (by decide +kernel))
      branchBlock132
  have branchBlock134 : Impossible (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 9 11 0x10f21d0c187c315f561c24e4fb7e01ab23dd18761f61c6fd7351c332a3811e6aa7210fb9a77c8f51c1a70ea8ac3b960b5827d6b26cd30b9beac9a8a37e6e4225f56655f08fabe1ab40c34d1f61c3727c4ef050c063151f5cda7 (by decide +kernel))
      branchBlock133
  have branchBlock135 : Impossible (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 7 7 0x1b93eacc9d10e88f38819f961da77343be4d9397d559 (by decide +kernel))
      branchBlock134
  have branchBlock136 : Impossible (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 6 8 11 0x1d128ac394734e0ef93e30e77a6651dcb06093eaf8e8b06628266c38c3a8ee588f88f83e60b3bd33050b56a387789f1cf51c8fa8a18a75b4e07c89f3970c9f56655f1d11159d6a39f560dcd (by decide +kernel))
      (replay 8 8 13 0x19957c18264c64ceb6e4c188650ea4e0ea1e4c198a26c75a3ee88664fab0211210e6289b0fae89de21e27c8080c53e5b918739efab5677837efa8305b744d1f05ae1921d7d59308c49b13e3e427ceb73480df56ad0157c47c72c73c8fb4efa8795a718a05ad2743ef2b4e27cc16e43ac3ac1430c89f0cc83dc670c9363adcd80c33287ba239e2be4d91f1b90794e4cc9d6875f540431430e6fd0fbca608305b974418a202509f216b87e1d7d4ef51d45 (by decide +kernel))
  have branchBlock137 : Impossible (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock135
      branchBlock136
  have branchBlock138 : Impossible (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock130
      branchBlock137
  have branchBlock139 : Impossible (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 8 9 12 0x15b7441131f540d451d6e8ae61e509b745731e519339ce8a9e07574464ce73adb907ca660e7305271d6332c086658115b515f557c3ca6a80f24da7228a3f2e68c0ae6d38c0a9efaa7632614764c29ed5b4e14740c51ca7b56e5b0e23e1df6fc7d5f140c53c26ca7a06d58a38a7b563be1aaf8b7e37e73b26af97306e50f72c0dcc56898f9a06e5abe69c4e4a79a71451aaa3887df50319aa3ea5b86fcfac661aa7ce2b27d0357dab1a72beb9b9aac857c735f556583 (by decide +kernel))
      branchBlock138
  have branchBlock140 : Impossible (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      branchBlock125
      branchBlock139
  have branchBlock141 : Impossible (0x1000000000000000000000000000004000000000840000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 8 11 0x51c3727db32df8cc97369c43cc3843d9930e81828a354d3206a3b565cdcb06e462a72e7869d99103103515cb1a75cd2704d9a65cc77cf99f91df73d031d6a3b360d32e6d584a46a86984fa0662b56e58c08dca26372b98f8a0677d9b0c50e584db370fb021f11476059b1b972d1303e98ab98d58ad9ab6fc66cdf8eb7c5036655f1ab39e1f10fb7e4284c56652715f6dd83 (by decide +kernel))
      (replay 8 8 15 0x514c086e5ab07784a5ab40c6d8eb664dcae62e611e818e7b32cd8dc8dca262527e50319914f6e57372d471cb3be1b98ac1f3326808a151dcb66477ce599953c72c72ccd9f17d5450eb18a77c173267158eb79c405ab664202136778fb1013e24cc7d98e3ad9914f2e62723eaa7b26252372ef8fab32809b6df86e4faa020b98eb6e48ac314eb7d50177d9b145064d472e680a5228e3eaa78dc9f5405990d58949991d6f3b723327c5f5315cb6055f0dbbea36edc8d39059f36fc6fdcb06382262b605bf6dd990db91e26c3047d39ea7a763a23a22be53df551583 (by decide +kernel))
  have branchBlock142 : Impossible (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6f9df9f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 8 8 14 0xb99871bf23ecda8a08f17317321cef23e37e1421e4ef23e4f847d4761c36e8f84d9de46636e8f8ef136df89c82b5396dc8703be3343669862a72a388f83c9de77c79e1b23d7e49f66d2734ae886951f10f36e08fb4e6fe330a1136142224284870a127c4da3f0f850c7acda4e1278f444c75b4a0fa26d7351d991870462568c54e5276dc23d6ad990e78df9e734b19ad6db8d29cf5cc73c6adf961d471df0568c54e47949f6dc4e42251f6fcd285691ea8e3bec3bf22337d5cf66d81 (by decide +kernel))
      (replay 6 9 10 0x18a699a5744cc8e7b022e61993cea786652769c605877e428462b9ea28cc86fe3334a1a628c3f31eb56cc86acd361cb98d28fcb3234ac3a06e5834c87a8a32666c34e69b0efc807931573515cf6e547 (by decide +kernel))
  have branchBlock143 : Impossible (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6f9df8f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 9 11 0xfcb7209b0ef3bea394f7e4d2b96c384f9453be28ae7834c62b6e73d2912723328a879df1bf30e51c206a393677b96cd80c717327cfb77d271df73c5cc51d03266778d29b747c73cf8b0ed3853d0f09b28ecd9a719b37e0fb4e4a394f72c2668f94f11f5cda76946dca3849cfb6fc6e4f8b362e67c5a773d99 (by decide +kernel))
      branchBlock142
  have branchBlock144 : Impossible (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      (replay 7 8 13 0x77c34cef89f69c0c56dda753c11e9c9873e2a291887d18a1df6ac77c3be73cd59f93eb198f2cda8a1df6ac77c6fdf566c3144fb6e94b0209b72c8cc315b766c3ca14223e036fda71a77c5590fcbe23723e27e63d1f97d58103e88991234e11226c37e72cb751dab7e6510df99b7e5f156599 (by decide +kernel))
      branchBlock143
  have branchBlock145 : Impossible (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 8 11 0x31d93043687b02f3b36086d0f6048fb36c38e7b4e09f43623edfb3639ed3a4e1bf6e48f83149f3eaaf8fa9f173db71811275cc15f49db986c47df151c21ecc88f5991cf30ed39a551d4f (by decide +kernel))
      branchBlock144
  have branchBlock146 : Impossible (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 128
      (replay 8 10 15 0xef8ef19930664d1f49c3143151f3ac6941d6d2ad6a784d8315b908fdb73bc79ddf23e23ed29cf4a5471990c713e21ccc877dab0c56dc2244f87dd4726dcb37f06862bea3ad2957d8106e5ab3bc69d831810142f39ab3064398a050b263becdbce1b764dbf0c56acc19361936fc23f18b563366dd83304306629d6dcabe3e23563563ad473363e28656b66441a7d59960dcf51419b6ac9987794f60d2719923160d5f1e71cf1a52d6f3b3218ae58ccabe1997d5833e439e57c9b14214f1e4c53ad59 (by decide +kernel))
      (replay 7 9 13 0x9f605470b5b0e396c1947336047d9357cc198253db70f96046dce783e460b6e73d0f2be1828f86e4609dd39eb5a9e057862a1edb8dc836ddd69ce5a9e29ee79f2a38a3a0b10f24ef384f90f182db9cf60d995142be13369d3b28ecc8a38dfa52c08c39471471f164db70e5b56372dbb0203e48769c3047cb6e0fa8fad38e5b6e73d6b6ac07b3e5a707c50cc7edb84466953dcb0d5a193e5cf51d991a739e60425151de734e73d990f96dd83514ef (by decide +kernel))
  have branchBlock147 : Impossible (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock145
      branchBlock146
  have branchBlock148 : Impossible (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock141
      branchBlock147
  have branchBlock149 : Impossible (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 8 8 13 0x6089f57c9d8d5836e4fb261b6d5abe3ac73c64d5f56c1824fb06a28462609f928ec99831473a44ec72c4fb2660cc553c044cc11d6af8d59931d643d6b5cd450d59bf28e356b59833a47d4c553c5146dd473060d311edfafe53d3b222cc8cd8cd98a29e29e18a75b4aa3837e93ab653d8374424ecd8eb1b73360afb566fdcb5fcc10cd97f6ace798a3bed2873c45681b565b8c509d3ac35623edfafe314c16640c549c79c62b4a5b9188e8b4a7e479cd5afe314c160d59 (by decide +kernel))
      branchBlock148
  have branchBlock150 : Impossible (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock149
      (replay 7 10 12 0x1b961c326dca6ea38e5861d4706a9996ac6659353db919b013e818a114f7d5996adcb029efab56e5839dab37edcb269bab20f883adf17d5cb66444cd399926e1390eb4ddcb7c414730e1f127d2740d5b09b1a61a64f9373ac0e779cc3a8e3ce61d5b44c1b624e4fb5699bbe26e266ef91eb3218122620639c8f5ab64d9972d4f6e55f (by decide +kernel))
  have branchBlock151 : Impossible (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock140
      branchBlock150
  have branchBlock152 : Impossible (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock123
      branchBlock151
  have branchBlock153 : Impossible (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock102
      branchBlock152
  have branchBlock154 : Impossible (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      branchBlock61
      branchBlock153
  have branchBlock155 : Impossible (0x1000000000000000000000000000000000000000040000000011000000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      (replay 7 8 14 0x226af881581436ad9de4dc604e78c093357c604e91d1302778604e94ddf5034c3bed59b739e81abe43c7d851c18ec983bf05a8ed59b73a661d5f3547d5cf3bd5b5146fc30e87b0234e6fc2b68788793357cc3b022bee8a262be1f71276fc3570292769c745871d173d5b4ecfb1ab37e7443a5814dddd (by decide +kernel))
      (replay 8 9 15 0x8ad05bbadb9830efbbacdb02a381de57d9b60537057db728e60d991830d53eadb9dea284e449c77ad660a0209b2264ec999832dc404db093a0630e89933099b329d9aabf90681cf6650357c6643ce73d9934d1f18743c20b28e6dd5f1cf2be43d6b66436eaf8939a643c6dd8760cef7d55b7340cdbca898ef51c745370a3ab61f69b877856cef57c20b30e08913e74b36ee86de1b7d5131b737e36efa9dea38af83a6316fc14737f188fa9f987cc366c7d5834ddcd60561 (by decide +kernel))
  have branchBlock156 : Impossible (0x1000000000000000000000000000000000000000040000000011000000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 5 6 8 0x21b1d218a7788995b1875fc8f8af9873bc3bd377e5f5 (by decide +kernel))
      branchBlock155
  have branchBlock157 : Impossible (0x1000000000000000000000000000000000000000040000000001000010000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5f6787ccf47d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 8 13 0x1d619b86c77dab19b1b9462d5bca0c38c3c3ed5c0a1aa4ae86ce9c3e0f318c16c0a1e89a8eb086dcc3a3e1cd6dceb10f1d1099b0ec08c08c0a663027d98eafa761d111f60444c75ac2af8795611df1df5858161d4756c3249d983031d8143c35687ac22065cc18ed5b0e1cd306b0a1ead88181e4e943d9117330e13eaf843d6156c0796050f644eb51d4f (by decide +kernel))
      (replay 7 8 15 0xc095b15b0c540c75a9eaf844ca796b3064ed0f0a11611a41de43689ac22724ed5b1614cca78f2afba205ada71d61b95843ad4f0b08f27798687a8e0ef9d339e898ef30d831cf4ec56c744fca26051a26cd9832b66fce9b0217347cad8508793bd392662b69d87e428e818aa0808d261a1e1e4d5061a1e4ccef53c0d2508372432303028c99a77e61b51d611e4eb57df5 (by decide +kernel))
  have branchBlock158 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5f6787ccf47d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 124
      branchBlock157
      (replay 6 9 11 0x11f26e1833a619260db73bc3243c96b0793acc198aad870410357ce7b5674d7f1e56454f06dd0f30ef2ab619153c3155b3ad15 (by decide +kernel))
  have branchBlock159 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock156
      branchBlock158
  have branchBlock160 : Impossible (0x1000000000000000000000000000000000000000040010000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6797ccf47d9e4f37c1e6783ccf0799e0f33c0) := by
    exact branch 128
      (replay 7 8 12 0xbf9372d621e18693ab621e1a76dcef1a71de93ae6094b4e5ac1a972c2d6f3b4e17f72c2d677b4ee9ae67ca4e69828ee999b3540d557c39e1aa4dabebf8db8d3b9eb9b7e2e62e673da72bee99f2818eb0d518236e49ce79813e475b0630e60c34eaf98709b66c3366fc73da73a6afae61a739efcb066a8df9a71bf3362c256cb597369d5f18334e1733065ad99336afb9e34e6a5874cd15 (by decide +kernel))
      (replay 6 8 11 0xd4abe1dd1b6b9b4e21e61c5ccc3a8e4cdcb10f19951d3b0db9f551c8ab36087bce73d993823ba7043ba7d61b4524edd36dcd4b0629e7583ace5a8e37e14761cdbb4e6a55b1f534e6a58314f050b366a533454ef (by decide +kernel))
  have branchBlock161 : Impossible (0x1000000000000000000000000000000000000000040010000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 8 16 0x28e2023bdd32fe1de1833e475bce1290f95ac83583405cf69c1131de47ca796b69c73c7791f2d6c19f24edb70e7afe1f23ac2d68085ad011d6e7a2a0f8a02e7a06d38b583acc956c3ad830808ef23ecc840d9956c3ad4f2d62b67d4b5b067c93b6dd5f08a9de192758ada062e660cf9276c389da6e1de2be75849c835cf69c834e79e7081ac2206adb6eaf8db9f560cf92761d69bb3618361c73c32587455a9 (by decide +kernel))
      branchBlock160
  have branchBlock162 : Impossible (0x1000000000000000000000000000000000000000040000000011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 200
      (replay 6 6 10 0x13710f3a24dd470b99bf1bf2dc35474a8e758c39cf0511bf36f189cf51c30e19964da704d9aadf9188fa98adbabe73cb756d45 (by decide +kernel))
      (replay 8 9 16 0xbf87d8c98c9ba6c38fab3634e3eacd918b6e24ee9b0636e24e47d9b60469c51c49ca3b3628ee98af91f1d349da77e59901aadfa061f6c1abe07d5bf6655f6057f1b703149f6dc182af8ef74d9319336e0fb56ca38ad8698eb1f631474bce74d6b49ce7b3624e18adbb060e9a4ed397f1273ce04fa3e3ede764c64c26947c7db26f3b4e18a3edb757c51c0898ee3ede764c3edb757c314077355a774d275ad9915f28e60c09f23e3ec75abef39cf66cdf862b6e1b739e48a8f87c96b49cd574d815cd01 (by decide +kernel))
  have branchBlock163 : Impossible (0x1000000000000000000000000000000000000000040000000011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 2 6 3 0x3a49b8ef (by decide +kernel))
      branchBlock162
  have branchBlock164 : Impossible (0x1000000000000000000000000000000000000000040000000011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 5 8 9 0x1d21d23bc3a53745461c3a679cc18d320677abe834c5 (by decide +kernel))
      branchBlock163
  have branchBlock165 : Impossible (0x1000000000000000000000000000000000000000040000040001000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 8 13 0x10cb32219436eeb3633669c69ca7b3233619943d3b74cd51b9075942b993b3bc3a6af853c3be47a8c60343650ab669b7219b33274d5b29e231456ad8ad8cca9e6aabe818fc9cf396704664d55cd010b9a1e3ac6e457c604d4ab6b58b5ae64ecef0fab02136b99a944c11369cafba6775033141dd60481b364ec778ee9011deb997f033269bba3ad5f0e0bba72c382eeabe8196b01d6d3b320c9665cb7757353ce9 (by decide +kernel))
      (replay 7 9 15 0x41ac083557f40c3022fe66d9336e5bae619943c74cd39a936eb9ad635234e3021991813268c4cd9a6fb8cd9a736f0db724623ed032dd0101f6648eb6dccdb72336336192dbb32c08eea066a4c510f1f634e778649a93153b0e99e739e6dd7319936e878fab0e3321f533230ee5b7efca4e34e6a4c55ad5b (by decide +kernel))
  have branchBlock166 : Impossible (0x1000000000000000000000000000000000000000040000040001000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 8 14 0x3247e469ca79cf3be72cdbbbaa38fb06dd8751cef1d22e61b71f91995ad275ccc0bea80873d7315b1470fb56c0e7a1edba7651cef58449cc98b589390382da70ef74c74c2e735c32e7a9edc85cc44cb9a8ee7844ddd15b1b713e89beaaf86dc5cdd37d4ef1f52e661c0ee939cf30ee9a9ec098a13b20660456d6b315a9 (by decide +kernel))
      branchBlock165
  have branchBlock167 : Impossible (0x1000000000000000000000000000000000000000040000000001000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock166
      (replay 6 10 12 0x43c44d5f64ccd889b064ce1b74410f74443cafbf30d8dc8af8afb4efcab672c21ed3b06a78e9874df53bb058dc8315f557e051830c9b7e74d5f0c51bf3bc5fd3366df96047cc43df96a547 (by decide +kernel))
  have branchBlock168 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 124
      branchBlock167
      (replay 3 5 5 0x22a7480c53bd5b584c9 (by decide +kernel))
  have branchBlock169 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock164
      branchBlock168
  have branchBlock170 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock161
      branchBlock169
  have branchBlock171 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 8 8 15 0xb9b3266c66cc39f934d4706494f7758308799b56c43d8322a7d8649d61871a760ccdab26a4649de23e396a396b29e0eb53cf93061923363ada92761f94ec276fab529b8af8d4b9610f26efc9a960d4f454e913b29e28e326c1a8a1d21d22d644cad8b09cf60cf95143e55969c29e4dd5f3960fa0a24f8c096129e565d34ecb58eeab61d21de56cb590f3227ca8e60db7013630d47276b09f228a5845166c40cc187783eddd3eaad8ad9371dec1ac264856c56cb594f3bdf56a4c5 (by decide +kernel))
      branchBlock170
  have branchBlock172 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 86
      branchBlock159
      branchBlock171
  have branchBlock173 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock154
      branchBlock172
  have branchBlock174 : Impossible (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      branchBlock32
      branchBlock173
  have branchBlock175 : Impossible (0x1000000000000000000000000000400000000000000100040801000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 7 6 11 0x2e6087ae66d8fb2262b62b6d49a63ada7062a3e44486c89b4ae58c9813634e57b566dae6352698eb072dab2dc356d295e1a51ab454b73ac69a26a3822a898c551cd582bd4706de3f7d428474b4a3150f5cc80cad88a469e457cce78455f36fd730fb0b744c758ef95e34dab6a422ad48c54456b (by decide +kernel))
      (replay 7 8 14 0xe59ceaf840c7596e3141d6c9abecd873a0509d928bca3160543da739e14230413e2850321e62b6e1a63ac3eae0873cdbab70c8c543d6b10b9b644c758e5a2b0dd18aac9ce2512846dd592bf028628e79ceb5b5618a88b320b595f6ace90a147c10f5ad9315f1bf5adab1ab182dbb8216a0fa4f8a1445a9 (by decide +kernel))
  have branchBlock176 : Impossible (0x1000000000000000000000000000400000000000000100040801000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock175
      (replay 7 8 14 0x8a8c519935239ecd91506ac2063ad9b73c3324eb6e6dab662b0215b6046640fb199315cd56d813253b2d61030b766c6058719910d8e95cd871870759d2c9864cb72063ad9b6049d075b0e1b709d39ecd8d5a9e818eb604c53e5470cc9b71036a436e6ad8115b3563ad8751cdd0fb2d61f2c398aac840c9d8b999b10f5ac5ada9454e91031813e4604c931511 (by decide +kernel))
  have branchBlock177 : Impossible (0x1000000000000000000000000000400000000000000100040801000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 6 11 0x3a66e874d993143f24e8818fb1f921e6198a0c12193a42dcc53e43a46e88f9da2765ac43c8196e62992051ccd96e4e9d21d26486498a88b32e68748454e944451c914d5ab26e8c3928b566dcfaa453b5a9 (by decide +kernel))
      branchBlock176
  have branchBlock178 : Impossible (0x1000000000000000000000000000400000000000000100040001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 9 16 0x19b30ee08b98c99cf1a6c3b5234a1a9075b6e6a5cd64d5f0b71a93826dc9d1991d239ed48d4a19704ed66c66c66ddf39e34e6a8e9057c87c52cd9992b25a869cdb9cf664864ac88650f1b769d99704102a2943da737e6adc121d182db9cf6a4ed5ccb5856c3f286e45452cd874ae61d2d59f22e636e5786de1986cef81f2c0c32e085acd5bee34e34edb9cf86c1a6d5bbed49dac3a261ab1f556d5f0d335643d9b1229f566c8655b61d4f (by decide +kernel))
      (replay 7 7 11 0x5cc69d87069522ae67d56b43d5b5643521f6cc8cd9a90fb31466c629a953d81159356c3ab60ccae617343d8136ead8ef877d813e2db94f6ac2d6b98dba2608155956d0f605c10dbae629ed5b5276abe2be1b739ed48ac866dc10ed3e2db9a957d8156d3b (by decide +kernel))
  have branchBlock179 : Impossible (0x1000000000000000000000000000400000000000000100040001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 9 12 0x87bf207d4b9ba6aca4e1132066490f06390f10f3e276b6eb9abe043e571b73026addf1df18743e1b73461c7c46de1b43dd344d471cd0448c551dab53d990a790f31444ca7a8e2e661caf8629f6ac8ef8c3c3651c3ec3ee1b3eeaf94f3b5a9 (by decide +kernel))
      branchBlock178
  have branchBlock180 : Impossible (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe7dde0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      (replay 7 7 12 0xfb0c998e87a7653c0b57050305b9121f4fb03ec75ae639a69b5618ec9a1e0fb31ce794f66c43c8f9130e953da90fb08784fa063527596e5087d992dbabe1c140c7582bd0f0d5bbe42e7e5b71b7352e7a061933567cce7a9e7596e29e336e59df01f314a1e27d9307566c6accda9ee09a934c3cadc92886385aa06af86fcb543c7d4dc99b34dc12451117d5a93a547 (by decide +kernel))
      (replay 7 9 12 0x9450f0b5b6e08f0fa9c928b6f029f625121740a5bb6e89b3210f1f6dbb52af84a2f283adb7815993524a243a815a93a547010ba063ac2065bc5650b6ee68d3851dab34e9c8878c9142dbc0acc922a2937e43e69e056a51f (by decide +kernel))
  have branchBlock181 : Impossible (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 7 8 13 0x3028a48a5a92222d6b98d343c664d48649d616b304304704d495eaf902a290605996ddf71cd1f743e8a5c13530d875914b56ef86ac39b0db2673d4753cb743c72cd344c0db2bc4fb7e4364364fb5243c8150d9df35237222a2246e47d734d49a6b5887d0f06990e3243a94234a16ec0912272324272dc9823e9a957cfb (by decide +kernel))
      branchBlock180
  have branchBlock182 : Impossible (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 5 9 0x77ceb32644461cd38cc9126dcfb7342be53cf999302ddcd86d8736e7d86983270d9423a4b7445a9 (by decide +kernel))
      branchBlock181
  have branchBlock183 : Impossible (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 10 12 0x6a50f15921e4451f05ce0543c3edb704f9f557c87a8e0c74ec4e466cd4c0a27c1f66389f6dd5f0750d543c88a8e8f840c69abe0864fab3273c9f43c2bed599b34d4753d810d316b3ec564a391147d871df1df61c915cf11f69c3edb70f98efb0e72cdb8f38f9b0e6dc9f3ec43d116a583 (by decide +kernel))
      branchBlock182
  have branchBlock184 : Impossible (0x1000000000000000000000000000400000000000000120040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock183
      (replay 6 8 10 0x60d7343cf9051d270c0a513e54f6646285ccc093b664fb3242e660c57ca3b0e53c57c53d833ec629f2d488783ed9932460c64b5205acc1b0e7d99216b3eda931511 (by decide +kernel))
  have branchBlock185 : Impossible (0x10000000000000000000000000004000000000000001000c0001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 6 8 12 0x9b115229114b8239c7cd4f86d931df396d596e382356d49820c09d2cd9ab074b022e64330db4ae590c84483a936d59289cf6a5152bc1ab324d49152bc6ac9161b29e5b9d61cd72cd3 (by decide +kernel))
      (replay 8 9 12 0x578c999b2d464a06066cb5abee08e0a9e819ce356229705931c108a880d9b224b76ac452e0b26e68e79cb0b76ac5accd874a296adc12bd0f064cd59f339ea796e758b58a7b266a408f94f285c164c38286cef942d5b7210f15f27ca7b26326d4b9a02be6fd93704a78ea508a78e08e0a9e508a7912e6b36698d585b8ac9b934dc11b93a4735a50db9a594422a509ab34e21943c64b6ee6b324521f3604d59930c16dce79d245236e73e1d06dda743e73e453a51f6a573 (by decide +kernel))
  have branchBlock186 : Impossible (0x1000000000000000000000000000400000000000000100040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock185
      (replay 7 8 11 0xe799320542eb98b9874b2673abe3521cf64cb5a1e6ad4f03ad9b1113523259357c0dc9a933239e665cd69d0f64c0eb605a7081bce73d9b04f8c939d930891d632427cc16dc305a957d7347c5ac81505873b262221d2304649a964d1f57d87 (by decide +kernel))
  have branchBlock187 : Impossible (0x1000000000000000000000000000400000000000000100040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 8 9 0x222d385b9110b72230db0ecd86ac88b32a384fb6ee684455f0889a6a389f1df0898cc8760343e11f9161b2dda9 (by decide +kernel))
      branchBlock186
  have branchBlock188 : Impossible (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock187
      (replay 7 9 15 0x15f1932228f848a81b360939f31487c9117e5930d48c953ceb069b366a436c21e4459b34eef9cf6647587c8d49993243ad113a5730fca29222e9829e6d88a863864d05a4553cd36059b1cb5ccf9222748664d50d3b32649d6c3a8e1f96dc3e4ac8c91289f24366aa8ecc877ca78e91a729e75a8e88828e509f228e749116a583 (by decide +kernel))
  have branchBlock189 : Impossible (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock184
      branchBlock188
  have branchBlock190 : Impossible (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      branchBlock179
      branchBlock189
  have branchBlock191 : Impossible (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      branchBlock177
      branchBlock190
  have branchBlock192 : Impossible (0x1000000000000000000000000000400000100000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 116
      (replay 7 7 13 0x5ac72cdb98318a6fc64c79ce5c5260d5f22973c8a51f3b51310fa8e5ac86ce599b30648ac988aad6768cd98319b1a739eb9993306af96b3754f030714b0e48a8f514b9e76894460ca7c8a66d1e8e5885d036dc945df1f311ec36dba1753df53b56b56c2be2bec194727537 (by decide +kernel))
      (replay 7 7 12 0x37e31431583039e4fa4e1c161cdba1eb987698aad86aced3069b829eafab629e4dd473064a42b643a9151f0ed4dc39e8f93757c6dce795f26eb5b3228e4548f87c8b99da1cf3b51f56c3b4b5a6ec38af97323e0fb3b53760d5900f993eb59f629e818c398147c14f27cfb20547d8356ced31539 (by decide +kernel))
  have branchBlock193 : Impossible (0x1000000000000000000000000000400000100000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 6 7 10 0x192a795b15f27628ecd9832d69b832660bce6dcc183563049f3b5cf1f739e8f94f0a7a0643c77c605cf23e698af90f29e1428f8c098729ee78c098727ced56cc5 (by decide +kernel))
      branchBlock192
  have branchBlock194 : Impossible (0x1000000000000000000000000000400100000001000020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73cde6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 116
      (replay 7 7 13 0xb713e33663a9eaf87d4c50b9a521a630e5a86283727d50330c4d8c52d5933b55f0db0f9abe5b87ccb72e6db91882d46927616e3cbe6093abe5a8c55cc0f262b6e0b981e4d37ccb73265a83c98aa79dacda720faabe0f2a4eaf94736ecd87db0e1ba13e62ae61a63ed4f4a56b (by decide +kernel))
      (replay 7 8 11 0x57cc38ccad62e661c28e26c4f847cb56fc3adb764c2514525a89b64d8757c36e27c4da4e57c40c4d84f88f1365aa8e3b43e68a5bf1733e6ef876abe5bb360b7147665bf06a8c5665b71bf03547d4c543d996dd7314707d8eb41687b6ecd9228ed61c16efb922ae620b3e6cda4e3b55f5ad39 (by decide +kernel))
  have branchBlock195 : Impossible (0x1000000000000000000000000000400100000001000020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 0 4 0 0x0 (by decide +kernel))
      branchBlock194
  have branchBlock196 : Impossible (0x1000000000000000000000000000400100000001000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock195
      (replay 6 9 12 0x4443ad6b11f1d22522523a5475ac6fc075b6e27dab43cdfad605b96adf8db85b89f82c314eb5ad470579f62453ecb505a89f224ed07698769c0ed2be5a8b76adbf276aca3e9c9ba04e8cd98ac99a751c4455f0eb5ad4f (by decide +kernel))
  have branchBlock197 : Impossible (0x1000000000000000000000000000400100000001000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 6 8 13 0xcd98aadabe0a793a4e55f0898d382bdb766cc31d6af94f51ce907493957c29e13a53d5f3a4326cd9a729e62a8e6a96b062ab6ac911 (by decide +kernel))
      branchBlock196
  have branchBlock198 : Impossible (0x1000000000000000000000000000400100000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock197
      (replay 6 8 10 0x16aa3a1e08f2d45b85a93e2851f04487d3b5371a7080d0f6ac81a3e0890fa76a6eaf8899031b71b71daada1e57c7d5375ad73 (by decide +kernel))
  have branchBlock199 : Impossible (0x1000000000000000000000000000400000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock198
      (replay 7 12 13 0x37ea3983031cfca1764ce796b077d0b9cf36d0f1d6a3a9e60d9b10f88f8eb64d5f075a9ea39830af1d6b5b6e01d6e7a22cd82dceb0eb445b757c1d6db8e586dce7ca2cda9e1936dce7a720b553c628eb4454708885b91153dab0afb6edf877cdba521f96dc7d515b326491151d6b0a7a22c1a260cc8c98eb66c53dab51cc19f237e60cdb99b44537 (by decide +kernel))
  have branchBlock200 : Impossible (0x1000000000000000000000000000400000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      branchBlock193
      branchBlock199
  have branchBlock201 : Impossible (0x1000000000000000000000000000400000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock191
      branchBlock200
  have branchBlock202 : Impossible (0x1000000000000000000000000000004000000002000100040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 4 7 6 0x79cdbbea1f67d43971e8d38dbc7b0f9f53bdf9 (by decide +kernel))
      (replay 8 8 14 0x23e6389f07c91551cc391e3269b860887d0f23c75b6f0183ce879bf66418adcb0e6acdbab2326372c397f0dca1e23e638eb2fedbbea2be43c1f564d1f0eb2b687b0e3569b8d39873266ad4715b22635615b64d8747c7d93704496e27c9bab2cd8c9afe0eb1593ea818ac8bfa1f7d51f57c47cad89d96b5fd0f15f2767d8ac9f508795e6ac818e89f60e895923c4d88980c15a638af7d47da7677a6edbbf21b73bc0fb7e59b061cef20623e759921f13f322a1e3edb76e40acab68fb0e23e758dc915b6e8797f7d5cf (by decide +kernel))
  have branchBlock203 : Impossible (0x1000000000000000000000000000004000000002000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock202
      (replay 7 7 16 0xd317349c7e41de56d6b3150f0405d14324e8c098a057cc3a263be7590f15f30e43c57ceb3bc9bb6e33251c61c9bb36a78a393710f21b61ccc82756b1b69ba4ee9b021bad482be61cef1d34dc56c3acef061b0e9bb6ec0860481a9e5fc6049d9ded498afa9f20dd66ce984050cbf2cc83c98a21e1ba315871d60dd6dc18293ba61f226e9d98accbea6a559 (by decide +kernel))
  have branchBlock204 : Impossible (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47ddf1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 8 8 15 0x8a52721e3eac39b712721e07787789b93df97d58774cd51273561dec3872c758e59f51d662bce73c72cfa84f8573158743c8f4748e89de1f73be808834fa8638eb315df3bdab39ea38af8c53ea18afc81de8a8809d6dc9f53a5b70664c39069f573d0f0ad1aa93a0228e0d556d8703561f6dc114c3e6a9f2e7a4e77877887df573c355a53add35cc24e39e7d4d2ae6079834fa98a21e0fcc36cca4ee99aa1f23ace99cb37e3a6fa9d2a781f53bdf934a3a46e4fa98a6aa6e0a79373a46dcaf88a4ef61cc57d5a9 (by decide +kernel))
      (replay 7 9 13 0xd2a521df19974d0f3364dc6fccd8a3ba6c39b722908a5f51f51e4ed01e4c58a40eb8343adf58a4e90d5bea8a48195a94b2214f26efab52afb2645210f9733a4ed2191731d62e6fa9d294b22e78d488f9030b993b2068a4d4bea768af9733562e62bed59cf864d54a57f (by decide +kernel))
  have branchBlock205 : Impossible (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47ddf0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 8 12 0x6652721e24e43c3eae790f3bd8706650f1a561d3b30439e93822a779a543c0f973cef49dd309f06157c39e9d9de628fc8778768fc8fa87b4a3ee3b47dc778eb1e73ea73e1907d74d9949cc15cc356d28629d31f31f35ccd5b4a60a6e34a2be0dba26af93e6286acf99da9bb522e622618e4d8b5a2a18edbabe3e28644560d3eae781f56b3057f (by decide +kernel))
      branchBlock204
  have branchBlock206 : Impossible (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock203
      branchBlock205
  have branchBlock207 : Impossible (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 7 7 15 0x879b73bc3f2509a93b441a1d3416d39b71f2136cd8c89d6fc906b9e4e90699248a8f5a93a473c9b8608eb39e22a1d275abe2521d63ec354ef73d5b64414f0d39b77e50c9de0fb18634c3cbf29b9d28aac234e745a92b40a7bf2322322e7c3274a2a3040d39de4dc9d584f90f96a4c5 (by decide +kernel))
      branchBlock206
  have branchBlock208 : Impossible (0x1000000000000000000000000400004000100000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 7 6 10 0x37e252445d36046fc665a71bf1993f23161b3a6dbae63a61d64445cd993a6db90b81da3757386ce9b6e21b3a6db98ad5abe30228e74cdfae63e63e63adbf58458413a7c8ac9393b5c10dc98177c3ad5f0c31a64f98aad87cced1bf3a656c9d0fa2b61f4c544587 (by decide +kernel))
      (replay 7 8 13 0x1bf3a41291d6a79d2e99611d318a8883e66acdbafe1daa7ae636e37e6ac27476ac289844ced53c4e4dbab636e7ccad88cced6ad7f43c37e9d95b24513b0d3a8e3a49d18a7c851d613b43029dafe89b0e1a63a462a22e085fcad9133143a46e8c51d6948664dd11331559102a1718a6dd5b18736edf89c8698dba06bf862a9ed59da22622656cc54455f (by decide +kernel))
  have branchBlock209 : Impossible (0x1000000000000000000000000400004000100000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 5 7 9 0x13a202ac8ad8814df9f3705730dbac23e6a39bf4ecd59da1de3a511 (by decide +kernel))
      branchBlock208
  have branchBlock210 : Impossible (0x1000000000000000000000000000004000100000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock209
      (replay 7 8 11 0x39eb0a264dd8709bb0ead887d876ac44cad8ef26edf8694e79f96fe3d077d5b08abbe898ef1c14dd87072db739e276df89d9cb6ad610c54455986456cdf8db9bf3bc2b57f1bf3569b8e58b9b7e30e2fe3e69ba7672dab695d1 (by decide +kernel))
  have branchBlock211 : Impossible (0x1000000000000000000000000400004000000000002100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      (replay 8 6 11 0x14729e1da1daa3a260c54323b5473bc3e48aca79da3f2808c50ad19218782ce7942314ef56c31434ced1929b81de8792772c66c375b718a24edfabe37e74c62a6eac851d130628eb51cef2fe24e3acbf8d39b739e7787790118aaf876873dd34046fc98d0db6e778c543d5b15b10f1a686449dd34047ccc99da0e7992ad8618619d6e998a9ba7603246993a75a2616a324698324ad3ad5b0455f31a674a6e1f13e613a75a8e0c92b55b3bc10e7ccef26e34e73d5b31511 (by decide +kernel))
      (replay 7 9 11 0x8098726edf83f28a8fc9d6df9f16dc1153e5271cf10da02c3a1e22a314e58ada76758274628d36e434d3b09d09d18a9d9d69b91174c382898e7a9e3823155b0c54dc37e74d4f2fe1d638269ab640c36e7055b1b951c43c704d374d130eb4dc3151157d9b (by decide +kernel))
  have branchBlock212 : Impossible (0x1000000000000000000000000000004000000000002100040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67d3ccf67dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 8 14 0xfc8e0a761c140c5fc3e2d59deb9880c80d733bd870878ef61dcb10f0fb1f35cd7f4eda51a7031c4fb4e6fd99016e80dab69c44dbf6657f33619244db757c6dc698cca76219665cb43c3e680c34c89b9687b0eac8406d5abe10118a0c5143019ded5a8e47a6fd810ef29e3828786fc21c8648f14f27de70a7bce6fcc76655f64c43c182cc8898d5a0622a7d90e10e62abecd80a17e50f2e6778815810fb142fcabedb87d90f1dee78758d30e089c8fa699019cf5ccfb0b51a632423c1b72b90e87a260c921e4447cc649f656915a1928e456db942314ef61db9 (by decide +kernel))
      (replay 7 7 14 0x416c0845460a1e1c186cb99d6db872d0db02694454e5b0e1cb43c75b6eac8705b9222a783bd933321a63ad7f4ec44c57cc39de063b7e332865cb077b4ae8a76bf816e898db9dedc8dbb965fd4f6ac1b943c698dd53c0cd94281abe61c3e68aa1e142758c90a7b2629ec091534c224d2ba2898d2afe356396db8d2ae62e634d8710f1a6142d597330e455b93bd47 (by decide +kernel))
  have branchBlock213 : Impossible (0x1000000000000000000000000000004000000000002100040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 6 6 10 0x43cdb8778c5396d5ae639e406ad8315c139e15a1f462ab60fa314e7b56b9b723269d83e8ad18a88843cdf844c75c32d583e2d595e18a759cb745730bfba29d8568c5445a5 (by decide +kernel))
      branchBlock212
  have branchBlock214 : Impossible (0x1000000000000000000000000000004000000000002100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock213
      (replay 7 8 13 0x3363024ece5861c4ed0f6fcef372ccab63021811994edd31813323eab219918134c44cb98ef26e49df96fc6655b018269b3293ba6dca020c397349ce5889abe396142d39ab0a16fcef5641737e49bb7e1131de2e693840493ae63bd0f26efcab61132029393774db945453c40cb9afe1870eb5cc610f2779371010eb5fc374bf85743c30c698eb4ddd314f1031d6bf8d59a53bc34c75a6ea3872d3b1cb3bc34c88a6e2761ab8a55f34ae89b956cc5 (by decide +kernel))
  have branchBlock215 : Impossible (0x1000000000000000000000000000004000000000002100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock211
      branchBlock214
  have branchBlock216 : Impossible (0x1000000000000000000000000000004000000001002000840011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 6 6 11 0x15b2b46287955b0ad0d528462bcee88af9cf7d5ab0fcb32df87e47e474beaccba60fcc3ed59d337e56c86c898e99bf1d33a5277d59b0f39d13ead582b5932b615b22b7e37e2b6fab3674dc1 (by decide +kernel))
      (replay 7 9 13 0xcd88f5b70c523d2b5d35cc1d2f382b472cfa9d263b561bf8348fdf50f39bf3a63d6dc0bfa036fce59933ea74a4eaf83ea74a4e3f218afa98ecda263560e927293b7e1d23269cbce1e70939d2d5874b7e808f39bf6dc6ac64de737e9cc1a7d8509151990e97e63d1e702dc4fc0672ce96ac15a2d46290198ed58ccbceb98f39bf332c98e0879d730e5b56396f38cc9c16fd133a4375d3079314d58343f273c899d20f2629c17d50f (by decide +kernel))
  have branchBlock217 : Impossible (0x1000000000000000000000000000004000000001002000840011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 4 5 6 0x1ba0f20f22b98a9c9068e083c88787915cc57d4e9 (by decide +kernel))
      branchBlock216
  have branchBlock218 : Impossible (0x1000000000000000000000000000004000000001002000840001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock217
      (replay 5 8 8 0xcc9730db9ab27262abe0f940435451ce945451cc509cb7e1c16fc704fab56cd87e63d664454e93b5b9 (by decide +kernel))
  have branchBlock219 : Impossible (0x1000000000000000000000000000004000000001002000840001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 5 5 8 0x629473a66fcef454454eb0c51d33bcaf90f10f3adf5 (by decide +kernel))
      branchBlock218
  have branchBlock220 : Impossible (0x1000000000000000000000000000004000000001802000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c3e67d3ccf67ddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 6 10 0x704cc83ed994045cceb0664779aa80ab233222a3321ba40a62a72ad8cc863ab63ad736dc354794e09a60d5704dd076b825685689f07b0ae27cd308713e8998ad585cc49cd340475ba6e888982d469a023145cdd3665f5 (by decide +kernel))
      (replay 8 8 13 0x40430e43cd51113ac8197347a8a5d106e8c544c759e70509aa3826e8448790fb27cc56ace98704d51c13a456874a063ace9856893be67d874b0e0e9202d2ae6dfc1a08089f6acc50f2a722e640c7e4416e08ef8c4d54041a640c75a720705f344d992b410344d991d62063326aab280c1adf86292911308f5996fc49dab34c6fc705ab14714744d991ab1130faf393e15a3143ea7281a02e881a640c75a020eb6fce9b82cd816e8183e476a4e69a023142525647c98a75b561011d6b98f3a2674db77d55f (by decide +kernel))
  have branchBlock221 : Impossible (0x1000000000000000000000000000004000000001802000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 6 8 9 0x7d443e8f4d507e4d31d719bea80827dd11137d4c50ed18a3ea0ed6acdf86997351d0120d3ea62c161229738347e63d404744c587d99 (by decide +kernel))
      branchBlock220
  have branchBlock222 : Impossible (0x1000000000000000000000000000004000000001002020041001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 6 6 11 0x1b90d32290d3704d52053bc18415a778f2afba23723accd87d8dc8578eb0f294a1edb89db0e372e78308790818c21e4ed57e0d06dcef1e721f6dd0f10f1a62770f9029dec3b8236e1843c8e99b73bd5f22973df5 (by decide +kernel))
      (replay 8 8 14 0x10688c55f39e46277bea9487d83822e677b7e73c6e4665f557d031872be7d96a2be079db96acfa9bf336af8d599b09dc164d8df8faa38225e53eac3b823eae79a676837ecd9b749cd28db99b07da0531c41a878fb2bc75840a93c1669b7e30e66c336a39876fe297040d330f069d13eae0a763323331e836e3ad99704704455b710336eccab20af13618724e448793b5c166e0d04a26fe0d665a504d8893e41de3ae0504d88995ce999b8a529705d108c599705f557cdd (by decide +kernel))
  have branchBlock223 : Impossible (0x1000000000000000000000000000004000000001002020040001000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3dde6797ccf0799e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 233
      (replay 5 7 7 0xe5b0e36eaf872d871cb3beafa4e0b995e3ea629b60fab0ee099934d0f0a38c9a4eb9834d2961cef (by decide +kernel))
      (replay 8 8 15 0xdfb0e1c14a59b1bf23d66c77d3b396a38d58df9ab0e79bf40dc139637eefc1611366409b2523cb8314b36af88998712912944d993962e60fcae7158f6ef8cc9c123c6647d43c27619b7052939eb9873d7349c15477c7909d9b98ac7d43c3563971ec162294623cb361421ab093b7e77ce7b36e09b71e47d421efb8dfca2cc9df08abf2814fab6e3e86e4310c262c56af88784ec7d24e69b0e4f893837ec9abe37e73d7351c20664d5f2e6db8e59b937e3be252df822a34c7d18a6fe0b6e62b61cef (by decide +kernel))
  have branchBlock224 : Impossible (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3dde6797ccf0799e0f37c1e6783ccf0799e0f33c0) := by
    exact branch 128
      branchBlock223
      (replay 3 6 3 0x10f5643153b (by decide +kernel))
  have branchBlock225 : Impossible (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3dde6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 86
      (replay 5 7 8 0x2762be1f757c938df9defc9d36e4664e792b8df9defc834d0f19949c61cef74d29 (by decide +kernel))
      branchBlock224
  have branchBlock226 : Impossible (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 156
      branchBlock222
      branchBlock225
  have branchBlock227 : Impossible (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 0 1 0 0x0 (by decide +kernel))
      branchBlock226
  have branchBlock228 : Impossible (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock227
      (replay 8 10 14 0x1cb3b44e456841a6e8eb4e422a834fa9d24fb6e94b5604559357db76fc4ec948db99b3727488a8c51cb1cb6dcdf99b20d3eae0a529c875a22a3821c4f8dbb961d6744e59f50e89f53965b8eb6dc18e41a6e8eb6dc9f4a441a7d4dd1d641a7d4ed57dab08ac6388162b15a75abe3bdb76fc6e419b3a6298346946fdf98f46944a5cf0f90939ba382698c539e9493e9c88f5b937e1423147447d4e4ef0c50c526c315391bf36e9d87043b5ab8a51e8d58508e08c52be6eb6e18edfc1a7d5298ad471470d549c0ad4a52703e4faa7672c75a4e0ad4a62b51cef74d01 (by decide +kernel))
  have branchBlock229 : Impossible (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock221
      branchBlock228
  have branchBlock230 : Impossible (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock219
      branchBlock229
  have branchBlock231 : Impossible (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 6 6 10 0x6acd340464cdb9ab31437e6ad0118aac856851c9d1ab3a613a27dbf454e91148e97d4c56e43a41ab564dc8ac9b974d011d21936dcd5875ba6629aa9d88a84ed157d511 (by decide +kernel))
      branchBlock230
  have branchBlock232 : Impossible (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf77ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 8 13 0x1275ccaf83143eabe07d56d734e44e43b52704fa4e0d50ed0fa1db069821da4fa4ed39cb44c4a41848987d57c43ce78949cb49c3b4758768faafa7281822621c4dabe73ca111511e9f556d0339e3e83e9820fa3821f4ed4e57310322a16a3153918240674dcf4ed01 (by decide +kernel))
      (replay 8 9 14 0x74cd31d680a4e43e6950f1d3113694ef1b706eb4a878698e09ba3a2664db89f315394ec888808878adabe09f3b4745069f54a433687abe9c8e795f0c3a1e57c779cf56c18e6ac6131443c43c939dee989391ea1e063b6eaf89d9de47a878d3b9ead849d3b74c7d07781f58707d6dd0f075b6e1f62be73cd31d6cda4ead877c551da24e1d11f969e3d3ea878fad589d84e89d9f51f52774cc109f1cf4a441a7d52943c203864fab561d621e4dab6af82be72d0f56c9d9da10cb5627643d5b3b47d4e50166573 (by decide +kernel))
  have branchBlock233 : Impossible (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf77ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 5 7 12 0x74d730d5857cdd0fa0d31d657cdd0fad5ae6768b9876b5662a724440afb5676ae6076b323ad73405a5 (by decide +kernel))
      branchBlock232
  have branchBlock234 : Impossible (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock231
      branchBlock233
  have branchBlock235 : Impossible (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock215
      branchBlock234
  have branchBlock236 : Impossible (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      branchBlock210
      branchBlock235
  have branchBlock237 : Impossible (0x1000000000000000000000000000004000001000800010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dfe0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 6 9 9 0xaf9361f462a061821f57317311302855f6dd030c54dc40c4063ae055cc40c4ddb744e193b449c74c36e76a3e445131b740c6dd737d561 (by decide +kernel))
      (replay 8 8 15 0x61c61c30e6ac7a80ab60888c14ddab12916116a898eb0448a13b43047d3a680c759b6b9b4e10f026c18f069f12847c47d8ad0105084d96a6e87d4e488a06df8d382d4ed0769420db4047d3548896103e89b36c4a4e89f527cc540dab056c3edab050b6e1031d7159df406d59b676b4eb9abe1011da40d131d33ac182182284f3ae676a4e0fb49d2907d50144c47cb984058144c44c4d84dc9b4e5031f66e87d8eb2066acc5101b0216160488a2608f13e2023149b4e4888d5ac281849df339e103585e70d518211228561202315ab5cced57d9b (by decide +kernel))
  have branchBlock238 : Impossible (0x1000000000000000000000000000004000001000800010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 7 11 0x4d9d30ef39e3b4c394222a3e9aa1131cf5cced1f51f4c10778dbae62843f2f383e8a16acdb881c32e591e9376fc6dcdfbea76ac20c134c758899871612229b815c3d9f64dd033b4c5 (by decide +kernel))
      branchBlock237
  have branchBlock239 : Impossible (0x1000000000000000000000000000004000000000800010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock238
      (replay 6 9 11 0x43eaf8e08c54ec35444d6172c1da315cb101080929354dd0fb1d61aad586a91174cc50e7ae6276b091103964496a3e687c9b4043e706a1f3741e4c54e4ed7059b (by decide +kernel))
  have branchBlock240 : Impossible (0x1000000000000000000000000000004000000000800010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 5 6 7 0x4e44ec6dc8aae60c1704e7a26b08508e899b39662a2227630440c9d902a2918a76a720afa0634cc5445f5 (by decide +kernel))
      branchBlock239
  have branchBlock241 : Impossible (0x1000000000000000000000000000004000000008000110040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fffe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 8 16 0x1d637e6a4ef0a11472033bc89b7e142cd8e7889c3ed49da19b6a4c50405bf0ed0ed87dab07d8273189f543e76a3ef98fa9013723721e4c586d9b1f51f586da934c0d2c16df87e4fa9df382c08fca1b69488b366a4b544c0d3404704d2a266a91174d5f19911f0c53ac9b92786c6ac47d011d63bc6ac888dba3e3bced44c49c202939a622211e80a2618a75ba6d38604ef011182e310e0a3e43e1f3f2c09a61ab3246fc2259b22a69841718a1f245864b543d133b424e8082dd133b447cc500f701a1b2860b04e4a13563318a779117d5cb (by decide +kernel))
      (replay 5 6 8 0xed6e43b51f22220b454404dc91151c182768eb47c202698e7a2ae9abe1a70b519234dcb3b5ab (by decide +kernel))
  have branchBlock242 : Impossible (0x1000000000000000000000000000004000000008000110040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 7 13 0x768c522a6d8eb1a96fc10144c3728a90118a77ab63a66acdb1d61f60d49a6ada3e20b36e1a536e47c0639ed4ab6778eb1a90ef1d6db9a544c44c6d8d30c53ad373b5a71011373ac69cef10f11320b3bd4734a18a46248a3ae19695373b5cb (by decide +kernel))
      branchBlock241
  have branchBlock243 : Impossible (0x1000000000000000000000000000004000000000000110040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccfefdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 8 7 15 0x28e47c9b8dd66c1de8a83ea021ba4dceb6fc74c374808c510ca023eb4e3a6e5b321ba20237462abe2223adcf26e2be3960ef82d3b0dd57db719b73d997d4372a3822223d3ec8890dc3eadb32afbce6fc20231477b96080c32e598121f21f47d9b1cb11ea39a957dab1cb2763e23e2d58864fa85091ee58508c96e59957db70d31f140c2dceb0192286193e281b6ead84788c55b47c11f0185088f8acef060b6e0ef865a544dab69c2193eacdabe3ea9d8fa93b37269d5b352e78f38d29031d6d38628c16dc864fab9e44411e1b640c6993ed390ca3172dab4dced (by decide +kernel))
      (replay 7 7 12 0x1bf023e036fc6ddcb07d1cb23147adfa8e1cb40db756ced0a10704b744c698dd18a3727d5cf51c1d68f8fa85a8d33542842dc893ec3ecdd08f9a63ac81879ceb7d4c50e09a63eae7ba6ad8e78698eb0dd1d702a8e40a39e448dd3eaf38444d339ee9a26af86e8c54dd9b (by decide +kernel))
  have branchBlock244 : Impossible (0x1000000000000000000000000000004000000000000110040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      branchBlock242
      branchBlock243
  have branchBlock245 : Impossible (0x1000000000000000000000000000004000000000000010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 8 10 15 0x1cf3521f673d9b081ab63acdf906a1f45214231479c3568650321ea396a4dd99352cdabe1c166cc3a763821421012d43e9aa19b79c23e73c9f21ed5850ba694b32d38af8814df9b721f136e7abecd86644fb5666c2d50369c9d823c3eb321f2356cdabe9b8e89f56a46a41cf57c665a747cd48d495f4dc3e93e15f3360fae5b321a5352df83ec69a76332fa9a966dcf26d010e7a8e56c372ad9cb20677840d9947c2becca6e2b61b68f8db9de9d8e78faa3e30e77b52629da0fa73d11 (by decide +kernel))
      (replay 7 9 12 0x396c388c42be5bb8269b3630e1a6cd9365a874d5f0699278c5148e0a763320d385c34df30d3814e9b82afb366e81a6af9cb0d34ed870d30d30af0f89d96e2263ec9b93b20634c9f0cca060f275874dc10f269abecd98a2296fc09b57c9bc6287d14b36e7911 (by decide +kernel))
  have branchBlock246 : Impossible (0x1000000000000000000000000000004000000000000010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock244
      branchBlock245
  have branchBlock247 : Impossible (0x1000000000000000000000000000004000000000000010040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock240
      branchBlock246
  have branchBlock248 : Impossible (0x1000000000000000000000000400004000000000000100040001010000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 7 13 0x3bc3bcbf8e90b99de75a8e1d634e6644ddb735277ab61de47c07791f64c605cf34d470ef43c43db756c3a46fd9934e21edb8f39b73e63e669b52bf8db9934dced03249b9de43c4dd0317f39e604d356cc5 (by decide +kernel))
      (replay 7 7 11 0x40c3f20ef7e58786cef9a6d38c883a59169ceb11320620674856c3b51369cd318a39e0792b45fce969ceb66c30e778878f9a6e66d0317f326336c08302768f99de1f462ab6c39a63223826a57f1de75b9623e13774ca391f181314d4b9623e2069b91366c11f26e769b633261c1e4ad3bc30e77869c690fa66cd49da698d498aad853ce93522b63b447c1e55b53cad3ad5f (by decide +kernel))
  have branchBlock249 : Impossible (0x1000000000000000000000000000004000000000000100040001010000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock248
      (replay 7 7 13 0x28e1f237269cef56c47cad856a6e2e615aad9de51d1510328e4ec39666cd39f2ad98a07d5ccad8b98f92b63adb73361d218a7c8b997f26e44c8649b91334dcb11366c0c53e4d356c34c8f9d6a3856c3bc748c551c18a87a6e18abf9f29d8284629f2276315d16a4ed (by decide +kernel))
  have branchBlock250 : Impossible (0x1000000000000000000000000000004000000000000100042001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      (replay 7 7 12 0x3ac6fc79d9b1f56dd5b11f1de4164670f9b756dab57c1ab23d5f10f15b34c75b7e1c11a68991f66c66dd115f382382cdbeaa38778639cf0eb6dc73cc99b70ef1f64ae47b0db6ecca1ead8cc90fb261b93526659369c7d47d581352e78878c11f573c64cad98e3adb747c664d48d4b4a19943c314eb6dd37043cc764c758698eb050b7287b82191994fa83e4d49f57ce451d6e7a8eb986aca3a0634a9b8e09a934d7f (by decide +kernel))
      (replay 6 7 13 0x5cc7797f24e4ddbf23e13a3024dcc50fca02315b956c274604c551c15f1814dd016fc3327cab639e39ead97f3242fe0cd95f39e5fc9bba64e856c9bb3662b02664f951df5 (by decide +kernel))
  have branchBlock251 : Impossible (0x10000000000000000000000000000040100000000001000c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      (replay 8 8 13 0x87c87834d133adc121f1d63526988f50fab6afb5643680c3144630d8878d38cc43c818eb87d1f56c73c40c8c50fa1e3ac6a4d37051366c16a8f887c361926191e9151372dceb1a60b715e6d8ef1d66ac15a46274a1f3e6878d3053ca12dceb2330d595f0f8d31d6d4b8289b0e26e332e5843e47b327cd5b1930a17ccdb1d60a156cd48eb6ac15a1f5393520e92191ab2bca12453e68786ada734d1326ecd877862a6e1131de50ab620643c69b530f835250a264dceb70443ed58fa8478a118a1f61f56c7d59b06495a2847d4c53ac865a973d73 (by decide +kernel))
      (replay 5 7 8 0xe91d32e618a9b8a793766d8108f6034663bca11d231587 (by decide +kernel))
  have branchBlock252 : Impossible (0x10000000000000000000000000000040000000000001000c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 220
      branchBlock251
      (replay 6 8 10 0x1a91a957c4e8c55cc1017d59b089b368a87793708193766df5314e5b020d31034ddab069a3e1de36e705ab44d8719b1d64363ada55cc21eb98e09a50d2c3287a261a55cd031a54dc704d317319334da972ced (by decide +kernel))
  have branchBlock253 : Impossible (0x1000000000000000000000000000004000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock252
      (replay 8 8 15 0x18174cd597340474cc50c0a0222a508dc9811b71e4c556c2026a5d30dd18aadbea075b4e8f88a8eb6040870fa8a8508c91824dceb47d9318119319126e75b6eb9881830475b226a51f060b6e87c7e54f35277815a285a743e8a8c89d66a57326ed5821e23c66d3787d990c919943e2264dc879189923ec06db9a90314f93ea356d4833243c3ecdbce21e2846487d8a11930fb6ec0823c3e9a600a1192db8faa293f30d9864786190d9b61927590ec99a987d1f0649421b63248f11536e7cc1a61b1f321e3ac6490e5682dceb21e3247d44d8756ced (by decide +kernel))
  have branchBlock254 : Impossible (0x1000000000000000000000000000004000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock250
      branchBlock253
  have branchBlock255 : Impossible (0x1000000000000000000000000000004000000000000100040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      branchBlock249
      branchBlock254
  have branchBlock256 : Impossible (0x1000000000000000000000000000004000000000800080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 8 8 15 0x4047785a85a9aa8f87d4e90b56653b063a3e2176fc72ccdbce0e7b6e85dbf3ce74d4f21f2d421933635656d993748a9aac8a1e356322df9f6b98605d306d9b747c6fd7305a8644ccbe657b7e9d88f87052730e6a58166c6dc15e939b7604d4820d604b579c79caf0af49d9911f61dcb3a460a261d21811f52192270689b6650135447ed588f5010b54e4cdbea27232424e6d93e0c7326449993ea80b7e15b1421997d50c91e26cd51f522a4fb22272d49da8181cb7d51f44c6fcfa87d5cc18a354ed40ceb (by decide +kernel))
      (replay 5 10 14 0x3560cd85089b396ccb7e6ac72c66433306b3672c9d89b3f2df9ab2d423d53cc3bf2e9a02314d5 (by decide +kernel))
  have branchBlock257 : Impossible (0x1000000000000000000000000000004000000001000080041001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      (replay 8 8 14 0x14f1ab08911e1f24d8eb79d732b632256db714f22902064489b404b50c9a026dcad7055b2e6df875862856a2a18a7599b53c1de628629d640a23f0f8db9de8aae61152b462ab6dc86a49f1b718a4d88c514c36cd86fc8919318a4da7618a7583366dce5a8e42edfbee452e78c51bf3bc374e784f8d491273d010892311e5b7022a73cdb2064388a936cdc3e15a0ae629d68fae61936dc705e739e3ce3526ea3e18a75862a06a783825a9363366e86e48c4e78cdc3e85d03704ad0610571e4c556df5 (by decide +kernel))
      (replay 8 9 14 0xad90104483ecaf1a6cdab6044beecd99909f0fb1997dc9b5cc3154f19b3266ad37404f914f1cb18a07918b14b82ad88a8314d31d66eae629e39674c1e4c50699de37e6e834cdd229114b26452c395a77ba6e0ab622a1c174c1cf31c75b6edf9bab9c1a0dd1d637e73c332a38b739efb818e6a4db3751f1d6809148d4c66914ef5cc6646651f1c119330ee98666316dcef0db0e09a64b28a4db1b73bdd337447c818ef1d61e4c556c1de3746286390b8e08c579ce7a1eb99b63523823155b04063118aad86e8e99cf3154766cd31bf3ad4f7d529 (by decide +kernel))
  have branchBlock258 : Impossible (0x1000000000000000000000000000004000000001000080040001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37e1e6fc3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 8 12 0x1bf3ce18626c791bf1bf1e744cc8a3e3f20c726c8fbce47a23e23e23e6393706b7e80ae61e71d6c883c98a41a1871e43e47dc8f89b41a3cb7ee08fcb3280ab61ab70475a6e10131c436fc9cf43c41a7d4e91734043a480b826984a4a39d228ee09373ac1da2b6808c536c2b63c8348ad8f2808c534c4dceb6ad4f (by decide +kernel))
      (replay 7 8 13 0x3a232477c72c7d5c13be4da0232275ae63723241e4c51c13be3be6e5874055b0e08e087d5c136d010c915b36c7598af385682b4793140c51e4d320607d1df18a3ca3d56cdb405d10a38ef40c3bceb72d4f26ed5837280b821d6252778e09f50f209b2297d52913b09d36c7d49b1e51f26e80b221d20f24a46655b40427456c51ceb2b5c153dbf (by decide +kernel))
  have branchBlock259 : Impossible (0x1000000000000000000000000000004000000001000080040001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37e1e67c3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 6 8 10 0x1731de94b224dc404f88c953c14737e4d9068f39bf8ad1f5cc3bd5b1914dc47c404454a156c73c6d880c7a81a9e638748c90749912b453cc51e4eb (by decide +kernel))
      branchBlock258
  have branchBlock260 : Impossible (0x1000000000000000000000000000004000000001000080040001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      (replay 7 9 12 0x44cad94f0a795b61cef4a40e0ab68f98e07055b31d2953c15a69869ab6c3a0217329e2e64ddab8a429e74872e29069a9e3ea41a914d311f26ce5ae6fca02056cc77e5b701e4a795a72e29704ef4a54709493704e9de0c730c77114a3d0d37454f21c47a5689393a3723e93e29e22a9151f1cb36e7786ddd137272d2726d015ccc9 (by decide +kernel))
      branchBlock259
  have branchBlock261 : Impossible (0x1000000000000000000000000000004000000001000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 106
      branchBlock260
      (replay 6 7 9 0x2e61156fd4f1e787c37e6ac202df9ab53c8a9da3966ac53c53db76fd298342e63cea79da1d38a46fce9ae645239e79cd31e7452878f39d344c6fc629a93ad4f4a5f5 (by decide +kernel))
  have branchBlock262 : Impossible (0x1000000000000000000000000000004000000001000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 156
      branchBlock257
      branchBlock261
  have branchBlock263 : Impossible (0x1000000000000000000000000000004000000000000080040011000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 156
      (replay 7 8 15 0x3e8815b711f3ea3ade70af02ba1e3bd14bead589f1b7093c2e6ddab1f579c34c9f72c64c1a63ad476acd49b76fc35714b3644810e23e3ec7593ed39bf3966a426d0f8fb66de734a1360c621cad09b1b65b88794716ee58a38698eb79c34c75c2e1f61f475b4e4f84789b10e3ea3ead393ecd9a96ac36c3744f9f6454455031d6db8f22297d5cf (by decide +kernel))
      (replay 7 10 14 0x45406fc9b396f3c327d50135236e31c452fa90ecd87d50136e6a4cd93e07d28421c3e831c7d1cb1bf3970c99b1e49b404d51ab3ce3571487da4e34c13627e0d3ea06313e21e0d3ea4328ab6e8195ac986fd151d647a91514bea6a5cf (by decide +kernel))
  have branchBlock264 : Impossible (0x1000000000000000000000000000004000000000000080040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock263
      (replay 7 8 13 0x33273cd58cd820d66df342edf860c6222b0d9a921c304d48fac9813e66e29352c98f20d4847c87986d58dbb7e608fa0c1115182cd8d4b9e4d84d8fa1e786c4547588aa8e2313bc7dab6db87595b352d59cf2b415cc51e539 (by decide +kernel))
  have branchBlock265 : Impossible (0x1000000000000000000000000000004000000000000080040011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf4799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 106
      (replay 8 9 14 0x1ab043d933bc81ab6276186ad9036dc44c4d8c99cf1d313613e26dab1e4d323d4521bf64cdba7672ce92061036dc2b68183c9a6d5830d0f0c32763964d98e0ee1e4d364cef51c206d39a50e9830a1e6e9156ac053c6137453c7943d3915b40db706983ca2640c8a50f79c40c0f231c81b8272d4785c2b61ba8f94f31c79c0e9374798a50f66c43c40c13a8098f0e82751f10131c87c5210147c274ef85dd310311f11f56c2b687a9e63b6ec9880d0b84e514ab735beae79b609c90c8ef51ce78f6508791391f4eb (by decide +kernel))
      (replay 5 8 7 0x779ba0ccb3718a3d4527483bcdd09cc628f4e7a293a4db (by decide +kernel))
  have branchBlock266 : Impossible (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf4799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock265
      (replay 4 8 5 0x22a32607964cef56c56ceb (by decide +kernel))
  have branchBlock267 : Impossible (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock264
      branchBlock266
  have branchBlock268 : Impossible (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock262
      branchBlock267
  have branchBlock269 : Impossible (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock256
      branchBlock268
  have branchBlock270 : Impossible (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 8 9 12 0x3bc35277a9e4dc6dce79d308aba644c3ce15adfb267599b53c455372ff0689b97f14f3ac2fe4dcad352e9bea26e36e29e85c69a2a21e61c7956c5cc3723cab6182182ad93e1a613e3cb362060f20f2818d356c30469a264ddf53b43f285c37e74d932b48f436e1f73d7313714f40c2d4698818d34dd3b7d4e90a7bea0e90f26fc3a5472b68a81e55b22628e74bea569d6c88d4856d0322615b40c89bea13a744fab023ead48c221e604e88878879933bc818d33026a5f51f4c5 (by decide +kernel))
      branchBlock269
  have branchBlock271 : Impossible (0x1000000000000000000000000000004000000000000020042001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff9f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 156
      (replay 8 9 12 0xef0e0b7e73c15ae09a67686481069f56fce7b82699baa3815adf9a63ec34cc50e09a64d8814629a63edcf0e08c564c225cf13637e2244d9cf34d1f3b59b0dbb221f6cc87c8c99b7077a8ecc9aa0fb37e69ca395a33234e6998a76b821f11154a475c2e0ed1d6d3b32d283542d428ec89a92b4644d498a76b720e0cd6cd848b35a5209b18a8f8ef3b591332fab9eb982d4629a61b66a8fb1f221e11e698478938e083eb9e478c56e4fb0b51b61b6628e7840462b8210118adcb9e479a60b540415cc503cb8273cd326d1f3b587 (by decide +kernel))
      (replay 5 8 10 0x1a6878878df9d339e69a023ac74c34c75b7e77a520cc9cf1cf1df43628ee991f7e4d340474dc166d81 (by decide +kernel))
  have branchBlock272 : Impossible (0x1000000000000000000000000000004000000000000020042001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 6 7 10 0x39e10f23e3bd9910161cd508fb3235234c2bc5ba0d1cf18a47a062064da721821f62313ed0310291240a4789b231704d34e424e7d9cf0f98c53ed030cca1939e3bca135529644ed (by decide +kernel))
      branchBlock271
  have branchBlock273 : Impossible (0x1000000000000000000000000000004000000000000020040011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff9f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 8 14 0x73ca7914a1e3a693837e3cb8273d1f1d614f49c4621b753c7948fa1b27ce9bf293a023146fdc16046acdb90f29e3ea0c349c3eae093634c759baa3843856b2622443ca798a19351c9b08f1a92bc51c9b09b1ba3145690e1ba3149f49ced1f51a942e0f2629dae786fcad0f22021016fd1f8c4314229704ad47c23130e698c523c2248a461c795278c4ad0793142b4c39368f9db0f9cf118a4e73e3d19938273df560539 (by decide +kernel))
      (replay 7 7 15 0x44cd329e1e74051f056ba6779cf0568c53b43ea1bf2b4629dae09a61cb6441d3354a16642d4508eb6940d5069cc98f256872c79314ed34c6ec6200a13bde70ef74d9369c1aa112769a6dfb2314b821f52b41e4c51f569c705bf73d7306ea261ba31415a57a021278f469e4573cdb0c30c90c33147d46aba6322704f98f9beae795e7783c86a86e91f18b0f823dbf08f47c6a9f5405c11bf10118ac09a973cd361d39 (by decide +kernel))
  have branchBlock274 : Impossible (0x1000000000000000000000000000004000000000000020040011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 6 6 10 0x938694939aa818eb0405d336c75b0e0c536c818eb11f1f61992b43ec3c98a819da3040d2cc8808c50508c56052736c11ea1926d994041e4c540c314eb3559b (by decide +kernel))
      branchBlock273
  have branchBlock275 : Impossible (0x1000000000000000000000000000004000000000000020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock274
      (replay 6 9 9 0x202b98e0a061365ccd3076a261393b4d35fc17347c9b8698efb325fc08f2fed5b8314a069cb4e19330e73c73c3eab98fa9a6e095a0d3604c53b5b9 (by decide +kernel))
  have branchBlock276 : Impossible (0x1000000000000000000000000000004000000000000020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock272
      branchBlock275
  have branchBlock277 : Impossible (0x1000000000000000000000000000004000000000000020040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 7 7 10 0x87c796e4ef1b93ac3ec9b849c75b4e0793b5f53bd3b19b0df89f1df13ea38f2698699f60d369cef4a443ea381e4d31d63ec9bb361a63ac2453a6698eb69cef7d5cf034d8103e9a6c3c3e322e789b8fb20634c7d5cf69c4a47d5a91813ea6a5cf66cc5 (by decide +kernel))
      branchBlock276
  have branchBlock278 : Impossible (0x10000000000000000000000000000040000000000000000c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dffbf73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 7 8 11 0x1a538219b37477a72031d9326dcb02fe64c9b7d4c7122beae7b367486957f0dd4e4226e0b2641a1f3915f50fab366a51373c778e98629011de73c39ecd9ba9c83f28a59370469dcf3a50f36c272808382455ab69c455bf21973d913520432df9f53a5c164c7d47cd0b8c99dae0a722722727cdf573d9b34c1ba1361362847b3153920d1f938273cbfbea38273d913a4eb (by decide +kernel))
      (replay 6 8 11 0x4e49b81b70da726a5031393ac452143188db08a50f24e217322df9a6c987cd0db26e7b36202644314db3363ad393b5b90ed1aa0dfb82192315393b46aa060ef2d43a49c8ef2fe7c9b63adcb (by decide +kernel))
  have branchBlock279 : Impossible (0x10000000000000000000000000000040000000000000000c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dffbf73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 4 8 7 0x62834e77a2a314136748c572d0302dd293a4eb (by decide +kernel))
      branchBlock278
  have branchBlock280 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dffbf73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock279
      (replay 7 9 14 0x1d30d39a630243e878c09d6e7bea37e74c39e74bea1aa759920639b721c49c3adb727d9309c8e91a63145690e1ba2b4748c527c1d29384f88734c75942d38d2afe11e8eb85df573c4e4c08404604e931d0bb266947d5cf6fced0e918a3ad11 (by decide +kernel))
  have branchBlock281 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock277
      branchBlock280
  have branchBlock282 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock270
      branchBlock281
  have branchBlock283 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock255
      branchBlock282
  have branchBlock284 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock247
      branchBlock283
  have branchBlock285 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock236
      branchBlock284
  have branchBlock286 : Impossible (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      branchBlock207
      branchBlock285
  have branchBlock287 : Impossible (0x1000000000000000000000000000000100000000000000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67d3cdf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 6 9 8 0x3565ac2729d89c94f57d5b0f999b56c2d6d395f6ac40cf99cf6fc09f3745acafb57059cf1f31296acc53ad73 (by decide +kernel))
      (replay 8 10 14 0x28e20626c7ccaf4ecaf856873d5f375bf15f3e22bee7ad63261ab20b6fce79f15ad1361c3acb5818e3adab3e6b5ab6a78374d396b6dc66cd39cb85c4a49d8608eb0dd2bd5f0375996dd6b7cc3e6b59a7396c39f10375472be9c91118756457c9b87dcc384d98e3acc5077b4e57cdd82d6b6ac15f3743746386acad9ba578c10af9ba818eb69cc9c2edf874888ab2e786dc2be9393736eb5837462a3ec39cf1b93960dd57c3ad375ac23e4d8c511f0db4dc4ecfb2bd8779c2be4dc4dcb593b11f27657b0e6eb7e9c91187573 (by decide +kernel))
  have branchBlock288 : Impossible (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67d3cdf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock287
      (replay 5 9 10 0x356cc83ecaf1d694ad6015af39cf6650f1ce3ad6b4ec6fd5f (by decide +kernel))
  have branchBlock289 : Impossible (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67d3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      (replay 7 9 12 0x6ea1d0f3c32949b626e7586650327661c9b8c38818eb1d216a41a7d4c54e5734a55b1ab02338657f56c96440d7f6ac43cbfb26f2b7e0c54e40c54e44f91274b960df9cf2ff0c9d211216aad88f93b1cf1cf1d6dfae66e840c79315397d418afa8eb4455f (by decide +kernel))
      branchBlock288
  have branchBlock290 : Impossible (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 6 7 9 0xcd8e8b96f39bf4e43a272cc5444564e88744c5445cf1115fc6fc39e938b98df9cf3bd8756c18244475b7e13e445ab4dd6b (by decide +kernel))
      branchBlock289
  have branchBlock291 : Impossible (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 8 9 11 0x1824ecac8acbea8f8ac9ab4dc33673df51133ea6a5cb06ad13794d4b72a38e789bba2bf8f8875a6e5fc6dce5a8e1ce3ec182e8afef38e89a92fe1031d6a38304eb4dcbfab6e781cf794d49dea386e4d49d173c73ceb4dc0c52bc64a0618a758e0a766a57f6ad6b0b9a8e5ac2b2d39cb06db722e6ac86a5b93eaafab68f8d48b9857a6eac8d5ad67d86a55f0c91b96a5591e71f17446a5cf056b826a5b910c8e7705cb51c3e4ac8b59a91c1352a3b722b251dcb6ad130e8afe0af565371f557c0d4abeada3e0b70c951d4f44c5ac53d474ddb913723e6adcb3ad87 (by decide +kernel))
      branchBlock290
  have branchBlock292 : Impossible (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 8 10 0x818fb2fe444758874628fb4e46fc7d8252f9b7e73d733e2bfab6e882fe47c62ba27c5390e58a796b744c5445a9 (by decide +kernel))
      branchBlock291
  have branchBlock293 : Impossible (0x1000000000000000000000000000000000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock292
      (replay 6 10 10 0x1010705395cd5f03545ac455bf57dc15cd5907058756c0b56fce9abebf835664d9157d4f044c6d96ad38e0b0e13964443c43273d5b44dc16fd731d1382b5a522b61e583 (by decide +kernel))
  have branchBlock294 : Impossible (0x1000000000000000000000000000000000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock286
      branchBlock293
  have branchBlock295 : Impossible (0x1000000000000000000000000000000000000000000000040001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      branchBlock201
      branchBlock294
  have branchBlock296 : Impossible (0x1000000000000000000000000000000000000000000110000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      (replay 7 9 11 0xdf9dd0d59bf57d9b0eea9e57c1da89b7e4cd6b1dd0efb564624628f5f96fcee8eeb9eafab61331f6af85ad5f336a7887947081a8eafab6e98736192190a3ba70eba221e51c445d31476a5dd0ee9d386df561c7343bc99877a8e3f2afb7e7d415f1ced59d315f82d0f0c351c51da977573 (by decide +kernel))
      (replay 7 10 13 0x578a1182af86089994f2dd871871ab39c5ccaf8e74cc39c3566fce58609ab77ce7936b9877cad902a193eb0d9cb1b714f7cc69cdc9dd86cef9cb6acb71e535260b0ea3a261a961c51c6fd5f1a737e4cca3ae6047a8e80da71031bf4cca38999477450cb96c3b9a30e0af61ce6a8e30e2bd33284ef (by decide +kernel))
  have branchBlock297 : Impossible (0x1000000000000000000000000000000000000000000100000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde1f77c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 7 7 10 0x30e26673a9e0b9ab70fa6e1d636e36ed5a9e1f572c5cddd14f6e42b4eb4dd6b1f51f73be36e3bec38efb570f9cf6e44dc73873cad182898eb72c0b73be51877d8730472c61c61ce7875cf44c44c75a6e35664c3970eb9e87d1f77547 (by decide +kernel))
      (replay 8 8 15 0x3e6704ef9f1372c3877d29372bfa8e3a2040c999296acdca8ee8b0e0d5bbe73db9050b5639c2069b8e751dd15fd4f1dd0db9875ac36e61ddd08fb6e75abead843289839687901b3661c73a26d58735b710f1d6cd83ba864af1dd0a18f50c9463adb739eaf8774faabec3ab694a9e1ce5fc2fe4db0e36e1dec3ad61ab3960ad1bad38b99cb39e0b073bee77ce5b361f613672c56c16c3853ca36dddd57d3310b8af9461d6b9bba5fc6ac57df342e73c3ea8150c9f2c3808f3e5ab7750f14f34e57c6650cb9616e27d292842dc72ca339d131de129774dd51d81 (by decide +kernel))
  have branchBlock298 : Impossible (0x1000000000000000000000000000000000000000000100000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde1f77c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock297
      (replay 7 9 13 0xd4861d0f1cd43e43e7d50cb9e9bb020d5a6661dd11dd02d51f1f6ee8dd21f61d5b036e61e0b56ddd1dd3ea6ea660d596a1e4ad094b561b739e2b7058792b50fbbae6a6ec0abe1814dc6047d5a94a56b030c5cd876045cc0af0f2f9c36c3a2615b43e1e5814dddd0775813529b9d615b26609b4dd1317f86dd10f2a264dce6b026a82845cdf93026a4eb37547 (by decide +kernel))
  have branchBlock299 : Impossible (0x1000000000000000000000000000000000000000000100000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde1f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 6 7 12 0x3bc6e8c56041de568dd3ac3a66e8c50999d337440c4ddd303a49bbbaaf8fa93766ce5a66568c56054f0e718727c998c509bbba3a6faad615a314774dd0ad1dd374eb51da9 (by decide +kernel))
      branchBlock298
  have branchBlock300 : Impossible (0x1000000000000000000000000000000000000000000100000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock296
      branchBlock299
  have branchBlock301 : Impossible (0x1000000000000000000000000000000000000000000010000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 5 8 7 0x3ea1734a47453b61c30e53dd160cdd03baccae61d153d8337511 (by decide +kernel))
      (replay 8 11 16 0x314af61d3b19b37e18e9158757c2be18e2bc8750361df560cdd4e4074d3b375471f33560c740c51c2e20d40c35466cc53adcf03550318e1e4519badbabe06a9bf70413e8f90ba063ee77c5adf318141ae995ee8877dd11d17053b375874e5cd09d9873066a9c153c3324ecc19a73540c1abe37e61cef4a419356c47d9b3066fcc101470b8af56da737e7789b3b44ec6655f19942e61c3b5cf60df537404da7611f3a626df757c2844ecaf936e78c99cf6fc1421e49da3e0af39e85d0356c75847dd33140ae509ded39834e4dd354432d390cb0674d1170573 (by decide +kernel))
  have branchBlock302 : Impossible (0x1000000000000000000000000000000000000000000020000001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77cdf6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 6 7 13 0xe6839a898fa9c140dcb51c6443a21daef9de998644e08e094f1e61740d5f1011d23742d4b9a1e0c55cc3a46ea266381d11d11f582d0f9368f95a374629b6998648dd07d1d23146e8f23227061740d3b2190ed70583 (by decide +kernel))
      (replay 8 9 14 0xe686dc75ae61cd1ba314ef8a31cd6643065ccc71833ac60c7356b28e050c190331c7356b1831cd5aca385db739e87a7639a73ce99b71cd72c74ca30dd66cb98e0b06a380e69c13bf05a061de26cef9d6d5a8e0c88dd744324794e6942cc8a786e9daf9a060769cd37e7cd03266bf98e1dd3a46e86e879142779461ba284c88e8b9a1ba644e68f275b6e21e1f5382a3a060a1704b98749f210e6284da8e28e3c9d6e786384ed0f1de518e6847dcd7450385d5f (by decide +kernel))
  have branchBlock303 : Impossible (0x1000000000000000000000000000000000000000000020000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77cdf6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 106
      branchBlock302
      (replay 6 7 8 0xb58e6abe0e6abeeeb0e1dea3839ec38d4a8e1f6afbba6383baaf873ddd4ece91ba3826a5830fb30619b1c161d3b1c160cdd744ed (by decide +kernel))
  have branchBlock304 : Impossible (0x1000000000000000000000000000000000000000000020000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 7 8 14 0xe09a91cd1cd66c1f73a63ee77c53dd328dab3bc3821c16fdcd3a677cd4b5675a8e07786fd0cae67d95e3ba29ee99463ad5f1a95adb7086d472bc6dccd8cdae6638db8e69a966c18eb9abe3ea5cd473adcf1d11c1353068e0c323826a5f561c44c44caf21e39e759a960cdd (by decide +kernel))
      branchBlock303
  have branchBlock305 : Impossible (0x1000000000000000000000000000000000000000000020000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 5 8 9 0x1cd39e6196b1cf0eeb6e73c1e4eb7355f3067c8e69a91cd35239a6a5cf3ad29 (by decide +kernel))
      branchBlock304
  have branchBlock306 : Impossible (0x1000000000000000000000000000000000000000000080000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf3f77cde6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 7 9 0xdd18a8887d5ab1f36fced40c3ea28e6a8df9da778fb026cd51da77b369989489988f94640dcd0dc8dd28c8f8d58dd39b0f9da1292226ebea9d8814dfbbe2e64cdb73563ea1c14cdd10fa9badfbe67345cc2e63bea39ba315f573ceb (by decide +kernel))
      (replay 7 8 13 0x13660dcf396768889d173439610135494be6fb8948f29dd664252774af7cc3b4f29dd09498a75b56d388f8ef0f2a3e77d3b0c8b4e759290889ba794e69dd665b70c8bba1dd39a322768809915ad1f1de6a9290e99dd2bc51a770b8ee90f90151c3b58310f0e0b0640503354948c8a7618a75b9eb98808769112521d31d64cd29734ef0a387d4eb6ac999830fb3ea864ed4a42b5116454f (by decide +kernel))
  have branchBlock307 : Impossible (0x1000000000000000000000000000000000000000000080000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf3f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 155
      (replay 6 8 11 0x70482cdb9f24441cd2bddf0f96de1f1111112b5f54cc66cc19ab0ee9bf5cca7866cf919b87dcd7cc66cc194f85c37eb994f73c88a060f2136ee9bf0e095ef98834fabbed58735290eeb9a7cb6e2d62523e57373ceb (by decide +kernel))
      branchBlock306
  have branchBlock308 : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf3f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock307
      (replay 7 8 13 0x72c62bbab98bf894ae63ba9b8b9b96e68948375f54dda90ed1f51cd18a73cfa9d63244cc6fce79ba3bced4a43526e8c544437e6a4ed1dd3a6628e88888898fb1d63bd291114ddbf73422231591129222e69a972c352888949113142064dddd735cf1cd1f56a5b75ad4f (by decide +kernel))
  have branchBlock309 : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock305
      branchBlock308
  have branchBlock310 : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock301
      branchBlock309
  have branchBlock311 : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock300
      branchBlock310
  have branchBlock312 : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock295
      branchBlock311
  have branchBlock313 : Impossible (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock174
      branchBlock312
  exact branchBlock313

private theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H3 := by
  intro w c0 c348 support c154 c194 c134 c214 c144 c182 c166
  change Goal w
  by_contra avoid
  apply boardClosed w avoid
  constructor
  · intro x hx bit
    have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001 : ℕ).testBit i.val = true →
        i.val = 0 ∨ i.val = 348 ∨ i.val = 144 := by decide +kernel
    rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using bit) with eq | eq | eq
    · simpa [show x = 0 from eq] using c0
    · simpa [show x = 348 from eq] using c348
    · simpa [show x = 144 from eq] using c144
  · intro x hx bit
    have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0 : ℕ).testBit i.val = true →
        i.val = 154 ∨ i.val = 194 ∨ i.val = 134 ∨ i.val = 214 ∨
        i.val = 182 ∨ i.val = 166 ∨
        (0 < i.val ∧ i.val < 348 ∧ (52286 : ℕ).testBit (i.val % 19) = false) := by
      decide +kernel
    rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using bit) with eq | eq | eq | eq | eq | eq | ⟨pos, lt, off⟩
    · simpa [show x = 154 from eq] using c154
    · simpa [show x = 194 from eq] using c194
    · simpa [show x = 134 from eq] using c134
    · simpa [show x = 214 from eq] using c214
    · simpa [show x = 182 from eq] using c182
    · simpa [show x = 166 from eq] using c166
    · cases h : w x with
      | false => rfl
      | true => exact Bool.noConfusion ((support x pos lt h).symm.trans off)

end OMA.Green14Board52286CaseH3

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H3 := OMA.Green14Board52286CaseH3.checked

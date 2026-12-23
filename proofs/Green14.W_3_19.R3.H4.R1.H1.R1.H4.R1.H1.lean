import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H1_R1_H4_R1

/-!
# A branch of the W(3,19) upper bound

The search tree assigns colors to points on the 349-point board with residue
mask 52286. Each leaf is contradicted by propagation from red 3-term and blue
19-term arithmetic progressions.

Reference: Ahmed, Kullmann and Snevily, arXiv:1102.5433.
The kernel checker is adapted from @n1stal's merged proof of
Green14.W_3_19.R3.H4.R1.H1.R1.H1, which credits @nijv and @romius.
-/

namespace OMA.Green14Board52286Case156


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
private theorem boardClosed : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
  have branchBlock0 : Impossible (0x1000000000000000000000000000004000100008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      (replay 8 7 14 0xaf8d390fad6b983a61f47c43486d1321f47c62a7618a88894869dd310bbbe7cd6b4366e856c9d8dfae635a8f836d732b62e6b59de569da44421c1a4db0cd95f86cef8efad62d6bf8f9c3e15957c74d6b3bcc306dae656c9d8b995b5ac9f22262cb21de21a44c779f215b2d64ec8896a2b62666d8a386d89f7cd0da76444ad40456c9d8df93b2d6b985ac9dae6868b995b06fdf315b77caf5acef1df1ad80c644b08c893f0da3e76847d6122264466c226ef8a69de3babf9115ac444bf96b4edf331629 (by decide +kernel))
      (replay 8 7 13 0x1731732771e82265acadb724edf32e70f8b9844ce90898fb2fea39f216b5cc43ebf9f656c5851f3b4888a387c8fb222cd8a3a1f222b598af9bba35a1da2267c91118a56df3062a2648488c363ce44447c778f996b2b26e8768a7973404898809593bc57c69d4f1a73bce798a7c9118a45ac2d687ae63cea791f0db1cf5acef9062b14f1f347c7cd7f19b2761ad77d6b44cad83e6b5ba223e3a29d8a11616e5151010dd44c244e9241284629f24454706fd20bbb0d85addd11f22a3e5b97cd7387e05 (by decide +kernel))
  have branchBlock1 : Impossible (0x1000000000000000000000000000004000000108000020041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf07d9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 223
      (replay 8 7 14 0x17f49c4069497351cfb17f1011734a4dca8e8981e4fb4441daa38a393e2023b4404508b9cc61aae984888087528444c36579b63267d42030d9cf1df82db904494d35432673db929a8090dbeae99868f84a46191e8c374e171b917306a94207b3546d95e1212bc9f80ce9b4e15f2525cc27db980c30c95cd574d930224d56e5cf8ac74c99c8c4fac2f0581127d4d54a4a69188405e5905b964c0355b936dd395dcf86c21c4f8809862030b586c9f1d430c7d444ef (by decide +kernel))
      (replay 7 8 12 0x3265aa3e1de88847ced6e443e43ef990f91177cfb1933bc1dec9b721f63bc2020c32d46a9121f59347dad57c147226f3bbe10e51c73c9f3bc0c2c1a4459382c404868ef1d1075112d686146ac6273e6b0ed2e63bddf2be0306e593222d68446517d61b36c1b605091e6d9f602847b51e2b3bcd574da7 (by decide +kernel))
  have branchBlock2 : Impossible (0x1000000000000000000000000000004000000108000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf07d9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock1
      (replay 7 9 11 0xdc9bf51c11f11f86dbf0c308fb7f0dba6af9f6082ddf4360892521d4af80d4f69c2523e68f91121b0684457f1a72fe77a66af834e6ea1e2fe3a6d39153bc21c889f61b6372b0a26a3b5614d3ec6d877824529356ef9d30fa95e8ad0d885c77e2b43657ba66db4e29a34f15a1b1113a6535476fd73 (by decide +kernel))
  have branchBlock3 : Impossible (0x1000000000000000000000000000004000000108000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 7 12 0x1f644cad87d54764c6e4898afa2213357d1f03a27d9aaa3ae60af222df81bf6e4af3ec88abe0db1da1f48f0225bf3b4224354a136caf26330d1f122abe43698dbf3bd5b82c2228988695e16144c07d5cca6a8e57cfb15f023e8991e7d898d0dc1677b7ead9aa15b08914d47d9357cc374c0fa8f82d51f6b4898535475cc35b05a1f23343e898898ef0c54460356d7f (by decide +kernel))
      branchBlock2
  have branchBlock4 : Impossible (0x1000000000000000000000000000004000000108000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 8 12 0x35691488a2614d51cafa3e34e34e14d87dcb51c28ec9b7eb98e58a387cc86520bca8fb970f87ce511f327c1dafa87d61786e0b6fc4046ad471a737e28e6d9019d13ca4f82e647a3e768dc95f3ee0b77d5b1b93ea1a77d47cc7961b6fd7373c1f56ada70b9882cfb56c89bbedf8c9856d0121a3a6036b42e62e6ac9116fdf305cc432904d57960b1bf7cc15cc53ec224ed0535bf564e972d7f (by decide +kernel))
      branchBlock3
  have branchBlock5 : Impossible (0x1000000000000000000000000000004000400008800000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 257
      (replay 5 6 7 0xdb2be2b6e58e8a7680872cad9de2b62b6e58f986163f72d3b405f10e5be24ece9 (by decide +kernel))
      (replay 8 6 13 0x2028fabe30aad8224fb185434744cca022da48acc9d29d87451f0ad96b405110c295a434326efa0216d51ccc9d29d8e891f0406417953b72e63121057ce59127c876a421cb8fd018a42bee09f114d406171cb0ad3ee1f030c8f1012bd5f1131d1405470db85c28e578609870f887d5b27d1f0e5a028883e41d216a7c9127d56b03ea02ac8744ad2313a2564893ee3f0444fb2b4868899593a60d05a82025aa8e898808405991bf7c4b53ec891851d13ea27d011c156c56df12b6174edf3 (by decide +kernel))
  have branchBlock6 : Impossible (0x1000000000000000000000000000004000400008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock5
      (replay 8 8 16 0x80b72c28908ef0ef3824450d1b93322d647a664666417961b40680ab61333a42d689876ab62d677a4216b39651d131f62292b41bf21793d0fb831491e3ca4830d8e7a1f80db956d0100b551d0f40474a260b537e73d013ed3b076a4227622a4ec60b827486e55b0fa9863c8c103c9865aa02099c1673cc986d8c31854855b3bc4ece913b0e8890522a7656e0b43ec99cf30c6fc745931aa6da024487481121f4ef56c9da4232634e73c1f41e43e9aa2d4fab269d86d8d39cf4ec57c9d9d164d5b4049f47c1f4077ab66d89f404ad4456d (by decide +kernel))
  have branchBlock7 : Impossible (0x1000000000000000000000000000004000001008000000041400020000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf07d9e1f33c1e7783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 7 10 0x88be61c122247c363e682c37e479e586dcf1011854cc4455b120bea445d31c1222a3bbe1f222aef8a3a760629f2a3ae6878c29610704b0c16ef9cf56c3a2ad872ddf39ea3ae6444ef0744744eea660f97955b82d731d102b720bcb05b960e9835f34ed7f (by decide +kernel))
      (replay 7 7 13 0x36da70ee9d347c73c82d0da3ecd836da70a11d2404794405e739edc91166c5cc8885ccf95fdcb51c1012223e5e786c4629151f72c40488bbe3ce7d5cf1df3361f2404704e972d7f4ed6d07059b0bf8c17c4e0a510c10436efb824486098a7c901905a77955b0fa8ef915a1b4167c9f55cda707d5f169cb9b962b626656d9b0f90f9325476e561 (by decide +kernel))
  have branchBlock8 : Impossible (0x1000000000000000000000000000004000001008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf07d9e1f33c1e7783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      branchBlock7
      (replay 7 7 11 0x56db964cbf847e0b23f48b15b4e1733ec8f9b987c69c865c119b1d3336405a79041a79055b5861b0e99de12777d0fab6069ce5c2e999de1de4ccbfa1eb988087dab64c6bfa76b58404fb1331d35acef1010db69c1de5fd4772c4cc93ad6b98405730809f6bfa7617f2c2df84cd6d0fb584bfb960704913ed6d2fe2feb0b361b61b6d38a3b96b984056d080c5348f72cdb5fd3b47ce9 (by decide +kernel))
  have branchBlock9 : Impossible (0x1000000000000000000000000000004000001008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf07d9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 144
      (replay 8 8 11 0x74ce79d22263a67d851d1347c3ec27c3bca147d5b0fb16d2fe74a7607dbba13ef8a0569d734542b45ac9d8a3ae65fc4ecdcab6479da0b09b6898c31188a3ac289b360ed66c4f8c3061ba60c310d9b689ca25ab7ead8ef857a2b4366d9cb093ab611382d475ac2052d4f974d7302d476a3eb688fae623e05116a4784fa3e808c2836d22a3e5a9f6ad88f9130fb2023b55b0579da2d5bf5fd3b2245cc3e2e8877a22436445bf0ed1de405b956c44cad851c3155b3bd1121721942e779470808ef51d0f5cd6b086c4f888b968fada28eb987cdbf5fc3ed5b4ec7d (by decide +kernel))
      branchBlock8
  have branchBlock10 : Impossible (0x1000000000000000000000000000004000001008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 6 12 0x37e73d3b23e1015ace79dead8ad80dfc0674da739e4370f9b6ada3eb087781d29151f82c2028fc3ee5847da774c2021f547d5b4edcf5cc20348a6dab611f79c8f518ba6b9823e749016fcb9843429a304e947e3f10d2023a4adc6621a4061f086ab60e947de7915cb4ed7f (by decide +kernel))
      branchBlock9
  have branchBlock11 : Impossible (0x100000000000000000000000000000401000000c000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 7 6 10 0xd59331213bead826715ae643a82c6fc90c56adba6d38568c50fa9bf82d5b0b9b26e5a8e3be4ccad8243159f52bc43ba63a64340449aa43ba693815a1f4af8ac7c48892145705ab6df8f9849ddf47ef286dc2ea38ef84cca3ae656df327d6b (by decide +kernel))
      (replay 7 8 12 0x9d947147584324628f91151152b5bf39e22a51ddf5ac3543256124223e27d110a7a1a39e28ea798a7cab60f90f9584889f61730f92c2a3862a76898a385854739ecda9e1a739e6d89f2768f9d2b68ef9cb15e15e2b853cad0c551c3545ccad9f537e569472bcdb10f28e1475acb98908a3bcaadbbe28e66d4f2dc56ca78f98ad8ada7636ce5bca7d4e7ada4385b53b29e56c3269d96b5cc3eaf982b4db7954727d01 (by decide +kernel))
  have branchBlock12 : Impossible (0x100000000000000000000000000000410000000c000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e77d7ddf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 6 8 11 0x44c7d912314f925272df317f2b69d82b4629f656cbf894a9e20231456ca78af15b1f64fa53148478d397f39e578ac95b3544a49f47c3ec62a224ed21 (by decide +kernel))
      (replay 8 7 13 0x5fc45642e86e29101c9e3144a47c9118ad4777447ca38909019b6b986e8c522207d8ef3e4890f913e62a42adc1a7d5a716d0d522221a314f923ead97f41a7d4acb960489d23150682426a89093e8f87c9e504f98a8352177d5b2b27d5a71e518a834fa8e5ab2bfa763ba1133a4869016fc354629cb86421e5fc77b56ac9069068c515ee59f23e615a898ac8d5a4257a5212113e568c54442b6df83e42b462a8e8987cab612156cfb77c3ba1f2e59bf82c835f35fd3b15b1df44cbf8ef7d56b (by decide +kernel))
  have branchBlock13 : Impossible (0x100000000000000000000000000000400000000c000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e77d7ddf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock12
      (replay 6 7 9 0x7d84054d276acb7e11f09663382dbf1015fd5972c5ac23e6dab6406e583ed472b61f547dcb324202b9856c36d1f2fe462779016fdcb565a7 (by decide +kernel))
  have branchBlock14 : Impossible (0x100000000000000000000000000000400000000c000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 220
      branchBlock11
      branchBlock13
  have branchBlock15 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 194
      branchBlock14
      (replay 7 9 11 0x1da3147791f22a1d369c1f6e995b5ad0108fb5612747c454fb66c24e7d8d5893ba677ad61f614d11e29a4fa028fa767481bf7955b3eab587c8f29f50db1de18a7cbce0f979c4041d2eecb21f21d24053b905e577e0b01f30e90ec366dab639e3bc43de73eab5ba6d39019f50748c53e488bce72c2221bf0f98355b3ea22a56e1f2bd6b07c9118a451e4173df366d13 (by decide +kernel))
  have branchBlock16 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock10
      branchBlock15
  have branchBlock17 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 214
      branchBlock6
      branchBlock16
  have branchBlock18 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock4
      branchBlock17
  have branchBlock19 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      branchBlock0
      branchBlock18
  have branchBlock20 : Impossible (0x1000000000000000000000000000004000000008000000041600000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07dbe0f33c1e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 6 11 0x2bec9ada0325f1614cc9f618ac88c31013822297d59106650b95ee98cca291912be0369cdb5cc135c6718bca7444530dbea3ea7c5a7051caf1ec1d23e4614c91aa7d90e3226184790d90e34e66447edfbe26e4af36e0b1a716e1a782caf56561 (by decide +kernel))
      (replay 7 7 11 0x19108719135a372b09592bd5f3ec58457d912b22b2ad9861d33522b680ce9b726b479c405d364c2d46a4af0b52173be57b5abfabe02bd011f558593074c8747c664435ad35257afeaf85cc7d56164c305cf6e5bf0efb561a93ea565c13beb9877d610dcbca7c66382c3224628a55920b42ecc95ee984f8c11912b213e8f856cf896e27d732443245cd911f11f1325612be0369cdb (by decide +kernel))
  have branchBlock21 : Impossible (0x1000000000000000000000000000004000000008000000041600000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 7 12 0x23f72df116d6e4d49591cb20238221737e6d8c97c5851855fc0db6e50111370414240489b7e1930bbe2ad8325cb0e91dadcac20acba302902862c52fab525781b940685cdb7c58510cb966e469ce5be221e405d166470442e6dbe210f7c4405d1665591b906d959815d11f32b28a5f56a573 (by decide +kernel))
      branchBlock20
  have branchBlock22 : Impossible (0x1000000000000000000000000000004000000008002000041400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c3e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      (replay 7 8 11 0x4067d45b47ce29305c10c30f9ada10ec295ee98b6808990514be6b686a8dd614af6fcd4873df13a26a4484608a107d142e7b7234e242dc9a9314354484c52414527d4dd1f56a52956c3727d5610c921ef8872cdc8c53525aa423966e4d494218e8880c956cfab72192e5be63966e48885a8c51f5375c10e59b948488888992f8b0a3ea1d235464b961d2325b9584375a92bd47 (by decide +kernel))
      (replay 6 7 9 0x49c3146e462ab6578938ad86a5475ccaf36c2dadc9d30949015b4b0b7e111090b72b9b321115b5ad51c24e24e90b32101445ad1995655b0adb7e173222e89b98144a3028808df9ab3b443cc58a5f56a4c3 (by decide +kernel))
  have branchBlock23 : Impossible (0x1000000000000000000000000000004000000008000020041400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07dbe0f33c3e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 109
      (replay 8 9 13 0xe7ab227c3225661b22980c64419185d6d8a5d30e59ad37e35a6fe17352f987ccb580c332df81aa8f59169cdfc2ee9afe37e34e112e58c886eb82192e5b0a15a2842b450a4212121ab0992dcc063721995fdcb0d52b2d38222c8c065b5bf352e9c163321913827d58569c3ced395f08a8c980c4550dbcadfb720892d464b5a0efa1b3a6c899969c795b9101112d6a9ac980c980d0db26d3886d14b265cc5cc706294369486490eca22db149018f3c36326416e5bf73caf (by decide +kernel))
      (replay 6 11 13 0x31dcb0fa8c94a4185372b0992e5a260dc9cb37e3726fd93485993520d499347dd31936e4534888e781ab2bc0686d936e47d44ae86cd564dd36fc5fdcb644105a0347d5f372c9b5a564c3 (by decide +kernel))
  have branchBlock24 : Impossible (0x1000000000000000000000000000004000000008000000041400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07dbe0f33c3e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock23
      (replay 7 10 11 0x8fabe35674c69ce588a6032fe578d5815f018c310d325ab6e43567c8f88f8a1a648fa9f1355cb5854744c020324529645a751c372898bf9cf6447cda96fc0a131d4772cfb0c99cf045701a1b8a5a703ab225fc4367cc864e9c2ec89998f5cb2bd4736d73 (by decide +kernel))
  have branchBlock25 : Impossible (0x1000000000000000000000000000004000000008000000041400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c3e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock22
      branchBlock24
  have branchBlock26 : Impossible (0x1000000000000000000000000000004000000008000000041400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      branchBlock21
      branchBlock25
  have branchBlock27 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6787ccf07f9e0f33c1e6783ccf879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 97
      (replay 7 8 11 0x1c187dab3a63a622964ddd5846645846a506b9edc8e7ba6adb361596a4375910949150e987dc11dd58445480b5a23e0898a50108088911f3a5ad3730fb22c9abe3ce1ad382c9b7e1c156e1f15b73c664d68e09d2bfa7637e3e64055f1c1222bf81bae09a92027c52756c1f23b48a88995956db95856b (by decide +kernel))
      (replay 7 8 12 0xd484cd6111356cb766c5b43b4614c956d3b04a5852b65bad627c16e87df33a6114ba239e948b68e8c3a80db966d5b1852b6b58d6a7637e6a474cf9ba230a6a469df16b53336c374357019d34a42b55b0cc9dd2226e443e905148b7375c156d9b15b4ec15a7484828a5c14a4dd0f93156b06d86dc3e614acb8244469c3a46289489f3755f0ac89f77c5fdf34ed914ce0d (by decide +kernel))
  have branchBlock28 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07f9e0f33c1e6783ccf879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 7 11 0xb08cc8cc991115704e93a6bf8ad8ad9ab5856b0ad9b62c2314f90d58cca335fd6b1155842b55b2dd130cc86dba28083b46dadae0849c4523cb0f98624e64a3e748bf9b6b089d84054d22aafb22c981da3d98a16d7c456561324336b096e16d2b4192d38649d12b56136d33 (by decide +kernel))
      branchBlock27
  have branchBlock29 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 6 11 0x1c13a26454f23f019330999b6df82668797f36dcb0adb6e1f2e78416ef9cf56c416efa6615943de769c10132299a1e47c56d7f72c3226a5f30f2b226a61b6fd3b1bf0efc0661418a7cb961f2e983bee8864bba1d13baef8ee9a973c9f3755b49d6b (by decide +kernel))
      branchBlock28
  have branchBlock30 : Impossible (0x1000000000000000000000000000004000000008000000043400000020000008000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be0f3bc1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 6 6 9 0x101a3315b1bb15b4ec2887ca119b35a6e5cf5b43a4d69a91f31ad79d855fc352bf8568c55b5111bf10db7ee78768d6c0a0ad3b44fb7eef8df9cf7c46b415a769116fdf3076b7e2223b5f172d91 (by decide +kernel))
      (replay 7 7 12 0x1112da6454706a8c323d1f0e91152423a5990445a747c382e5afe15b1f2e0bbec288f850b32ac9a90adbbe73c5fc1aaa3be2e5b22b9856dcf147056a8ee08e0ab62b6d4ad61a95ac352dfb9eb9856cb70b9ab6112df8dfbe215a3ba834a1705990b99136fd910644f896a449228adc521854aee595b7c48895ad687761f6a57f7cc2e62bebfb7e56c1d26b4e0ada61439eadb2243687da947d93 (by decide +kernel))
  have branchBlock31 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000008000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33e1e6783ccf879be0f3bc1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 8 8 13 0xd39bf19172c80d93080e2b5ccaf99b08c4c8b4e87cdb72c6a4d3887df366c7cce7b5a08c50169d0f9b6644d6b9643a661112c264862843ebfb360e09593e250bba382644f88e0c5306b4e6e8b997f1cb58420d665a735aad9a92b43143527c5dd374122ad999352115484f89a96e4ad73cdb44c6446fcaf9cb4545cc22a5859b7cc57ccdba60dfc1687d1529a35b1497372d7f0ad9996fcd688a9592b6372b0b364824830f8dc888bbb14b52e781c15b4b0bba6a55f64cc3 (by decide +kernel))
      (replay 7 6 13 0x51cafada1d364c3146b4e995a35a644f8b9699a9e1cf3262fed4b7e043e034366da2632245686c4cc8ace89912460336d4f69c17f3be8980b0992eebbef28e91d11cf6e5f3664d4a8eb58c881f2b0a66242565010ed266c8a1e28ebf841b148f39213a2266f8b321d17c59169d4f72d73 (by decide +kernel))
  have branchBlock32 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000008000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be0f3bc1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock30
      branchBlock31
  have branchBlock33 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c3e6783ccf879be8f3bc1e6783ccf0799e0f33c0) := by
    exact branch 147
      (replay 8 8 11 0x1b92fe72c2b619177e1f30c5b8bf8b743ee5a263be482e5ae61855cc36dd3061ba65cdcb072c8f30c2d669c645cb5ccb71a727e038a41bf795cb1910f972cc30df9cb6445fd3b0af9cb35ab696147cdb1a93226b49f64c5cc8cc534c993b876310644b719127d73904584c88e999111f58435a8f8c8a76bf9b617f0db6e4e5b222d672d7315b18535abfa765b84049d91f30c2da56cc8b72b993f1491488f9732769045349d85b86291f30ddd8a61f6a5f3 (by decide +kernel))
      (replay 8 10 15 0x6442026453b1915cd991731595fc47d61322e58584c89a945423ed49ba4f8ac9910a3b2272d1322220232221ae5afe9d8f99f10c8a8ecc8cc99172d732dc3a664cbf96d17f0a796e27e033a608fb32bf96172c11f9ae3164c2c2645b9352e788f9730897ccc9c3f22887c57d9347c645111dd5cc112cc9910c897f225ad4ec15f47c9d9732230fb5328c0a0f39cf43e27d6d704d48b68e9afef88f8ac234e15f47d931f316d64d3b2e6c88315914464116120311372ce9b2229a6b4e9afe32614d6e4d4be66b50d90da0327d6d8a4db (by decide +kernel))
  have branchBlock34 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be8f3bc1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 6 7 11 0x644bf9a9372f99111131a7645731591a92b2f991166c0e7b72b9bbe13ebfa764327c43e2664acae623f914f8ac335b961731df4067ccf8ac2878f8973222a787c4d4be61f36b53b2e6bf8c89ad27cdb (by decide +kernel))
      branchBlock33
  have branchBlock35 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be0f3bc1e6783ccf0799e0f33c0) := by
    exact branch 99
      branchBlock32
      branchBlock34
  have branchBlock36 : Impossible (0x1000000000000000000000000000004000000008000000041400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 87
      branchBlock29
      branchBlock35
  have branchBlock37 : Impossible (0x1000000000000000000000000000004000000008020000041400000000002000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e678bcef879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 7 12 0x6fc19979e2b09d91331c3b43556120257c063ea462242644acc1a1daee9f52be1b69c404202e9a034cc0e5c7e86d9151c1f569d0174c7d5a964c79cf983b4b572d7f8a427c1f343672ce9202192db8649cb1f33965aafe3195f0f843ad39a910ea296e4aca77018dc84ed993530193387c30a644904776296a5bf86dcf (by decide +kernel))
      (replay 7 8 10 0x10da031f16ac79cf89cb0649f16de034cc1918fc10cc7ee5b26a785ae031bf86dcf0ccc067cce58fab52bf98e16d133326c8c7e1cb43632301b4ea7837272ce9644d4c3e1a97cce5afe2fe6a44328a4644d4c3f35c060ad21adc8eea19664c89a986dcf2bd47 (by decide +kernel))
  have branchBlock38 : Impossible (0x1000000000000000000000000000004000000008020000041400000000002000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783cef879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 135
      (replay 7 7 12 0x6fc3222669dc068ac814fac36d3862885d01afe868e8915b4e7d4dca02b587cce99e75ace58f89a93ba42ed38c8b9699c7a047df340686c86b72c88869010633968f8ac879c86b22e596b4cd9905ae5181480e416a61f1591a71a70ed5fdcb6445acd38768c51f5405b95b43728096b6a6290acc064526a50f8808cca1a6a6035ac6e4cc9911bf111775a986dcf (by decide +kernel))
      branchBlock37
  have branchBlock39 : Impossible (0x1000000000000000000000000000004000000008000000041600000000002000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07f9e0f33c1e6783cef879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 6 12 0x665bf3523261df56c80d6d87c44cd4a0373db91016b45fcb08ef9d3436c89a91016b5f52b21f534ecc9a91113a20b556df1352d695a43680c5b4406ccafe19343f0d9d3644e98342314055f23147e325610645930c8ba680da7586290ada1b19980d6187dcb (by decide +kernel))
      (replay 7 8 12 0x1617942da21ab08dd1cf51caf1c13e215e7d4dc8dc9f54ed6d1dd3960c9435b93e2b0a1e8987d5a93221017c43a4869016b4534d395f644d495e10f40457d0d44438210d22456a03664d4ad63226155b4ed7f16d087adae09a9080b4e202e5be220269ce5b223e21d28986a480ce9b7287a022be3a20ea404ad9cf43edcac28687485850f404192b0a1ae595e0e995a80880a1a1cb644c54454f (by decide +kernel))
  have branchBlock40 : Impossible (0x1000000000000000000000000000004000000008000000041400000000002000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07f9e0f33c1e6783cef879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      branchBlock39
      (replay 8 8 12 0xd6a9e1da578665e527d0d56c73cbf86657f39ee982d42d5ad3523ba6fc2d5ad3530dada1b91b915efa8c8914ba22454a28a61b24545286caf7d4dd4055b64d1f0c51f13a421a5791f58414f69cb58645a71f1352eea8e578ad9149a966caca3e0af352b58f899124143e2d6566296a57f4ecdd02b5ab06a5016ac69d0fa3ecd88a5ab39ea3ada34e72c8f8d588abba1f2e582d4f96e547584372809f1057a02b68774d485690d6e547584bfad60b516f019cb2da202704314374568e798ae09a95b46b46fd993523e237ecc9a980d7f5ad3b43d13 (by decide +kernel))
  have branchBlock41 : Impossible (0x1000000000000000000000000000004000000008000000041400000000002000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783cef879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock38
      branchBlock40
  have branchBlock42 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783cef879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 109
      branchBlock41
      (replay 6 9 11 0x14f06eab219339ec885cd215b45657f1a93753b47c094ad632247d3b3a44828a4acb36352b586a4b0b365addd09061b43e43714bba7d45fd914ecdd30d13 (by decide +kernel))
  have branchBlock43 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf879be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      branchBlock36
      branchBlock42
  have branchBlock44 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      branchBlock26
      branchBlock43
  have branchBlock45 : Impossible (0x1000000000000000000000000000004000000008000000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      branchBlock19
      branchBlock44
  have branchBlock46 : Impossible (0x1000000000000000000000000000004000000008000010003400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37c3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 5 6 8 0x37e0f934c354af0dd27dc10af13e43df10d31f643487b22047cbf9a673d2156d99 (by decide +kernel))
      (replay 8 8 13 0x1c11997c5f3406bf90f8d306456b16e89905a3343ea7880830b06a1f7ccfb21abfa1ed586390d1b6101b3221ad5ad603ec16ccb9e0c77ccdb90d0db18e2d5995fcc30869995fcd347c0f99cf3752144c16e3e6bf83752173d1331c80cd32171f31b71915fce78b780e1d40d5b086a2621ea78b5819932250c16638284c92bd131a68f8638d30d38cc7cc63853d9940c47cd387c2263ecc7047a3e69c16ad8808c51229f63152921a664202315d133243490887cfb31c19286a1e89843e6fdf3875031013323330f8c89998ccd35fdcb (by decide +kernel))
  have branchBlock47 : Impossible (0x1000000000000000000000000000004000000008000010003400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 6 6 10 0x40b188e5be270440423e23eadad66e8c898ae89229914a41b63ee1f3e673c72c31480ab65ce0b14f1011a731469ca156c4068f88fab6b581f450cb23ca18a40450c0b28847cd31f61d232262bbb22b9623e69d7385d99 (by decide +kernel))
      branchBlock46
  have branchBlock48 : Impossible (0x1000000000000000000000000000004000000008000010001600040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 7 7 15 0x15b15b336a7856d5f39e5ad1f0dcad669d7306d91e16a57c8719133221e3328fad66187cc5b60587c87c6a8b694f0ed56c7dabf0595e2ddcb1f516b80c69c7c4b772c466e886fe0b39f1585b8c51ba8f6030cc986356579bf34e20306a8b518a2863172d5f0b5142df9f521c5b8d391985a8a18c5bf7c61756cef (by decide +kernel))
      (replay 7 7 12 0x1bf3823824060db3be177c5a708983550118a8f86189f15e779915add12450fb17343c30c3edcb53c284629dec8a521733e70f906b9e16b47ca787047dc1aad83743e8ef942ad9de4a20fb2c8b6c8ae58b5ae7058d38a795b66c30c1010b73155b8cce995e34e50b9615eb986e8a12b65cc30c6fcaf0ad99130ca12032e64fa3e1912027c4323189f12855b3bd6b85d99 (by decide +kernel))
  have branchBlock49 : Impossible (0x1000000000000000000000000000004000000008000010001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07f9e0f37e3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      (replay 6 6 9 0x106a1f56cdf9d30e99bf5fe1701f15fdbf39e8fad6077b361617c57f7cc7c43e2db92301ab60ef69c32221c618b78cdcb04a4ef73d9b74e1d (by decide +kernel))
      (replay 7 9 11 0x73c07d18b05a3324277ab616166ce58462b0ab6484ef05859b16172cb743dab44c1ba10d1bb05a1f12173caf02d5bf5fce7842ec88ccb7f058665bf73dd330c0db485130d50ed485610c902d5d32bcdb17f0ccafee99870b9a6ad80a172c779cf21cc70dd1921aa20b56da73967795e0bf8bfc3e63ba217f31c3e677ce9ba287b220c124243db958487c56c41a8cd7f6fc3eadfba705856cbf8b0a1f018ad9dd72c72c5fdb974e17664c35ad1f (by decide +kernel))
  have branchBlock50 : Impossible (0x1000000000000000000000000000004000000008000010001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37e3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 6 8 9 0x2050e995e3be170b0a4222b0af85d213bdbf1a73727c40af7c5a70c7434b083a66e4eec2e90b328f8c890d2c234e7759943d6b (by decide +kernel))
      branchBlock49
  have branchBlock51 : Impossible (0x1000000000000000000000000000004000000008000010001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      branchBlock48
      branchBlock50
  have branchBlock52 : Impossible (0x1000000000000000000000000000004000000008000010001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock47
      branchBlock51
  have branchBlock53 : Impossible (0x1000000000000000000000000000004000000008004020001400040000000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6797ccf07d9e1f37c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 271
      (replay 7 7 12 0x14723c9094f1c10e59c135aa38dcb36a7a260509914edcb121322db8e5a9e7d82247ccad36c224306416b41da69b221b66b4c89c135424135b0181a664e417946b5332b420386e4148a449b620b23c82c3ec224db7ccb9ad690b321b63ec698d387ccf957c2e66fd995ad215851f (by decide +kernel))
      (replay 8 7 13 0x6d88099131cb0c0a3270e84846b60d3ead39611998f61b0dd23e3ec9987cc1f244b6e23ee089d96b382ef93334c7c4c944c41a4ecd343a90c661da1c11c1462e8890911664ad2314044856136c276e8824301b7e462ef9b60a118a699f28986454f0e895a644cc9616fcfb82c1da3a266c406e8ad66e8f8992818768c93ec23ee58f88efb82396c88648d547d3b1d138258423f0591164547051d9157cefad66983e67c503266af9df1d30ad74432656b323a27d5610ad4c620d746410e095a6a829b20a452b429b20a45225991f50d32256182d1f36e17 (by decide +kernel))
  have branchBlock54 : Impossible (0x1000000000000000000000000000004000000008004020001400040000000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 5 5 8 0xcc96186e193ea2c2482ccc3e3e21f569c47dbf35a90c06048513665f11297060d (by decide +kernel))
      branchBlock53
  have branchBlock55 : Impossible (0x1000000000000000000000000000004000000008004000001400040000000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e3f37c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 8 8 14 0x24274873d3386d3b40c80c1214ecb5b3305882ce796b6661b1211215ae1f19b1a743e73e1b0ccbe61994860321d4830dad681880c48488c36cd874a766990190ea4186ca38ad10d96b82c32640720c365ce1f22432320873d058b9c3e90b32749b61211d2618909a626626687ce936c3a56b5851f0382e890ea1711f18a24274c1686da71ab87d3b53c0c53e5d10f95854744c322e887cc3a450c068f8a7ba637e0db82dcb1cb87ce7a66cc874d5f0c8b5672c66ce5ba6a7a520d58f9b37019d357cb983228f93357dcb584fb (by decide +kernel))
      (replay 5 7 8 0x382585ab0ccbe6a383370f834c6aa3e3ed5f4cc2fe698db51dcb (by decide +kernel))
  have branchBlock56 : Impossible (0x1000000000000000000000000000004000000008004000001400040000000000008000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock54
      branchBlock55
  have branchBlock57 : Impossible (0x1000000000000000000000000000004000000008004000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf8799e0f3bc9e6783ccf0799e0f33c0) := by
    exact branch 99
      (replay 8 8 11 0x242ccb4e1b62fe80c36d1f5ac6e5cb192a382d65cc8f105b4e72c2b464ad68f8b9afea390e37e744436df8665bf7cdf111f1f62266a8fa14237e7d8644a11c10a16455f56c1c17ccfb5fc396b987d5bf07d95ad6be63320b56b5cb4cc74440a7d5bf664744705288fb22256b5ac9a3e43a761733ec3ed5b0dc905b965ad9147c1cf34e3e2e5b226b4fb1471f169c3e251d9172cd6a06a78ad96b0569f2374818c951ce7a261d21d23827c4fb6b4744745f11d1815914ec91 (by decide +kernel))
      (replay 6 7 9 0x32258419923c20587d0b90eb0a666d8a3836d9907d4845aa76698192b58745470d51f53b0a10ccae69d90e698a384ccad21c5849136d0f (by decide +kernel))
  have branchBlock58 : Impossible (0x1000000000000000000000000000004000000008004000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf8799e0f3bc1e6783ccf0799e0f33c0) := by
    exact branch 79
      (replay 7 9 9 0x5cc51c7c5a735a8183ed032662e61bf64cfb133206ad88f8dcbbeb5b221f656dad30c40c7d8e08e0a067484cd5b2035fc914adbbe322705cf102899c16ef8dc9d17cc645cf314db05cd913ec1f69997336c4447cc6461f11f2ff01a8e21f266dc9a70949f647dbf5ccd385d3b (by decide +kernel))
      branchBlock57
  have branchBlock59 : Impossible (0x1000000000000000000000000000004000000008004000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 87
      branchBlock56
      branchBlock58
  have branchBlock60 : Impossible (0x1000000000000000000000000000004000000008004000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 8 8 14 0x36c3ec89851d6b40c6b4dc9019f55ac4a49f4cc910e9b261f264d1320329a9983b44fc6687521030d9131c888908e9ba20d399b704cca42406705ad0b535623e6e603382445d177c6e4f89210998fb64423d36d13486036fcaf82c37e58483529485cf1130908f657848466c4a5bf4ccaf36c584b58d388997382c3e2df9ad3eab5b221aa7c4a69610db2e6cc96a2d64a472cafac22d615e2d4db222cca4237e0e9b266d8cc9aaaf86646ab5a3225847d5996fd6b4cc8785d5b (by decide +kernel))
      branchBlock59
  have branchBlock61 : Impossible (0x1000000000000000000000000000004000000008000000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      branchBlock60
      (replay 8 10 11 0x7ca8e1471de47df3815b90e09f135a1b94859b0909f13245bb96c28dc95f17369c1da638664fb2dc44c7c4fb35461b961ab3967d8814f99cb3ed5b7459107c9131de6e55b1ab0ad6e59b08755f0e9abf0ba061da3725b9f615b0691d36e61757c6e61f30dcb069cfb1f31de99b560fb6dcf9ab61f13edcb7456153c2b63267ccfb3ea1d243c744d38f9b727dbcac885ccad9991991ba1732b6d38ccafef89920fb72c332909911215fd6b07d3323255b85de56153b (by decide +kernel))
  have branchBlock62 : Impossible (0x1000000000000000000000000000004000000008000000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock52
      branchBlock61
  have branchBlock63 : Impossible (0x1000000000000000000000000000004000000008000000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 7 7 11 0xb996b4845ccb5ab2445dd1d109111f0c71a69d933315592c20b5a3ee882d70fbba3365adf55842e6d385ac5acc347c36d7387d591a711f1deb5a223a20ed43d594360ad03e4d37ccc5744374868e90c71a662ab30fa7728c0a14d83641 (by decide +kernel))
      branchBlock62
  have branchBlock64 : Impossible (0x1000000000000000000000000000004000100008000000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 288
      (replay 7 8 12 0x2e64ed0f880ba23361a71f33bf0fa26e8833643e30d5f79d933e6d68b9866cc714630c57c142638a356cb99b68f8cd8b999b56c87d4744ddd0cdbe64561f644c8fc0686dad4ecf9064499893ae6063ada7d8c31b68f86dab64528ac51e1f44cf977561 (by decide +kernel))
      (replay 8 8 14 0xe89613e44cc8f8d395f336f38afab6ac88690dac2fa851cfb1594341f636d475cc8982c27ca26ad85ccadab20af96164cfb2b618636d732267ca3f0f83ec86be60a39f60b691e2b5f32e68f8f9959314f921b0fa764460507cd6b080ad6acae60db69c35ad3b3632636c64cf957c7cc36ddf5ac4047cab28f87ca7644486856d591df1df1de47d5f07796b15b87df36e40db47d731f31f349d5b0c99b64cc0eb0da1f3bea3a26ee9f22e64cdf558629 (by decide +kernel))
  have branchBlock65 : Impossible (0x1000000000000000000000000000004000001008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 7 7 12 0x11310356c69c44d9b53c30c3b4748b08e7ab6534c366c3a4768774a68b0c0640a85d01ab728927a1f914c35ad1f07dab643c21f0f90353c2d70b9288adc6618636c7cc8b35a3ee583e26eb4eb98f38d3ba634f02820369c3149f8165114d914e7901b7e08f6fc5cc36df169e1756cef (by decide +kernel))
      (replay 8 8 13 0x11314f40cb988997f0f3b4e87cbfc8a456b985fc774fb1dd44c2e68cd01afe8185fc406bfa1b774c31cb3ba898a38165108c5a774c5cc775cb0db1b93bce58c374e179156b47c69c85cb71b93bc22639e226bf9b618614227cbf9b669889828e0330c406769a60d380c7c6173bc1de898c314634e338165120b43e11318636caf146f383bc80ce99b6d3836c36cd39adcb85e4547c3e2bf880c69dd313e8f94f1de1b630c6b54f21737e2dd135fc1d369d4f1df1e8cd8d699b5fc704f9915e740d5b (by decide +kernel))
  have branchBlock66 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783cdf4799e0f33c1e6797dcf07f9e0f37e3e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 8 11 0xcd86db962523227690d21f3be6b4cd86b486961945bf30c2da87d1998616130cd307c94234e6290d2fe1da3e486ac26db96086a336fd7f39e086c626db4e37257c08713f01c62d3ac277ab61a721a77829a8ce314a274d911e7372b09861d2434774dc98621a2423e24855b06b63121c51c06d39de1f24345b47490d6b5cb44d6b (by decide +kernel))
      (replay 7 8 9 0xef8c2afed58b6919afee5821a585cb6acef0434b71612da1aabfad6e58915cb19b0b772d4f4a513119c6291480830a7ce311b9584fb484242ef8808dca1a4857f0d38b7372cd8434db1f12ddcb53d1312286189f8c50d1614846e5133bd5b (by decide +kernel))
  have branchBlock67 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783cdf4799e0f33c1e6797dcf07d9e0f37e3e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 4 8 6 0x3e269c21a2c2eead621ae58899d169e51 (by decide +kernel))
      branchBlock66
  have branchBlock68 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783cdf4799e0f33c1e6797dcf07d9e0f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 6 7 9 0x768f91deb5a3e5cc5cc7c4ef2026a843d131229f648a80ab634e66c3a519b96a79734a45ac47cadabe6e4774dc9bf34eb98b6b963966e48ada73bd61 (by decide +kernel))
      branchBlock67
  have branchBlock69 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783cdf0799e0f33c1e6797dcf07d9e0f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 270
      (replay 8 7 12 0x434949b6818434db3bc40c6151f0dc9f174cef5ac4368f8ef3be22645612221e034368f8a78ef4ccdb3e2b985cd4f1910a11d26da3e0db207189de915cb036c896fcbf840681ab64cc23c448f9afe8fad62b61122da9982265108088091328a4585d5b47c20356d0320347d7f72dad08090d56c3ce948868ef56d130949613ec8987456d2c277a664623e6e89292c206e886b727c5856fd130c130a6986e5df3a25853347c23e3bde730a1de4070fab673c1b944e033e64a57f099b72b09f140d9b (by decide +kernel))
      branchBlock68
  have branchBlock70 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf07d9e0f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 276
      (replay 8 8 14 0xdf880877ac21616fc7746db4e10d202dfb96f8b0a1df2dc3727d57327c7786e9331deaf877c4568f93336d7309f3bda70ef9130c30619ba899d347d6b1d339eb9844d292c22c24a5734cc18626640c9f2fe938e78b99da1ba86cdb1868fab61733b4809330ed13318680ab677b7e0db34c89876a662fe81b96c885fc5fdab14f10d5fdcb40472d290809f12fecd8809f11013a27c6035ad1f0c8a3e4a4868618a796e20607d3550ba3e1019a64f8c3434ef4055b1f11d216d66c3bd6b0ef9cf20369cef56c614a783eab6e5a022023a5294cdad (by decide +kernel))
      branchBlock69
  have branchBlock71 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock65
      branchBlock70
  have branchBlock72 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 8 7 14 0x20540435a72d017441cb40486b0a101614a7830c5b89f4055b1015fdad7c43e2bf8ef84354d10d5fdf36ac5cdcf11f2fee5b221012668984d61f644c80ca2e5a66a78b698518580c3cecdc8a16d81434c9984cc69adb35c8ae5a3e21947c99ae624243408990d20328c0a79c3b4869017c5a739ea781f2508c521a406050d39f21a680c8a8fab63e67c44048692979c72c915f347c3e64d6e5a3e2424055b010d835bf43ef99730869b618236e6b72d1f0ed21a4055b946055fd99 (by decide +kernel))
      branchBlock71
  have branchBlock73 : Impossible (0x1000000000000000000000000000004000000008004000003400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      (replay 7 7 12 0x14f2fe43c4cc3155b0c898a1cf30c5fce790e808809d2a3a262021a739687e313e40c1404d30568a118a7ccf90f986cdb07698e06fdf323ced34c98cf98d3c366dc0b288c882e7059cf146c89f23a40ee69a0320a3e23e6fca38a38c2a3e8fc18ae5cc62427c61b36c79c37ef99e76152910d90da52d38f9880be22b620320c36df90d97f21b4a5cb814fb (by decide +kernel))
      (replay 7 6 11 0x1f28f9131f6406050e89f52b64f86d847cadb7e7460b77c77c436efa1764c3548f872c4055b47c905228748f951d1377e0b6b486c4043551377da70a387dab6d6b9ec887d8998744629f2a3a261da3a23a2f99f28f8615333ce39e82c28c9f56d010cdbe610d91f21c6b49f405e74a5b9 (by decide +kernel))
  have branchBlock74 : Impossible (0x1000000000000000000000000000004000001008004000001400800000000000040000000000000000000001, 0x799e0f33c1e67c3ccf0799e0f33c1e6797ccf07d9e3f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 288
      (replay 7 10 14 0x1e73ea26b66d0db26af89999372c7d54d0ef9e73e27d55f3723eaa6ad619336c3266db961cb4cd9b53c3e24394744c34eb9844e511a75ccdb101a0635a41a749f634e73c79d059cf51d1366c0c9ac301a0632609195d0bbe61d3019f130a3a6a69f61d289ad647e2e644c7cca280cf8b962d620d79da70d30f944c2525083747ca2634e6fce5b22489f64d685cdb82c3ec44d6b73c29a7d8af8db3e61f86ddd (by decide +kernel))
      (replay 7 7 11 0x32628ee987c94d72ccd83e461ba6203774898ef3056b0899737cc6fdd319b21f5ae0305cc9f16b2e643be71583b462b263ce7ca1772c0eaeec366d86fdf33962423046fce59b614744c72cdb3e6030c91913b46fcd69b62e628c898db3e61b81651 (by decide +kernel))
  have branchBlock75 : Impossible (0x1000000000000000000000000000004000001008004000001400800000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e3f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 290
      (replay 7 9 10 0x57cd3842e438896b43e43ba7d54f3a6c9b4e6d8d69010faba67c8fa880b5ac98f98f3b270f8774f89aa0b0b26372e987ca1f224af36e175ac4a457ca68b09217744852964c1131f6b0bce484f966c7742b87da524043ec94c3e3ce6a890915933c364a5e707dbcf0f9b614d2026ac2e16b0618a34a4fb0ad21f224db79c85c36c5715f21d213e5cb (by decide +kernel))
      branchBlock74
  have branchBlock76 : Impossible (0x1000000000000000000000000000004000001008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e3f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock75
      (replay 6 8 12 0x2e6e9a9e25136c3ed030f88bf9069f139e5fd9b79d030c916b3e4944db39eb982fe819733e5cb44d47081a9e0db1ba72d4744c53c534c9abe51c29a64d4f72cb99f63722e6e594d3bd33 (by decide +kernel))
  have branchBlock77 : Impossible (0x1000000000000000000000000000004000001008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 8 14 0x42e90880a8e53d031033be73c1f6315a720b1031b70b9cf51d4f44c32245685c3b47c8dd0f928444cc580c3e61b36c1f26dc0b28835a66c6b4cdc3e7da524047c435a809ab0b844c618db0a319136c9f79c27c61857e170e5c328161f36d213e6451d316b85c82ce99f618621b64480b5a51839e4387d5bf39e61a023e51309461b3b40a118af3c0685c3b462c364a242f0dc163e618a224b0c063270dc3e41674d01a6322b41b0db9e7c9b720a3e1cf64464cdb0cd98a898d39cf37e9082026b5cb3361822027c4d55ac8705788747cdb85cef (by decide +kernel))
      branchBlock76
  have branchBlock78 : Impossible (0x1000000000000000000000040000004000000008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf07d9e1f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 6 8 10 0xef9d110f064b0a7dbba15b482619209b63e43bee89deaf85783754723e3e5dd66c36c7d856cd319336d1f1d30f956c36c7ca8e8986dae63ea77b4e16b3e5cb (by decide +kernel))
      (replay 8 8 12 0x7c9910c90d69b6774f944c0f990b8f980d6b034e899f301ab634e1f6af901ad61f221f8a60356d93396d6a3ee885ac3a4484fb19b2b68f9b60db87c34e6da263ec1b61f236e1f44d5b069ce7a1f66ca3a2621b1134cf01c52ada3ed6b820879135ac3e54734c1f6af856ddf5acc30998a7be67d93e0eead68795b0a395e8981f686d0f28f0f9a753cdb0938618db3ea87ad61b6d3ae611331c31d6b069ab63e6b98f9ad64f8ad8a690dab6df8904fac3677d6b1932b6d6986074bbf058d6be64330d87c8d39bf3a5d336d1f64529 (by decide +kernel))
  have branchBlock79 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf079de0f33c1e6797dcf07d9e1f37e1f67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 5 8 8 0x47ce58406a386d87ca8ee9a061931f2eea3ed3851c99b0a081bce7cd1f15b0778d379c775f351d133e5b9 (by decide +kernel))
      (replay 8 9 11 0x1d316b3366b46b4d380c5ac6b4db322c984cdcb07ca06ad9931911f615a224db1931b93967c986b5ba28f8e9869d1f66c36c66cc319b044c16d389060b18a3a2cd90e7cab619274480c405d13e54744c1d2dc8ef9f16b46b4e8872d330dfbe6adb728081df29e43a02ad85ad0fa06744f885ace7a06c88ef9cb4054744c3bad3844d6b1b61f33e47cca69e73a4202ada26cdb721bf56c3b4186ad8bfb96809822be77486de73a2c9b5a0dfc16ad8f9ad61132e705b961f22d680ba615b6b4df9d364d9147cd5 (by decide +kernel))
  have branchBlock80 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf079de0f33c1e6797dcf07d9e1f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 7 9 10 0x74d9b0f99e73e55b086de710fb365adf33e54744c2d65fc1a67c8db51d13086d4f79c416f3b727dae6087d5b80d9b15f15f64c57ca399b73dd30578c29cb44d470d6be693afe818e09ad0a39cb6b4cd8cdba60877045ac8a4db645bf7cc80d068a385793e7d88a59136c6448a4d699b51cd319b38220d69c36c4330695eb58c9b5a0af51dcb6464579d1f (by decide +kernel))
      branchBlock79
  have branchBlock81 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf07d9e1f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock78
      branchBlock80
  have branchBlock82 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37e1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock77
      branchBlock81
  have branchBlock83 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock73
      branchBlock82
  have branchBlock84 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07ddf1f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 8 8 12 0xcd85cd7f72c2b60efc5698d0dab6ee9f2d380c9903904f9202adb4e1f156ccd8648db51c4053b435b97943ec3ed5b217206445ad1292034366d87d903105a053e4949b6adb4e0f99ad64cfb102bbe7cd5b57c3bed587d4e8c0ad39cf4ec2fed68af8744f91d136c5ccc99aaa383e451cd544c354ada06bfbcee5b222061f61f6444f8b3699836da702fef2bced3a763e24327d51ea8ee5ae621a40c889f10814f969ce599b79440c47a7d5a739666de524421ae89e54ec22624294901a1b1d37c4f29b61de86c86cdb396c8b4e6b61756d99 (by decide +kernel))
      (replay 6 7 10 0x2063ec36c354fb7cce5a3e3721df6e486ab6c2a4e2fe1199f577c7d5f307d3960faf998a8f87cce5ae61f50d64464436cc890cb328f88099177c354869995fc404c88c899977c23e3ec809aa434435995fd5b6153b (by decide +kernel))
  have branchBlock85 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07dde1f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 7 8 12 0x64c699133561f27d5a71f5086b0a226c995b3ea87d9b6e42b63ead3a3e432d5856c99abe2dc3eca3b2610308f21a99abe336a3c2e7d40d63ec86a6656e1f6e5cb06fce91f2ee8fab4e32237ef8b9607cb0ad585ac6dba61f240477b7ec98df8f9c3ead885e0572db949c3266acad82450d24eb5c5206d9f647c77abe29e23e7d881ab63bc8c43ec6dc3ea383e54723e3bc945275adb97cc53c53c1f2a391f74db972dd1 (by decide +kernel))
      branchBlock84
  have branchBlock86 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      branchBlock83
      branchBlock85
  have branchBlock87 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock72
      branchBlock86
  have branchBlock88 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      branchBlock64
      branchBlock87
  have branchBlock89 : Impossible (0x1000000000000000000000000000004000000008000010001600000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 6 8 10 0x878ee9b944c2023e55b0ed5ad1f1cf20343e8ada707ca3e1a73ba7d4dd43d6b5cc1a72d68cd1f1f67684047ca3e62b9611f0dc8dcb964495e7686e56b115a033eab5abe352d388ad22c162bf19b96628af9a7374ef (by decide +kernel))
      (replay 8 9 15 0xe08c50dd18ac8869d73276191352488c89a94a2914db10db323330f9a735243f28a4528d6b1a73364ed4f43c3b4628e5874c879b6d3ae67d85cce59d21d14ecf944c4a4e7849d5b10195b57c6a8c747d6b1850c55b5cb0dfb9e23e1d13ea6ea1eb59a70d38fa6aae68083755b2e649c29acc837462901352b981f2adabe2da645bf3528fba20dd44c4055b0c8901352e89cb5cd295ac80c5ac7442dd91382e9901ae71581853256b80c8ad738c43744066eae61c13758535319b4e0d39a95cd2973cef (by decide +kernel))
  have branchBlock90 : Impossible (0x1000000000000000000000000000004000000008000010001400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c3e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 6 8 0x434192868dd4a43b4868c89c10b9b226a460ad66ea3e1f53ce80d6b20329e1aa46680cd31993057f72c21c6a5bf5cd01 (by decide +kernel))
      (replay 7 9 14 0xc180c3546eb3621ae5874cef0bf9cb34c182e58608dd4a5130c11da396949ded587c820d3757f664c89a92448c474d9930472c5b4c15843e4324ee9ba1de60a262633bf188b09a98a50fa1b0d496130c665cb0509aa34e6e8cc98277c0674ca347d6b114a1f45686cdb10d2c233280b960d540474d290dd1f23543e46e93e1a91a7664dd0dd0fa0facc9aa5781421f59935469c7c54d374584c928c1b6b68ef0ed1ba1f5993051f5ad73 (by decide +kernel))
  have branchBlock91 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000000200000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c3e67cbccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 8 8 13 0x16180cd3880cef57c6dc665bf05fd91352af86db4e77ba6ad8e987cc3680c452944db6fd7310183250d74c6290f97f5ccdb10d10d1f2b0abee580fb2570e8c6331afe113666516fdf30bf8dd6fcd68df86eb4e6b51380c434945149ba21a376171149ba7cba60f93143b4dd6a4c75ac1d10fb8c4d4ad60c17452783ec3b46eb226a4c787c6ae335fdf303526e8a15acc70f920260c061bf5fc69e030ccafe2fed4bce0c73a2ef9b782d730434704c556c3044a4e898ab686aa0305887d992e61017466310d80c6ac3b4c18cd7f72d3b (by decide +kernel))
      (replay 5 6 8 0x336a7821d6b34e2fe0dd8a56b16e949de8982b679d293ec79c3755b44d3b (by decide +kernel))
  have branchBlock92 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c3e67cbccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 81
      branchBlock91
      (replay 8 8 15 0x868c54a4ef15f0e997369cd48b9b7e6d90d9a966c3326a4cdc369d86d8e997f30c8988cd7f4edcb47c56cf38cd8778d386e8c55ad7356c3821f22dcc556d3b44c704bf8ccba62456441f6375d1106b7ecc850a1abf87cac26a4e9ad60d4b9e6d84eda711493b79da93ed730d510d32473cd38d38d4afecd8645cf1f31f364460afe9d869d731de1730db1f306b4e7748a5a92456b375130e98c88868d5584355016fcd4872cdf9aa233406868dfba6619421f64fab60c374c586030dd44c1daadb52cd85086fce7ae6c88c14ecd347cc7 (by decide +kernel))
  have branchBlock93 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c3e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 135
      branchBlock90
      branchBlock92
  have branchBlock94 : Impossible (0x1000000000000000000000000000004000000008000010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 153
      branchBlock89
      branchBlock93
  have branchBlock95 : Impossible (0x1000000000000000000000000000004000000008004000001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37e1e67d3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 8 9 12 0x534648db0c9585330af8c9c3e6d8744f95846fcfa876bba315910c96b42267790d94d2523a680cfaac26d982878808af94d3e41f3534ef10da1e6d9823e2648e8844cc170477ce98dfc36c8a523ea21e6088798a4361f6c28e89f57ccc9584a30fb1292c24324c68fdd11bf43ef9b326d87d9734361f2e9b22199101746031c186c324fb266d6841adf9d223320d3ba7d61b3e26e8509f6c890d83e4ad98301b5a6187d8c5115ba23ba834fa9d1322949ba2521914a4dd30c584f899215a324f944cc7 (by decide +kernel))
      (replay 8 8 16 0xf907cb3672d0f874c87d733e5a766434ec2ac221f72c775612520faa026d819b704dd31c628878e881d30c656a9e51e0b704c72c26d9f2d3a26044cdb1f60c99733ecc73e5a713357c44c57c285cb33663a52e08fa8afb7e0f93ec5ccc972c3ba10e51d1331d9b0faabe99ac274831d5b07c856d292c261ba6af83157322674c3a231c608c582c834fac360f93eb0dae6122315d336da76441d164cad0c943c3243255b28c66ce5887d9b2be41687dcb4cc4a55b305ad (by decide +kernel))
  have branchBlock96 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37e1e67d3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock95
      (replay 7 9 11 0x51c53c66cef4a4704c8872d1321f3ec744e59deb0a660ad18a0dd1f23bd5f74c3e43147c9f637e744fa9deb5b221f23a61f2af87c86d8f93ec77ad6c8ac2878396638c51922fe28e639b60745914a4ef0c51d105098e949ba1d2648e887447531c629f2a3ad689844c77b4e08a50fb23018e9c561f56461b69cdb1992c21f518a1f63bced4a4534f96456b43d73 (by decide +kernel))
  have branchBlock97 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e67d3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 7 14 0xed3ec80820b43e6da3e28e629f24050f0d69912667d8d69911913a430a2e60c5664fb3a4d6b82075142225f31bf20b69ce7ae6315913e51f01121d5e73a2645a739e5aca3856ca390e629f28998e0a389f24533614779d1331c99b8274822643cc1705ad0ad1ba1f5284569a61da37444ce931c7d4c564529 (by decide +kernel))
      branchBlock96
  have branchBlock98 : Impossible (0x1000000000000000000000000000004000000008004000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 6 8 12 0x2024a44a413b30c28d4710e80ad66eb5a1f534c1df03b9276fe1b5acc316b1f3437059a73ea7794631c6082764fb4e13321e6d87d93e10e63827da73bd6b31591 (by decide +kernel))
      branchBlock97
  have branchBlock99 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07dde1f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 7 8 9 0x21a3e443c8c43a47dc3e99b960f9774325cb0db266dca4e19223e3e5dd0f91a628e56c8c50d3244346a95b1f30fb72898af87ca8e5cc36d1f0a78778f944cd307ca2647c77ab6dc837460a261de3ec8a4778f90ef6e5130fb47df35add1 (by decide +kernel))
      (replay 8 8 14 0xbf89d91153c2e656c1010d521a7797f34d6b086afe6d95b6e46e48683e23ba489b6d387c86da1ae5ae6a785ac47d5b3e46e41f636d5b2ff18a1a2661f65184cd5b231434d34053b79585018451ad61d321f4ccadb7286a9a10d3ec22977cf9ad63ed1f7448983727449156c8cc888748e89223a26dae6d38ad8878fb6ac88abea781f643c5cc87a1aa6bca2021f35cd0d037e86afe0913751f044b7e7dbe61199224051f091434202434913eddf5add14ed91 (by decide +kernel))
  have branchBlock100 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf07d9e1f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 182
      branchBlock98
      branchBlock99
  have branchBlock101 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e1f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 7 9 12 0xef1f65189d9a627661847e2936c3a609d96b44e0d31c336f394720a5215f0ad18ab5a1e2b623eaf93b0ad18ab594645686cb58a395b07db26af87491366c8a42b4c3226b5a3e22906461b4070fc828f96b4ecc73e488811f8a5133a44cc53d0f0f947c1f256840686e41774dd44e2b1130f91ba6d81f23ed930fb3a51f0e93728998e2e62263a47cbba2263e5b934e1f076a3e1daad8dd7d561 (by decide +kernel))
      branchBlock100
  have branchBlock102 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e67c3ccf0799e0f73c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock94
      branchBlock101
  have branchBlock103 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 90
      branchBlock88
      branchBlock102
  have branchBlock104 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      branchBlock63
      branchBlock103
  have branchBlock105 : Impossible (0x1000000000000000000000000000004000000008000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock45
      branchBlock104
  have branchBlock106 : Impossible (0x1000000000000000000000000000006000001000820000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      (replay 7 7 11 0x2d4466284c985a8a13e4c71930b518a7c95e7d82b24896e1d12dc628f92bc5088984a4af2267c96a818808c1080ba27c9a62b20c9794ac8b5913306190778d322660ba23e823d030e94162b23a61f30c47f0684348c4ad91430a8f863a8e18e94c7f0582429391e1a64384a4f92be1f3ed9b (by decide +kernel))
      (replay 7 7 10 0x7c51340a22622636d4f21f41643a1e3567cc1f33e4af1d31d26083ec3ece98147cd6b34e1f49c814f987d8834508f899257a061f65acd382c20b1b68195e07ca4eb59a70fa8e0e998e3a2314af3ec31c5787d2843ea11f1f70fa0b8656121f3e6f885ad6111f3a641325b7 (by decide +kernel))
  have branchBlock107 : Impossible (0x1000000000000000000000000008004000001000822000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 6 6 12 0x13e2dc509ba3043ec375030fa8b715e81887df334dab18262815ed5be63ea3ea5b8908e0cb27d49f40c609da0c73ec81a529385783a96e21c15e6e8c13b4202284dd4a50f (by decide +kernel))
      (replay 7 7 10 0x3827c8999293750f21a10119244441a629f2d387c90f4ec43216a46260ba27d5c14a5130ed20210f276809a62be3a27d501252818808c510110f0fa62a761d13eae0a52898834f90870fa6289395b20d3e49d9da3361f2e8a527da421f621a40c7d84cd1326740df569c2c2a38b08a14cddd10c9f544c09f28506a4e7d85b83e93e81a521f69d88c60d08cc94a062764a51399df53e4e9 (by decide +kernel))
  have branchBlock108 : Impossible (0x1000000000000000000000000000004000001000822000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      branchBlock107
      (replay 7 7 12 0x28e28f0fa0b03ec69a420dd18aacba20ed56474bba938f29f33ea0c51f61f64fa4e21a15e34c6098aacba22c21daac8939d2eec2ed5840ae88e8bbb0590f8998aca1f05a1774da71dd2177d5cf07d9032662b30f95b7741f33e289903375d107ce3f1d198d337d5b7 (by decide +kernel))
  have branchBlock109 : Impossible (0x1000000000000000000000000000004000003000820000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf87dbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      (replay 7 7 11 0x16120b23e7481b6999d22423a50309388796a2be053ed5f0af0768dd64449c8f9d26186448898621c4f84f95e7da5223140c202815209ba10327cc515a25181520912062a265b89f04389f644d3103416638284c88e931476850a5257c627d8f28c896123182d134cda7 (by decide +kernel))
      (replay 7 7 12 0x1d30e9775f303ec999d31987dc3f0288746382424ece98cc3a61f34d2751c1b70186d8fb87c14f2dd0f1d14ce0b69c1f33ed2712740c15e34c5aa263ec2c228447bba81a8e14744cf9a660e934c4a48992140c30a4f9f608993e3224848f40c40c88889bca69a8e1d21d2ee849e414a5f36ac1b6d389083250d2224848f12112936caf51c43c8c436e1f1dd7ccfb21dd385c7ccee8906177d5cf (by decide +kernel))
  have branchBlock110 : Impossible (0x1000000000000000000000000000004000001000820000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf87dbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock109
      (replay 8 7 13 0x3749448947c9994711f090bce7da520af18605695ef39b694a060db15b2b5296dc076a425782021dac895f2ca414a40a11ec4f9ba2413b5291293255b40c3a2ee9d3089a0619124256456490a523d8448c541a4a4f931c3e43747ca5257bce7d83745a860a9e40a578f88fab2299bce45626b1d17c54f1d11d17c53385dd311f21a1b740c40c4350f6ad4f1911914a4744745b744d3380cdb064ba620b79c82dd334c192db874c161e53ea585130899f274bce1d242e79cdb74d334eda7 (by decide +kernel))
  have branchBlock111 : Impossible (0x1000000000000000000000000000004000001000820000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock108
      branchBlock110
  have branchBlock112 : Impossible (0x1000000000000000000000000000004000001000820000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      branchBlock106
      branchBlock111
  have branchBlock113 : Impossible (0x1000000000000000000000400000004000001000800000043400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 281
      (replay 7 6 12 0x5a8c907b0f9a66438648ea5083d89f314397228f8b4e1d21cb2b6899e569e412b418e2661a610d944af6acc9843c93cd720bcaef8904a3c16e58acb9e19b56c1da29a27cd518ad5ab21aa3156b37e08996b34e7d48216a1cf904d39ad477cc89 (by decide +kernel))
      (replay 7 7 12 0x79cd690f95f21f27c43bca16a1aa12979d5928464824443b961472459b3144d720a452b451d15a1f48a080bceac872cf3a1f6ac49c63b7e51d6b8fc1a6a3876a421da355912be1e737e8985a8c51da90ad61a629a72ccda1e31c1dad59cf15b3bb0f89498a93ab32b8628c913e245564b70e89219450f9ad28e5a849ca3c7e3366fe171272d70f9a63366b457cb5b6e1592d71fa4e2525ae1f2be6b225f3 (by decide +kernel))
  have branchBlock114 : Impossible (0x1000000000000000000000000000004000001000800000043400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 262
      branchBlock113
      (replay 7 7 12 0xf281b718a411270c2c669062b064b0b18a1f3bcaf119bce322226310ef1478cd208448c53bf18c2e3223e63bd5987cd381479469c7959b0ad0568d5584896b5e7066d0f8c57054735af98938e998e432f2b97228ee90bb7e3cee8828e818f2a1e31e0b72c72c31d0bb7e101225d10534e9051c89534b595c0d328e11f48251c8931e5782dcb6b5f30e922a1bf35a744ad08ab96629b6089454127564a1534d51bf2b22b2a68e5959454c974df1 (by decide +kernel))
  have branchBlock115 : Impossible (0x1000000000000000000000000000004000001000800000043400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33c1e6783cef0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 8 6 11 0xfa3e276a421f13b5270939b686835a449da3a64161bf49e1f3cee58e9b5a74a3e2033a6c88fa9bf7cc1dad58436033e6ad862ba6ac8794e9b4e15b57c30c4363148aacb960ad9da908869d32b6c885850d20210d2d4ed565bf8147950b9f310174d6b11f21a3a46fca3b961e57cd31816a4487691113e3ea4301ab6074be2434891f14327d50174dad3bc5642023247c8f29614ce0b106b7e1f2998c5219405e703e5614cc41a86915202df87c9150573147d5015ae1743d13 (by decide +kernel))
      (replay 7 7 12 0xdb9150c910d2d5930434c70fab7e242d696ac99de0e93245a8d6864a1a77a662b61f43bcb50ef325030df9cb18580ce99b62b2101b96396fa85ac99b824360d28421cc53e5130c89ad0b556434e3a286c0644d6b6ac416113835f35ac648c99132d436c584c9435bf1a714d6443e2a6b5a998d68704f8a6624280ad621a16a30501565d33bd0f (by decide +kernel))
  have branchBlock116 : Impossible (0x1000000000000000000000000000004000001000800000043400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      branchBlock114
      branchBlock115
  have branchBlock117 : Impossible (0x1000000000000000000000400000004000001000800000041400000200000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e6797ccf87f9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 6 12 0x908ef9cb6b477520835a5ac21b1fa4157caf2244546454d51c16b8fc89062a9a74959242939f6f98ad94711539615b225dd08f044ca245432335c82a6a8ef9a2621d3e6df8898e97747cc7485ada744e4110118a2b51888f8b5a272083750d1ad47d5f79e03 (by decide +kernel))
      (replay 8 7 13 0x2418cd296fcd388cd5b23351dcb3ec48229f01b4e72c3e680d2712918a536411212dc284482f9b8248280b7e29a998405bf1012dd01bceb5a1e3ba20347c86b7e6b46fcd69f60c522280d912425641927d4a6c8223f0187cd271e71277ccaf3ed29193080c8301b5ad58a392714724f208f3919a4e7db962b23e680d9125948232301a5220220286856864a1b01b5aad8e5920bea11fa51225014624a2e08809c14d63a6417cc5646fc15e6e8a11d2315e7486035ad5f (by decide +kernel))
  have branchBlock118 : Impossible (0x1000000000000000000000000000004000001000800000041400000200000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e6797ccf87f9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 262
      branchBlock117
      (replay 7 11 12 0x51c2ddcb14766c644914af12153d5f1cb56466c1ba1c12bcf979c4a59357c51dcb794f985ace5885d2728ecd83247b13e2dd0b8d6877a43228324508c51ba93ab2afc321cb43c69c56dcb66c7943148f9d26455f9060311f1ba49e878a69a6122c1614f484acc3e85dc19642bf19a03905f5 (by decide +kernel))
  have branchBlock119 : Impossible (0x1000000000000000000000000000004000001000800000041400000200000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 248
      (replay 7 6 11 0x79c43dd30a7a1f019b61a744cd694753435435461a9aad828f198acb7e7d90f72c3a4644f9a0356c07d15a2025a8c956e036b55f08aa172dc87d270fac2e3ca7d5270c91bf3ea4f83eb0ba4e5ba4242eacc6606ecb2908454c93a6031471471ba938f39f314f0e918a93a6b72e330e91bb019b60a6c3e938405276fc6fce5a260d51f53b52710122a5b8f99f56fc99c661e73760343d6b (by decide +kernel))
      branchBlock118
  have branchBlock120 : Impossible (0x1000000000000000000000000000004000001000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33e1e6f93ecf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 8 8 14 0xc51da3a474c0c53ec1da314fb3a60d7cd4d49d9b1e523180c42e93821b019d356d4f191161202d6a666db4e19135a1de74a66102c1a07ca023160d7ccfb49d5f0af9de22a7d8467068315e78c4fa85086eac2ee8c881f2e08fac2e50be6a6b3689a8e3ca41a774e89f53ce3ceacc661f551c87cfa9dee980913745688a9d231479ca39427d82be2852151e3383441a8c4fb2b60a13ecf8a9a159285dd3eb0b87d8834834ee9427da4f0fbe6b5887829a3e4fb44d4720303ece9904404768629011d23ca18aac9427dc0a3e6b5c661f31d3814fb1f35ae1f49dcb (by decide +kernel))
      (replay 7 9 12 0x7690686d816b0b90d36d153bd3357c0ef4cc32462862b969395e7d8af894b226b434e192e596e16a304406d39cb404db44c2c25b8cd9862be778af894b223a6d69b6998e58b09016b458559101101a52202e5922a4122a404af36c41a6e8c10ef45472d0121c584484f89421f33cf22a414a43ea9487d63372d012dd130f90d3c066d869dad3bd335ad0f (by decide +kernel))
  have branchBlock121 : Impossible (0x1000000000000000000000000000004000001000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33e1e6793ecf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 8 7 13 0x5859b0252c88779016b4c357c1e730d5f0c34042b26b6033b4d356c2b6535bf14779ccd8db8325850e9535e772c16a87dad06d8356338355b6fc91457e0d1d190498d22c6218e7447446163141adfc6687dcb24114724f18a1f0a3a2606e8c55658549e0d66df305360d66c79c938e8893b5b0b91886fce94a4d6c1aafb26056a4e48af89b63a21a693a8ee99f61e51f56b5018b0ba6d383223a54d34f06b36050be66d87ccc91bf36c6fcfb118c1acd88a94d2c2d68778db80ce957d33 (by decide +kernel))
      branchBlock120
  have branchBlock122 : Impossible (0x1000000000000000000000000000004000001000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33e1e6783ecf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 6 7 9 0x26610136d0f0af889b36998808af9dead9a607795e34e0502bd138ccf3834d477ce0d15f1913e674d5b15b72df13ec1a67d8405ad43d6b (by decide +kernel))
      branchBlock121
  have branchBlock123 : Impossible (0x1000000000000000000000000000004000001000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      branchBlock119
      branchBlock122
  have branchBlock124 : Impossible (0x1000000000000000000000000000004000001000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87f9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock116
      branchBlock123
  have branchBlock125 : Impossible (0x1000000000000000000000000000004000001000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock112
      branchBlock124
  have branchBlock126 : Impossible (0x1000000000000000001000000000004000200100800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f97dcf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 7 8 12 0xe9a8e56a0218a2b624ee594d30c3150d1d4242cd880d5b6b4466ada0369ca685652721a7488363335a19b13ea6be68f81df01b5a15b43e7d90d1deef8ac9477cd3b21f4661f34ec435738fc3be0372c7d44edbf3360f9a9b1fa0372c47e5b89f6b5033b430c4f8870fa1823a84f87d31511 (by decide +kernel))
      (replay 8 7 12 0x3963368181de0af6fccdbe66e9f640cb70578e898a7d84eccd98a8193e1da31444c88850876922878509114cc1da48a060a12229984a49140c9f2d429e222998ed43c53c3a488a6613e76a4e6087d829a949d25a84cca3a023ea949ba21a3a83e672d7347c66cd69cb3ec8683ec3ed9b4cc4cd733a47cccd828eb995b4a4d6912819da579b610d2d419b49c890f26e84cc565273b4c122219b080bcee59121e4888dd40c2765cd270df9cb5cd1f15935a72ca69f637e565033a4c3 (by decide +kernel))
  have branchBlock127 : Impossible (0x1000000000000000000000000000004000200100800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f97dcf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 276
      branchBlock126
      (replay 8 8 12 0x14734eb995f4cc222afa4e0db69c21a4553357cef077e331bf3e25654d04ccc9b7e50abe2b29da4e34e34e4f8d39de3e63a443e9d9de1293744a444d593a4db49caf3ec30c22a30d5f2767787d9d32663e6b9879cf99f674c69d734a48885353b2e6ac9b687905a330ed2e70b8b995987c43ef9b7e51c3a680e1f0746334066dc62d3824f0cc7e080ba2564db1df0b8202e8bbe7ce331f312710f53cdb0e8bbe3a2f99f628e21cef87d5f02b6808e99f33ec77a4ee88f98ef5643a2ef8e8be70fa76444d3 (by decide +kernel))
  have branchBlock128 : Impossible (0x1000000000000000000000000000004000000100800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f97dcf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock127
      (replay 7 10 11 0x39e2b647c7cce5ae6f392ba6b2be2674d6e88898e928ea6ae62574d6e8a77028628808a3a063ce8f9ba3a443c3ed3b1f31e772d1f0adb7e819db148e78e7bce39f2282bcdd10f1e742e7d8568c5406819da23e40cfa9d314a5215e1f64fa2208957c57c1d2af8e587487d57cc18a51f122c0a1f61bf404d31d20d351ced8a445301b9e23e434778df8748d574cfb14737e69c2e9d81f4d3445ad (by decide +kernel))
  have branchBlock129 : Impossible (0x1000000000000000000000000000004000000100800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 7 7 9 0x1730d590356c3053323320618299840d4f26701ae6d39cb03b4c76fc7453305344546eab261ba68785cd0f9cb794444d6be611fb7e87df308fcaf7450fba6f89f69d8b994f0e5a3e1dead83bcdd4ecc31931cb37eb9830caf74cfb060986086b7eb991f27674a6618a73c7c4dd40d5f (by decide +kernel))
      branchBlock128
  have branchBlock130 : Impossible (0x1000000000000000000000000000004100400000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e6797ddf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      (replay 6 7 10 0x7695acd9611614ec23e40cef0c3061a064ec8f9a621a20647cb510323e404ad36c77ba6af85853b39e122a2957dcb79c24557de787c40c3bc8350316147d5f044a4527c3e86160d0ed8a47ce452b53b85cfb (by decide +kernel))
      (replay 7 7 11 0x10d4cc3a5030b708a50fbe65b95e0749b6578b6a1f0449b714be60449b6f9a0622229a4545848943e444db4ccb53ec22287c2b6297cc21a2d44048a95a6d88a5a73bdd343c0e91db1891182c1011d234e51cad36c77ba70ba1f01f2a3a0d1de72cb5080a8e30cad74c3b43e89f1112be11151d4d0748ed1f287d6172cb50ed1851015354716e15b4ec202a3a9a4f9112b5f38a4d3 (by decide +kernel))
  have branchBlock131 : Impossible (0x1000000000000000000000000000004000400000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e6797ddf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock130
      (replay 6 8 11 0xb51a62033a669847c871f64ec36d5f64e2940430451c1127d91f3b456cad06d90d23e3ec3ec8f90d3bd5f0768fb47dcb0f91473b43bcc14ed938a561 (by decide +kernel))
  have branchBlock132 : Impossible (0x1000000000000000000000000000004000400000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 248
      (replay 4 7 5 0x9d8b73bc224db1331335acc9 (by decide +kernel))
      branchBlock131
  have branchBlock133 : Impossible (0x1000000000000000000000000000004000000000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d7ddf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 10 14 0x15b22251c106a26879068f2a4e7d86e8a39cb36d03051e1977cd382dab062c1a12918b1483146ec525b836e290ee9b640cdd2bc3962264042263eddd2766e8c53e488c1a69a8ef98a689993e2b651c8897306e8c577453488c1a999b603a44fa525a9b624262a0626656c56c7da8e24e242a387d90eb9818a7c91183451c226a69d237410e7c98a445dd7ccd304392113e40c948909294ecfb13b252b984a50303a6a695eb99b629a69a8ec9c2e0629f20d331511835cf (by decide +kernel))
      (replay 7 10 12 0x4cda73963ca8344a5068ad1aadf8835bf4cc355594ec1aa452404628354af8ccdb16e34dab0d39bf835335ac1b61477cc1aa578b71a6f3ad64edbf08acd50d327c8acdb8142b2446056dc15e6a83e47495e40cc513330434dbf79da706a80af206629f67496e21e1aa579b63ca69b56e583566d8d34845ad597d573 (by decide +kernel))
  have branchBlock134 : Impossible (0x1000000000000000000000000000004000000000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 248
      (replay 6 8 10 0x2e69998237e72c354b0a763ea1b6df86a8db72d730db2032dc20634c939d2452909115cd6b1730d51153244548096a9d89383750143d6b565ab (by decide +kernel))
      branchBlock133
  have branchBlock135 : Impossible (0x1000000000000000000000000000004000000000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 214
      branchBlock132
      branchBlock134
  have branchBlock136 : Impossible (0x1000000000000000000000000000004000000000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock129
      branchBlock135
  have branchBlock137 : Impossible (0x1000000000000000000000000000004000000000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock125
      branchBlock136
  have branchBlock138 : Impossible (0x1000000000000000000000000000004000000000800000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 7 7 13 0x2220fa8749861a662ab20f99b75acdd1f51b75acc51d2b9c3e0c519b375599152085a832262c3e69a23028b58e5c7a1d2d6879cef8b5be66e959223028206cd9333e4768ac98a28e23eb09d2445dd1df14772c77477462bbe72dab7d629 (by decide +kernel))
      branchBlock137
  have branchBlock139 : Impossible (0x1000000000000000000008000000004000001000800000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 8 12 0x2420ad8a1485a73bdab2452be5ad1f19b1d30fb0ed3bc44c7d9d33743ec404609de3e87ccd31f610e77942d58898db47d6b43c1ad18619230d4f57d5b0fb0f89f53e690abe3e67d4f8a0343d6b1d366d0303a6d3ad623e7d47d86e87d56d5f48573 (by decide +kernel))
      (replay 7 6 12 0xb98e99735ac9982c2b59ad40c35a77a66206202999b6a383227c50f23e352faad619134c834836416a55b0908a1206352c89a62b65349986494d40cfb1215cd4744c1036ac3ed330d6a06adabe26644ce9b360834d4a427d4b76ac485731f32036ac5cdd343c6fc20d57cb9ab663a06b58e98698909f557dab2e607789f6acd30dca42b9a261422e6999f62d61d15ade535a3a2c88b98d6873de55ad5f4850351d4f (by decide +kernel))
  have branchBlock140 : Impossible (0x1000000000000000000008000000004000001000800000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 7 11 0xc88fb1913148f47756b33647aa3bca1da10e6987d85ac5aa3e3ec4053357cdb0e997344c3267cd5f2e68f82b46287d4847946fdf3284fb31c31c18e7487db5a36d3351d6d1d32e62e69082d460a0237e74cee8fb0c9434a143d59 (by decide +kernel))
      branchBlock139
  have branchBlock141 : Impossible (0x1000000000000000000000000000004000001000800000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0f33c1e6787ccf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 7 8 14 0x644d4850a762b26a44163b6310629f70fa769088985655f5cc444484acba6242b983e8326510dd1011426a8c92bcb9c1689ad606aa1f3ee450448a1354434c918a3b42024356b2b30fca29da1e21e3bc8f85b48713eb986d8e8874c3e69a7699c0a15b44c744c8a9e6a46b43a6e5a9e17374d6b43c5ccb58898b69b65acc14cc444744d4b2219119180d0f9a699887cc91cb1bf7cc5b5d35350f4ee41 (by decide +kernel))
      (replay 8 8 13 0x1ad4562764ce1f0d69591b608753cac9df018b68b6a765661f43c3a65cd5916b2e60ef564fb44c0ea4f90353c206af9069f69d874d592261133bc698698e58ef0dd565132dd4f089a06206518d687ca26564794acc8a3ca5650d34c16d2254d2b26da76878fa8b9b520c5644d4906a1f7954f0c70c734c44cd4a1e57cb9a7699c1614f2766a40b6b7e6a5ab14277a663523a65b53387c6a42861f04ccef57e0d7cc794b68d58f28e8b228193b1e535ab6abe2da4ed7382caf51c66cd693b1e535a19b36cd698e27644d019ad4cd6d2416a5cf (by decide +kernel))
  have branchBlock142 : Impossible (0x1000000000000000000000000000004000001000800000001400040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 267
      branchBlock140
      branchBlock141
  have branchBlock143 : Impossible (0x1000000000000000000000040000004000001000800000001400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 8 7 13 0x4630583bdd387c3be6e8769188ed77d4d43c4047683546e86e9426d89f2dc3246a8354a123e23e4eced5343bc5ac91518b368f88c515b4e20b3e69ad6b456af88ae4512112225250c62cdae66ea1ef386ac6ad8513b0c94855b1ab72c2b6df84fa76456b985343e9011422e60fa9d9466a8448e93b4284519a9315cb79e330b599b192284629a614d5ad1f0868d518aa6a762760809aa1de6e8c534c1aa8f946adba60578a31e727d6b1a774c79d9b3757387d27 (by decide +kernel))
      (replay 7 7 12 0x8663312187d3b3521bf222af849d5f28e202202af8a14a432666cb5abe8f8d6a220c91a927c6db4e3a218f15abe18e49ca39a966d7379c6b4908d3ae66a56137414712185c9393b66c4a456db91921bb2086aa411929dc56f28948c51730c751cdd222b6b0a11f04f84fbe66e866d1347c9da42445d1074a5218e8884cc7cd3b484ed5b54d (by decide +kernel))
  have branchBlock144 : Impossible (0x1000000000000000000000040000004000001000800000001400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67c3cef0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 6 11 0x1612da564c10db043ee5bca6a5612b25351f15929a869da1212224347947953358421a648b55658501f499a418ade5087dd1794d6ada2197956103ea02173584ed564c11331f33a66b56d0c90909125a8c110d28559534ef (by decide +kernel))
      (replay 8 8 13 0x2dc608dd6ac372356d39cb36d010a7b363e61baac8ac84047690d80da71df66c4343b55972d4f36d730af9de1733b469caf8b69a95845b54d3bd9b08cda75ccaf96116d534db4cc56453cb69593044a4888d3ae61e747c79d7356436cac8b686dab2b9abe3a256488bea6e901853c1b66eab2f39335cc53449cdb0b99baaca3e768f984852906ea52acba61cb1d34068cc87c8769d4f0dd05663343ee598293b562b249c324608dd44d1f2663a63e68f88996d4cd4d3bd6b (by decide +kernel))
  have branchBlock145 : Impossible (0x1000000000000000000000040000004000001000800000001400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67dbcef0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 134
      (replay 7 7 10 0x1e51616b41dead83bc8c5e766d330e890bab2ad879d9b2d699ae6898a686dcf3a171e71e79161f063b7e3b63156d5947c834564b59cb5cc1d1534acb361d12b2b9b9620d4cc4cc7d5e75cd6b8cc834f283bc6dba6ac9731ad1d166d331a92b25cd6b87d270744acc63019068808a69dee8c2e23f83474418e314ef2033b5598c60b0c29f529a9982d6e8ab62b2df87955b29a99a4e0d5ab318bcf198a68768b548a49c31c5a9de5355987d3b (by decide +kernel))
      (replay 8 9 11 0x66e0315b53435469c56d9b3153b3960c551c99862ab66a60b1f51f50c556d6b15b28ee589394714d3529986acdd4859b8cc56cd4856e333ea6e456cd4a8e898af9b915b1daac856cf38f9beb19a1f5ac3a21da90876ab31989095987dcb49c3526d9cb0db24eaf95b0352f3b361dae5ae60ed1cb15f79cc38cd5b5651f1d10939827d63f159076a4e79e19056527305d11d12da6a479d597d63302dab09829395b15b15b47c3bc62823ced305275661f4ed01 (by decide +kernel))
  have branchBlock146 : Impossible (0x1000000000000000000000040000004000001000800000001400000000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67cbcef0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 3 8 3 0x27635ab69a9 (by decide +kernel))
      branchBlock145
  have branchBlock147 : Impossible (0x1000000000000000000000040000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67cbcef0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      branchBlock146
      (replay 7 6 11 0x1861e743e8f95b222938938444c71462d5934ec18eb6847c648a149c9da1a4443ce6ad0d0db5b42d486a7677a66af84443bc88a761a956c72d4744cc70e909dbceac83cecd9cb30c24279cdd5ad1315b2d60acab6cd8d3ad6779469386493b2d61a7352cd8d39b7352b59ba34e34e57c2ab6e04055f5b63379c66ce88efc670b8b6c3e6d8908e89ba0b6a26608b6ac2648a796d35234e6a53b2d4ef4cd73 (by decide +kernel))
  have branchBlock148 : Impossible (0x1000000000000000000000040000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67c3cef0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 135
      branchBlock144
      branchBlock147
  have branchBlock149 : Impossible (0x1000000000000000000000040000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      branchBlock143
      branchBlock148
  have branchBlock150 : Impossible (0x1000000000000000000040000008004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079de0f33c1e6787ccf87d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 6 10 0xaf13e748aca1a21a4a435af99cb3051f1290585a70d32c25b5473e414772d933a5135cc6b44442bd0d72c744484b090156451c72ca3ad6f2bbe24256448488b0a949f62220c12224390d3141f6b69596b4ef (by decide +kernel))
      (replay 7 7 12 0x7dabe242b9a661f60b09013e2cda0607536c7cae689a8e038274986afa061932e6af889a8e7d83e6b5abe66c66c15e81ad6b98b9b966da3eb6808890d80d475ace58f2a0d56d0319320d444e582bef9c1a1e541aadb963a622236dcb51d033ec0db0f95ad0369c03a4869b657a8e81b96b9a9e1bf2d672c4663e5cb57c27c5b84f95e30d9b11f8e5c6621a5bad630a94ae62d666ce5c8a8f8df8dfb961cb56d5f06da2672d7353d59 (by decide +kernel))
  have branchBlock151 : Impossible (0x1000000000000000000040000000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079de0f33c1e6787ccf87d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      branchBlock150
      (replay 6 8 11 0x3bc88b365cd4f1d11f17953b14f1e54ecdf8a6bbea38252b6b7ef9a6620d2e617336d0353c9d828e7d8adabe3be0db7c51166c6e57353c74469de54ec2762527c5035356d4ce171e52035b5cf (by decide +kernel))
  have branchBlock152 : Impossible (0x1000000000000000000000000000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079de0f33c1e6787ccf87d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 270
      branchBlock151
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock153 : Impossible (0x1000000000000000000000000000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock149
      branchBlock152
  have branchBlock154 : Impossible (0x1000000000000000000000000000004000001000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      branchBlock142
      branchBlock153
  have branchBlock155 : Impossible (0x1000000000000000000000000000004000000000800010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 147
      (replay 8 8 14 0xaf9731011da87c6163310fa0243e77ac2322744faa1a6986d8b98ed3ec404769a6908808a68c94344a41f65b8c34041869d8e0a52779ba091182c887790d34c305733b50f074874a1a6d830b199b669829a0509e73ed4d3a5914a48696130c33656cc30f993e1aac29f6b985848c50fa1a698355853ec1427d8c51292c2748b0a1a6db961bf4346fd610d313e23356c6b60336da70b090d36c61b96322406d690d1bf0d572c80d31b5ab088696130d3b3bcb5 (by decide +kernel))
      (replay 7 9 12 0x39719bce89ab63ce9da3e0c89ad44da71e72429d9de15b0e5bce7687d8f39da9da3e0dc9ad2d657e17484466adbce21f79c3b462a429d9deb08644e89f579d0d06da2a404161224fb3b43b448ae09914a45cd613746444627d4b7404584ed0768c96dd154344047681f6a782d62b9ba89b4e8a85b4c10a1454644dd4a43b410e76a2a233406d3894bce15e30c76a766eac23ce4550d3bd0f (by decide +kernel))
  have branchBlock156 : Impossible (0x1000000000000000000000000000004000000000800100001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87dde1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      (replay 7 8 12 0x72db906a9a63bc9d92710f069a3e7688791310f11f18a69a7649c6b50d3bcc105acb709151c77a2607dabef99f149c15e7d8d31de9d88983edf13bc057ab6e99f69db5a6e877869a8e1f6a7a2a07da4eaf87d8ef6e4231404868fb1332b63ec2250d3bdb90768899de60a3ed68ef87d90d6dc1de6e880880a3e43447c869de698fb6b53b64e05 (by decide +kernel))
      (replay 6 7 10 0x1e7077b3672d470ef0af22a7d816e7d8869b71991543dab14740c4cc36c81b263be51cd396b5cc1f65ce050b59a621a6d8c306ac668acfb6adcb49c0c93ec779a610f8ac3263372c33636e87ce5b726b60564d3b (by decide +kernel))
  have branchBlock157 : Impossible (0x1000000000000000000000000000004000000100800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87ddf1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      (replay 7 8 12 0x24e4ec57c53d7313b29e16e89840462a9eb9a1e6d88a94f10f1df1b77cca34ec9382449f0db9f353c93848927434db2bcfb0fb07dab68987da4e1f61278cd5b15b1f70fa761bf56cb593b24e869a611321a3bd9b08090d3ec56cef57c3bc89a8e2b63ec3ec79d9b44d1f1011aa6fccd877d9b0d351d135cc88849c639f637e12795cdbc3e698444d311f1f6435b75cd3b64e05 (by decide +kernel))
      (replay 7 7 13 0x2be10f1f6a6ad6036c7dc66dcc0aad9aa0ed18b02a1a17317366d5b11f2063967dabe2b636c21e3ed4d2b657b569485cc66c81ab62263bc8ccfb23343dab3543ecad81de3ed5b6fc77d9b396b98778484b713327c5346e8c50c293f1995e7d8578ef4541863bd1543dab4a54f01ded5b726a8dba1a10f355294ede5 (by decide +kernel))
  have branchBlock158 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87ddf1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock157
      (replay 7 8 12 0x2520434db205354fb56c26390434c7dc666aad6dc83ed010ef8cdc2eb996b04a4dd18a3560522a0434d3242cdab70b9f6e0816a28cfb56df14ec2311f18cc406416ac1f66d8869a624277831494a42b9c2ef2821798c66d933ec11585e631290d34363f5cde57054f (by decide +kernel))
  have branchBlock159 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87dde1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock156
      branchBlock158
  have branchBlock160 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87d9e1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      (replay 7 9 12 0xe78b9c2e94b36022302ba25853366c1f60db1f70284cccd98216a80c52e887d9f51e73bd6147d5f0e7888c529484a47690122302ba20d579ce789991f2053eae98df9df14ac29db5a18218627cb50518fb27c87ca391130c28e998d39ad43c57c3bd0f09f133284fb49cdb70493c51d9b24232457c4048f9a61b63b50f0c905a9b628c5784ccc9a764f9ba7d85a8c923143e608878325f13ecdd3bdad585ab (by decide +kernel))
      branchBlock159
  have branchBlock161 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797dcf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock155
      branchBlock160
  have branchBlock162 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787dcf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 7 8 12 0x48222a86821f34d474540efabe3be9d96b8a5d137561079d3b11f57d292220e98a44cc3366ea263a22be1bacdbce7790f8ac39719bea0b5744454749f51d135a7d8ed47c4555b28e1f615b57cc30e94ec4ed9b79e1f58593 (by decide +kernel))
      branchBlock161
  have branchBlock163 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock154
      branchBlock162
  have branchBlock164 : Impossible (0x1000000000000000000000000000004000000000800000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock138
      branchBlock163
  have branchBlock165 : Impossible (0x100000000000000000000000000000c000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 6 14 0x51d13875f13ea3ce2230e83ce7c61d5b5218343221151d644d4758519a1b21b57c1f551cf3a269dc32122b230ca414a5e51d3099b0a21a4ec8c61756df123f25985df50fb23e2264ec7595f4347cc8761b49de756479da9 (by decide +kernel))
      (replay 7 8 11 0x6456d191056ab690847db736c3ec909911151213e4759b6a38479912429da8a56411f29e23e758a791f1d70dc3aee83cf0e8f2c83018a295924153e1b8345145b5213227953b69c0749216e5e783480cc8c322da2b6f28dbab21d2794acb22eead6074e41514482a2a9ed38c89058f2ba6d38878648ad3ac905451a72d66b4ec2415b51526336eac81df0f9e5905455adf5 (by decide +kernel))
  have branchBlock166 : Impossible (0x1000000000000000000000000008004000001000022000841400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 79
      (replay 7 6 11 0x1473ea77434c758c11dd51c0dd43c7d315210775479649dd33a6b9043baa3ca2f2b5618a21e638808569f61f64047c9d23ba6e89486483125289921314af11321e608eb6dc34c3b49498e1f11f4c50c50d31d64066da8e0db1a6898699f63ad298747c52087487c9f676838289c829486d9031d13ec3ed5b1f14821f32881f4d57451e9f544cc5795a7 (by decide +kernel))
      (replay 7 8 12 0x608d315b3ac18c94a1e0db24287874862a26284909a6a391e2511d244c9091169c0fabe6a3b7228ee589089090122243cd53ead395a2421013a490a8e38290529284c70ed1f13744044054725274919894c361f2219874875cb4043e4a151d130890892023150f0878fb4a4a1484af03b4dd202818374faa0228e74a261c1794e89f622643e1120fa60c56808628769f1794dd43c87 (by decide +kernel))
  have branchBlock167 : Impossible (0x1000000000000000000000000008004000001000022000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock166
      (replay 8 8 11 0xe90f295969cdd0c91f20c5266d38dba526ea262523b41db06876bba36e10e9059b1b7101482cd93e40666ca14a4dd3ec38248a7d55940415b28475ab2868314284dd51c808285c14a4444db07c9da0ae6283722860377d5b08f0b50fa3149f231285294843ac944868c556c15e24450b366eab27dabe21f7048686e8eb0c53e434e314f94cc94a262454a40c9774dd0873149152944c2840ae5a8ed2242526e62b48a3ea0290857c6a8a140425948aafa020a18cd2295f4cc0fa808a14a4dd5650f (by decide +kernel))
  have branchBlock168 : Impossible (0x1000000000000000000000000008004000001000022010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0fb7c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 7 13 0x3b46a8c106e9f7058eb0d51822d4508462579f2628639274346e86e8c53ad9b13320618e3060d036ca32068681462bcf93eced0db1f23ecc58c436c6a8639031b6628818db4343246288798203498a10e44c1a5a9db2881a61d3ba3e21b615e81901a1b31c18228cb718e2be2b9460d06d95e21e5184668787ca269998e40e3137423c2d50d18a20d462879ba1124349448c4753749f3ac3048c4d50b5314774dd915a7 (by decide +kernel))
      (replay 7 8 11 0x7d83ec1f70dc1ad39ba0fb3b44a46489494286891483447a66d383ec47a3169c8c6454a4dd43c2520fa28462ab67d87d8a10fa9223ea5098a1f643c7d4043ac1f2db880828c551224a2509f6cda4e047ca276929266879ba0c70dd2330b710327e5156c9110fa0356ca349c56d3b09f15b23ceb4355f (by decide +kernel))
  have branchBlock169 : Impossible (0x1000000000000000000000000008004000001000022010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 7 8 12 0x7d8d31d61d61f206e92228c7b0ae6a98e1ba43862862901375d369c4a43e50110f2523a28087690128cdd0f91466284050d1dd37462942db83e47587c5031dd48a8c50f10f3acdd69c3a42850d202182404949ba0f944cc56dc9f (by decide +kernel))
      branchBlock168
  have branchBlock170 : Impossible (0x1000000000000000000000000008004000001000026000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e1fb7c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 8 8 14 0xc913e04f9f2898ad9f640cc71b61b643a444e89f53364385a93e75863866cc89ba0dd142ee9b68780a1774dd43c3a257a065a8618638af1ec2d4322879ba439288c88e987ca302a9ba4f9113ad4707050c9aa3e50307b0e59f31f310ecda426489f07c93b82ce587cd0586e87c9d30d95ecd98e7d821e28c609210508c89227dbbb029f56ace587d920a513742d4638f29f5304e9242cd986466183288306514ec32672e331f33964330dca24060c9c3b33a1f86d9b2bcdb0a39b61924f8f8862ca23a421c1d5dd644b53ad5f (by decide +kernel))
      (replay 6 7 10 0x69e330354f28c527e333e51301f5704b09f2898142949ba2527584a4911b941a7d4a13e488b22a3a1e1b6382908e904ec939f2a381a4c51ba9484f8f90c8a4e24e7ca8e4a48f3ed5f (by decide +kernel))
  have branchBlock171 : Impossible (0x1000000000000000000000000008004000001000022000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e1fb7c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      branchBlock170
      (replay 7 6 12 0x5849141da7d8eb9451f56de510cc66372834fa8a39f71f8868ad9f70f8878eb1f62526ea3e745910f91e537479412921a315e53e4758f29baefa1e19b3ead39d147d1308f8879f53bea38af91321a0ed1d67d56147d5b7953b (by decide +kernel))
  have branchBlock172 : Impossible (0x1000000000000000000000000008004000001000022000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 8 8 13 0x72c864fabe222b7055b15b3ea3e5917942425787d9461f609f146324fb3b4456d39f50944dd3b5dd36d0f0879da3827c83e4fb2027483ee0b644c70e910f3b47c8c898e4a4d30db0dd30c7c8c90949ba3049f3ac1f26991599107c93e8998e0808f98ada73ea1daeea1e1f13223b8c71291d21f49f3acb501f2d3a261293e482c4a5b73744447c98a2026dc2444f9f2769f6638d389d9a71d134e94827c62b4e7ca266983a27da3e1a63a26aa260142eea3e6a8f969c74423c4f8c895e7ca8e8196a34e15ca388f92927ceb8756d (by decide +kernel))
      branchBlock171
  have branchBlock173 : Impossible (0x1000000000000000000000000008004000001000022000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock169
      branchBlock172
  have branchBlock174 : Impossible (0x1000000000000000000000000008004000001000022000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock167
      branchBlock173
  have branchBlock175 : Impossible (0x1000000000000000000000000008004000081000020000801400000000000000000080000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33e1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 109
      (replay 7 7 11 0x106894876929645452b2d59208354891ba322568a298a435d115b21a26b6464f05a8808f910d15a3aa8a89c57288908e921a3e21d12b24898a89874a531ec061d11031d70ea413e31e88756d1dd076c56744315dd4854520d089514206a2ba2c883a8ed18aacca26a61b (by decide +kernel))
      (replay 7 8 11 0x1f2c89591212b2778909912b281816a519de129644899a911321a7c9a61f1374629130d51f2c895935281ab6322129644112c8ba221e4a5593526e8e08698c52027482a9294842523a2906050d58c4910b51da35455644463028c5564f93ec08935464a8e21a3a46e8c11924825a9a94a4eb (by decide +kernel))
  have branchBlock176 : Impossible (0x1000000000000000000000000008004000081000020000801400000000000000000080000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 6 9 0x11e9f57943ec3ea8f9d2314314809aa4442223145aa423ea2d4e91d694ada1aa16a948ad8eb2024a50d13331559 (by decide +kernel))
      branchBlock175
  have branchBlock177 : Impossible (0x1000000000000000000000000008004000081000020000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33c1e6783ccf07b9e0f33c9e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 6 11 0x4a431c57a4218a18a6985690d1d2648638808314d3142e095e6a91144c3ca1f53a56d354a30749467589485098e10f142314f91aa578382509a6608eb0d528d59 (by decide +kernel))
      (replay 8 8 13 0x18e7d83149490e0949f24398e9086a87da5251807692982cfb0a134c873e447c56d0305a90e28cfb355910ef0878fb4a4d5031cb52443ec808c5266579f2ac8c885a8a34a4eb0d32520a11df314d307c8c5202285df0a10e928c578b51d6949aa325130628b51a67c8698ef3240ad142698eb8c5294840fb1d6949189426a83acb515e244244579427cb22a3818e3da0602847b354ef28c10695a314644ac9da439f22b26a8c8876ab2578a33ec2d428cc93adcb (by decide +kernel))
  have branchBlock178 : Impossible (0x1000000000000000000000000008004000081000020000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c9e6783ccf0799e0f33c0) := by
    exact branch 109
      (replay 8 6 12 0xad14210f1d6568af1293ba50c06a285b4d4947028904314508c19462b43e7d490444df18f5e51cb1213a30d9159d122b3a2578509330dd0dd142355932bd456dc242444315031293ad6d74e1d08156d41a7c886d4574410f142a2c0a1458ac5161b8341aa448c520345628b0d9ba41a814ad744fab6e436437069f56a59110d1d3374202224d521a3520c186c75374434808c1314a30774d4c672c902ca28f4a11d31f191421e6e90d22728a3d2d559 (by decide +kernel))
      branchBlock177
  have branchBlock179 : Impossible (0x1000000000000000000000000008004000081000020000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 79
      branchBlock176
      branchBlock178
  have branchBlock180 : Impossible (0x1000000000000000000000000008004000081000020000001400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe1fb7c3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 5 6 7 0x6d85b5e543c2da8794616177c1e53e56143d130639212b4484b50e9c62508888628a141a7955b61529 (by decide +kernel))
      (replay 8 9 15 0x4364a518b361c13223a901a1b336768d499b23356d2936d1f0b0815f34c913e4e89d309121b43e43b36c88cd8c9066e314a4769a69088cd0fb223a2ef94702a4e1611ba8c485d0d85ac568ccdb47c37482cc70f2888991834e89a90f93a2ef9a61ba87903244944cda3d10f064a3e314f95b4e89a928c1033e42067c942eea0d21e1f243dd13525aa8e89828c4fc8266ce883249491121c1cb21d1f1293bca307499147c2063a4b514694abe0ed3243a59b0e90fa9493eb687c9111209f2445910b50b527d296a4eb (by decide +kernel))
  have branchBlock181 : Impossible (0x1000000000000000000000000008004000081000020000001400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe1fb3c3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 7 7 11 0xed19b47c276a38e8a3e6d8e0a5218a13e1f256c8f3b408736dd147c31421c66c6d8eb23c4f9db1884785a8c527c31466cad05795a1f46293e18a66ca18c529484382a3880a1e41a1293a6313a23ba744745208809119460d2d41b63d83d93e62840488b0a3acd51dd46213e2026a4db7446a520850c62cd9ba8fa2621f462cd8438eb089222cdc1a0dd0ef23147ced03366ea3e57880a3344cdb0c51d63526e93e10e23e27d133548974591 (by decide +kernel))
      branchBlock180
  have branchBlock182 : Impossible (0x1000000000000000000000000008004000081000020000001400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0fb3c3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 7 11 0x1aa31428c6448f3b59b10fb3677c251814ed18ad593e93844915a028787685a8c51d3375d13ba0eb2766a63f8343b4ee823c6a9dd87e0509d93e1da3159b05b8879b60aa4fa2715c1b2887c8d518a3ba6ec8a0eb1b666cdd19b0530c24f98a3222bc72c9d94615e1d2938eb27ced8c51f0519d616a6e85b8c90eb3a46e84898a19b374a18c529 (by decide +kernel))
      branchBlock181
  have branchBlock183 : Impossible (0x1000000000000000000000000008004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0fb3c3e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      branchBlock182
      (replay 7 8 14 0x8788c52147c1dea39189dd3528f9b64568cc6461b06e886e514828c4d4c066da3e16d1de2311df0dab69088f95b336c888f88c51f56d2940d45083528a064a26d88747d59094545644ac82b24a2c8ab6192e588c43e64180c484ac99186d9b5150349c484fa860ab210e18aac9b62423ca438484fa95e6d83e4d316aac9de9d8315590c521c56436d1f23ceb (by decide +kernel))
  have branchBlock184 : Impossible (0x1000000000000000000000000008004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 8 8 11 0x2763ac77c563728f4faa264567d5a95842c2904759de36c94840488a3e1b9354775189f27d56144c374768438d4a512bcdb1d6252444314608dd8c59b0fb1133526d91107d8ef3b4628509ba9493ec8a8a16e24e518af12727c6448791e1918fc2d633080c1b288c8c628f84f8a316a1d29483498a15e27c5189d90f146608fa1b61f26a6334c6479de081cb23d9a910349c3bc2d44f9f6948819293ac6a44a4d49d64627c44068ccf8c9e87a266d8939133e210f1425b89f8c59b37559 (by decide +kernel))
      branchBlock183
  have branchBlock185 : Impossible (0x1000000000000000000000000008004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock179
      branchBlock184
  have branchBlock186 : Impossible (0x1000000000000000000000000008004000003000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf8799e0f33c9e678fccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      (replay 8 8 15 0x10e99186c3ca9da3e1d24569049f2dab086461b0939da2764a4585dd13b253189f64440e9775612dd1f514584484c8875a3ea2a8e3520fb4840ea578819a921c40c87876a31434224868dd3528f8748dd4a4c30e921b21a6d886cdb4624a4dd4cc3748686e89f4a447c868ea759110dc9da4a44a6313ed91514050a52c884a4ad142315215141011f663a660d30698fb27c91142c88c8c8220634c758fb26b2663ee458c51f10118b289d23225a9115b55f (by decide +kernel))
      (replay 5 6 9 0x10f23eb6843d3312147d4510f15b1d63ed1f1028eb5b46ea66ac9a957c77c47c87ada21e18a7c9b951547 (by decide +kernel))
  have branchBlock187 : Impossible (0x1000000000000000000000000008004000003000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e678fccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 271
      (replay 6 6 15 0x1291422243a9a68f90f03b51f36c74a661a61ba47e9495e7d83a8878fb224eb645450a2b22d488793306ea1e4a4fb0af92948441a8f875a6625286cfb3a52707ca1ea3ada15b26621a6a51f2dd59 (by decide +kernel))
      branchBlock186
  have branchBlock188 : Impossible (0x1000000000000000000000000008004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e678fecf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 7 15 0x1da324864db0b519228ceb53d930b096d3e61f08698211f0c14cc8691e759f50a10faa5224e192518c71d67ca3e2527d832462862b223ea56864659462904a1515031912d56d14712121a9990c8f93eac884854527628a7cab61f618220b28c758fb1dd2d4f93ea8f8c98fb02d4c347c758fb3e5911f501f63ae1f47c8f3e5215b47d5a95855f21f07c82d4ef2063eca356c8c515a660ad9336dcd496f0f9f557d59 (by decide +kernel))
      (replay 7 10 15 0x698a79b63ac3ec7783acf956cb693b5854709995b514b6875ab21d628a3ac9dab610f3e475ada2027d55987c4a28f92903bc8fa52568c516a90928886cc5062a8a21a314eb4a5030ad0fa88b2223e4cc7d875a1f56c9d8434ef0768c556d210d31333bc2030a12430d9867788f8ef34d5b1f6088a1f53d01ab6434db0304c31aa0c130c6a90e27c7d3ad91515b964d5f (by decide +kernel))
  have branchBlock189 : Impossible (0x1000000000000000000000000008004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e678fccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock187
      branchBlock188
  have branchBlock190 : Impossible (0x1000000000000000000000000008004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock185
      branchBlock189
  have branchBlock191 : Impossible (0x1000000000000000000000000008004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock174
      branchBlock190
  have branchBlock192 : Impossible (0x1000000000000000000000000000004008001000022010001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 7 6 10 0x2023ba7c47d5271d66e8808faa1f3750f0879f11d2768768e932450828e1f07cc3e4f9028f9b964d610f31bea7c48aabe628519d33e21d6af9ba432454f88e99f169c34c608a322b0f857ca1093c3e4327c63f28dcb1f4ef (by decide +kernel))
      (replay 7 6 11 0x1ba3b444c87c7d49f39677a8a091374629d6938768dd10d101374fa886b96878fa9d61426a410e192e5ca27c50f1d68aa9e0808dd43c75a9e06a9f1432e59f540421d153bdd307750337437449c75a1aaf81f25090d0d331469cee9ba8990ea0618a1d11d4d49ba75a9e1213b4868608fa31474cf88d4abe6e86e918a511f4a10868a181421b02ac27c4c93bd5b (by decide +kernel))
  have branchBlock193 : Impossible (0x1000000000000000000000000000004008001000022000001401000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e1f33c1e6783ccf0799e0f33c1e67c3ccf0799e0f33c0) := by
    exact branch 182
      (replay 7 7 14 0xc90479f153c49d5f08f56c999ba0404649f543cd490ea78324608eb515270f90fb57c41627dc104f8877ccfb53c8c50f8e5c327c4ef56c21c4050f08753dd30938eb1deafa6656840b189f53a69484055f0f91dd3754f2313bd5b0efa173a6a787c528bba74d0f1de8a8808e59f53bd332843b461899856ddf0c953c284faa1f43c8890e1153ea43843ab64cd5f184c5 (by decide +kernel))
      (replay 7 9 13 0x14f0c29f539621e75c7e1d6efa8e26630aa39151da778f89ba2be20599d0f9de1baa7ab6f283ed5b07d8eb49c1d63bcc943c1d63bcc951c3bdd30ef95f0c953cfb56cad1dd25257c4a4eea9e3e23ba87caf0c53ad471293ba3bcaf8eea9ead88788795ee99ba0c149ce98898e5a2b3ea77a8e07d90353ddd37443e778774fb10b95e81a9ead942a29a9 (by decide +kernel))
  have branchBlock194 : Impossible (0x1000000000000000000000000000004008001000022000001401000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 62
      (replay 6 7 9 0x6a4745df56c53c8c4ef72c6a40fb56ddf4ec3743b50143c2b6e89df0fc0a18a18ae98a10a115e3acdd185028ce896e6e86a942adbbe15f1031d6a78814af9ba372509dead9333061d (by decide +kernel))
      branchBlock193
  have branchBlock195 : Impossible (0x1000000000000000000000000000004008001000022000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 144
      branchBlock194
      (replay 6 6 10 0x1337d50e821e8a9338fd0f83961d6fa9df51d130e59f551c999de10d77d5b5841f68784cc53d5b30513745e5 (by decide +kernel))
  have branchBlock196 : Impossible (0x1000000000000000000000000000004008001000022000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      branchBlock192
      branchBlock195
  have branchBlock197 : Impossible (0x1000000000000000000000000000004008081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fdbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 7 7 11 0x3728f448a9d8eb87cfa9a95840ef21cdb0c51ba305911e53ea18a375dd3e247e80c3365b89f2034569dbbe6386490f1d13ea7c4ef305131d6a2828c3149f0db0c891e51a763ad1f09f146192455f13bc56ccd86d9d13ba7c5130ee9f127ceb37559 (by decide +kernel))
      (replay 8 8 13 0xad8878f886e8c99050351440a8fab23e2815270c91f14827d44a290c0a69a760a31212c21baac99123c6464147ceb11586d86d8c928dd10c915b374324ed15b094a3156cdd127276769a62b62b70f9130ad9f22b6648ed49c1da3255b4eca34843a26e8d5115ac2649d702847a905e557c51d1302be63ab690a761f24ec4ec9f16d324eb45416e27de53a6774f888fe0d3a22b6745df090ba2e982b690942ee9f131c6e518862bba23156ce98c53e440a768f91dd3e274cdd7444840f2b5674cadc5702ac27c4c92bc28e3be51cb713e56877561324eb514fb (by decide +kernel))
  have branchBlock198 : Impossible (0x1000000000000000000000000000004008081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 7 7 11 0x19230475bca1d1795d31d111320616e7d83a4568c51bb2c9d690bba07c911614dc928bba06ec06ef915ba718a4215a4352088886eab2e9ba3028454324eb3a3018508c90c921e36c324eb564325d172df1037424227d035165923d09f8fc2312b521914eb82d20902a41645f5 (by decide +kernel))
      branchBlock197
  have branchBlock199 : Impossible (0x1000000000000000000000000000004008001200020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf8799e0fb3c9e678fccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      (replay 6 7 11 0x1ba315c110d58428a3bab6a3e4cce907d8dd5143ee0564456c94821e3ec81a8b0581f5293ac40c56cfb1de0fa75c2ef29f51a905185198aa78a7ab61ba324628a14cc20b30c759ba4546291147d6d77521 (by decide +kernel))
      (replay 7 10 12 0x1293224843ac875211dd584584a296e8f8908ad83ed911d23adcb12177545145090c1aad8f29d13ea94864875a429d8e08e90dd0ad1ba28455485dd27c1da3766732245410118a3750f36c6444550dbca7da8a06ea2618e7da8a22a06ea26638fb5152156c1d2eea6643a9e0dca26396778ee81da3ae0343db921972d45352b081baa2a4206e86e9d6a2b3672d9153d47 (by decide +kernel))
  have branchBlock200 : Impossible (0x1000000000000000000000000000004008001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf8799e0fb3c9e678fccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      branchBlock199
      (replay 6 7 8 0x7953b4855b050ab67759b0a293366c3a64cd0f4ec2763ad1f2b62763ad3357df509d87ca8aa38a296d051a6656d59051a3e23f7c5029a93bd2157dcb (by decide +kernel))
  have branchBlock201 : Impossible (0x1000000000000000000000000000004008001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e678fccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 271
      (replay 7 7 11 0x2b61d24851f07d4e90ef36cc11d612740c7794699abe1d210f36c4cceb0eb3ed91077ab60a157d1f485450eb28a4823362b6dcc0af28a29a90ef23c4cc3ea8f9475149db3615b0a147c51cad8a13bc4543255b3ed456e52158474c43449cef56c28456c5b434c75ab7029928f8374b74cd59 (by decide +kernel))
      branchBlock200
  have branchBlock202 : Impossible (0x1000000000000000000000000000004008001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fdbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock198
      branchBlock201
  have branchBlock203 : Impossible (0x1000000000000000000000000000004008001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock196
      branchBlock202
  have branchBlock204 : Impossible (0x1000000000000000000008000000004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6f87ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      (replay 7 7 13 0x121352514f28eea315642d69082d4628c136c758d51331aaa2b2221a3747c902ca28c5597451f16d19174447b1fbca25174416e28e1f46215b22b18ad64cdf1564ef077ba21031de3ac8f4db5143ba7c4db5b5210d518a4541b66290d56c808ef0db3742b65b83755b36df15654f (by decide +kernel))
      (replay 7 8 14 0x1826290d945d106d8d596a11f28e5a9462261d68f9912b48fd0d98ae8c8219143435651d6d09991582d913ec8781b67d95a16a6286a83547d314354964db28521192a78063ada1d2284868c5566594823acf9241222645d182d1f77453cc8828a4ec445131d68f881874a263ad4f7765923f905f5 (by decide +kernel))
  have branchBlock205 : Impossible (0x1000000000000000000000200000004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6f87ccf8fd9e0f33c1e678bccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 6 6 8 0x3be19147c8f4e8bbe3be74cf89de9d82531fbcaa78b08285dd3e23a2efa260ed182444d31bac8a8a1df3ecf888a90353c8351f22b46228cf89de16b4628f8e99f13bc2dce89dd44c31c7c5189132dd4f37559 (by decide +kernel))
      (replay 7 8 12 0x1df0875ac7da8a1210f8a4140d452b2482874acad6120bca94890991121324645208c8c6294a8a564fb2bd1f0dd0e898eb58efa8e89834d1f1d33bc28c1d131ddd47c46263ba67da761130e8850a42122c8bba242e99f66383a23e51323eee890ba6202434202e89ba0c8ba289844ddd22b47af2a427cb5669847ca3b2274c3ca909456ac1d135488b226ad6b40d4f (by decide +kernel))
  have branchBlock206 : Impossible (0x1000000000000000000000200000004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6f87ccf8fd9e0f33c1e6783ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 135
      (replay 7 7 14 0x704b080870fa77ad60dd8ad189f6a2810ea2a8e8983a28c5ab3a6b688c4b70d327c45644e591ec1a6cd8f89e50a118a375dd3a67d90ea283ed02c563ea9e23e3ec3ec77ba69da4220544c3a2ef9154ec8c4e8887de53528aa9e40a0a11ec4487d93b1f5211cb40a7c4e990ea2b2222a0c9454ed118ba61424349dbba7c87447d3e247a21b18ba6778e8a3116b77421dd337559 (by decide +kernel))
      branchBlock205
  have branchBlock207 : Impossible (0x1000000000000000000000200000004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6f87ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 8 7 13 0x3146eab213b1f26a4ad4841aa578a315c14777d5f0e893b1f2445471a94ccef06395a0d51f2445912b25a84b29056b222e89a93751f21c2760fa322568dd222435d18142b42b4b51472660fa2251f34c23e16b47d91222e89baee93e1df5141f6a393306ea66acabe1ba1f628a568949591ab744e99ba90a9e5b82b5452da40a3e8e8a413e21dd3ea8f8ef1df44d617943146eab26480fac895953c7442d6e88fa2da5641f5917751f056a8a1f113ea28fa0dd485e50890fa1d177ca290ec8a8e0ef28c4ec0fb15a313225656b21c564b774d0f (by decide +kernel))
      branchBlock206
  have branchBlock208 : Impossible (0x1000000000000000000000000000004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6f87ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 261
      branchBlock207
      (replay 7 8 13 0x86d15a1f21b3a6c88e8920a1b456f281da27cd349c7947949f0faba677918a410c8a9f0f9b687ada10e10e609188745df904439a619177caf1e53a32882430f83227dc3e3ca8acef21cd308704cd9187caf36dd351407cc3e8f9159dee987d82ddd334d2723116d1df40477cef21a37421a6d8869f214f36cdd22b3bdd387d0f5641e52315659b25148221f4369056b645d177c145745913ca21f37443e43cdd2dd5974ceb6ae05 (by decide +kernel))
  have branchBlock209 : Impossible (0x1000000000000000000000000000004000081000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6f87ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 267
      branchBlock204
      branchBlock208
  have branchBlock210 : Impossible (0x1000000000000000000000000000004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6f8fccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 8 11 0x3a24ec4ec51434d271d6455b974c484e88c8844c6ebba90a1f0588a8eb12722b0f844c77a7643edcac30b8c88c89d63222d690a8a382584c88404774dd1de3ba72d13089ad669a8a07d27c2b4628dd0fa519d690c161e50b7515cb21f6e43cab09d10b564453c3a2569d610108740c898ef2d5454856b85dab (by decide +kernel))
      (replay 7 8 12 0x56423e7490bb9609f5150f9d34a472c6ac10ea2b22027ceb322a2b5621f5b4f2a6674b36afb2608cc4861f8150bab621f8150ba66cd9d3087d912b28785090f10f3044fa423224cc2243e8a10a121c4fa42698744b710e1ba2c26495927ceb0568a121c34c9f15e13e1f64398a12187ce88578eb566050e90af56474c08757cad142cd83e880b364f88095b9452185d456ad6b (by decide +kernel))
  have branchBlock211 : Impossible (0x1000000000000000000000000000004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6f87ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock209
      branchBlock210
  have branchBlock212 : Impossible (0x1000000000000000000000000000004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock203
      branchBlock211
  have branchBlock213 : Impossible (0x1000000000000000000000000000004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      branchBlock191
      branchBlock212
  have branchBlock214 : Impossible (0x1000000000000000000000000000004000001000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      branchBlock165
      branchBlock213
  have branchBlock215 : Impossible (0x100000000000000000000000000000c000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 7 8 12 0xdb1d642e3ad470878ad9f64cc3eceb6dd3b1a9432cd90c93587cdd33ae1f4363a636ef8c2e120b72a784ed473be0320327614d2be6193b8a50d08a9b634c75b52df80a39a64cc4350f6acdb09994729e89886a1ecd894522cd69d84cd3b0891b92223c9863724448708fb563724459b1334ec8693e75c2e13b69c10f6ae1766c66df38a5f5 (by decide +kernel))
      (replay 7 9 13 0xdbb7e3ba8f4fab4e252133a3e3ac878878eb4554d21b3e66147ce1f3ea94a9ecd821731cfb1de3adbf4ec79c46694b6e6e41613e4888eb815dd122a52445f55b416e94836c4f8b779d1f034c9f1def3a4e2520af3b4fa9aa2c2609b743c1ba9390f0dd19b3ea629de36eb0a661a70749aa3146e90d66cdf914beadb9d6ac879caf21e3e6698eb19b775a9 (by decide +kernel))
  have branchBlock216 : Impossible (0x1000000000000000000000040000004008000100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 6 10 0x6fcdc8fa087b72cd8a7b4e21e9d8ad90f18aaf9125783b46a8cd81d4316e4c33140f630db92b48883b5b92222221b91f4e93549f1e443c3a4dc9111e4c1 (by decide +kernel))
      (replay 8 7 13 0x3a456c534535934ecef15b2be66c66c74e1f0434ef74d934ecdd30c4663754f0ed1bb0f8466948ed101a26a79ba22a14d4eca79ba3b50f64cdb1d1074abe3a29d84355f8cdbf0e90dd12718a768e98cc3a43ce56c62b72768768e92de0b66c2761e718adcb3676906a2b0dd744db69c24e748d389db7e66cdd0dc87b57c56d3b0e966cc587cfb2bc23e43c34e8991121ea78a79b92be4ec57c8890e1d180c37487c66d3a1f4ccdb11f19337e778e91152661de87887c661333bc23e7686d93b3bd0f87db930cc1 (by decide +kernel))
  have branchBlock217 : Impossible (0x1000000000000000000000000000004008000100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock216
      (replay 6 9 9 0x206252df9ba0af96e7c41b68fba6e88869151b93b5bf0dd21f66c375d31199da2ddbf4a4fb09d889ab67788986e91130d1f0ad98693834e6d9ba06ea76618db3bd330513acc1 (by decide +kernel))
  have branchBlock218 : Impossible (0x1000000000000000000000040000004008080100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f37e1e6783ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 109
      (replay 7 8 12 0x8c55b3ec0550629de47c9134c57ab618a6a53344c0b7375335643a2f386083145684f9da69831456ba26092246611f7442b4749aa564ed2be2b115bce1a9834e8b270d830415a3545534c1a6568dd24441a744ad1ba466355212bc88ab615a3546082b4d31ba43ce89222be2b80c80c9461b7d54f (by decide +kernel))
      (replay 7 7 11 0x41a7448fdf566cdd08994f66c3563d853ce89465659b3bd331612b20ad18a48a9e23e4cc3b4374629f223e3ca7d5853554f56c49c49c16e6e8c5565332170c515ae880aaad9ab06901c564368fdf553d9b34c18a3554f0af8f911f2dc57cdc93e16e27dd149c3544386a9d118a4f8c296ea79a629e5788ad0fb72834e88834ed07c90e0c22449f3156d66cfb (by decide +kernel))
  have branchBlock219 : Impossible (0x1000000000000000000000040000004008080100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f37c1e6783ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 7 8 0x7c90db7e4cce9c1a3368c42671fa458ac91499c3ef2840495cd31224cdd374440686d0f0879464ce699da4cdf5 (by decide +kernel))
      branchBlock218
  have branchBlock220 : Impossible (0x1000000000000000000000040000004008080100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 6 13 0xd484ed290614a31ec4fa9e564d583433607d3554f27613b1f456cad1333144ccc187de52b26a5b907d09d8fa608c506a9f653cad13b0c50f92b53374dd107d44421a374628ad7443b488ada6a5f5 (by decide +kernel))
      branchBlock219
  have branchBlock221 : Impossible (0x1000000000000000000000040000004008000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e678fdcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      (replay 8 8 11 0xad8fb1d626643c698629d6a7abe0b0c3ef2a7615f3ac9db520eb23356d290ad9611d6afada10d2c285c43e1f08698275bca2c2b6a76df828456cad4a456cb090d6e506831c34cad56c905f511f5856d66c36c7d83e8c10a7b7e56ca395a314eb07d8479de1612251f3b48689d89d9823e8a793b12957c226a793b6fc53c49c88abead877a8e5687593b314d3023e809864455f15f2663ed2706e8c515aa39d623e4442c280a1e0dd47c2b50121a444eb0c71d624e47c49c8fab6489f61b621a778eb4cd3b74dd1 (by decide +kernel))
      (replay 7 9 12 0x4cd5910f1b934c3ecd553d5f0e8a9e21eac81baa7a1e948aca1acd80c54a486b72af8948aca1acd9d633615b1f202dc6d9ba3e4af87cfb0dd1f299ba2af81d6acabe2b61f2698939820fa2b4629d66a443c998eb5661f6e561 (by decide +kernel))
  have branchBlock222 : Impossible (0x1000000000000000000000040000004008000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock220
      branchBlock221
  have branchBlock223 : Impossible (0x1000000000000000000000000000004008000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock222
      (replay 3 7 4 0x2c24a490453e176e5e5 (by decide +kernel))
  have branchBlock224 : Impossible (0x1000000000000000000000000000004008000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock217
      branchBlock223
  have branchBlock225 : Impossible (0x1000000000000000001000000000004000280100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f33c1e6783ccf0799e0f33c9e6783ccf0799e0f33c0) := by
    exact branch 91
      (replay 7 7 12 0x40dd182c2063adbf1031d6e8c061031d6e89bf3eb0d90184566990e2460d101122e8829e808ed34df506a9113ea3c9d60dd1d694856d0318529a7d8eb3560b77c23e53c534fb354354eb72c021c3cbbea7a0269843c2251f34ced1010793b4629f62227588f821e7d9aaef9f521b3b415cc540d9b (by decide +kernel))
      (replay 7 10 11 0x2033bc46247f069f547c758ef72caf0779a63ac1df436479f566d0321c3143ec40c62a9ea38768769f61f10a1113069f68784a4a10629427d9cb3bc871df3363be07d47dcb3b414229e818f67795e15e1de3eccd8628ed72c873acd508186e862a9e87922266608eb0eb20623f0b895d02c563970ba1b3a68790e20340ae89f50a3c7e0ed1d2efc0a1011da37479ce951e033eacd80ae6ea3e0ea1ba9490d4cdd32bcdb (by decide +kernel))
  have branchBlock226 : Impossible (0x1000000000000000001000000000004000280100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 79
      (replay 7 7 12 0x578eb3b494836db9103745e70df836c75c0ae888c4fb66de73e27d61b04a46e8c540c244579f618a3b48886e98529a4cd2934e0b3ea1f54a47488f9da4443742b46e821cd315e449da315030910949ba5786a8c5129374888224ed18a439a67db3641a7d4439031291121d41d494894a9e488faa0521d0f21b40a4a4af36c2242525b86eb360ed266569b6444224d53ea3c8c13addf (by decide +kernel))
      branchBlock225
  have branchBlock227 : Impossible (0x1000000000000000000000000000004000280100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 276
      branchBlock226
      (replay 6 7 9 0x1270cd96e18a4f95e7d83b5d12223a67784b29059b86c83488bbe4f9a60ad35466cb719b27ceb1df1d19443ac4ccaf74cdb (by decide +kernel))
  have branchBlock228 : Impossible (0x10000000000000000000000000000040002001000200000c1400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33cbe6f8fdcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 223
      (replay 8 8 13 0x43cdb0dc9b67790d906a523e680cfa886c8721b2dced0e94a49140c1f521741a949d20e93eb0d83a51f4a4ed40c21a3748abe685c23e768dd1b93ea8684355f25274bce6d886c94bce22b0b9de5781430283b50f12912943676a063bc88c82f984a476c7e202456769119450fa1b053d0323e76823eada020e90fa8f9da446053eb19bce29e0b713e16e3587553d13027d4d2526e84884486b2bc4f9da3e63ea3e08f15a4465107b2228147d3be1734c3a41d41d27790e5684a4dd2050d64448695a3725342d5293a49f3ad93 (by decide +kernel))
      (replay 7 11 13 0x7ccb73741223150121a6d85b85693e7586d8878c99a6778fb1d62022023bc7da52819aa4441def9823e768899d2434af36c3ea3d89f43675b721331f65b881914a3e6190f91123e6987951f2bc75b36372053c3eab6808dd34c75856cfa9a60f27d4eb6e44cc87903074c3e14d404534e904f8a110e809ba2067691199cd308908713e444793ad9b2dddf (by decide +kernel))
  have branchBlock229 : Impossible (0x10000000000000000000000000000040002001000200000c1400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f8fdcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 6 10 0x1112527d87d94d0a69227685a8fa3150314f0f8a1e40cb536c3b43ec7696e1aa07da9a6a87d2dd130df9aa3b46290e699069f50ef1b6998354769b6a782526a4e921a6d8fa83a4faa3e3bcd33b4206768ef355bf2bc1d41e4870e918a23e768d52bceb (by decide +kernel))
      branchBlock228
  have branchBlock230 : Impossible (0x1000000000000000000000000000004000200100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f8fdcf8fd9e0f3bc1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 147
      (replay 7 7 14 0x3ea1d23adcb03a46288753c7d8eb3543ea3ad032dc744744fa9297ccc30698fa8dd40c4048f90d0e96e4889d6c993e1029863262dc4f9f640cdd09f3ac13e75b727d5df0d311f30c27ceb20d2294624f9f618a2bc3ea949861d25b8948949d24f80791a64a43a46993f149ba7d8eb0faa523ea3ea449da8190eefb360ed40c7d86a87db26698eb72d5f (by decide +kernel))
      (replay 6 8 12 0x1d241666cdd0ed4341df8ace89cb82c7d352698a68dd21a6a50f08fc1699823e6a9120f21f480ccd818e191cb37e66e313eb0d9127683ea030ef23e2667486a82b95b30dcb82d290570f262a0610d4cceb (by decide +kernel))
  have branchBlock231 : Impossible (0x1000000000000000000000000000004000200100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f8fdcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock229
      branchBlock230
  have branchBlock232 : Impossible (0x1000000000000000000000000000004000200100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock227
      branchBlock231
  have branchBlock233 : Impossible (0x1000000000000000000000000000004000200100020000081400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f8fdcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 239
      (replay 7 7 12 0x8f847c77ad63bab0a1e0b0ada10fa528784f96134c9166c3bc3747c9151dd2450f0f91de27cb0848ba269ad6898489d10965208db87ddd0db1de454a312218a834e88568a110f2452934d6b53c7d45b59b02dcdd8a488ba211113e252cd90bbea0913747c9117456b34d27048b3607790d28c4f8f2245d103b94603a98a1f5290949dee890e15a086c52df83bd1f7447d27d6b0ad444eb (by decide +kernel))
      (replay 7 8 13 0x3e415e27cd340462ad6a790d04f9d153c18634c9f1deb686283156b5b62910da9e3e686d6d87c53c2851f14f23e4f83154f7440faa1e618fa9b6111744fa9a6b5ada6a6330dc9d10ee6a41dcc58cceb4a434c3e56d0ef3ad611111de0ad34c6e9221da1f334d0110dc3e0911d12bdf38cd2953c3ea879149b63bc7cc56e290ad3bcd321f5856d0241774d387d616a42c2b68778fa1ba0fa779223a20ea8695a0ad5ada93adbf (by decide +kernel))
  have branchBlock234 : Impossible (0x1000000000000000000000000000004000200100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f8fdcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock233
      (replay 7 8 15 0xb088ae332c287877c77ac2998999d6ac83a5291dd1d108716e0aa1f49f4845646ea1e1213a24f9a616e27ceb0870ac98634c7593ef3a52b58b083361f3336584af10d2456b374564d527cfb0868e88e89b93e4fb23e23ecdbe66986a8b090d304889d62c23a202bc4f9bae8ad621a4526eb36ac9f62da0f921a3ed6b74421e6186e90e2d64f8f9222cd9a60dd4524456b3addf57d27 (by decide +kernel))
  have branchBlock235 : Impossible (0x1000000000000000000000000000004000200100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 8 10 15 0xb688fab20d580d4f1069f553c3b4628eb5b44d6f3ab27788f8ef11f3ea6d87786d8b747c36cb583e4779f55ad472bc7d50f44c47d5906d8834e8959354fa93ef3a9e02526295e4f9f60b5ba266c9f2457d4d349c43c43d4f1de0c13743548895a1113547d27ceb86c069ad64f85791496a6d88cc2be2966c43c6982b46e9b63bc6a8d32bd6b745130db1f534cf286a89495f06848914887ad6578cd83548795eb59a6e8a9e0cdc1a744fb0872da2dafa88885b8f90ed1aa3e4af222b5ba269a4e13327c43cdb5643e42b49f0fa444202374c11d32b5d13addf (by decide +kernel))
      branchBlock234
  have branchBlock236 : Impossible (0x1000000000000000000000000000004000200100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock232
      branchBlock235
  have branchBlock237 : Impossible (0x1000000000000000000000000008004000000100020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fa7dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 7 13 0x1cb20586c12951ce921b018a391f2b675849d0d0578e59df0912312261b2dc4f9a63ad1f3b41d23751f28e062a3e3ac47ce921adca4e61849ddf061a4e6082be939820dca4e434c127ceb4cc2668790d8c3102c367cc9f1cb3e63523e718c365ba3e3e61a924e85c7908fb72f9c3624e435188e908fb7223e49e317ce05101a0b48b18a1f39624e87df34a55f3ec51d11 (by decide +kernel))
      (replay 7 9 14 0x21a5786d8ef43e1f6f99860ef56c7d9aadcabe0eb53c12b9aa27d4f34c1aa1aa4fa9e4cceb075c061d70da1736c1d3222699de226202a7874cad1aa578c12226d8eb815d10a79a62226d8eb7d5a707787d8ef80d5b053cd356e1b0dd1da4368cc3bd13206e0829e808ed1dee091134c47c8883d8771c115a3a4870289a6434144e927c88c3675a8edf8d384cdd306ac1624e85e1910d4369160d3ec267059d6af90c8fa8d33ad471f56a5cb (by decide +kernel))
  have branchBlock238 : Impossible (0x1000000000000000000000000008004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fb7dcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      (replay 7 7 12 0x40a44423ef99029f586c88c520ed1aae89290fb11f3ac21e66c3ad1f21ced044d5b07d98e8f85a8ed23e759f21a63ad2927c4a4db22302843ca791f1aa80840c7da4e1d63eccda3e76834c47cc51aa1aa3149f075ba66dba21a61d6628d50eb74e0d3ea949118a5a7 (by decide +kernel))
      (replay 7 9 11 0xad8fb3961da3bc23e81ad611f5ac7c90d93e759f569c51d9b03146e9c10fb02a3e0dd24472c245c12d43826e8478ef2b462847c77ab64447d34d4701d6e99ba3147d9aa0d53ece5b7293ba21f541ad390d8fab4e72c1f674c1a94822618a758629f606290e15a3149f69c2b462a8e69b82446057454f (by decide +kernel))
  have branchBlock239 : Impossible (0x1000000000000000000000000008004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fa7dcf8fd9e0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 0 4 0 0x0 (by decide +kernel))
      branchBlock238
  have branchBlock240 : Impossible (0x1000000000000000000000000008004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fa7dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock237
      branchBlock239
  have branchBlock241 : Impossible (0x1000000000000000000000040000004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6fa7dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 7 7 15 0x44421e454a29b60ef4ecd30ef3ae6b16b0f94ec23e514873ec47c9d8438998fb2bd4536c43c8f9d621b7d4ef74c043a23069f58a443603749144c3e4314ef1f6518eb0f943e8c4d349c8881821f48c4ee922639463ad1f1131de3ad3382d6b13327623e7583ec8749dd3745df (by decide +kernel))
      (replay 7 9 14 0x4524f95f11f0afba2452948374fb1d642e76a8aad90e10f2c22c275bca0dd4ec898ef11f2263bc0d64887d404889a61221f444c869112b4eb74444c2b64edc13bc744d311f2223bceb85c3e627674a26202434768dd22a1ba434749159ad0b9b62b677829e5087d4d68088f9da2270b8ef34c3bc1ece08f995a3a49f3ac3bd11515bf (by decide +kernel))
  have branchBlock242 : Impossible (0x1000000000000000000000000000004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6fa7dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock241
      (replay 6 7 12 0x7c84a4c3515d3044c47ceb2063bc86c2ef29d106e8868dd44c375031de34c87c27d1f1de7593a853d0f21b47ced1031d2482698eb4a6297043bd11515bf (by decide +kernel))
  have branchBlock243 : Impossible (0x1000000000000000000000000000004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fa7dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      branchBlock240
      branchBlock242
  have branchBlock244 : Impossible (0x1000000000000000000000000000004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock236
      branchBlock243
  have branchBlock245 : Impossible (0x1000000000000000000000000000004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock224
      branchBlock244
  have branchBlock246 : Impossible (0x1000000000000000000000000000004000000100020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      branchBlock215
      branchBlock245
  have branchBlock247 : Impossible (0x1000000000000000000000000000004100000204020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f97ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      (replay 7 8 14 0xd50f93154f06a86d98aa7c9ed388f882c8753ca3847d6d7750cb9611f1df15821d6b10d18aa38a389490118a43a7ce4f5ac9f53db9086d5b5ac15b4a49dc062b64044446d8eb47c56cef8cc21e04fa2657ad64ec779ba1ba75856cb51b92b443a47ddd374db0dd0dd3e4889a728a8edf9f5 (by decide +kernel))
      (replay 7 8 15 0x3ec6990ecd81aa3749488187c9a63ad0b98acdbca08f887835df08c5df66de5814fab4e10da1f02902901c521ba1ba444d31b618e04492953cad36c6e8444b51ba75829a4a4ad53cd3056889834949df1486e8639de0dd2dceb14d22269821a77ad66dc66f9a8e09096e27d4f0253149aa818869b62227586d9de1de3ac484db2294a4dd0a6a3e1b6778908ef25236d4f34d4785dbf (by decide +kernel))
  have branchBlock248 : Impossible (0x1000000000000000000000000000004100000004022000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f97dff8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      (replay 7 8 11 0xf93ea2420869f299bca87879418a8ac8736d0f114a423ac1f534c759baf296e0808809d2462206ee9bb14b7e578775bf0db1d6908dc844c3231447e6d9289a63acfa8c577de527d470d51012421f63148734c093ce92248095e43462c526d8758db2513e682c8ac4a333b7e7d61b34c36c699a73ba7d4c527d4f (by decide +kernel))
      (replay 7 7 11 0x870316294a49f48410e0db6e4ee8c527c1ba698698c5244b78a43ac374568c50fa69a42a38868dd1011ba908749011aa3ba80cdd2bdbf1188568c51bf29e3bc62cb315a423ba37ef883e98a1aa24e3bd332521f243c1f253caf0dd43d9b315e58a5a7 (by decide +kernel))
  have branchBlock249 : Impossible (0x1000000000000000000000000000004100000004020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f97dff8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock248
      (replay 7 7 12 0x489a63ac33669a9e4a24a218a36c49c6293e7d91885b89f8ad4f4843548ac629f24566d83ed6d16d24e53c2dd1f3a443c8f94f314266314f92526eb3608348956c80a8e37227c3544fa062526d91147c778808dd0b536c629f60893ba7c87748915a6d83c9aa0db1f607a6990e1f4c553d218a5a7 (by decide +kernel))
  have branchBlock250 : Impossible (0x1000000000000000000000000000004100000004020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f97ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      branchBlock247
      branchBlock249
  have branchBlock251 : Impossible (0x1000000000000000000000000000004100000004020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6797ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 8 8 13 0x1ba8cd470c14edbf023e374b711f314fb7cc31c56cc528f0b87d8eb8cc9085782bd470af53c871330af3ec354609d64f826651c8f8a791f314e93ec29e3154726656ceb1472666e96f05b3626640c0dd074921814c53e4af3ec1aa5783543bc87890a9e7d4c51e46e96e1aa3744ccc127ceb05790da9e1019823ae3308798315a6702847caf2663e27d54f85cdb69c0c74a4ad0af35436c758999de6083e4af0db07d48475a1e62836c51d2143c7789f22b036c818eb1de57a8f19b7e3ce2bc4faf393e82d291069f522b1f38cdbf2bcf93756b (by decide +kernel))
      branchBlock250
  have branchBlock252 : Impossible (0x1000000000000000000000000000004100000004020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 6 6 10 0x485475ac16d51c4354f6e41216e603087886a9f18c36b5b7e7d412107d8eb9048a520a8ea6be706862885d0dab718bca7d59b (by decide +kernel))
      branchBlock251
  have branchBlock253 : Impossible (0x1000000000000000000000000000004000000004020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f6797ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 5 6 8 0x1bf0ad18a45290a8e21a314749212511f38a480c445f3905bf10118afaad607d8d321df32224859b (by decide +kernel))
      (replay 8 8 13 0x794d31d6ef8efb96a381272b46288088095a0ef1b634c870fa62a9f18a42d3821c5ba9e6fc8891f9bf7c42b41a73cea790e1f4c51bf7c5215ac3ca8f84390b9b6043a02b5836d0d0871011ecc551c51c4a486cc52b64056b27de753c48418229e6984f887485e705a86d8d32b5477cd016fd9303ecdb1aa57813b0e966cfb82cb582b46a84398a7dc66f996e0568d518a7d96b7cc9f2220c121d36da70db21e30464ad6f881f656a020f21f4c50dfb4e15a1f41f4c55adf1485b7 (by decide +kernel))
  have branchBlock254 : Impossible (0x1000000000000000000000000000004000000004020000041400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock252
      branchBlock253
  have branchBlock255 : Impossible (0x1000000000000000000000000000004000000004020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf8fd9e1f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      (replay 7 9 16 0x12766c7748ab4e0315470af1d6d39b622228e79c3147c9f56dc51c5ab7eb582bc938eb3746291169c9f14f0905b766c9f37e06aa762b674cdb0d52033ba74cdb53c2bc7588f8f29de3ed5b0d518aa793ed382bc758568b553cdb1b70c71a63554f4ec0c780caf1d618e406698d553c9f6fc1dd69cdb08791f69cdf83547ccdb2b462a9e43815e3ae033e685dbf20b42e07d8d3222568c553c3eca7a4ef9bba4fb3714b2637e7d5cf70529 (by decide +kernel))
      (replay 6 8 12 0x86be229e4a4869de29e77d5b1290f977c47c6fd474ec49c3749da3e131c36c9a9e73c3152122a33627c9d8374913e453cdb4341cf53e634a55b705e5 (by decide +kernel))
  have branchBlock256 : Impossible (0x1000000000000000000000000000004000000004020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf8fd9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock254
      branchBlock255
  have branchBlock257 : Impossible (0x1000000000000000000000000000004000000004020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 8 8 13 0x4342dc7049f4a56b49c40a8091888ce314a218a4354f21e6d91587c9158d310143c6e887a1acdc665b8608efa0b3546e8c50d59652893ee0845480ab61de36d0d1bf13ea2be2d386e90d0e7a334a48686e86ea524350f36c21a4a4b73ac0890fa3acdd69c705294cc43c202455a7374466e0a5208096e8792705b98a75a1ab58466e09f139e6d8375c13e25b8808c519b1bf69cf89ba4f840c759f127c4044ccf89ba3ad0f1ab0df9ba315c10dd18a325f13bd6b515b7 (by decide +kernel))
      branchBlock256
  have branchBlock258 : Impossible (0x1000000000000000000000000000004000000000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ddf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 194
      branchBlock257
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock259 : Impossible (0x1000000000000000000000000000004000000000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ddf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 6 7 12 0x15a315d11dd66df31e71458a5f5044d0f23e7cddd034c759d20d304a4ef30ceb3a5e787c43489889a1e1da3ce748b68899d20f243e5a8c53acf947ddd1130d347c1da315e53bdd18145ac2263bdcb16b6de297d561 (by decide +kernel))
      branchBlock258
  have branchBlock260 : Impossible (0x1000000000000000000000000000004000000000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787dcf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock246
      branchBlock259
  have branchBlock261 : Impossible (0x1000000000000000000000000000004000000000020000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock214
      branchBlock260
  have branchBlock262 : Impossible (0x100000000000000000000000000000c000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf8ff9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      (replay 7 7 12 0x7c501ab6186e9a4e7d83e27d50331c24e619d60a13a6939f640a3a6f39f547d5f2033e21116b6050d3a26faa1e0fac828791f0c705aa053eaaf8fb49c0dd3ea8fabe3eceb1273ea3ac372939f701ab64f8445ad21d6e4fa9029f11113727c5d32030d321ee9bead39de1f23ba7d5290f8be63e279e1b1b923e864f8920a2a445d30945038743e4758fb21f22c064c674df566547 (by decide +kernel))
      (replay 6 8 11 0x98c7c9f534ddf1a73ea7790ea061997cc3ba7d4db1f530ccc8eb74c4326666b21f98e1b47c21921913e75c36c990188995e19922b019f543c86cd308651895e23198c9f47b0d9d6d583ead39f281a9e48a9453b (by decide +kernel))
  have branchBlock263 : Impossible (0x100000000000000000000000000000c000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 5 6 6 0x4a4869f51d31df21f01bce3563e280c8a4664664d57c5d369cef (by decide +kernel))
      branchBlock262
  have branchBlock264 : Impossible (0x100000000000000000000000000000c000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 2 5 3 0x11164e05 (by decide +kernel))
      branchBlock263
  have branchBlock265 : Impossible (0x1000000000000000000000000008004000000300002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0f33c1e679bccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      (replay 7 7 11 0x2296fce586655f7941f456c3970ea4e5683b872c7b31c72c518ae628639cb8a5d10c51aa1cb30c2845698536c34c758a335527229075142cc8372cc9863e98f0686648fd0db7f0683326e8c512719928cd547c35476a06e890e45269cd68938ed12715a948f998a0dd18a938448798cd1f74434cd5848a93c6e6571f4c7664356e88c2b7ef98354551da1f26283adab4a6031a70e8c3a08914218a3098ecccce87e1b8349f (by decide +kernel))
      (replay 7 7 12 0x14263a023143e64582c664665478cc0f92844f9029f5244c707c9421a73ea6b547374af86d1f0808c501f64582d1f0f9c6680c7461b51c48b058cc8c580c3a26660b86e0d8750302d5010dd56c62a0615e28c2bc51a8e1473749f47ceb0b08b0c360b53ea808c574482c0fa3161d86e0d40cd3 (by decide +kernel))
  have branchBlock266 : Impossible (0x1000000000000000000000000008004000000300002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0f33c1e6793ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 135
      (replay 6 8 11 0xfa808c5233436436584fb3b42263ac93cfb4a43e46a8358fa9426d83ee313ea1f49f40428e6d86b0f92c27d9da10e24f36c7706b0fb93c9f315ab0db0fb3743547d4dd18a7c8609d620d86c6e5189dd8cced47e05 (by decide +kernel))
      branchBlock265
  have branchBlock267 : Impossible (0x1000000000000000000000000008004000000300002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 4 7 6 0x3e83e98a3ac2b46287d1d6af86e8eb07d314fb (by decide +kernel))
      branchBlock266
  have branchBlock268 : Impossible (0x1000000000000000000000000008004000200100002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cef8ff9e0f33c1e6783ccf079be0f33c1e6783ccf0799e0f33c0) := by
    exact branch 135
      (replay 8 8 14 0x114a8e3142b529122c3e7d8e8a4121f06eba3149f506b13e62a8f0d8374c31d61aa36da70449aa375470eb1f640a6e9da10d91127ccc8448b69427c986142444cca4136c51c889d61f23ae454a4222758a39ba1ba3eced8a410e27cfb199079122949b68a41461dc573acc580c0949ba3ea774478890fabca5095ea390290ca31794fa95a6d851caf0449aa1127d48895a4f9d623137204f8f26e87d0af11f27c89744ee83324a4dd0fa4fab30283c8564f2a52508ad205225f530c36c51dd13ba72c1dceb31633 (by decide +kernel))
      (replay 6 6 11 0x12928436c77c2bc744dc9f2f98e89b93ba5663330c3747c8948f930c9f2d4818a38b086e9114a46a93e7586e89f0f90b09ba2242bc4f9f25a9f640c51c2246e87d1112b4206444fb51c9f3ad5f (by decide +kernel))
  have branchBlock269 : Impossible (0x1000000000000000000000000008004000200100002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cef8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 6 7 8 0x3a211231450a5215e2413ec9f03ee1f6646e56110d95e13e3e4c57465110c9dd8148c46fe19794314f2bea1f38147d9029f5315d18cd47 (by decide +kernel))
      branchBlock268
  have branchBlock270 : Impossible (0x1000000000000000000000000008004000000100002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cef8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock269
      (replay 5 7 9 0x7c4fb21e4441f23ad0f22222205513e7c91151c20d3e522a8eaf90f40e03 (by decide +kernel))
  have branchBlock271 : Impossible (0x1000000000000000000000000008004000000100002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      branchBlock267
      branchBlock270
  have branchBlock272 : Impossible (0x1000000000000000000000000008004000000100006000001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e1fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      (replay 8 8 13 0x21ccc85099936c664666330c14cc2d486cc164c9f1d30fb664a30db0fb21f86c2d4509bf0f90a1355cb3ea4ce33664223229f520b48a3ece98768482915993a4905229126d8fb86e0d64caf07cba637e43e332c21d32314830da293746a827dab1069127d64515b1da915069f58a5292054527d56164c56c15e304488b51cb284fab270d90e8ee8f8b7f0287c90f7d633664c3062ac22b6057a8e5a84493f0db3216130c4cc9f0c50f90af51c4f90f225998cc1f4914914fac6622921c30c7ca452bc4fc36448c564ceb (by decide +kernel))
      (replay 6 8 10 0xf91da4a44829161b3a68cd990dd1da31487c44450a451d7199d36654743c30c62843706ab6c986e8e98879031d6a396a31421f86c93c31c618d56fe3356ca1664fb (by decide +kernel))
  have branchBlock273 : Impossible (0x1000000000000000000000000008004000000100002000001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e1fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 182
      branchBlock272
      (replay 7 8 11 0x43c336949f60949ba354628d390d3060557c3ac878fb58436c1d29495e3ac22443c75a521d68696130dab10ba2b46687cfb06e9222850f2193eaafb3210f3146643327c92219986c43e3340cdd0b0b263326a8cc87cd99244dd14d326374c53ec1b66646283e491091664dd43c1993263e9aa33232666491374629f6898225f343628f1981226e87d11302b261bacc8c53add1 (by decide +kernel))
  have branchBlock274 : Impossible (0x1000000000000000000000000008004000000100002000001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 9 11 0x4fc667d906a1f4521613ec913a64cd5f1613a68cd0f30c21c3b91993e7591fa1b07d8eb8165121714243c7c83e8c53ec75c8a1f22d45090f1f621e3e4758fb9161f06e8f94cc7d42d64540c21c4f9d616a72c30c4f9d67d8759cb43e3310f74d99 (by decide +kernel))
      branchBlock273
  have branchBlock275 : Impossible (0x1000000000000000000000000008004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0fb3c1e6f83ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      (replay 7 7 13 0xf9795ab0f93a28196d1018eb77cccab20584fb21ad5886b3233281bca1d60ed1f21f2354a149cfb20b3e686c8ac6e4fac662418350c9f586c48b0c9f5705990914ad142cc9f6818998eb4456d10d1f334c75834ca16649989441f4868c591427e33665035655b (by decide +kernel))
      (replay 7 7 13 0x9483ca7488693e99b7e37eac82da808ed111314d30dd21adfab6cd8814b0ba25646ac31464ced6660d076ab6664b09068acb5666d2902526acccab70688ccc310310328599565df27dbf3ec1273a6b687948a503222efa2669856cb69a6332819113ed4704346fc1b6b6c9e3ad2977dab0b6a0d1d694b3218627c9992906ea661ba94b32ac813e7d4dd120a4513eb69f2efa8e40c2b20a15659977c81888881911665473ed0f (by decide +kernel))
  have branchBlock276 : Impossible (0x1000000000000000000000000008004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock274
      branchBlock275
  have branchBlock277 : Impossible (0x1000000000000000000000000008004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock271
      branchBlock276
  have branchBlock278 : Impossible (0x1000000000000000000008000000004000200100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 8 12 0x24e24281abead82bcb514616a818939f643c2be5189f1e5224629d68f820628c699617441f5211210fa10e569d6ad857caf14615a698eb74cef0e8bea3a301906920beaf988788996a16a75835462a1e406af9460db1463ad5f7d5cb53c1f522944d0f0ef4cc8196a0e88899d33530fc0a40a8aa1e51847c7790e2065b88895f0af8fa5b8819113bca30890af9de29a40ae89a93ec2be5aa3e4447d27ceb0226e9c3f029f534ddf (by decide +kernel))
      (replay 6 7 12 0x1f586c1da2425a8ac94d16e23e4f9d67d87d474d4d87d0f1bf14d3a70f8b69d1352fa9a60db0db21aada6643ee9abeefc0a1d180c80c4c6a7beb0d84ccf2935beb019de21e47c1111aaf8ab63e2ac9dee98f29f572da7 (by decide +kernel))
  have branchBlock279 : Impossible (0x1000000000000000000000040000004000280100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3e9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 239
      (replay 8 8 13 0x22616a7da4e101abe938af9de9980912b3068c9ba3199149d12b30196e43629e4ce332291d18c50d82bc434c18361f44c374628fb1590a13048a4911991015b48a95e89c066d90d8e8a294d7019de87844d0d87d86a9470449f287a260b713e909188c50fa87a9f19c1a1f610143d4f04fa0235409149cdd18a7ca2643677919a311132333ee1f4ec88ba26982b48c52ca430695902bc518b515a314fb8c421a3ee0310d86e5920310f2263ec8fc6622647e1b905d10c18a42b427c7d444eb (by decide +kernel))
      (replay 5 7 8 0x226a390f0facd677c061dd53c898878faa59182898d349c7748a5f53ae1b (by decide +kernel))
  have branchBlock280 : Impossible (0x1000000000000000000000040000004000280100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      (replay 7 6 11 0x9390f0a30b694243e6e95e8f811f2bc86a4eaf80912dc244af3e51343c2312dd3b24e28c41a7c87460d36caf3ec3a228e7ca1e23143e87a761111aa3e60d0f90579f2ad9189f6e8821c57ba30fa4e69bbe0c547c43c10e28c88a1ea3bbe7591fa2b10f0af1463ad2912720b1f586c112e8c3e578eb3e56d0a315e21e5b882d35c624385186e8d52bc3746b4d521e1f564ef (by decide +kernel))
      branchBlock279
  have branchBlock281 : Impossible (0x1000000000000000000000000000004000280100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock280
      (replay 3 7 3 0xf28f295e1d17c4eb (by decide +kernel))
  have branchBlock282 : Impossible (0x1000000000000000000000000000004000200100002000081400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e678fccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 239
      (replay 7 10 13 0x2d444c7450fa7620d3ba8c4a343e6a4a18141a650c521a98145362924412928488866d8510d2263ece8a9a4462901dc15a8793e6d9615b490437629222e89a987cb5066cad8dfa0d5346fcf9284889f505089f3e46fcfaa52444445d13530fc0a69a4e0910dd0fa2b49f1464460507487d15a0f262cce44641051834c99a766a49f3a24447d0e89f5244c58a4eb (by decide +kernel))
      (replay 7 8 13 0x106920bea0374db53c6a5131defa86e8770d494286cb70b08fac664454f4364f8586033bd270dd0fa9ba8f820287886df53754f1a944c2022426eabead9b64067d464c99abe7795e11512937422a3754f3eb0da1e519199f502b450a2690a1b1dead9a60913742b61d1944d48afc368f93e3bc7d1e53a2434ad3ae05 (by decide +kernel))
  have branchBlock283 : Impossible (0x1000000000000000000000000000004000200100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e678fccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock282
      (replay 7 9 14 0x82d291422b2253069d12d4fb0ed21f08918a6a8244fb3b54d015a2d46293e245d193c0fa6a83e43548936cb514d2b41acc50fb16a6ec3e94a1e16e2224f9d60c553494835494c1b0f9a6027cac9ba090913069f319a3e0f90c34a462a3e129834e904f866c9f56c91434db0664af094c164349183487d14ab27d84355b14f0c521acd9f669827cfb105a331124fa3e444eb57e05 (by decide +kernel))
  have branchBlock284 : Impossible (0x1000000000000000000000000000004000200100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock281
      branchBlock283
  have branchBlock285 : Impossible (0x1000000000000000000000000000004000200100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 267
      branchBlock278
      branchBlock284
  have branchBlock286 : Impossible (0x1000000000000000000000040000004000080300002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e67a7ccf8ff9e0f33c1e6793ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 9 13 0x15b10f3bd059059f586c79410f6fcf983443c8691315b3ec3ec56cd30ad90e75843c938c61ec56c8712727e1f10f1a61223acfb10f1a63ee6b8c4ef7441de23f20ba2d4bbe23e11f36d0f11334c47ceb12721e7d829acca1e21e7d822b405ad129127405d195cd33bdd3 (by decide +kernel))
      (replay 7 9 14 0x1d13be031dd1012b61d2898769f63ea77a4f0d87d887a260db15b3552735277ba6119abe0dd86d0f53c0f9462ef88c50fbbe86cef43d1310da260891423be74c8347d65120d9061b2446a50d57c74c77e3316d122182244629db0da1e6d874d0da1e77a4e05096e18e1aa1f6453be0b1a91ad37e6660d06a8489ba3143ebbee8893ba60939d35360d86ca33ec1d1374af1df3a621f0d94643677c9f3ad1f (by decide +kernel))
  have branchBlock287 : Impossible (0x1000000000000000000000040000004000080300002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e67a7ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 5 5 9 0x7d8568c53ea74cef21c2b4eb0146778eb1a6ef93e3e9a9 (by decide +kernel))
      branchBlock286
  have branchBlock288 : Impossible (0x1000000000000000000000000000004000080300002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e67a7ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock287
      (replay 4 8 7 0x74456ca387d8a3a06a791f3a6f284ec444eb7d515 (by decide +kernel))
  have branchBlock289 : Impossible (0x1000000000000000000000000000004000000300002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0fb3c9e67a7ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock288
      (replay 7 10 13 0x57c3ba8f8cca292224cc3e46a8628d58a41031d63ec40c7d8eb904897cd9947d5f83410d8155b082ce9abf06882d5f0e974e2947c88b5a40a8a5a9043c75a597cc3ac87c52f29610b5087be67d4ad9132b443cef029eaf92244629375d114f2c20dd09dc0a5687d44c436e0a9e03e93b22302c3674cef744d304891121f7d5d166547 (by decide +kernel))
  have branchBlock290 : Impossible (0x1000000000000000000000000000004000000300002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e67a7ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 267
      (replay 7 7 19 0x3ba69c3bdd302dddd53c106b0b14a5266477c4a249f20ba30dc0a93b7e7d8e9840cb09f6222ad90d9613a63a686d5b3bdbf1a7027d0349dbf53c40c88a8e69844440c88a4e27637e81a8ea787cc794ee9f586dbf086cdd16a41a7db7e6a5df47c23eef840c7789d9f64a2251664332304489ba2847d8449d720c668f90d8351481f4af0ad21d116fc77520b52ad81335b4d495e8886290d3523ec1de354af5b51f11f0d33ec47c7d8ef5b53b74d5f (by decide +kernel))
      branchBlock289
  have branchBlock291 : Impossible (0x1000000000000000000000000000004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e67a7ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      branchBlock290
      (replay 7 9 12 0x7dab63a68f8a787d8fa8a1112938eb47c6a51108192221e47c889d611141aa788186e8890d52851f2664456d6fe0b51c56c35288a8e24e2035b5031a9445bf85c34c3bc834dd1a911f244f943c1f2375131d310f7c4ef0dd48a8fab211f05090d80cef57c15a284629f248a8f8ef43d3b0e99de0dd80d5f15f47c6a5113ac22247d01a6624e43c43d1f13b37243e445f13bdd385da7 (by decide +kernel))
  have branchBlock292 : Impossible (0x1000000000000000000000000000004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock285
      branchBlock291
  have branchBlock293 : Impossible (0x1000000000000000000000000000004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      branchBlock277
      branchBlock292
  have branchBlock294 : Impossible (0x1000000000000000000000000000004000000100002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      branchBlock264
      branchBlock293
  have branchBlock295 : Impossible (0x1000000000000000000000000000004000202004002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6f93ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 6 6 10 0x1ba3144350143c1293e66d89f0dd18b0695e7d890862a8e75818ae088a8c54860d0808c57047cc21c4a4dc9f327d0108713e62a429383746650118a908416dcbca2176e5f35843ec77ce7a02315c151cd3 (by decide +kernel))
      (replay 7 8 12 0x16d1de4050f0375290f8999794aca028788987d5e52b2485293bc22ab086d8b099215a4fa527d95e34e51c1aa3160d16e51cfb06286ea52909de5181de94a423e67d4f88f889f4861710da0b4663e23e320c568c6050864dd4851579421e628cca0245486879451df33e46281423bda7454d54860d10d0f8b4e4a47cc9f10e77ab2698664b718a2428a86ea522520a615cc551ceb (by decide +kernel))
  have branchBlock296 : Impossible (0x1000000000000000000000000000004000002004002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6f93ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock295
      (replay 6 7 9 0xc99de2425b47791520256885d9321741ae7ba61b739e628242cca4e3ca1b706b6e73cad56c3bc8087c8ef202568778eb31547 (by decide +kernel))
  have branchBlock297 : Impossible (0x1000000000000000000000000000004000002004002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6793ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 6 13 0x6ec163827c4ac82d4629f69086e85b4ad0dd18a224225612d437e1baefbca56491086d19a0b45306b4e609b687b5618e4627d5e50908c16660d73c0dd6fce78485275b43328782d5994860d36c3be73c6a831d216660d3ed930d58f2b32d381badf95ea38a38354ad69c24137505b4ecc8a38305218359327c6644852099927c436578efa1b27d4773ceb (by decide +kernel))
      branchBlock296
  have branchBlock298 : Impossible (0x1000000000000000000000000000004000002004002000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 5 6 8 0x15e0af3ec7793e89863a0d087a023154536c28e1aa3160d3ec69ca386e90d18a4f9de5186e8405c12b4eb (by decide +kernel))
      branchBlock297
  have branchBlock299 : Impossible (0x1000000000000000000000000000004000002004002000001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 5 8 11 0x41610f20613e75c628a6030909331d7029f145306b56d381226e8c1266ccbce1614cc69ceb20d665cf (by decide +kernel))
      (replay 8 8 15 0x1e71df704436d39df6ace799902d49f1d6192b08878eb0c710f21d40caf1d6dfb32a3841a3043e4b09292d4db0fb27c834889d612122306b32c984f92711483be3145290c067d43560d2bc1618a477e0b43657905a1b0664b0c6302a29482ef93e75b56d3815e7d8a39d6b084621213e3339932230d9b61f2324889d6d388ac4a6031932230db4e4f90590ea063ac88a8eccbce0d50fb6660d10f18e18ea38ef93e29a444949b93323be4fa4e064911665f12c251c77c9f3ae2b0775610eeac227ceb8ac35449c3e4eb28e445998361b73d6d (by decide +kernel))
  have branchBlock300 : Impossible (0x1000000000000000000000000000004000002004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0fb3c1e6f83ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 7 13 0x40c19940ddf56c2b6698ad95e070443d6144ddf6650304fa263ad115b439e0b523c62a069082b421cc5405b902bd20912ee85690d6e5611bf0ad0f921d4824f9ba31411e27cdd18b14bbe3be3cb0db9ee08795ab0ef9cf79411eefa06e0ab60dfb82f98452eeac221d4824a29049f08f16d27c27cdd8a5bf704704ccc06819f609f3ec77ceb44545 (by decide +kernel))
      (replay 7 8 12 0x229482e086eab21f21bf0dd18a4fb82ef84fa52252889590809ba266628809b90dfb8227d292b488a8a20d6accc9b909f564484b689f4a4fb20d2b210309495a41a629f690873d016e43e4f282bcdc8ac9213160d3ec7941bf7cc666038752140dc109f445df56d27 (by decide +kernel))
  have branchBlock301 : Impossible (0x1000000000000000000000000000004000002004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0fb3c1e6f83ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 6 7 11 0x37e7c5330d53720f918a90b3208722927dc12429491156d27064a062520d32663ae05325ab11309f3ad1151d6d0e09f137474c1ba3152156c3753306e84398a908404d521a1ba948185213149f6ac6adf149d59 (by decide +kernel))
      branchBlock300
  have branchBlock302 : Impossible (0x1000000000000000000000000000004000002004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock299
      branchBlock301
  have branchBlock303 : Impossible (0x1000000000000000000000000000004000002004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock298
      branchBlock302
  have branchBlock304 : Impossible (0x1000000000000000000000000000004000000004002000841400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 4 4 5 0x568c50ad404704f88c507d6b4ef (by decide +kernel))
      (replay 8 7 12 0x79c908f2ba60fa1aa568c918adb8455ad64c0f98c58c4f8a422c27c4c93ec314315613e21de315210354af1823156d4a40dd7c4af404db1f12021122b435464a291f462a4275880880862bea4f8e08568f8a2a13e62a421cf29a5b8871f32426b49f4060d12909f20b21da73bc1f23bd611b914d7d5010ef22921774d016b41f26e874ca10fa779199d30e09b986c6e5d32850118a90a8e69b563e21f2908e08dcb7e0dc9cb284d50dc93e21cb56ac4859940435515101a8e38264c1f52127cc52190c57744328a5dd58418a90850887455f132503 (by decide +kernel))
  have branchBlock305 : Impossible (0x1000000000000000000000000000004000000004002000041400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e1fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 6 7 9 0x45624301b4e3e690464e2922a37280b7e3326dcb0a661c16ac16a3823e8c54859951c3e2f2880869c2bd478a440488b9ee08dbbe2d68948d39bf39e37f1490149c4ece08314c97c547485d3 (by decide +kernel))
      (replay 8 10 13 0x6fc0eb1aa5a86a95a10e62b72808ee918b961f29d86a8df9150c951cad6e56106ae3f39e6d8eb192f88eea2926613e6288a5a739616e193354698c551c7d5b74ec355b940437e6e434d3b1d61d6ccc621b92768088093f208d384ecdd6fc51c6293f14a52090a8e5a90c9f52413a616e4520f32093e08966422629485bf83469cdba766e851caf14727cc53e5c10f899937272d011189b94048a8f2b3239e3cacc87947060d6ace78f2b32efba6d383746a8c5192e9b6e3826e45b4c936e23d43264b320c958416b14a02445ad51cfb (by decide +kernel))
  have branchBlock306 : Impossible (0x1000000000000000000000000000004000000004002000041400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock304
      branchBlock305
  have branchBlock307 : Impossible (0x1000000000000000000000000000004000000004002000001400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e1f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock306
      (replay 7 9 10 0x11f3721a747c69cdb9de77d3b0699937054f0648fa3e26e4ad1b94043e2649deb091e8864f88ef3254722b2193e264a9e7d59979447d0d9111bf05a8c16fdab13b2031476fc80c9f6acf9222948ee880b5a7d451c8f851cdd3ea3153b3e464ac21927d43ce13efab4e1921b63bcb525240418f069dd3e23bd156fd216656d (by decide +kernel))
  have branchBlock308 : Impossible (0x1000000000000000000000000000004000000004002000001400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 8 8 12 0x5144050d1a73e26e8584d51613240f3c6614f286292dd0d405cb0f890e08ce05355b91cf7c49f1df080b5ae98e9a2b466e0872ce9c5226664be2d39de20210d6fcf90e0a6605b928982246030c71821824ccb78cdbf47cdd10d0fa405cb0f89189f174da722b2050dd0fa325f180c9388a9012193eab09019d3192f8c2edf9decc8e58809f10cca66e09ba0e5942375011cb1d63751553c37e2c2704d5c66949151c14cc1aa6650110d1ba515c13e22023827c5334edd33bdb7 (by decide +kernel))
      branchBlock307
  have branchBlock309 : Impossible (0x1000000000000000000000000000004000000004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e0f33c1e678bccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 6 7 9 0x21d35ab68908efa02314406ad93e53c80cd5849e036fc10e93ba67785a8c50819b6206222759923a669b7e40632488b5aa3a8a1273a462849dbf0eb0d549dd33bd59 (by decide +kernel))
      (replay 8 8 13 0x36c5b8af14f28e5ac1a819d379c3ac1dee99e753c35a444eb0b71d6202444d318aa2827c889d6f3a8e1aa20b3cea79a609490d2dc4f8ef5644368cdbf56cb504a48096a2b4d31013543bc21c5ba9e1df34c9f3154549dab047cad82dc4386993e56a023ca77b7e938d69068f2a4edf8d68888a2ac228a454ef127405bf85c2b69389493e2b647e74d0103ca024a49f835e753d931013be18e22a6989d8eb0c71d6a2992a382bd45106be67955b1451d664918bbe778354649d68344851508cd292b43ac819aa2422423c98a2058c46adf13254553db7 (by decide +kernel))
  have branchBlock310 : Impossible (0x1000000000000000000000000000004000000004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787edf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 135
      branchBlock308
      branchBlock309
  have branchBlock311 : Impossible (0x1000000000000000000000000000004000000004002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock303
      branchBlock310
  have branchBlock312 : Impossible (0x1000000000000000000000000000004000001000002080001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdfcff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 8 10 0x3ca121835dd3ea818d689060d79435b20bea09131c87850844c1a444af774db245241794fa80fb745e5835dd28c48ad68e8a4179411231427d2183488bba1dd915209117d4eb0df8cd9b6161202d6a1e14627ceb815270c7101382f288087d8eb585ad1c10af122809111012c224582dc13ee1d118880874c3720875836e0331e5183469cee9cb3ea0d558480b5a3ae452d5e7 (by decide +kernel))
      (replay 8 8 15 0x744e0a414043ec80a76445bf0f99e70870eb15cc58341d662bea079cd31b680ba24a2e08304c510179e4179458480b5a22243c7587483edc13b4374fa86e9f63ac7cc4f82bd199122860d3ea69a0212230440c8349f3a4305213154549dab53c29e8087588650118aa7a420ad18a3ad2170418a2852122a9d8b089096103160d484a13ec3827d4c30fb21c34c608c527c50a029391156c4443a23a320bca336315f50c92422310a118228c62c1af99df3ea43b6ed581f31d648a284a348486d31beadba060568a118adba429d827c518fa3151156cef (by decide +kernel))
  have branchBlock313 : Impossible (0x1000000000000000000000000000004000001000002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdfcff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock312
      (replay 8 9 14 0x15e27d290e08a2919a1b905012bc2030293e2411bf8761b40d5b06286fd452b4382a29212844fb567d83adab3bc56c77a22129087454fab4e0fb0f99f63e67d50134d451d69387d8909de3ad1153c73c3ca7d4ef0e79f7068ee9e53ea1f7069cf3ada72514362313ec21c319d6d38834fb534b0bce8f80a109f315f353c22450b7e47e0d07054f6ac8f888877a76e9bea1f509f1f706a8af38e0a410454fab6e73c74520b4ed59e753de512093b40469c8151f0894ed616b50f (by decide +kernel))
  have branchBlock314 : Impossible (0x1000000000000000000000000000004000000000002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdfcff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock313
      (replay 8 10 15 0x13b79c3a64ed0f6dc4448f8e9a1e12777ca79a60b58141aa5aba677b4e023ef39865a8d58a55f40439e79d4f03ad1f2020d54048a46aa3ef3ba2af837e276e99de8084055f105a764061ab0da9e7d9029dead8ad9d315f21e609cf1aa8f91169c73c15b1d609f6ace9914ab669a4e808809f63bd5f0449de1a70896fc69c69dbf3a677c524ed010ef4cd0f10f445457044040ed202afc0a878d3893844dd121ed3c0a7784055b1013ec864ef1012661a780cdf9333bd0f4ec0a381486c7dc8a0ed48af39f50af14677c52af8808648573ac76831da73bd0f47d61 (by decide +kernel))
  have branchBlock315 : Impossible (0x1000000000000000000000000000004000000000002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdfcff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 5 7 10 0x41a3a26dc0f974d0f0d395f452e896147c375116b6051d340a3ba34e6dcc58a5f5 (by decide +kernel))
      branchBlock314
  have branchBlock316 : Impossible (0x1000000000000000000000000000004000000000002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 194
      branchBlock311
      branchBlock315
  have branchBlock317 : Impossible (0x1000000000000000000000000000004000000000002000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock294
      branchBlock316
  have branchBlock318 : Impossible (0x1000000000000000000000000000004000002204000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 7 7 11 0x2026d89d9a62767584a5ab0c54ecef105a294823ad47322ee95b23143404063143e0569c121452ee9f569d1f0c70c715b3bc56cd321c6a8d39f50ef1d67d53318a64a76b68dc843c86a6647c81514a1b1d621a7d96ee5820280d0f1011ba579b61ba7583246eb7e85cd351d45 (by decide +kernel))
      (replay 8 9 13 0x4043bd290c118aa283bc80a1ed38908c5021cf29f6452794af7041de4383bcfac5257b2294a4e20d6443ba568c5323148e5b6e1f586c4830d8486038c4fa901a1b12105a8af225918c477d0dc8306b320fb1f21f25a8d518b069918a5a747c1152b6638d31aa22a314c96641cb86e314820eb1f70dc7a1a63ec77c529481f2c89c11f6638649a61922423249493e7584855b1f54a4ef69d3b035ad39b6578638db1273ac7794603a92936c7d8eb2b40ad704faa52778949a71ab3bcc527d11 (by decide +kernel))
  have branchBlock319 : Impossible (0x1000000000000000000000000000004008002004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cef8ffbe0f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 7 9 11 0x7d8c1075bba2da18e908eb3ecad05650f0dca8e518878a37c50d21d10f146a395b1473ac43c51ceb5b4ad32469cee93b2b26e84a44855b4ecac86ea8e121774acc6613b0c956c40a7c462992b68dd51e0334c8c447c98d3b2b451c51c9f10e051a8e27c438778eb98cc94ed6d0dd56533 (by decide +kernel))
      (replay 7 6 14 0x3540509baa3b5694894a2218231c1e58c4ee86093e322568c5814f8883518847cc13747d4c51930286e8c57c60343c4ec7c4c9222518578d50448c57c4c90fb1aa4527c4dd044be26493e444eb1b92050f91aa3160d644f888a837464c1a7d6054822b23146a8c97c60334da7 (by decide +kernel))
  have branchBlock320 : Impossible (0x1000000000000000000000000000004008002004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cef8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 7 7 10 0x1bf31c3ec69ca39ba1126495e21b2bc304374648fb2be0b27c1f65681127da3e648ee9bab091106db4e2c2649111472bc5b86083edb9222568949ba0a3b72b09924f9d60d39826d8584c91a73749f16e2221613249f3ad33 (by decide +kernel))
      branchBlock319
  have branchBlock321 : Impossible (0x1000000000000000000000000000004000282004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87cef8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 267
      (replay 6 7 12 0x56c21e6d8eb72c8f4ef12711312174c519de1d649c3229490143c3141991a63145294a42444db088c364fada3a672c1ba6b4ef7c5590202225cb118a3d3ba90c06462382585dd41ae99332bcdb1cb2dc2230d93327d45 (by decide +kernel))
      (replay 7 7 15 0x1110909a63ad20a8a0a2ac216d0b695b2bc779a628a5b4eb24f1892b9593e26ea430185789f14618a30488920a1e6d8834facb2904d3106cb2904eb86c1b627c51c6228ab08b08b0c62f290d834c75c1aefb2241a1df4d66ec62acc67028888fab222da7743ba87959375610448c536c4066d89f1011ba7756143c998448c508163118aefa0d3eac890dba61c1224948c580cd30dd15a1ba448578b7314eb51629 (by decide +kernel))
  have branchBlock322 : Impossible (0x1000000000000000000000000000004000202004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87cef8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock321
      (replay 5 8 8 0x21e949110c90f2890c2e6983261728ddf0ee95e4cc1ba485dd34d4558547 (by decide +kernel))
  have branchBlock323 : Impossible (0x1000000000000000000000000000004000002004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87cef8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock322
      (replay 5 7 6 0x2223724ed610e921a0c95b53b2229981594ee174cda7 (by decide +kernel))
  have branchBlock324 : Impossible (0x1000000000000000000000000000004000002004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cef8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock320
      branchBlock323
  have branchBlock325 : Impossible (0x1000000000000000000000000000004000002004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      branchBlock318
      branchBlock324
  have branchBlock326 : Impossible (0x1000000000000000000000000000004000002004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 7 8 10 0x3ea2177c5590698569d6ee9f50af0c97c43e31e9a613e7590b8a2a1744c998578a293e75beab6a8e062c52905c10628c108f86d9911532415e27d13355f183411318b0693336c51d069f60c993e6e8ee8e0c1a7d4ad3ad11 (by decide +kernel))
      branchBlock325
  have branchBlock327 : Impossible (0x1000000000000000000000000000004000000004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787eef8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 7 8 10 0x809b64a4f282b5158acc9e6b4484485cf18aa29b60f935af388ab6e9dc063566dc74de78340db23147a77c0641686c8c51e862c530193e94827c6287790e4ee0335423351e053e42521d4db0b518a4388cd0da523e49f83591 (by decide +kernel))
      (replay 7 7 12 0x1cf36db90484ad2bc2d4649151b73a71581b657c62776334cc2dc4ec9f3ac1ba3152119274c1aac8c665185a837462ab2998a3051a767583ba7c462a066d879501a0d18a8193ea2c52d5827c40cdb077bce85ca32b22063ac51bca1cf2d451c1a3e2e5c6613b28c3149f0b51466d8372444a295a1124a4b518a6da42205584c980c484ac9e574d99 (by decide +kernel))
  have branchBlock328 : Impossible (0x1000000000000000000000000000004000000004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ecf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      (replay 8 7 18 0x82c2050f922274d2bc164071495a8f901094b568a4e998b1583ba7d502a292b51f202229774fa98b0db823561f6ad87da3e1dd0af147069f60af83428462c5287874a3e9480c286c3cc1a774fb4459169c37e41af3a52315cb0c89116640444ad1ab14b2294b5a1157044824441a6ada5306843cf9223028e58c50d31d643c4fa52445dd10f7d59169d3b07963181447d14bba0c8a8a86d0f7d41de3ac814db0ee9a63ac648fa9b90dd774db5150f51c3bc3143bcc93ac665029b640a7db9616e40a879029f53ce10f81440687bba0ef43df569d6d4ed61 (by decide +kernel))
      branchBlock327
  have branchBlock329 : Impossible (0x1000000000000000000000000000004000000004000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock326
      branchBlock328
  have branchBlock330 : Impossible (0x1000000000000000000000000000004000002004000020001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6f87ccf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 243
      (replay 7 8 11 0x2b216a31415a86c6289f3ad615b41033ec3ec4f9d640627cd369c5ba8a0ee822462a421ba315598c4fb80c4621b7069f70d840686cd35b4ac84a46da315b4585208586038c54506ec62ac9f64ce0b6641f6a2894418231c5aa430db7e48a8ac15e88c5286d915b593 (by decide +kernel))
      (replay 7 9 13 0x5b5bf0834fb2661f61213bc32441a6d927484fb34c15e2425689f3eceb2670285a823c4049f40641a49cfb484d30fb3ac9987d4f29a60f2a0d36caf3ec81919a1b3ac0c5192579f701a8b14b56d38f2a0d0a3a8a436121322ccc1a18e0f98347796a222c8c52332814795018888d5646290fb3326461b49d6d6fd93 (by decide +kernel))
  have branchBlock331 : Impossible (0x1000000000000000000000000000004000002004000020001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 7 9 11 0x758cc8354c728448424490a5221b3e2d383c89131c38294961484db2b41b6d38638eb58431c75a524849061b09495e3ae3327d6d090a0619227ceb0c71c105b9222bd9940c3243546493e75c1664c4843746495e3ae3351416d1a7515bf2b434d0da7621b4670693e2dd33 (by decide +kernel))
      branchBlock330
  have branchBlock332 : Impossible (0x1000000000000000000000000000004000002004000020001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787ccf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock331
      (replay 7 11 12 0x2221ab2294a4b540c24269a761f640c4a4888f99e72424a488a0211179cfb34d45099a02314644999ba22240c3ed3b24e0d3192444ad058494c5225320b56664889ba75a8eef81aa11e890c66569f694b7e18e13e7588a86acad1ba94875a22518455992d5475b4ef (by decide +kernel))
  have branchBlock333 : Impossible (0x1000000000000000000000000000004000002004000020001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 7 7 12 0x12213e5a8c70dcb7e444eb8aca284cc758b78ad59031c5a8d50cc8cc98e7c95a315c10c97c4fb2230683e51f1293bc2526e8d50e0a525687789f314f89f609f2b462a2293885d911c1252f2a1b0d310d9a62067796a122834c70d341a4443324460d86c9f0cc9f20ad18a488b51f34364fa529388f8ad16e2330f92530dbca8349f3ac4527950da3e20646686cd3114bca834eb27d453ed47 (by decide +kernel))
      branchBlock332
  have branchBlock334 : Impossible (0x1000000000000000000000000000004000000004000020001400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ecf8ffbe0fbbc1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 7 15 0x664ad1b63542b46d8584874666a9de27c0db13e909593caef9069019cb06d96a27c62c1ad5885c72c2b5d38addd121397189199938359947c6441b627cad18ae086a911192f8a333be47b318c8a0d3cac983acc9c1a22279cefc62cc8d58f89bf665d33bda70ad1aa3caef9068c88a2b5a7941b9452638c95b4f2c56835a747db7 (by decide +kernel))
      (replay 7 8 12 0x37e6b4c9883593203466322dfb32f385a89f18e2c2ee8d6c1ae78396316311ba0dd11e2bd28c561df18ba6ccab240646277506a0340c21c2523250326680dbf66464422456b5ac986388a5930ad6b4af0a118a2b5cf74d4520d0c7456835bf1bf1cb31c192df9cb2bd456dc28a35a3227cc1a8f816a242569f20f927c51a05315b93e27787c9dd0584909f256b722031de508c895a1de485614a5bf0cca294a4664f972d27 (by decide +kernel))
  have branchBlock335 : Impossible (0x1000000000000000000000000000004000000004000020001400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ecf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      (replay 7 8 14 0x644d30c8a334eca305b8a33bc2b46493e7581b65a8c96b416e818eb05ba3e10e7791134c6fd06a031d6406444d327d91515ab1e5048823141a8f9a640c912311f18ad06946938eb129222a2bcec8b3218e0374628f96451f206488b549c444106c828a518a3e27c37293e1b192f89b68186e488b2269a8a3adcf (by decide +kernel))
      branchBlock334
  have branchBlock336 : Impossible (0x1000000000000000000000000000004000000004000020001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ecf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      branchBlock335
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock337 : Impossible (0x1000000000000000000000000000004000000004000020001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock333
      branchBlock336
  have branchBlock338 : Impossible (0x1000000000000000000000000000004000000004000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock337
      (replay 6 7 8 0x8f8ef1bf23e3bd3b08153b34c2d42029d9aa11491e5a9f22034ccc943c3bc1de404d34ec22a779b6202324eb47d45 (by decide +kernel))
  have branchBlock339 : Impossible (0x1000000000000000000000000000004000000004000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock329
      branchBlock338
  have branchBlock340 : Impossible (0x1000000000000000000000000000004000400200000080001400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e6797ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 8 11 0xc108948acc9860756443ac8966c8702b4b088936caf0db08928ceb69d1f03e5910893eab090169c0c721c4fbce1a636e174853b02d4a399c21f6dc5861723d1019444a64579d99094bcf2084a4c8cce1ab31c530186484386196acc8618fa8dbc3243ac233234eb093e1e730c4f82d4d51da4540f256a5243b230d80ad18627d453b486d229aa18627c6a8c14a5e770503 (by decide +kernel))
      (replay 6 8 9 0xd5a023568a827c51c067d486d01bce99a062c23ec6fc6fcb54043ecdf87d92289f705e74a477cfa83ece90fb584355c179d334ec1863ac4f875946db8638c11462765a8b09d6f38d38638c11462d5e79151f (by decide +kernel))
  have branchBlock341 : Impossible (0x1000000000000000000000000000004000400200000080001400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      (replay 6 8 9 0x998356291151930ba061b730c3832295e1c11124041f2355c1914af85c28a61816a16a6aa0242ee0ab657c528f887826630cad405451208c8c8a8f498cc883e5a7706292b529043c94b22706293553b (by decide +kernel))
      branchBlock340
  have branchBlock342 : Impossible (0x1000000000000000000000000000004000000200000080001400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      (replay 8 10 13 0x9491120623e3e685d032230d89988a9112527d50300af4a6035160d1d181425286d4f7d5a76ac4cc8f901a1b0fb0c53ad2940c88bce21b66c436758efa76d388a922876c067d48ab6e1da354faa4579c30c4f87688a5bf34e7d4744faa2a6a90f0d9110870890fa2b48a4a1146146285e735469cf398a94a06ad83555b26602b462b36949453ec9990e102a3e3543554510320556c18a3555b8a5296dcc30609115141823e488ba3029029337d422314843a527d41f67c911815a74edd3 (by decide +kernel))
      (replay 6 9 11 0x48472de524f7d43a23a320bcad3881b7e276242998cd8db2768f88f8698a120d3ea3ac9f1c11f722a761a73364864540d29222f3810e1865086093e7d430c62946db8314faa3130c27c648a118a94bce1864ecb54855b (by decide +kernel))
  have branchBlock343 : Impossible (0x1000000000000000000000000000004000000200000080001400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 214
      branchBlock341
      branchBlock342
  have branchBlock344 : Impossible (0x1000000000000000000000000000004000000200000080001400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 5 7 10 0x12909dba647dd107cba61a61f2638a31d60638eb3e5e72d51f6b488c0a1d32671d68f911815f5 (by decide +kernel))
      branchBlock343
  have branchBlock345 : Impossible (0x1000000000000000000000000000004000400200000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783cdf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 262
      (replay 7 9 13 0x40487c77ce9c2e73dc1079c4fc3640ae99d23041a6231482f39863ac3a50f95e1aa4fc3621f30c6aba644b221ba3a480c8c520c36914324e92244361d701912406202ad93b1b63967d8eb69cb5120a024a28c521128a311d690928a41404872b4112c8928844c82809188648c123134c73cb51d70d8fb3a49f0759d22b6c8946cc82025a8eb8140fb1b65a89f146f38eb905a9 (by decide +kernel))
      (replay 7 9 11 0x768e986c6ab821993e4664e910f9dab0901944202304db0649d227cd316128c584b58c487c43a44b9e1993747d50e9aa382112b09a92d5e71cf1d385c73c4630189496128de734e21e3e480beacc920b525690b9d324143e8c4fb19210eac30da172411aa85ce99f23ecb572e45 (by decide +kernel))
  have branchBlock346 : Impossible (0x1000000000000000000000000000004000400200000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 276
      (replay 7 8 14 0xc15141f6b096a3541f6f3be63be3a21f6b0be634f0d87d8f98f9bce61879dd116a2c221e34e304c73e46a43a257b4e8095a6d8584fb0fb1867c946e9c0a352fa8ad81865aa021d273c21c4f8af0af36ccd8d50b53ada7706031e70890c121c1f20ee449860b536c619f318243b825685688908092ba674d685c8936c36c7dbe6e09912bc0f956d291aa51ba66a60d (by decide +kernel))
      branchBlock345
  have branchBlock347 : Impossible (0x1000000000000000000000000000004000000300000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 6 6 8 0xa121719920b9060d2d4794794ee87cbcf22828462947069f60d3c82ee86a8c50fb2225081f6ccc1a5abce7d61b0b520d7cdd3 (by decide +kernel))
      (replay 7 8 12 0xe89028e8c529148a5f579c4161aa314354d396a87e4556c0f93a59b0af13edf81b61f275c16efb4e1bf7cc6fd20a521bf3ec75c0adbc6610e1ba1f21f2cd9d2578c10ccb7e09495e3ad9969c69cf38f3b32cd96a1ab4823eaccbce40a112128a3199dbf3a4af6dcc31bf1bf4a2f38864dd0773546286a8c512907d6646aa416fce96dc1bacc8c10818fb2763ad992d5a727e1b114b36252355e7145229482948c5229355b774e0d (by decide +kernel))
  have branchBlock348 : Impossible (0x1000000000000000000000000000004000000200000080001400800000100000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 269
      (replay 7 8 12 0x3cb0c869d6113318e15e3ac5a91220618e2d4f92448c5288f9a2b904a1102b4e2179160b21c69d0b93ee0bba46229e0af112245dd31c31c34c75982244482354d324140a6394233657a4e2661e566d031f33ca7d85a9d643920890a4e6fc3ec5a891774244eb27dc1834965f5 (by decide +kernel))
      (replay 7 7 12 0x1e5119a1f10f8a33ec759f243e905617760507d8eb49e313ea1cf34e0fb80de766c3ec948db894bcf0c8f9c627d5cb9140d38818fb66c314eb486030faa4319c624629048c5209bf36c49c698c74ec704eb10593b36e3ae311cb37e4ec3145a9d720c66119b6e3ca6de0b704fb4a60d (by decide +kernel))
  have branchBlock349 : Impossible (0x1000000000000000000000000000004000000200000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 116
      branchBlock348
      (replay 6 9 12 0x90528928b8212736e3a2864fabcf198382f3cb24c720c36e58fa819b3ea76a4e698c51821e7864ee9430d88c43e461c8a568c54a44ec30c30d18a454a5e72d521 (by decide +kernel))
  have branchBlock350 : Impossible (0x1000000000000000000000000000004000000200000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock347
      branchBlock349
  have branchBlock351 : Impossible (0x1000000000000000000000000000004000000200000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      (replay 4 7 7 0x8a5dd077d0d87c9b774e056460d2051b78a5f5 (by decide +kernel))
      branchBlock350
  have branchBlock352 : Impossible (0x1000000000000000000000000000004000000200000080001400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 214
      branchBlock346
      branchBlock351
  have branchBlock353 : Impossible (0x1000000000000000000000000000004000000200000080801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6f93ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      (replay 8 9 16 0xfab82d38a29156dce583548ab9626656c4ccad98a15b6dd157d5991f30508b51a731521322ee8314482db90fbce809bf05aa426446fc0c22bc609b6f3a0215b77436de7315a7664d4c1a23143211f068f29a92c27d9da322484c50dfb32199874664d549d0172c8a5f51b71bf85c3eadf9d23963a2775a73eac8a2b0d83a47d85a90e90e4a24fc3643a9051495b1f61aa1aa438748fb27e1b644e09a910f58413f0d8fb514ed2034366dce99cb1f52b4453019f324186c69cfa93e43a9041f393e1d482618d574cb54041d1905b70ad9d383617455ad (by decide +kernel))
      (replay 7 10 13 0x18a6d8e0914ac2404d4ba61b61a635a43cc31b627c7cc3a4af0d30d318b0693ea28452948d53ca6d9ad05083160d27e297cce596a7d8eb49c1f686c6b46b5a979c383338d6a02e9a1e43674c74c74456d911d3704c73ec3a4eb4553b (by decide +kernel))
  have branchBlock354 : Impossible (0x1000000000000000000000000000004000000200000080801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6f83ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 1 8 1 0x1d3 (by decide +kernel))
      branchBlock353
  have branchBlock355 : Impossible (0x1000000000000000000000000000004000000200000080001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0fb3c1e6f83ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 10 15 0x1d6909a90768eb4a5912456b42d436e74e0d452229285c1205585291c13228aa7604ecad14294b825841d67c8d51da0db87c8d574d3b4a60d64410e27cd30b530c15a698d51f32d53b1d616a19b2b4ed050a1d664c32190c54a4d493e48a7d47cc69de7122b36ef83327c90e30c87469e4127c87430d22c826ac3616a15a768c30b50d32b46293e1456dc6fe0b20b436f39d3355298359123145243720856874e67229704d496b22b5a81a0244527 (by decide +kernel))
      (replay 6 8 13 0x15ed69cb0d6a663227043cee0c8a94840a63b828aa761ad36c6a820523dd130c7ca020872b406d8f90db1e4878a4ad146e096106a9b630ce58f9a7641a3547ca06c8a5293841ad6911815a9 (by decide +kernel))
  have branchBlock356 : Impossible (0x1000000000000000000000000000004000000200000080001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6f83ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock354
      branchBlock355
  have branchBlock357 : Impossible (0x1000000000000000000000000000004000000200000080001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock352
      branchBlock356
  have branchBlock358 : Impossible (0x1000000000000000000000000000004000000200000080001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      branchBlock344
      branchBlock357
  have branchBlock359 : Impossible (0x1000000000000000000000000000004000002200000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8f33e1e6793ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 10 11 0x233233119a9b0693e87c19113f069d24a41d2d4bbb148eeb9e0508896460d1450fb6649f6dc40aee88a451475ba702b5a72cfa83ecc70c913e758c8918b32142eea8a40a452c88efa1b6a44ce4372ca6b8149ac9ae1b9059921b73cb5080ba26a5d3835a7 (by decide +kernel))
      (replay 7 9 11 0x4a44a46287790174d0f69c4a4266cc843dc13223225aa520d33a4315213521d27d591514c3074a6643e1912846446e8c89427d8c89d26d96a0dd18a8983b462b82644fb1cb40436c4328c462a9a3e7149f674a8a57834c34cfb1d6a285149486292969d9107d8e9534d38142f9c529489498ae09029296a4b527d27 (by decide +kernel))
  have branchBlock360 : Impossible (0x1000000000000000000000000000004000002200000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8f33c1e6793ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 7 11 0x2661912c28f98e25225148221cd36651509f0e932444c73cfb31c354129199455bf3a4c703eaccb7e6ace927cd307749493e324e93ac40aad8794fa9a63adab3bc34c34c748fb31c48480843e053ea949de192484eb74da7 (by decide +kernel))
      branchBlock359
  have branchBlock361 : Impossible (0x1000000000000000000000000000004000002200000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 3 6 5 0x1f66d8dd6b5a7 (by decide +kernel))
      branchBlock360
  have branchBlock362 : Impossible (0x1000000000000000000000000000004000000200000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock361
      (replay 8 8 13 0x835ab081c1adf8d689391f1cb40c88c620a145240c88c061462d45081559927e1b835e71113960a147c88810e569da315030cc8c540c1842a9a986c9f835dd3ec41a2bd2907da52cc8d68f299121b6a60d47c8a40eec0686e5920346686e411118a545835032293ca1d620d437208e0c5244529205405ad74d0f69c37e814c739e39614627ceb1bf7cdb70eeb4e36edf9a61f566479cf2906a052057d437eccbbac88f3b523cae9b4e10db4e5a83e67d47595a25216a809df158815a72297d61b74dad43d3b (by decide +kernel))
  have branchBlock363 : Impossible (0x1000000000000000000000000000004000002200000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 10 13 0x128a1b05a8d586d910ccc62111452d68f289150db32f3c623ca6b61f0482f2c36cc9ad10dbcec8c1a7d90ea0524545216136e056b481448b029998c479436c4fc0ad689150db226b5f53bc1b622b436df915a311212030dbce436e7a26cc8404fb6b4914355d31df8cc814ccc36c8c1a5ab4e3ea12110f922c37339b6cc869e1b6460d03ec1f733c365359921b6460d27db7 (by decide +kernel))
      (replay 6 10 10 0x644629f213328462a223226b44cf0d9ad4ed011c140628b0d89ad33c36914e78fb4ec8f1bf03b54586cdd1cf3147d818aefb2237e41ae7b8220d73da92d49f0d39292220c58153b74c69c37e39e6ab226a53b2d4ef (by decide +kernel))
  have branchBlock364 : Impossible (0x1000000000000000000000000000004000000200000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock363
      (replay 6 8 10 0x3145a9ad0b518a7963174c2d43e4a146616a315d38351f3eda70ee9f60f9a1b6fce79d33ed1f049c3b4c71d3794fb6fc16a15a2d5d33eda73bd3b (by decide +kernel))
  have branchBlock365 : Impossible (0x1000000000000000000000000000004000000200000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe8f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock362
      branchBlock364
  have branchBlock366 : Impossible (0x1000000000000000000000000000004000000200000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock358
      branchBlock365
  have branchBlock367 : Impossible (0x100000000000000000000000000000c000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 8 16 0x10287c9a91d3436f382853387d1f09983b46e4f8cc645488a663e289a8f0fa9e0fb4cc915149f142e818618eb0819113acdd1032054ec1aae9c2e7da4e3e23a6f3a3e07c4dd1f28998e27643f0d8dcc661152848641f399d1f87d1ea023e5d3222698ef90cc368186e8c51b90fb3e4ad22275a8e1a7276432819b986c0c311535488b32f8a0574cef56c21e4454f1d34668f931a3f46685d131d38142068f919a6344c3a66989da1744c81ab629e47c1dcc53ac3ad118a46acad9d33bdf5 (by decide +kernel))
      (replay 7 7 13 0x7751e9a63ad4723d40a4f8a38452568b56b47c63d3bc8a49f80c0db2d42846a8f931c75a3e06a96a2b5ad47a77ba67d83ec87843e5ab5a21e3e5f547c4544051f2222229d9a606fe19515e710c85ab5b228df9ad8f47d8d688ac8a8f54f80c8cc6b6297d50308a5ad36c40a8f9862031ad87d4f51c53c8fbea99837f0cbce7c4fa88f94711f11151cfa93e9987d94f80ceb6ad5f (by decide +kernel))
  have branchBlock368 : Impossible (0x1000000000000000000000000000004000280000000000801400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      (replay 6 8 10 0x3e20dfc6274424551e3118a4fa8af3883482df157dcb07587593ea2bea0ad9aa4447588890f36c7d49f5149147c4ee9f52453ea4fc2e8a8a38c51da1423824486b4af51c629b63ea3149f8a603 (by decide +kernel))
      (replay 8 10 14 0x28c1293748a85198acd93e7782d437462a8a7d8fa89f52ca4111257c06879b6047a1e6d830477cb566c9f3ac82cfa93b0af18a7c8224af0438af56c21de71df7d54736c56c0629f302bbe3befa9e751c9f051cf90ef05aa52354870809f6579b6242251835e701df189f53e4a1814142948f99043ee2927d5b1452450a1946050b522a5143e43e49f31483450a432c894844a8a10e2264f98b2084047d86e8d52855b8a59b01d6948f951c0a13745684898a9493e3be051df18a3be3149f4553b80cd3 (by decide +kernel))
  have branchBlock369 : Impossible (0x1000000000000000000000000000004000280000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock368
      (replay 7 10 15 0x40681818acd8d5515d308188cc4fb7e939a622912720d1bf41a7d4e9c5243849ddf20d79c9f2d5031d6af81d33cf068ed0b53e4d349cfb0d30f39cb2d4629f61bf3ce85cb50dd18a7586fcfa86ac1a5789f34c79c629cb1cb834fb40c2524ec7c83547c9426d96a315d347c22a28a819a613e3ea4545846d89393f029a65a85084544549f34cad075bce6289096a7d8cd856c3e2d428cc50c522a3ac519aa15e18a518eb3e5d33bd5b (by decide +kernel))
  have branchBlock370 : Impossible (0x1000000000000000000000000000004000080000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock369
      (replay 7 10 10 0x3ea7c55f1f13ed0303143bcfb40d5b66de700d31d643e51a8ef3a3e1f143ef39de7dba61030fab7e22af8827d1f2227587d48a94780cd353d9b1e711534c795069f10d30df9a6778f39bf1f137e779f61f6a7c0681ab62be12922a6a8f90a315e3ad113bc1426a82bc7b14662a3e20611187cd30d53ad3b74db7 (by decide +kernel))
  have branchBlock371 : Impossible (0x1000000000000000000000000000004000002000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e678fcefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 7 6 12 0x47c43c1e4914913ec51ceb20334c13b454a290e3967d5bf13b2223724ee033961bafaa8e8989d8304a172cfa9114cd4f0ef07591122a5688a942314fb028462a8e3bd1534c4a41332b48a942462905149ba2be1a62766e93e62bbe0a1454ef23e81ab61f64cc4cc1de8a9a614228a22a7795a314fb56e1f (by decide +kernel))
      (replay 7 7 12 0x40c889d651a1e07da7640ca322222299b7f0581f5087a263addf28d3b0898519deefa064454785c3967d4089a9a87946ef87c88fab643c86cef9470fa8ed5847c47c888cca06ad8ad9114cd5f15b2c251447c77c8f8eb047c893e46287c9292850356c88b32a383ec8f9113a6a38e98ad87d8ef6ac8f9114cd5f87de7 (by decide +kernel))
  have branchBlock372 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e678fcefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock371
      (replay 7 7 11 0x56ce9843c22aad9a61ba3e48aa06a39028ad91551cef80c484758909a6e58ad91115b4542c28f88788f9d640d292220629d6a6a2aa394612722a72d610af2b61862021ba879b63ad4f1de949114cc3ec5647c90f74c04ed0156d475148a8778f935b029a623e5187d88148791530c56c4554736d614ce1f (by decide +kernel))
  have branchBlock373 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6787cefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock370
      branchBlock372
  have branchBlock374 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cefcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      branchBlock367
      branchBlock373
  have branchBlock375 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccfcffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      branchBlock366
      branchBlock374
  have branchBlock376 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ffbe0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 194
      branchBlock339
      branchBlock375
  have branchBlock377 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8ff9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock317
      branchBlock376
  have branchBlock378 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8fd9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock261
      branchBlock377
  have branchBlock379 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf87d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock164
      branchBlock378
  have branchBlock380 : Impossible (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      branchBlock105
      branchBlock379
  exact branchBlock380

private theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H4_R1.H1 := by
  intro w c0 c348 support c154 c230 c210 c186 c156
  change Goal w
  by_contra avoid
  apply boardClosed w avoid
  constructor
  · intro x hx bit
    have shape : ∀ i : Fin 349, (0x1000000000000000000000000000004000000000000000001400000000000000000000000000000000000001 : ℕ).testBit i.val = true →
        i.val = 0 ∨ i.val = 348 ∨ i.val = 154 ∨ i.val = 230 ∨ i.val = 156 := by decide +kernel
    rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using bit) with eq | eq | eq | eq | eq
    · simpa [show x = 0 from eq] using c0
    · simpa [show x = 348 from eq] using c348
    · simpa [show x = 154 from eq] using c154
    · simpa [show x = 230 from eq] using c230
    · simpa [show x = 156 from eq] using c156
  · intro x hx bit
    have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e0f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 : ℕ).testBit i.val = true →
        i.val = 210 ∨ i.val = 186 ∨
        (0 < i.val ∧ i.val < 348 ∧ (52286 : ℕ).testBit (i.val % 19) = false) := by
      decide +kernel
    rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using bit) with eq | eq | ⟨pos, lt, off⟩
    · simpa [show x = 210 from eq] using c210
    · simpa [show x = 186 from eq] using c186
    · cases h : w x with
      | false => rfl
      | true => exact Bool.noConfusion ((support x pos lt h).symm.trans off)

end OMA.Green14Board52286Case156

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H4_R1.H1 := OMA.Green14Board52286Case156.checked

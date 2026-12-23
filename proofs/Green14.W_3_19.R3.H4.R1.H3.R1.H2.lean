import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H3_R1

-- Credit: @n1stal (PR #175617)
-- This adaptation checks one branch of the original certificate.
/-!
# Physical reflection class 3 on the 349-site board 52286

Each leaf represents a partial coloring. The kernel propagates blue points
from red pairs and red points from nineteen-term progressions. A leaf closes
when a site would need both colors. Independent leaves are checked in parallel
in 512-bit lanes. The nineteen-term forcing circuit splits a row into
lengths ten and nine.

The packed verifier adapts @nijv's merged proof of Green14.W_3_14.R1.H3.R1.H2,
PR 8395. @romius identified this residue board and reported a local verification
in PR 120887. The search tree here was generated independently.
-/

namespace OMA.Green14Packed52286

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
  have := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hhi).mp h)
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
    exact (tile_bit g (m := 1) (x := 0) (by decide) hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hx).mp mask)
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

private def SymMask (m : Nat) := ∀ x, x < 349 → Bit m x → Bit m (348 - x)

private lemma goal_reflect {c : Nat → Bool} (h : Goal (fun x => c (348 - x))) : Goal c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 18
  change a + L * d < 349 at hb
  refine ⟨b, 348 - (a + L * d), d, hd, by change 348 - (a + L * d) + L * d < 349; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 18 := by cases b <;> decide
  have ht' : L - t.val < 19 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : 348 - (a + (L - t.val) * d) = 348 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

private lemma sym_branch (u : Nat) {r b : Nat}
    (hr : SymMask r) (hb : SymMask b)
    (h1 : Impossible (r ||| (1 <<< u), b))
    (h2 : Impossible (r, b ||| (1 <<< u) ||| (1 <<< (348 - u)))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hu1 : c u with
  | true => exact h1 c hn ⟨set_color hs.1 hu1, hs.2⟩
  | false =>
    cases hu2 : c (348 - u) with
    | false => exact h2 c hn ⟨hs.1, set_color (set_color hs.2 hu1) hu2⟩
    | true =>
      let c' := fun x => c (348 - x)
      have hn' : ¬ Goal c' := fun hg => hn (goal_reflect hg)
      have hr' : Fact c' true 0 r := fun x hx hbit => by
        simpa [c'] using hs.1 (348 - x) (by omega) (by simpa [AtBit] using hr x hx (by simpa [AtBit] using hbit))
      have hb' : Fact c' false 0 b := fun x hx hbit => by
        simpa [c'] using hs.2 (348 - x) (by omega) (by simpa [AtBit] using hb x hx (by simpa [AtBit] using hbit))
      exact h1 c' hn' ⟨set_color hr' (by simpa [c'] using hu2), hb'⟩

private lemma sym_of_decide {m : Nat}
    (h : ∀ x : Fin 349, m.testBit x.val = true → m.testBit (348 - x.val) = true) :
    SymMask m := fun x hx hb => h ⟨x, hx⟩ hb




private theorem replay (g rounds height code : ℕ) {s : State}
    (ok : reject g rounds height code s = true) : Impossible s := of_check ok


set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1863 : Impossible (0x1000000000000000000000000400000100000000040000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 172
    (branch 193
    (replay 9 7 15 0x7c43cf0d905be236f01b322e65fca79e71cd10dba2a7861dd15ce0b036c4dc66f98734fba9b05a6e27215f30e628a39872d52106e8b514276a6f01b563326a4c382033ad4753c73d0f8944a13ad732fed58b9987454664d486a52893a534e943c48a7c4509735353917f139112878b9a036dc4e44a2898eb51c1da8a8eb1dea796d2fed588a8769472d66e8af987315a94846a4396508d543c35280ced0e72853904e4ed1ce44a429bc0a3564dd01c8209090dbcea7b7228e20647d397c448693c93e1b2d6db86fd1329ef3b523ce4365adb75cc24227286d131deb0921901c9ea78454f3c9ed4b0e11f1f71132d5733ac51c86cb990da2b39cb5b6e81889890a0651c35464cc51152423ac819ba9db0eef879d4f30e5349d8b98fb94753c0a118a738d51d6a7afe28e28ec3bbe14f16a1aa75a8f01a42d58f988cde73e6d498718740c7941da5acdd6a501b6e03153b485930508c398adba06ef8898b72033ee5a9030c39f73be80cdd485ab4de1d (by decide +kernel))
    (branch 229
    (branch 155
    (replay 8 8 16 0x1125a8699a925148287815f199f739e26d0da0334d391d648849cd30d36a4878d4a063aca10d30fcb261422d4eb5cc4163ad9330e818d485ba2636c1da5098716a81816b1eca13b4eb6ad01064c81abe758898d32061da758b5b9e9c82dc4f8698eb206509dabf98a0db22237e73c12288b0e698e795e0d36aca14e41cf5ac406d6b0e69a1e37e73c7dce7b0e81ab61132bc23339e6dae62846aa1e1da758416638b76fc875f71f706d96a2ddbf73c7e4e78eb61d03016a3d8448dfc364d9da0f662a061366a8628a107713618e26c89354eb64d47 (by decide +kernel))
    (replay 9 9 15 0x9389d9136a43bc3bd5b4e417340420293ba6c9beeaf90589cc3622ae9856d2721b3adab20639e3569386fd390ef1d693bceb9a9e4364ecb98b9ba639ead9ab0664d4a2237290a263ac18e1425b9da9d89c93b0508c54e54f0eb1ab3b5275cde75fc3ac86c48276b563565aa060b57dc6a8ef075c0a6a57f0e7a263ee86ceb1cf40d4f64c37e355930b51cf11998e4edbf64cef03149096ac99b624e7dce78ed1e737e6ac665cf1f749cb53ac2416adf71f96fc6ad209019f747ea78fba336fdcf40d7351c3ee3cedfae6127404405e75ac436c99d3231482d58d596b20b5cc9d82023bc509da3a4404d564e1b79d4f079e0b7355b1ab37e7348c54f06e4b993b6fc5cc9c93b30c17331ced0eb35461a9ef3c3616a14d3a43565cd0d96e50920a1b17318e6a6336e4ed049d734363ce86d4f64c3b4eb0e94ec3cec9a1b0eb27719b726a88a83b4a16ac1429cc364ec86c4e4d4c66dc98702afe29e462b98b983f2b9b7f0d8fb96135302824151efba458ae05436a7b264163eeb983ee808fb9cf815730fba458150da9ec99aaa3a1e0ada221a65ccbf96e9386983a2d5ab66d8455bf1bf0b73bdab44c0a16fce9c3a8185cced22a09b40640ced35aada1e9c8d590f21d40d4f1730a118aad94f1211d622a7490da06bf86ad15086dbf4557f0d51d2ada1e9d8484d50d531c9d849dab113057a72b996a6d8b993b24275835a40673e057c62b4368cc7dc3bc75c666b4d543c20373cef8d5bee222356338750351d87 (by decide +kernel)))
    (branch 181
    (replay 9 8 18 0x5343ad377dc2037dd376fc87473c9390d9cf43db91cf093c16df893839d0143dd357c3ca3ac7943ca739d6808e99737e5bf39e3562b6639d33523a675bbe1cf3b480876b7287a6ec99228f29bf4e42769051fab610ec663e328ab6ef83b477cfca02938df9b943d731ab24373cdf8df9d611386c75be21b93b43b50dbe28784e457c9d93e738eb21eefa6e22231c49d73077c629f73ca86d22abe9c93b39c04d98e3153939c7dd0d9f934c28426c3d87739c9d9d69b8b98d589cc8a4164868ace70e91aa3b4c77c42e6639229aa18e284ed86d5f0509da9da1e1114367490e9aa436738739373b413e2e663a7215b4e4e726e62b72a7b26f38d590190d840d5b0c314640cef80dab4e487477ba61bf43ed58b993764c4ddd310e9221ce5aa722e64dc56d39315b909dc3a2765cdbf0759038751f05b9da9bb52c3874d5f15f15f74df10eb2062063ad8720543ddf15f13b6fd7324330e2be4ec93ae62be61dcd09dabe09d13b2448888acc72843cabe75857e1d15f7c5030af8c54e443a1e55f276758f9a0673bbe45686ccc902bbe076a7629a73c162dc7961b7c429accb9a87ab61de37e6ac56cc740c27c276ad96e2b6639ab3ac0ed6ad5f1ab4ec18e29a80b7e2beada0615f6ac332b9ab64ecb734c5cc3547c8ed57c0ed64c759aa142274f930c5346fd731ab3b486df113a1737355b2765ba1ea78534769422be3326fcd59e58c43b46a457c768769d6ef876b560d31d66aced7c4dd8743b43b4f2be32092221b7949d21b15f6acc54dc16e4e8af8e7193120922b98c343c87521073b269b9aa0d5942909209224822e63bead8b9bce6ae1d2dced0ef15f0eb3bd7304e49093e69a9e13e9b9209371210f218e4dc7787794f9049112113926e24e53c9bc824893e698e756cc56e5b7 (by decide +kernel))
    (branch 157
    (replay 9 7 14 0x73cf3abe2be4dddf06ab5a482dca1e35a5cc6b50f51c4ddab122c3e82d19922ae618a9b88793743e8157f73473c9b84567383a60543c43d3773d4720548241621e4dd9351db70afa1e1ce4dc4844dceb0e91aa87a8ec9bce43e3be82c77c4e5e787ce9840c758c72848c520a1d1dedbc06af8284ed069b26146758e79f740cc54ddab53c80c86c86d01abe13a3b53782c4dce9c3e35221e35676afe1da9bc6618643628439c4847798eaf9da09d3a42fe6e9110f8c3a8ccd557d470ed0ed2441da74863a224ea6ec98618186354fc98e2bcef1370793bceb51c3ac8cd0f15e21d26c9b98e76ae621b53c43e74d0d986bf843afbbbe4161ce3ac284c786d4f004d95e6a8eb51c136a398e50c16ccabe36eb9a2adf877dad0b98bf93990519b9edc8d68e893764c454274e94661ce3acc56e5471cf0e89df26f0fa1b6dc82d0e8879031d63749bc0673cefa8ef883545ba1e3727c519a8e1aa1226e83586e93676832673b7262a72f387e489c3e43efb9279f71b90c347c142638d316e3154f2270f93780c10351ddf1471df39d131cd089c3aef90fc068f83b46ab723157f26f19b561df87c734d4c163270d88f83bf1fa1f49e61ab64de030efa0b2053bebf9376acd4c6643e80d1986a90d9ba12276a72455736fd87 (by decide +kernel))
    (branch 220
    (replay 9 6 14 0x29e81443e4130e18713924efb8e726f0e8a25e726f20890519b9e4de0564d5b1371de18a4dceb20548a9042e66d8eb4dced21d43643b19a0361dab137122c361b64fa6aa1e4dc43abf9ce4361b701a331d34661ab4e49bc0661b0ead887d391d64557310f2c25fc36d0d90da1ea782270ea72b988796110ea72b9882e1d21d86d4f39c18e6a8638eb3b44e8ad9869bb26df86181427498610387cdb21d39c314284ed16a759155cc09d3a448449c819d25a9b61ab24e5a9031373a46b50e9ce618c50875ab30c6d8c54544546ac0ea3c98a908e91ab1221d5113ad871059d630e30e73ab60819da29a484b536c1ce444b51273b4eb09391336c40ce718707b3b461ce73acc514d22229a4e4a1091272454e730dab5fc2d49050ea9e24553c2857f24143aad98616a4368754f186758905229da7e430ceb0314b58742d52136d73090c3a48afc8619213ac1398749096a6db0e07e4e956cc30a12e66d9208a6c6636c6a4889cf57c8cd8706dc66534af94275c0a1f991491519c0a43643722a3330d0f0759863153721b0dfa1b9441d6b98fcb0f1984e8c50c53ad37874e764d47 (by decide +kernel))
    (replay 8 8 16 0x28e222ad9ab4dc8750d886d3928e4ddab21d4368cc86d19a8e4dceb21b794fcae6df8df84e4b086da9e1e544ca7c36df9370909b63bc9154f26ea3be204de056dceb0e7a8ed690e9e726edfae637e86c1112071fc1687d01a1b7c47c50d88749bc163f280e1b6fd9906a9373ce77df10efbe2c3b5aad882d5b2fe0efb262e66a57f86c23e39abfa4e6a6330b51df8c520a3380dbf0e9a33734ef927093ba2484eb1df1f13bee99861d621f47cc380c7e50e8a39d187d0361c3a24848a8c586c1d186dbf82c77d21b9e0c32e61b6905d349c9c87598745522c3e1871930e9482db98743c3b4748c549cdb1cf34c284ef18724275c061df39e41673d012d4904a12224162426a61d22262a06a78809270db1bf39e818df9cf36f019da0f2c3680c73c286033b4d31111da82c874c539e81a9e28e40435464ce7a0331450a9e21b1aa4485b922284ed3ad376ad5f (by decide +kernel)))))))
    (branch 136
    (replay 9 8 17 0x3e280880b961ab2d6938b594f6dcc397f6e43963141ba4882e661cd31ce4898a1229bb5676a7215f26e272c389bafedc8a793772d3305ccc76acf99031d610318e14230ceb69d391371ab39dcb51c4dc5fc74c30df351c07518ae9be273d3969c5fc9c8af9cf4cc39d4726ee5c0a0ed18a9080c7244ed1a739662a729b89c8608779031d6cca8e64434ecc8638509d629e3150351c9cabe0609d6a3921272c38cc8dcb2640c26651cb59820d2628b59429ca6e13a3b4639376dd4580c9043963a899abe28a2be375332442063ace5a8e4ec9b8738eb20618abf875b6eaf8d2cc815b8749b9cb1cf5343155f2d46908096a29e4ec4d9da14d2be5a9ba3c88c67d4ca9042025a8df96b1ce2d472cb5a6e76826eb59a61cb64c77d6b39cc523361e1d14d13357cdd245397445342662063ac99a9eaf876a761015349d8748e74ddcb5fc3a68fc584e5c6734880e1f14d8ce4113b2e6436c9a89915477e451c2fe29f0fb0e4dd3b0d5c3eaf8998b593b1d62be5fc9bb26a3c6672c4ccdf86fe3306eb4ec3a8e1bf3ad5f1d30ed2fe3bca7bce6dcdf8769bf57c9b877d47147272f39bf61d3b11f95f74cef9bf0f99df64d37075937466df8af93974d8714d2be1ba30eefa8e37e74d376dd6b0ef29e4dc8cc5fd199ce4dd4714f26e9d8a39375342071987593b26e40cef18aafb562661479a5e737e28e4cc28e7582d4eb4e499bce1ded5abe09d8c557dab0508e73ac3eed5a06a3afe0ed28ec98c9a6640c2d5394ddcb875a9 (by decide +kernel))
    (branch 124
    (branch 181
    (replay 9 8 16 0x16d12223e245f90482ef8d34ec73905a3e48b326a41d63bc7dcef9cf24148af396eb98759a916e352af8e709d02a942608d496eb9a4ea286addf39e1cf6fcd5bca6a40638eb8cd5f39e61cdcc0a1991d6ad8ef9bf24e2514cc5cd2757c40a74d7329e6986fd9339db93221a639c9f57373c6e5878742e677ce78e730f0ec82e88dc86e61d482f29208f28eb30e3a287a76e682be9d9209cf22920b72b68dc8905b974424f0e90ec82f2ae64823720c53ad738748c532a411b906d8939ce3741128996e48ae63ae1d7449a46e64109dc82e9836c904c31b949cb506d9466286d982332416dc98e10e8dfc823a94275ae6b6a3e3ca16d4d218a898c98c149c66499e693ad738746e4482dcba2060cc55ce1d794d353de74e40698dd24475c3a9c83730e9cd4e490449c3b4eb875737941421871cf0eb721b93066386289394631ca109452087a114c72443b46298243a284eb5cd395b461c3142844e9b930d0f10f7341420a14059931c44c4e98ab98e682844e88092293ae65b8c1079173274609d6a289a61d6a431c6aceb0a6973664d4856e05436dc93b43c18a3ca508df8c107508a488df9430ea720a13b42855b0ed13921d332f2ab64889d2dcd353db7 (by decide +kernel))
    (replay 9 8 16 0x1a92da205482dcba29c8b98cc8769734e55b1209dad5833287d4f3525fdab063a72b989c9a92e66aced0eb24356c69cdf921a0b352f3ae613990cd4b962726a4bfb565ba66a2843ae8a722721b6d389c98709cae6332a7a1e3be36d5f6ac2e6d39d60db5cc48a8fd19ae656d0f17317318a9c88cd731366a59339c46673d731ce75b96a28664c1922abea789661d35ab9a660d4c0a2266a481489ba30ea722261b643e15b3bcc349d730db0db49d875141131d173e1d4e472c618d5b069386a4e8a7243628a744d4c0a50abe28ac39d64823a248a8cc80d22a3f4663155b514d4c0a878744945349a919125186dd13963266a436e73d733be645d13ae1d4e430ead8b9b56272e58cc9d615b15b3ae1d0b99a94e475c66c9a8a739209d135243e43a9661b77c8747e64553c3a26a4eb0e89d69661b5fd336e5470f2c820eb5cc739330c522a43e99abe18ac394f102b7218a738dd51c3223be050ef39ced744372e88e89dab0813aaf84e5a75ccc3a6651c244509da31428eb997f13a2661732fe9998751cc5305454ec3ca618f29d13ce6dd4f2663ac5b4f294f6ac795cd1cd3cadc879c60db735676947044c99c3adcba2134b730ebcab98482dcbca2b64eca389c8768436db9da9db7eb9adac88af920b72482e68905b953c2be5fced0e71d6a394f5b59917f28e0eb15b43e45734a7899ae6fc875934a666ac9a5736a54d (by decide +kernel)))
    (branch 166
    (replay 8 9 16 0x1370a3ae66087593786e0539e03563143e90c3b53786df1043e0b4563ad731bf3ef0db06db905a1f15f2fe28e82c9f5cf5cc49c759cf4de330b5b6e2b65ccbfcfa02dc9b15e768e722644a6f0db56e883e28155f14f39c3e2afc3a1370af93782d21983375f14e5d16649044842d42fe1ce48a6e137322a2873a760d236e69cbf84da8e3c9d6245733b5398741da27280c3ab68dba1f1212410904e70e74dd9321b6fe694e41396dd7313939c9bcb30ebcadc928a41147069ad639c9b947406457e43ce2d637e5aced6dc37e808f39bf3b5395cc405371b73ce4046dcf39de1daaf9199ab39cbf9376e5a9 (by decide +kernel))
    (branch 106
    (replay 7 9 15 0x4dc15b7c45cc9b90f2514ce051d65b410336c1a56b1332064d84d9d6b9875a6f0e8578939ce15e8188193626e75b9630e5b426c44a6ec18488890791cf3745b45ccdd61cc89369da72e89f91e70f39278753910e9229b9f91375b403cc3af28904448793b5d14e44b2f29f94853b02b61ce8f8af8899a639d4f79c9bc3a0af862a9e2d448ab639c9b991875d118736e2762848fa6979c739375b5395adb9 (by decide +kernel))
    (replay 9 9 17 0x2bc998f8a0616e75a6e3e6404284eb5cc26644c759034dcb98908909373ace772cc182fe699732b45cc9b9429d861d6b26e51c2fe8cceb30672c2d6dba7617f4669d96b61c3e23bed59b71d6b5a6f0eb52e88e6973079d1f2270e875a6e39c4dd03664d4840c32673986ad89bb56db88993714f2e66d8cc9d626e40c6193e8e76655b1872e639c39cb99d61378fd0da3364c6ac17326f0eb7ec99cf40dcb51c49c738a39bf4d23a320a061cedbad61bf64c57dab0d49ab8ccadb0e0f8b263e6c3c7e2be39c64d3730f19a8e1820f2adb6e3266fcd48c39058509d6b98e7a063e26a473b26a38af8e71030793ac60ad6dbcd23f322a42dc81e78ac79e1b5fc87c48481b6ea2b7240a5fdf90eb6a47444cc44c50a45484484e71d6dca8e0eb17f34c4850f12139db91a719951cc1a0602861d484484e76e5b74ed611371cb1f377d0185fddf35626cdd26eb69208ad8ad8d4a022be1e49d9de2da6a418a51da91e4eb5cc1d46283496a15e26c628f29083c891056d7326640d452da3ad472762dab5b220d21e424ef2922352758186a396b2da48b2218a909ce1821ce48a6f0eb723e21de64cf99331371cee5983373028c19b99040ef7c57326e13740c64ce790339dcb17326ec186195b0ef36c9b88cd5b1cf3beb5849df33263e673d0372ce76e61d1a739660c60cdd119ad65cce59b9306878c186dce79df2fe6fcc8c3adc9ce18a15e448e59a71a7396c99369b9d60ef3043722ff208bfb7eb9873b227587789b08f9822456b3753b74539 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1894 : Impossible (0x1000000000000000000000000000000100000000040000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67c7ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 220
    (branch 258
    (branch 166
    (branch 191
    (replay 8 7 14 0x1bf3564820c343c564889f64dd3b74e1f061a1e4dc998618fb222e98939130639de998769d609d933354db0809b63acc343c9bb27158999189e53f237e79c9ba761d63ee43cf3a76ac8745273564ec3a2af9219f6999b63ca46290de739c3bc6293713313a3143a9f60c549c759ce88b262021ce4ecc522a44464e1f74d4f0c72660ea7586d91174422ae9a763563a27e5d324348a099c564ed818c5e769c2264edd107690122ac9ab21da305116fd7306292779ce783b4eb18a1d61f676a4ed584549393b39c266809b60ed1393157309c91153ce726e75b260ed1d69b8fb0695ccc11ab17326e39d937e46ac6fc43edf9cec9bcaa38ac89d9373b48883ec9d9da445bf15f0eb4dc73a8e15b7441273ec1b719a1ead91891307d8e749c3b46d8e743d5b53de73f226e39c49cfb09b9da26e609d67e547665cb (by decide +kernel))
    (branch 185
    (replay 9 9 21 0x266af844a3e6fc9bbce39e6fdf71bf79495d3e9f71cf015e448c195cf392b9e743e330a7a6637e87bef3eb4e29e10f64c6391234e73cd598a1da314449829bba23560e70c31d6c0a3e1ab39c3bca7a6607691131c75abe28a73a3ec9bce15f7441cf744ed0ed18a18a9c91539e72ce76ad370ed2224ec43c8f922486f287dd1f846269a3e462878e726e0af1e41e4c13bced4e48ac9161f794fc831d3926623e272638ef3acfca2226e7e487ab2c98aca2a23e4dc9981a60ea75a3e4dc8cd3306a8ef8cd0f79e2b605a782c4cc64ce7133272605a71590c54e4c0a6e455d30f993b13b3b4738768c53ac911ab37ef29150c327613b1e4ef04e49dc66879ce0ad22616a3149f4ed24460a726d82445a89b9da0fa3b4c101dc4504539e739221a4c54e4eb06fe3f90c43c6d8c5131a693acc187de51450f91ce9dbf21da21e274c31b62d42727598aacb26a383b473a1f8c423f437338a3a26488628ed1121a4c187439c758db0db0c551d138cc1473064337e0ef26e76c5637e1863054714736e1f7940d518a639b65144dceb0d543c8aab23563bc0db1ab15b4e8f86a8c34dc1aa0f676c5687856d0f0879869b857c739d136c28a6d9a70739da445bf06911228a82c9b922879868fc661da8ab0226e1114dcc31d31116fd3b1370628c1062a8e48a728988894714726e769d623e4853b74457c3b5370eb09d1823a23ac9130d1f43e43edf89ca8e37e1d251c51dbf87d3b79415f36c7953b0af182244c33a545645b7 (by decide +kernel))
    (branch 167
    (replay 9 10 19 0x1ab1f71a71e737e899f70769829b9811474560b66473c1869b93393786de7114ba2fb84ae4ddab7dce589391f2662b2445d12414862437de313ec914e891fc6223f8c55943c86d2b8e5cc67384f843d5913372cd518644473a6e0fb1ce4dc182445d12be4dc7398a3ee5650f56c34c738888e74dd010eb18e332878768e915f1d136d0134c744e747e4f79c2721d28aab218288887887bee21e1de7d88f9a6f38e701ec6198e888e74dd016fe0b1f91f7222182284db74490c6fd21c7e86c8a4fcc9e5650f0ed0c513b304ef1d6142304749869b91889bc86486f29f921b93ce751d931ab15b1376ac43c0b71b6445f356c8a9473ec43c8a8619d69bc163563566046ac8aab3058d581dae89376ae0b06dbe61d12849b9da1822840a17cd5b0d6489f2f3ad669b3210f26e41621e51c9bc86fbc6209d9477dd0eba23a314a1b93c3b4888e89e71110792bc75bee6d9131de1a61b6444eb47c51422a665ab27676a1b13b0c7050b320eb284274d33e4b70c0b326aad604e95f7dd9936d5b09d9da13b2855b5650f0284d327c1d6ac9aa30c31c61a229bc56c9b6e21d10ebeee5c829151493498187dd3 (by decide +kernel))
    (replay 9 10 21 0x1158eb0a2c3ee98938c99d624ee986091892274d0f5ac64c57c40449d1164dbf0fb2be2573ee7e487de557c24e779f93ca7db26d386fcfb0fc95969c3e46da4eafba60664ed49c639b618e778cc8cc8ef5ac619d611357c49c9d9de47c57c9d83e5271d63bc7dc1d6fb9d34670fa3e484889862263ee758ef5ad811f71deac83ac7ca4ef29a61f749c49cef02be7cc561f30f8769f70550f24f9aa43edfa4e028d2736c79051a4e449dec089c82be1f57c49c9d9def29f6db874424ee89592d4db1d31e516ac99861e506d942445d164c794c33ac21f794fc95949c4ec619113acfb51c7dce99279cf21f1d38adf7122a3387dbf64c1f67dcf29d136c9d95921b24587c3ae335adb703b6337448ccf921f3f2cc83b50105a922332508c53acfc90fbcac9a8e87ab61da302564d50768dfbca9c9823a43a2608e94453715f26e37e39c4de0b1d387cfba1e10f1f6938508c14554707698248488b6e37e1373b5d108787d90f36c73873a26e8a021d2888272578eb16a738ef09c9ce6190f1391d643c61a6eac81b630ceb74430d370db43c3b4744fc95a2025647593730c7e4b539d4764df1 (by decide +kernel)))))
    (replay 9 10 18 0x1a94cc664bfa4e1370c8c62444b593b1911f6a39a949c24ec997309393764c7598626e3ec1e4eb51c5cc88ad646224e4de1f19126e75a76dba8a2b61738c49db6e32615e4eca39f661ca78dbae70e826718ae62e6a393b644584bfb5217323e49cfb8bf8fb51c9dc621f628e9053b87de526e9c9821820d4a42ac9428a8ad8ad89393b1271d64ed1f1deb9bca202302ad8c093b3bc5cc8c58130e93d1f80c79426cef53cd48604778c14e5611730b9c5687c2570ef5ce2b79d9357c6ac878df9ab57d2727615f21e2e639c87936ad8ef0c158423cb5a9e9c8df89d95f44c3566fd733bca7b520ef4e44fa4d8479821824e836d7321e488759423527e4e764c2b65ce1f665470d4a0351cad86ac60a261813ec7390f12721f01ab610f56c21e3dae657c2753b3bc30cb99ab28e21e87450ad6a7bcedba8a7c82229390f12721e8f898e0b39c73c39d1f21e75840677b0e1dedb8c39b743c34e6fcdba1e10f266c38c39cf49c43c93b6e77ae635273a8ab5837e18a1822445b95a8f8e74e495d198dbbee18f0fa1ead8d48448f96dc1f643c73ab62b60b71cf0fb6e0c143edbb7eb9a727789c8698739d687db70d3c62878ef5853b17317336e8f93922aac81deb9b320eb47c244ef32224e37e7383489130673cfb0af13687847c9139e3144d9d6ada725841a46a449c77a727d9820f230450a2aa3828e60d39304272ac9129b8b998302dc739d69dac20fa3acb08b0a2aa389c9155657f74457c9b89dafe6043029c8485b74ec3acc193b396bfac2564d5 (by decide +kernel)))
    (replay 9 10 19 0xfc8d59832413f24830fb7e0b9ba227651c4e4879ab30e2765cc8f94f79d6b80cf99f44e53e9aa1df2ff208a45cd79cf890fb7ea6bca04dcc161ccc85cc3053751d9340407959344d5f276222b58af93b26e75982db8d4864c792314ec26ef2ad6db824e2bdb78cd0fa8e90880ab2079c8cdb71277de312762023acb98fb51c40d37794c14e48a84055f2d66ac9c851c7792729e4ec53c7597347d396fc515f93e44e45648a8e599319387d39242df9ce22622675830573206454182b9a1b1d60c149c75b969c9f622a30e40cc998244c3042dca13ad371ce1473ec23e43e77bce11f1f13be1f6dd7326e3cebf851cfb1ce1829b97f19308f98e3bc9b8eb43edbae6df890834dbf1ce9cb0e9d81ce7593b5846fd3960c1211f6a38e730e20361da91bf3cedb864cdb920b5260a6ea28e78dfae630e1d649d731bf3eddf1ce1cf10361e0327615a40644a4e0c151c2453b266f89de24e3ac73a3e11123e608eb4dd395ac61c61d4526e1ce61d3922aacba2095c95de764c6452719151c51d7f3ec062a668091513324e455133e43151157c314226c8869cdba3e5fc4cc90a8ed59f13b57303c98a9bba22b657cb993713751c6dca39ce39a4cc1ce3a2759dab996b09394f34c1da9c84cc9b91f5ae417443ee9c92139d9379c1373ac790bfa4e51c485730628a794280a6e7688a8ef8ad49c49c913e456447ca7915404454910ed0a38f262a4273b562d65fc2e6db85fcfb09c9829b8e764e1f6fde507da0274ce889b8769595fc3ec3b537405bf1bf2fe73bf2a68322f38c9a6e9c85ade75b4fc87d84893b121272d3ae65fc1e5370e6b6e2be405ab37e3ee1d114f4dc739da0fb26e39d4f405e71f71ce3ec3ee9dae62729b8d587452179d4f075927304489ab26eb5b6e6fd930911f709da6e3ede712139cdfb26bfbca2691cebfbf2a68488fb0bfa422428089c922c9864cc3ba23f239c3b4c38e71e521455593561d (by decide +kernel)))
    (branch 232
    (branch 270
    (branch 118
    (branch 155
    (replay 8 8 15 0xeb5ac9d88929a30e53449c3262dddf37e81b0637e73cc3861d0314f3ad9351c6fc3f281b963cec19931731f9111142e5a062e6c985cca112275b56bf822427c793744ecc18909832bca113b0db60c534734b9a0360c9d9a648813c57848986509d6dbab22063265789984d9a622260ad60d380c5adf31bf40c40c57b26ac8b98224af19326d4704789b47d6b3ac07944473c0a29e8161b1d67ccdf864c998eb47c1a426c7912288ad613379c4cdf30c32d6db84ce5973cdf8349d6b9a9a1b637e758e7a0644428ee79cee582bddf1f312779c4cdbf5cd834e44ec758c101e5932065b94d182454534eb285a9 (by decide +kernel))
    (replay 9 8 17 0x47cd485654d5fc6a44d93b1ce15e352664ef4cc5fcdf91f1992d6e7839ce7a3e4d9d6a381d6a3ad6db8a2836e73cdf9df7c5470df9cf51c60db747d59077a8e28e8fb528187c502a8e1cf51dcb30616b1dedb97f4ec1ab87c6adcf5ada91cf1113bcbf851dcf2fee58bf9cf60c444815473962fe9dbbeaca4e06db9a29a99be209b64c7585aa4e73c36c7d84d9d6a383bd4d4ce051330999de814f3902afe77ce78e751dcb06e9829d840c75a8e4ccf9822293b2651c0ef244dd4cc24ec99337c5df22b29e1baa3b6e28e19949c998374739223ad1f28ef8b9e11149ca783149d9ba2dc64ce70c513675a3ef3ad61333bc1d6b5a3e2d6136759ce16a1e4488ef3961de26c578bf9d660a8e23e5fca3826cc715e778e74edbf1df17f29ef39bf12723edb849d01cb2665cf60d39088c0a4ccdf87c8df9cb4e4e702453337e9cae6222272818e70f92054e415e24475a72a6ae672d470f904d8d31ce11f6dd736fd394ec3e40ef4ec12277a4edf849ce779ce787389147d395ad9104e4d48efa4f028d49d6b9836d932da6a5f135616d352f8a061029f151c8fb521de1de938ad9ce1cf7c50303057382cf98818c18cc13e6e8db80c3e6939a90dd80c910e726d1f4e56b2570ef0eb47e033be2e656c40c40d9351df117f1271934848a847c77c0681a8ed5ab20af1cf09b8152722216d7c50351c3569393910351d5972c40677da906ae0347cefab23be49c2e66a4dd0dd2d701a3e9cb061f12e677d590dfae6d481b6b9b9e1bf49ddf1df36e73d0309132273a7216b6a439c39d6b4e41a64dab28f97f4ed87 (by decide +kernel)))
    (replay 9 10 18 0x1ba26d2757cc18998efa8e06906da264889b69d5b27660c750a3899abe28e61d3b3064898a9c89d9331d626c2662d4a3ae68882b702b0e24e3ac998ada221223ac2444db0e8fad609161d3b11f2e613b56cb9c0a2b6db8b69273be2d6c3ba6af88891f60e2922a7c8af96b30e0e6a724887931426e3569381a5392068fae651c28ec38618b5206d581f62d5275cc2066da8ec9abe60d0110110128e47c5aa727c8a38c19871872d50120605a973664c1be29c912075be2c3a2aac836c6a475ad69c9590ef1ba315110db30610d98626d6d29e3ad6b21f0e68b5122ad85aa9e6d8244dd16a53c3547594f30547306f886fca3813a6eab611340d6b29edbbe20a3a42244dd1212d5ab564242242db839ca396a069314c11229cbe2cc8266809376acf88d5c3ed485a864c9993a404dd0998699132d4690db1df29e739a9244c54455f08892164c73488a06137564245116a474ca39059332223e6a3c0a13740436d470db47c23eb586ea2217f8cd15828c866da6616a0e71b66ea020d2629d66a5e711109135447ca39b60911d436cc53ac51c36c1d5110c151c3ec314eb60e050629d62436fc4dcd30c53ac915acdd6dc353208df887d474cc90cb505a8a3983314693ae5973d395cc079445391f2c888f9371115fc2230289b9597c5477e54d (by decide +kernel)))
    (branch 230
    (branch 172
    (replay 8 10 18 0x56cb98b5b6e61c2d64ec9bb6ec0847d5b2e6222bf8ed6ac1997cc0d51a73066e93743d9914f0b58c321e61e3356c51c7694d5cc6048fcdf9ba9bb57058a695b15b4ecc18adc1614d3ac10d96e4ecd320b40c5349d9de3acd556c416276f39a6a78c18eb0af93b21b2dcd556d0f20b063abe4365b8ef56c82cada1e6ead60d53ac2b643c91048b06769ba9bb6ef888a8dbab627249c6aa0b1f23ad731212224667c50f60c2d6db8e5905b0620b60d5b43cbf888a6e26e4ec4dd05b4e72c5fc87947355736641ba3ad05ae656c21eada7610f1f630d5b2e6a3872d5b08f8639de586033964ed8730621e60d05ae676836e77d0f56cb9a9a1123b444d4d306bf8374449aa3b4375114ddab81631 (by decide +kernel))
    (replay 9 10 18 0xd4843e6d821f30c75abe5cd1f29e6fc9bb5616b5cc9bb6ef886fc9b9b721f4663ad1f5aca3869cdb0898eb64d4704890f26e3ec64ceb51c0638eb1de6e986ad834c75ab6316335adb72ff14c0a9c815b2e629e1d6b99376ae0b0c9ab65cc1f62e66ea064dd4717326e34c18a244dd43c608eb206b5b6ef8843c9bb560dd5cc226879aaa3c0a9cc6205ccbf8d302c624041d6a3937147815a90778eb30e3edf11270b526ec99330fb21e4dceb8142e64ddf114781441681882df140a3ad738c54d10f1d64dc49c27ceb10f1d6a69ba48234e61c87db77c4a7a0609ba4edf82e64dcc3c1679df11372e611e27c4dc6621e122c3c061b6f3c52d39a917353c1a9375a721e3529b9d68fad634e15b2e68a66587c8c461df140c4626091f1de64451cc39b710f31c5b8ef09147cdd5ad3b4e4ed02e6af853caf8af94f0af9ba8fbce9c90f30e18349c9d8af8afc3e2be9c89c9d643d5b29edbad720851cd39876ac15f47d3914f2b622a49c75bbe1aa3ad7351d99183087bee87d5b1ba19917314d44c8793b56cdd4e5b78c605057d4d15f10f47d6b905f905cc44c4d8eb47c9d9aaa385cd4d3b449c3550f1d661c2b631d5f0c70d543c75a8e40ad389d90f0ed18ab9bce1da1da69b0e9c85cc1de4890f18a89a7227275b6e0c343c75843c57cc73743b5874e51f5ac4cc6dd0f60e293e429a4dc8fad62021e448b021ba1825ac758a695f0c38ed87c75a7616e2bd5b375397c41f616a75afe37423ea683c8911871f69983c8913ad471456dcf93520db1d6af8af85aa9a698db8dba7608f8ef24431c758d2b993769c36c12262a760ad9363a9a93ad5f3753981511 (by decide +kernel)))
    (replay 7 9 13 0x4e4ac98713b2d651cac9aa11f1ab222c98999b73e460c60c244eb266306878c182c26ed383bc9bc869991f844c910af92275b6ea3b262be51cc189990f14744c758314608b744c75a3eb582dc6093344c1b6998ed3ad376ad39536050f90b58b59da9c83ca223a623e6ad6b1bf3a69d9330899156ac99a8e5ccf981591 (by decide +kernel))))
    (replay 9 12 16 0x15f2e65fc5cd6d814874d5a0579430e1429b8c39ab0186ae031152424dd738140dd1de4548094764c26e51cdd66460c4e49b92164ddf7c47c44dc90bca0b548424e40cb54043ac819014de036ac4dc28e2424ddab795df0efa4e090b56efa8e14724ed59033bc8f93780d870c38698eb6de031cf454454ef93764c6dc8184dc9d9429c8508d54848abca1471aa90844cdd2061da75a6ed5ae70e829ed58779874ecc193782c56c56cb9b561aa2748aa7660c9bc0a12126e86c1aa4552126f0eb56f2849c8ab0e3068790312720630687b3230e2c305b562b621e1ba638d31d6b99830d321e3bc63a7640db71b71ab24e8088a8d3a02909aa306354354eb1993066ea6f01b9a12161c8789cae64dc61cb98d50d59aa9bc0605cd931f140d472fe29a0b551d2126ed5c3af28d585cceb206a792713924e53c9db0e3066ac31d7312722a2426ab0e3066acb99d63ec61c61dbf40d470454354eb1a674c0abf8cc8bf9396ac2e6df86ab56758d59e540d370f98b093782c454b996119920b40d4719956c9b9aaf889c92722a30234ea69f2356584535731215fc80c80d9956c27629ab99d2a39373560543dcd72d59 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1922 : Impossible (0x1000000000000000000000001000000000000000040000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67c7ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 229
    (branch 212
    (replay 8 9 12 0xa394f26e12924e2e649dbf87d4d15f26e3e2a3c3a2be53c4eca3afe4de0514f14f2fe44d4d1114dc5352111311326ea68b99375aca7a054cc24ea6879c93a9abf9374a466c3a679e334827c4484e740ac9a8f1e8485b909991ea4ee6893b227c89d893a9e2029b8af9370dfae657c9ba9e9988997332633639d0351d111cd15f905298342be43d6b29e6fc5cca7a6629a4a5371f33bea38df8b9902abe53d331f33be39d470945ab77cdfa054dd1107684052744494abe2c21da8897f4ec64d47089a333b49488159344537089928a22af9732052524a288a6e9994f79df5 (by decide +kernel))
    (branch 200
    (replay 7 7 12 0x89a4e4dc21e93a8e2664dca3a9a12240437e4dced1375ac2453b19351d1539ce9039afa831c5ba66a6a0274a220fb2263366ad5b0ad6fca39d31bf2b651ce9922122e6a9a39a74c735154ec11eb02e688a8c55cd4d4ccf9 (by decide +kernel))
    (branch 230
    (branch 192
    (replay 9 7 15 0x56c1115cd27044527404b0ba6af83566fd5f49c8345ccaf9e78f5d353c57cad81f2d5abe9987794f53426649c9094d56dbf0dfa020f957d612b653dd361c74c74d150d50d5535331ab1b91f78f5d3404564a6b0e6fc4a47c9871da27661d5958474c6fce99e730e998ed2d64ec36c5ba9a5654f0b72be6fc3e49493b0c52523e453c4da02a68534c91d12267684a4893547cab2c3ab68781d6769291114cde713361c2523ee8f50fa66f38948ac911405275cc13b43e99bce1069f23b480bee41a4cb18906a3182c29aa2c3edf829a4a488c1629a4a61f6fe3d49c6e487d18ab2276202a68afa1f79c2be76a531ea1e1f14830d8a69f13be8c60b1f73be86e0d0a699244494c7a1df49c4851ea6343e1f1291da0d543d3b8cd8756d9b0819ab41a3a5590df9d20b518a21e6ab5611532487cd56fc35643edfa2a74a4ea68af92706db0e1132e67496e3ac61a1e948665270d52221116e60d3142746fd21079cb7564a107448979d613b43cecca5207db566fc3ed06ba693a2a2b25343ad29127454e94ed7f (by decide +kernel))
    (replay 9 8 15 0xbf8bfa761d349cf903ec9bafe1d151d7349c7453b15f26e4ee0d4a427693890a0633687d0f0df94727690afea686394f0eb51c2529d95f28ebf874a6e3365fc1d3436faa029b8404f91d23ad7349d11088a762424453322a1115150130e07ca02afa4e25253429a48a229b8758a28664f90ef3252740416a3154d115325210939de40c244eb445471270dfa029b89d92712787d47102a222770592891ecc70f8efc66cdab61f20c90e951d730c990327462a6e8885350f14d74c534888c951d2153c24e24e3ad37080a4e3ec49d030508c5744eb51c51cf3a76948b990114d3a4818eb44429a4edab17379c49c9d94f64c49c49c87d0366c24e808e964c284629d6a3a42bfb7241a27643e2ff06a4e4de510dfa8e5fe31075b7246287d19ab64668c50f8f91d6b98d58898fb21f43d5b1f71f61d2bfa76127277068d59bf8c443c3a52787d73454357289f14624630fa062b69450f928c668c53766d591f53a64546ad27061c898fb64d333b42fe21e3ed156e414f1d6c98faa4edc9f2a387c87450f07450f44d472fe76a7607d476a261da314ef06da4e3ea66d032761da75afec9a8e94849cf917f13b266cd8c99332063ad477d5111f54622063ed9b56561 (by decide +kernel)))
    (replay 8 8 17 0x444a38a3ae6f885cc3b537266222e99477c61d3ca241795f511510f10f79c93a5246290829a94b0214f28f1ea42bf8e989b8fb0fb1b6b98f2893a023ace751c2befb9bf0dfa4e4ec9b80b528ce72e6938768e72227590fa06a38af93705cd271d64ee3343ea39114cddf66c3a706afe29e266af8b586a91e9f2af93b29a6fd27093a9ac38a690f9274a487d3b39c2fe37e4ec888a69114cd9b30eefc1ac0ada2b2444768e9a9e1da444e987691166d331f51298f474c48479527222bfc0a08799379d7f3b53b102a2a4a2fa88161f0ed66c202e984eced24227653c3b4eb3157f64e3d51d611d30b9c7a835470455734ec24e5b55f4cc5b4815594dc87d068ac93b24f02a8ecd874cdfa2a24244533064ab248a8f5210ef1ce3ad1151c4ec3b488a661118f547585937c5b9 (by decide +kernel)))))
    (branch 204
    (branch 223
    (replay 9 9 16 0x191088be2646311f119322a3e25852774db90948f397f26e9d8c8929222a6c8248adc8ac92914f534d38ac8f89115344553b1014a547094a2a1da4a488b269bc7a2fe2229b8dc851d5b1b95fc1d694a6e37286d2714f26e49d115364114d2d62d6998a691151c56d2914f1295fca39154ec1f34c62b24ec94c06cdab6252bfa4e29a302ac9291274449da6f1ec3e3723722fe939f240a49c45493a8eb0851c9b90da4ed3a222051922b4c897f26e768f394724eb0a764a42764a50f13b252bf93721b04ddf38157f49c0d50c31d650ab6a3874afe1d20af51cbf9429d8a38a3a1e4369397f3251556631734644222a69330ed4dc49c9bba651df10a2b22dc84dc9dba23e466d1109b89bc7ae8a523a64dcbf89bc3e4a2112f89117454d7361d10121d372f88af9372221370d519293a022765346a88994d27664a42445f3056488bee14726eaca0226e4ee1f7cd9b14d14d2523ec88a8e206222578eb57c534ac9292229b8a393710121e2524ec88a6ec9bbf05893887937222c9920a4582c9949166766e1b22b049d5b22aac893a220c766c484fb18122274a9a11544c938326809f71f8aca1e948ac9130fb0449f6f3c7e11551e574ec53436d292221da47e13f2b9924453b4ddf35fdcd14d088a9ae68ef83a8914cc604af95a051274568e68ad245273e5910649295348ab5306887ddf3522765aca39372fe82ce9b9a47a904445913523529b90ea416e60320b9148c41f2445911cd5864586df5 (by decide +kernel))
    (branch 220
    (branch 163
    (replay 8 7 15 0x1213e264430d015ac3e4faabe3ea0c1146b593b3e5732314824667c60d1cd3a67dc3bd732ff02b360efa035ad912fe19230c3bcf95cc8f4b99cd14d182f8b360f95cc8f59b7961f0cdbe274c87de539c322266bfc0a3bf068ef9cf7d481477d9b1730ef2da5090113b64439c2b6f8992579029f5305ab19139a2d6f8b9f0fa2a3ee406f38404f92524442224a63d87d0e8fba1b43f2085848f57326e80d0f920c36cdbcee690fbca1f50b99df1ec3ae990f8e8c3a43a90c5659b8343041da809122224043bd733263d7c41d61f743f20a020ef40474a22e68ac91115966c3263d7c43e43a5116444547590f0e9bcefaac2066cc129a202649de99864a4e3ad7f8147948f56120d43e19220244c7a73df139d93 (by decide +kernel))
    (replay 9 8 19 0x1ab2be2be5ccad8ac91147c94877ce69e51cd81464df157d3316b0f953c734efa763be7354d1cd3e2584a6a6687b4e39e43cc9857ced1291daa69f56ad370e695f7dc7dc56c9d90da662da56d377c5cf20d29a1912daa6906a768a887d3321f3044ec5b43b5915349149c7d476a6e3caf8bbe10f1cea293b15f1de99886cf2a761da4454547c6443b4949111292764461b7353720d3ca088a8a8f93b2662669bb9a088a3e4dc9d8c896d4ce0d77c4ec7347343eddf8353323e4de1b6040944ed1d63ed5f1e587d5b08f92251410157cacca2adc36e69219e51e557c4a286d0fab6e6847a87e4306193a514e756c1ce76a6e0a14dd290511e5304794911e513a73a3eb58e69e53ec091835910f2bee3cb0f93b5b53377c1211de64a76075515110fb56443687dcd0ef8758f49061f795295cd2715f15f47c565372764a45b431d3723eb585b488a4e4dc9d8e69df4a63d80de766c2b22b2325271592229084cc768fb49c8a91e8e74853b1292661822444484898a2b5275344a4808ed2229bbbe137564a6bee0ed5646ac6053318132666dcd534266f290f99b735291e520d18187dcd4ede71218faab2534734b0b2643680d9b1e54ede78157f08a9f55641de39c7c60569c43a815cd5fc48488a9ea691e8bfc3a39c8751e8938e6ab25857f8144847d51122aa7a7627639c5145b54d24528afaa1e39e1868793b0c53ac738ef22a22afaa6e2055351e91e9cf7d41de9b873cef5cc404e787527090890a02c984dc73a1e47d4d12122247c4dd017d43e44447391f5349043e5017d5270f90b71f539cc94554f5add3 (by decide +kernel)))
    (replay 8 9 15 0x10f26e5fc2b2514f920b455731912224a5930c0bbe2fe888644f92228f89b8bf9371f356e0509dab6f881f293ae63be9da1b79d5966dcd241120a4577c27722894c8273c6a4e7a229b906a1f436f3922a0d0e9c8a88849f44c8b0db4ee6bea29a13326e51e051475cc4ec3b537147222b988093357e1d7c4245910a39275fc5fd3706e8fb51c1f2122768d5182448ad5fd4d1471474663370f928a3f43ebfbce9d84a4649114dc64493a8e2223e46447787c91143e1d6b5a3e4dd9b1595fc2dc93893ab24450109dafe94bceaf88749441d448a4f18a2220b64c101222c9ca228e56451d1125225305887c5734b56326f3c1a0c9222c9a0b10f2224edd37c464c64dab0b593b2e61f2242a68a3a22c9ca2f39d386da7735d1 (by decide +kernel))))
    (replay 7 8 10 0x8aa530688097f192a684555f0890d54054d276e8853532ba222b06b36c0b9a0c944494888bead49068cdc7a7d4352bf99153420218abf9913533aa3148ac09188f8c8a13b2847c5732c264443ed59bf0c918aa393b5fe3d455b9 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1942 : Impossible (0x1000000000000000000000000000000000000100040000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799f0f33c1f6787ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 262
    (branch 124
    (replay 9 9 15 0x6ac99a050a17346649d9b74a49c8202efa9a3ce16a24ee6a9a3a8628f21b737e74d4d0bf8bfb9accbce0dfa4ecd97f30e332d3826ce697f665e74cc9d6049a43eee89cb37e6dc44c745332e62263ac7453347de7905a907dcef9d14cc77c73851ddf1df1395cdf7744205406734b9c165fd8179c2260c72b53b80db74a43b436e94b7e1b74a44a4af8afae6fb82be535f756dcd0dba522516ad4714734e3567cd21b36a6bbf0281b939ced17f7354d1b915b73457e031475cc43c745735ad2979d2705b8ed0b74cddf20510db7e28eefc167dc19b5360549c57de70948ed43db77351f8c4911d1049df7120b72efa0326ced01ce489da49ddf5343bf02a761e749c396f3b320b566431c24ef396a13a2d416a93bce73920920bce482488cd920bce4d89c8c1122274c343db977d471ab10f276df8416dfa4e61dcb15f2e62412e693b9680de712774c49c758e58e5bcecc830ceb13a2263ac9396aef83a8b9849cb530e18e49cfb72c913554709d13b0fb1aaa3922dba521270efb5676abe14d49d6b27624157c9d837e93c82b5a5215f36f2885ad5f9051f1cb24177c40b28a417cc5cc2e6938769d61d673a411f6e5bce6dd476a56d (by decide +kernel))
    (branch 148
    (branch 219
    (replay 9 8 18 0xf28c25b41aab686a4793ac3525cc74d13076a6e75abe0d55b47586a9811d6734c356c3b53b34c750d30d33ecd487d91116eb98734753ac551a91d24e83ac55147079c7b2bc1eca33b45b8f26286fce9a2637e26e795ab3a69386d8afa26061cd549cdb2bc15f05527c28a4e6d83c8513150312703aabe769a60750a24e86d8a313a44de539c1cd6650f07d8db6641543c8513a527055057c551ec7911313a28a0615f1aa3c8769811d4289a65b84e83a8aa1d2118bcac09a607b57c39a6fde53ea69a063ca738c2144c356c0fb0638f651850986b9835279428b264e872d7328ce749c5cc1ec3b43c96e3141543c8c38c26a8e71993a20aadc9371ce61ab65782a83d8f20f603dabef29aa3089382a96e30c6289d1450351c30c1e4b71da1453b2b430c938144c31cd49d3706b18a56cc39d60619bf1426a5373aced061a1e39a8986186198e768769d61131da0f66a4eb57cc51b9352113113372ef862ae66a4fb30e3721d64ddab3b55f13722626ed49ce1cd352af8d495f3b51f34c74c748ad8eb3141ec64cd58d58afab6e69b656920b5293a9a1a93a63be6a475a265cd4d11324e093ba2af88c514a4ed3889914a4143c758759273ec24eaf8fb34c57c759189a661b72ef874d5f062abe7588c489abe462569a61130e9a1b44cd31d6af92ba1b72d0f73501ab63521138a5731270e7127241734d330d5b47cb70ed07b31423e5cd270db5b4d50d5a030f6899872dc49c396795b90d5b72ef9a944c8a58739c372879131ab1a939d271270b9a4e73ab661863893ae62e672cd49ce18a1ce93b727d87487496e3a22bee69aa16e2be3d83d8af96e30dcd2416a4c53ad47056cc9b7eef87d50d95b3adcd120bea2be3ea8787d95f3ac56c144ad34c3b5376fe034ec91 (by decide +kernel))
    (replay 9 8 17 0xdf8315ab6e40eb1e4c5744d4876911352b6901864da777c231735f512713711324ea389393369c911a90efa8e14777d6b1df0a36a55f244eb74424e44c4cc1d699abe24ea396b245d139a15f315a9535ab0a3ada2be122a38e895a9385b54d82c53444df50c092275b9a3ead48a38af8ad8d32be4de310e8abe0c757d37905f580dbf66451c73905ba21271cef289d9270b53ac5ccef93b24e48ba27d55f0e89f5173796316fc29a4dc49c9b92214228e4dc913ad5f1273eadfc8205507b1e40db1ce9391326714a1d244c574c35662862c82d48904911f737e1ab285df1ab30e489ce3728086a9b974c3b47d98712710140c5ccd59d65a85cd2730e356818eb39c3325a8905271d6489aaa38356af8f9a8e629f56a56d72c44c758b5a4e9a4604759272dadc824f18ba215f15f2d6e5c82f2b3224146203c98aafcea24e5ac3ac5ad133324dc315330ad49c93dd357c665479a5d1090ce59d357c416af918a8e5fdbf231482b5a4e062ceb14a416042445a848aadb7e9390f0b50ad9862d52751c40488861a8e99adadcbbe13331475877c314eb6ac4cc6650f72c1d71fa45436dfb020e58eb31527c5290426e3a2b9c7f18a4e10118124ee5a4f8a520ba6e6866462ba301857e416a5e7 (by decide +kernel)))
    (replay 9 8 18 0xf8b722d651da94840f2dc9f13528082441f6dfa8ea28db9f10e91422443c8909ceefa9a1ce28435228456a4e0ad4845fc5fcd3405133ea3ac2dc2bc6a4eb1367398a3c86282662fe336ef9a949d81534e90939a615a6d8fb0ad8fb2e67d5df064cdfa6ef89a92e6e59ce03c96e6a4c515a75a7248862850a8a24e0c69c922352462815391f426cd482a93e3c982af853539033693a9a24116aa6b56ef893893b6e61c356efa8e4dc6ac26ed5bbe6a4e772c53427222687927266a685cd2726614261a8eef9a9406f39d235628a0fa9c8796dc1f61e5392d6f3982b6851d0114730418a1d65349102bc790faa3982b6a72e89da16d2be2be48a721cd03a55b2fe48beea68488488c14e43cabe181244a6a021d43041da39cc083d9d64ed5f2442b64d87b1d63c98a18a0b9a9a489d2304304a6a02b6b726a81541d5cd284734f89d10c15b47905aa020f25b49d101734e9081499947274e918a16b1f4c16a511 (by decide +kernel))))
    (branch 250
    (branch 182
    (replay 8 7 15 0x9a5d120509d93328a6dc755cc9ca227c41da3153902442454727676a72dbc5221d51c8156b21d0dfabe1ab57c9993728eef9b74a302a221da445f10ed22314b524a23322be396a3888a662e639673ad6f39371370af93b5cc4de033b43041e5394441da9b8efa3f39d476de6915f13b0fba1f406dbabe4dced1cf3564dc4dc24e76abef398711fc3e0ed57c9bc06dba5235643edf81e782d7335676b6e72ce71f71821421e53907939d111e53e27dcef8fb8e9b6e77e1f21f8fc43ed599b39643e21e94b6e1da4a53780d471cf3ce7c4e58f3bbe2be61c6fc57dcf3963e643ee7bbea38a3a1e4de035ae41057ced4e41e5111019e73b5290142769d61d680c79315478a5b9 (by decide +kernel))
    (replay 9 9 18 0x9ccd30e89cc520cc9cb2e673a73208a69f20d5905a1f79db90358fba1f5cdb96de411a705aca3a431d68093b57dab121abe51c57c73b96486df96b79c73457cb08afc06df8afa76dbc529484ec6fd27088abe3a65cd6b3363369d9a66dc16aaf88190f1ce9d90296b39a93b3205cc756645509983d8b72b6b58ed34cdb89983d8b75acc51e4eb0d51d61136ac75ad63b51506e50dabe1da3bd3313339e9d90d8315375fceb0b71ce28e21e34d6b354a68e686ad3b2dc5ccd53ac8c52088c4a13ac6e4e6a9a76a4ecc89386e52751c61ce7073a4e5b84dc7389bae6939da15b4dc3569b9da698738d31872dc43c699da9d84ddcd30e1274dced3adb722a48a5217351c43a3aca689055f4cca16643b413a2038c42e677a8e99915285994ec1ab1b939a5aced665272030b58eb5cc76a4e6e5470d5abe23ea69b94cc20351c569cf10d920b9a2e699a8e5ac2b4ed3a693b321474a476b6e4553b244f90ed1cb44472c9b8afae6b58445cb14d6ddf1030c8218318b3237e814d587c42b5bf8c5990c109b3b5b7205251905cf4ec1db209f115f8a4914e5d10ed0cca4120556c87490d0fc82f88e5934a4166ddf0875b7482afae66ac6dc8154720537e6ac87502a416dd5f80ced6e46642846083a98a9ca22a2836e3564cc889f177d28c0a2264ec74d031f14cc4edab1d70e879cd59da44629315a9 (by decide +kernel)))
    (branch 232
    (branch 124
    (replay 9 8 16 0x5cd5f28e12ba8f01a77208f38d3bee0519429493b1e769e030ada9a1422454777c4e47cc7cdf73bea3ae63ce51c16a3a8c0c1718828e445e73eead91311128e12728ed5c6244ddf5347dc285df8f4d482e647de717382c3ce94c063024e493bee20b4a49991f13b24e2b5ab28eefc6248abe2313020fbb72d3b9a1d6889735341e42b4b992209b49c26d1f1b923ee9848a265cd4d222af82a87da2a24e88873ced0c10f31eb722520938ed093ae67db9a80e31093ae71eb724886a47504d9733523a8aa4441f6e6888a030b7186b99cf3b45842443b47980cd4c7adc9d6a38ef84ec061424455f03c94730439c7594240626ced454454a68a691523d6e5471731a63bced2453b6dc14d6ac6ad3b77c665731990a6875a2ad5bbea386acb9a9a3525cc8aa8e0d489394777d992853b3b40f29ca22b6c0a0ad35260877d4d1da15a60b322be1829386a527406e5a66069a764ccc10eb2663b46a56b0eb1da9d9428a81471dadb85cced79d6d2223ca7205fd5b666310ed2b423e5fdcd17f3be6acad35274d4d19b2fe7953322a29a57c72cefa8e27656a7230e57c39a5695f49c2e6a695f47c4a439c44c938e70ad3acfb6e547056a52454735474ec15a28415aad9ce9481de6a4ef9cedca8e09b16e3ace73368f86e5df4360dd51cbf8ef80d3b3b5b72461d (by decide +kernel))
    (replay 9 10 18 0x51c8a86dce79ab44c759151131d6454e740415f11351c913740a39f64d9ce2be1cf44c3eceb51c91315390750e6ab61ab44d73244cc81221e424587314245154e53b0898d5a0545430448a3e0f2184488e99ab4ecc54e56b04896d8a4cca8e6a8b596d17f17f23e39e9bb5649c305730739029d616e2b6739363c98a24e5fc7c486cf8a66266d58e7c0a9b8e709b1a966d1f0e724146211f3ae1d73d73244173305b9039c7d87d9d6dcc0a17349c314eb875cf01e45cc7d305b940ab6a8e09bb96758e592224e15a3143e9d681830448a4e1822444d8c53ad1f2050739031a986c6e4e5ae693881893ae61365cd1f3ad01c3ae7ad63568147c451c779f1874462a3c0a3c88c6052453b4e4ed0a31da16d3543747507d136768f2888315ab0c56dc36e49cf39ab23d244c55341bf3b4915b41476dc8ab56407209e78c41d4628ed02be698ed2451307692215f244c53ac44c4626d8619da938899111130d391156ccda4e4de3134c8c4889d6e68cda4347a18a88849c898eb8a491057ccdb6e2663b48893728ed5a2636e758db8488a39422b5ab49e3177c1a710f6dd1315b05fced8cde73ee93869cdb92275c6247a34e5ac3ac93b5718bbecc8444e998a17316a24e3ad476ac18a1ce49c9b8938eb51ca16aced0c5445df5b54d0738eb2440eb56c551130c71df26c51a763ad471b91b94ec913543368794715b39c9b93b0b0ada509da8ac0a0899270a13addf11f2fee688985b9d61332066dca3ada35651ce78e68ed6dceb0cd96b2b527285e50bf91f0753ac93826ced16e23eb585babe3c98ad4873d1305cdcf2be898899da99817f8c444d4777cd51bf35261ce70a38ad6ac8f85fdab23ee69a93b52709ca8e2be18adbae6050a3e93b9a18ad49d648a9a0d50fb3b6410ad8ad97f3b4c3c8273814777d019cf5acd509b8e728e584d4ada73ced2851587529 (by decide +kernel)))
    (replay 9 10 18 0x93bca486075226226488628f2768d50913e4245296dc0ed2d6628f21731d6a6915244e71b714514d49c5ad3979c79e4187c05ac910f2d5c7a62c520ed0ed2446086ac911826aa6e2723544e4f979c4e46fc949e70df8ed4e494c3edb86dca3c7a0e728e5cc9db6f0fbbea686aced04e89156cc327651c0c54e494c3eb9c52b68578e5a4e39c7c89ba524ec2c2608f951c4dcaf94d1df51c7386a8768d54dca68e59cf0eb5629a51c8a520c0629a484a28a69230e81829bc828a415a9381272263acc13b53757ca287c87d937305470484a298276a770eb7edb92081ce5cdbf16d0a6bbe5cd2766d39139057b7e9387d8b9a4ea3857c9b8fb49d4d09382452757c39cb98b98eb3ed474e4f90ad8d58adb36ef9611475cd274a5b78744820910f2769f22da14293a8e0db57c285474a5b780de78c48f5189bf0fa23d43edfa8e2729d88c53b3548c48f451c3b51f37e18a73c3a48a9a4164061e5b727651ca686289139d450dbc7a13331427262c3aa6b525b5f10ad9bf0f95cced19b51c9d83552093b87d990fb2e63e413780d5b2e62b6cda52336a6830d5b03b475986ad8fb80c56c1f63e5cd8cc4a60366cb9a8e29a1aa60a771882841429db6e76857de703b43b51f2455f276db9f23a61f266c4dcc32764451890f8bfc62ccb9aa68e98e9ac20ed1f213a4dd5b6de0339f1eb020f39f2af84849b8eb73c2424dcc18f5476a407915b356619736de3106ade58c5471189736dd3b20313b0a1122af89d850abf018796dce7b363a63148c5cd0e92268c43b47d8eb5cde553545815b9 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1986 : Impossible (0x1000000000000000000000000000004000000000040000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799f1f33c1f6797cdf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 192
    (branch 262
    (branch 98
    (branch 191
    (replay 9 7 15 0x4a48188a9e73ec40c206949113ec4a481986ad8ad9d6064a66778fb0564cc942939b60a116a6d9d611577c2522667c8eb7ccf3a3e61b561861b67d81226aa1e4855b1d66acf38878eb12121e3ae033560ef10f30c43cdb1f63ae2b79d99049c30d0f2664848a8eb26f01b56efb7224223ef3880b5628a7c920a52d68f39d30f28c3c66ac91122a0d52bc698a318e7c8eb6ac41690487de766487d209d321f79ddf6e4355ad4ec3ce09093b8cc40520c56f293777c794c3863a1f79c9bbe6af87c95910287dbceaca76d686b60539e2570c31f63ac95d3321f15830c75abe4ee03665e70a6911904f3bbedcb361730cc96e7dab230e31c90861c5ce2b0fb8fe0b0949d63be80c52905e51294823ac332a7894a7663be6af89491574c3ca416af82243c96e9083ec768db57cc76ac0a148481abe276699199f6db88a93b2521da444948d54858709d92714f0f94ecc757df30a68f966c0d21d8771126a82d49091245429a1f69d9464896e87ab60dc9f63ad5f031c75c57288dcc3e8fd3b11313b1862d5730c724e7d8eb4a41b929acc8cc9f23ad5f0448f915d3b06dabe4ecc31132763ac8c4c34a50f79dcb (by decide +kernel))
    (replay 9 9 19 0xd6887894bbe2762b694b561a628487bcedb84a5e70efb0e0948ee6aa1eadb960aca763964168cd3b815df13b49ef385b8f3ad616e4442dd0f4ed7366c21edb8a7bcec1875875b6e14d1d6dba1e1151157dc45494b6e80ba629e3ac3ac0f2699151d69382dceb22a534c7405ab0938f94a4758dc8c19d68788898323ecd887c4ec3ec998f70583a9d6cc9ab13b0c74cd9b3bc6e4889291f23be18ee5c5260c3ad99405e724121f4670284561b70fb5af9ba60fb07912213cdb1d6d5c162313729059b027cfb19b3066dbe60f9252f9b5ae9bee3be20548319927a2b8a44548880f5292221f63bd591d6e8c1621e3accd8cdbe70fb561f2324815596b58712121e3acc18d58d5be728a4520b1df1df1df25275895c75b3287a4f7de058c46e4648815b93b48889384e8793aca29f249e94840adc9da32434c6d8eb1361b63aca69467c927a5287c6604ea8a7c836d453247453922202761f80cfbcd221f1984e9d694c821012223ad830f91d64e409d30d210910f2274eb4a411260cd51f2034a4e6d96b1d694a1e29f27c6714b6e2528a44ca43e5126521e9161f2051279a63ac04f3b47d847e4f36d270f91b675b3620366ce5a1efb82247587698e43e6982e31064a8a43c1dadca724048893482756b6dd299059912122224e3ad2914d1b93ac94a1ec1bcead84a5ad06aa76445b706aa762064cc6da22cd827cfb1362026d848a224ec2dceb6ad3757c61cb994f26e3ce482e9877d0dbce3ce809376ad5f14d3ce514664485b756ca7890a1e4dd6b09babe2b29d9296b4226af94d2761d33ce81520902a418cdb90a29216e4a6a1e2333b4664878ef32488a76ad93766c6e40ef4ed9b564535112523724a50f60dcf (by decide +kernel)))
    (branch 280
    (branch 191
    (replay 8 9 13 0x3ce22a1f63ad3725179c795df6ac3ef02b723be3ef02874bced683e6ad9151d6cc8759453e4405110ed089354354c90d50f93b48a9d24453b08ac061863ac9bc662058cd05bbe22af98fb9e71f73cf058938c780c3e48a8639f656df30c73ad994a4354618f91d63a42be4dceb0c9127285152053ce24e40a63be6adb32acb7e35a2be73cf28dc93780ddf0f2abe10122a4ec9bab2dfbe635a33237e748ac94d4ddf30648e94ec8884547593780d591e5535df81411f26e23e9d9b91f3534534769d302b32f3b3613b0f92dc4ece956466c74a9a094a4140c4a4eb0b73edf32053caefabe0455037ccc712961c4049d9593361018fc7dbe693b7e3ee664795b71990908cc8d543e0306a9114843550f8cdb981495c8165115f665f356c3e6ad844d5f09d9f65ce3f4a44042e6938b9a1e1f29d8eb4a4e979dcb (by decide +kernel))
    (replay 9 10 17 0x4cadf8af9e72b6e58df98309991f1d643663abe3722b23adbf43672c3ad8343c18e3ac6acef57c252b59cb30687ae6f39028e94dd9903b46aa77029832021d260c80ae6d68df8a6b0625260d270a68f91d68f9151bf101a0b9a482d1f1d6f3a52af823ea2abe276535831392761115149da3e2be4ec75a52455bf19927649c20b43c75abe94876922c166fd1f79cef1292423ac1b6748eb514ef9e71d115f4a4f3ad60ed222af87c8c92225ad45252dfa022055349483acf914d354121454d513b3b42e6b595f4a4a12053241b66a81daafc06ac94d0a10ad3e440a0aaf39126a9029929d8afa5215f7ddcb0814ef928a4582d0d9aa50ad687b322024a447ca1115bbe113018565e786d0f14d14d57c53480dcf43cc960c40adc8808c91013b43b5452221da0db57cd522230e61ab21e51d6af927093bca61a52df831d4524e24e94840cd529a5647952943dcb11160c6fc36c6aabe15f31c6aa0615f3721426aa421212846fcaf95a949a6102b7213e948f92b453490869a522844f9aa87ad719ab629a2225ac534ac929224d51112d64ecc188ab7e74a6edb90293b2051118cc0b73b47cc064460b47c2228fbee11357c9d94d73c2767787c8ef8dca6982cef4cc1df6e5334042be2667793b6651f79c396ac826ced57c0ed514ac9f2f398349c1f74cf348af8768f91929d95929a93bbe2be22a4044fa768999453e480a4edf8df9df0e8abe4ec24eefa9b44c82f98c38afa4e2be5349da1e79436f279289f70af927ab24edf749dbf7cc60c5ac889391274ec90c06050a4eccc66efc0a07698e3ad3b0fbc0a998809028a177c77c57df743660dbf49c8ac3b43b55f7dc4da1b1028d5142af85b8a11369dc063be4eca6b068787c90296a3543b4a147de71991997cc534af88aa7660d15bbe2030d890932a0556447c44c4d98743c93a9a40a9d9118cdcf56c101534c90a6959224d5222222534e94dd9b (by decide +kernel)))
    (replay 7 8 10 0x7ca8a24e8cd3b29a46618327664a4e482456cc8dbc6677cfb16b35a79c905df43d5b0c1a4e3064ee331e713b307199f613b79d0f53c79c77d9b5fc66c66c77d6b1151df2b6488d69df43c8935429a4553b33609130d6b3a537 (by decide +kernel))))
    (branch 258
    (branch 280
    (replay 9 9 16 0x44c618eb4a63356d6b0af813e698899aa3ae3343d5b5344dd8315b276119a3e466adb36a6b7213b57c79cfb877a4eb98af8df9de12720324e4449d9dedcb36ad8b98cd89d91324e6aab68783b488b723a57f72c5cc72c31db956c56dbf00fb82c75b72b9c7e27647e0366c1cb5ccad94d82c6fce5ca2878e58e59d2396dcafe0b0b369991f11f266bf85fcadb7e2b64ae99b9687bee2c25fc8f95b04eca7a426990fa1e13a75843edcc062fe13b5fdbf8fcc73b46ac29e698c71df3ee8784a4638ea75ab6a6b6e2d660c57cc1bee0a2ad64ed7387c57c2befba0387d5b03b4ef5cca7880cfbabe4066986a9f643d5b72c3b487cef18337425243c3555f7dc3b4b5c3eadba21da47c1b93b5f757c22a3ae1f3bc6e880e1f1211463ac8f87694d14d2dd0f1b957df720377d5b66c5343547683b49d8eb186878fb17314d3ee1f336f3b72bf8ad82b257c3253b3a57f3b5bf49c3a5376642d4648c18cdc067c86de1f3a25fc9b8744ed1aa9d9cb4e43245cc8fdf33e45ccd553429a6fcad97f15b4ddf339637e4ec9b9cb80d5911f9f76e4dfa020f911324e43e336fba0b4ccc957c82d3b0f910f24e3369999229e88b06b08af8e58fbb36999059331ab3b48787dd018dd3b59b4ec276cd84eced43d830f91d63ee998c19151ba66d3b29a2664eca6c16b986491118382d3714d22229a99836d5f276768ac94d1bf4ed150769bf1bf4ed1572d7f3a5ad (by decide +kernel))
    (replay 8 9 15 0x35a6ac47c759ad0b58fb27c244b715929a13e8898e18e6d8eb6ad0113335ab08444d58db40475a6e0a69b6cc83bdab56435a998fb1ad26e75a522764cc7da22bf86b4515b714587cf904ed5b26edb85197f1612fec384ed5b13b5fcc71992dc6482dd5b4de1f4a460c7c93b13b26e75914b5a2b61f28f90f9df2fe7d8ef1012fe758ad875afe18e77a764ddab564535119a5d114f1ab4ec61ceb0b58db1d611543c6dba61f618e6d8eb6ad734049b8276c39b609dbced68d52227d89d9ab3b43b43b5ab3ad7f088b9624260c9bb6e5fc16e069274c35347c8f29833b45cc8995b29e22a778998ef0ed56cc706d8c716e358b994f1dc2ba1e2263ac618d52223b57f72c2fea68ed66428a4ddb70adbee87922a410f95149bba630e4828fde71dabfb5b0fcd23ce29a778af93b584ad93773db9 (by decide +kernel)))
    (replay 7 9 14 0x21f056d0126e18aa6b563063ac3562b64dd2930662ad6db879c2b6a69376dd2987dd147a3366fc2be4edd112093b2d6dc99b79c1da4dc90532c36af88aa76df82753b1594dd8302e6d5abe47aad84edd130666e410eb2b256d3780c49cb097f049c3acc357cc196b8cd5b26e995e74a5b70d59e75cc37e356afb6e79c79d0f56c6ad7f72e31 (by decide +kernel))))
    (branch 232
    (branch 176
    (replay 7 8 10 0xa391179c75c3a1d6fa87d8eb8143263ea27651ceb6de059a41aa2529c8948d549e1d0ed39702c622b228a51c999838a425247c9dbce12964c9d8949d702afe26687e6909c91f1aaaf911064b263729c836c354eb2e6a391149c1f38fc19293beedc91160e058c5ad (by decide +kernel))
    (branch 308
    (branch 172
    (replay 9 9 18 0x2225cd9b3065fd2172cd6836c87ab615b87ddf2fe74c35428e404449aa5fe0d6fc2515ce1f21f2fe13b5fd830ef1f643c7c8eb5cc69cc18444809d623e4ecf966c4dd7f80e0d79c0462cdab618a75c060d53ec8791319b3bc0eaad8c53ae330fb1d6bfc1a508354fb1d68084483bcbf9a613e244578ef2fe7d8489d66282fe74d4d284889ba16e34c75a030fb56cc8d68336252bf901835bf416cc9198808afb3661e1f06e91149c14d284449aa32475a522b680c57cc3c3e0b7484eb3157f1cb1016660b6ad0306ac2b6af96b2e70fb32fa8c18404d30a29f23ac7683143b50f56c40c87c062063b57301d49d0ab019d694942cc84dcd303b475ab6224d543c2b6b59f319c1a2be19233257cc193b375730ed4dc32460c9d9ba9088082d66e4ef2855b15b276448c91733067684ec76b3215f0c74ed9956c3b5833e430c57d7327660cdd43c2764167dd0fc0718a330ef5cc9b8888ed0ed4ed7f1ab2d6a7840464ab63b46e84ed5b3e50f0a69aa276648ed1ba909a60dd2228086e8ef09d8ea60d7f04e918a3324445118a336647556c16b2e66ace5c62cca9e2e67694275c0a0c5123199838a5b70698c1a1e5fc77caf97f4ec1924ec4eceb57c664fb1871830c980db743c0d343cc1b6ebfb7302837475844c7d9aa93a0229e4ecc91222fe36f019df14d3eb0f8efc162fe18653c3e53b0ef8361f1df0c31df3ec77d3b5fc34c618698c35fc3be7d97f1ba9dc3f028354ef1291f61f69db330581e44888a1d4eb57ca16ad15 (by decide +kernel))
    (replay 9 8 17 0xf2c0a43e4de0307d90f80c66c778eb5cd470f3c663370597f5343548087d1010d686d90f6de0541aad899a6e5fc3e98235a3ecbf93b1cb4cc0a6b6e66cfb56c1aa7dafe1a680a4e4886de0506181161f4edb79042766a84edb78157f454276db9470b7404c18276618b76dd5b05098e3065b8e5a8ebf9d6af918860c77d15834fabe6101534314eb8a43bc6a8ed0ed1de5fdcb1d61543b5010648ed285158152102e64ec50bcf069da3543b60506de053cf0f8878b58fb2033ae0d7dc79cf99069b943d7f02b67da8e6a84845187b136a39de045244ed0a38bf96e27c5508a75ae69481d494ae68886a9010610ea7c8fb8dc93b1373adb71f716b26e2d64dceb6dd7309393b36c4dc5a9d6bf81d6a3c0a16e3ac6d9f56ac40a6acdb5fc3ec244eb5cc9b87cd5b06dc0abf8bf9028ad8fb906036dc36e77875afef3a770f91891e9f505184f3ac3acdb5fc47af397f1de3ec75ae69dc160819aaa393b20320b16b7cc40e0305791f3546dc668993b6dc36e3a9d6276276db8eb5cc2d4818fb10351c6d87da4e3ce1f53b1d6bf85fd330eb49d0183529047de724e6dd6b13324e89890863a661a631d2781449c75a520ea0db4cd294051157d99 (by decide +kernel)))
    (replay 9 11 15 0x102a7228e60c4ddab564815111e71d612774c8886d8949d6a3b261221b628a51cfb09130e05060a061f2939218742dc2dcdb3adab21d3ea3ad831270eb51c484514db1293adab306565ad24112912979e1d0939920c149d2912919299851c999aa898eb13726643c758948eb31cdb14518e18e93848a6688c0a482fab328083252106d8eb6e5391ad1732770289dbce36ec188087d88aa76202284eb815ab5643ecac84cc4f9f621e6da2618635679c998a11ab3063596e75a521b63966e5130fb26694a22bf814d1aa4455f15f47ca7937396f3cfa2d636cd5887a261b64a4eb0eb1e52be43ab5862a8e9ca4f2092c92cc0612766c8883560322228966d2795df70d31113ac48475a263266fd2798c53c36cc71f61a69086aa1e222758484d30a39f6878889d6fb8af8afa5247ea3856d6b0fb57c66c51a8e2d6f3c662be51c2be8794766df749d730619131d64455f193356a6afe2261da93893ae624ebfb97028076afe8fc0a14723e7c8eb11f17f17f3eedcc0a6d9ab4053905fd019112761bab9880b57288dc97f45605565ad0a117f1591aa3e60d09dab21da0ed5cc2fea68ed6ad5949ca11211134cc1a6af8638ef5cd274460566631 (by decide +kernel))))
    (replay 9 12 18 0x2e67c893973324325212221f22c29f4c915f26e2bedba22fa9059371376ac6ac22a325bf4ece5874b062b615b34d114a49bb6e1922d43b409b56c6ea4e3acd528443c7582b6638eb6dd3b05a8f39a69c9150a116a75b5635a72c18ad6b562fe192ad8fb4ed275846dc4dd274460556418e3ad7f15f3068f9730a10a131437e8a9aa325591cb15f56c57c79d735ad2905a9da3a40759aaac85aa529c9423243b4748948948ed15f3545665156cbf94232527814814758c1c161a628a7d5031d6db8779032663ace78699b71d68f88198349d9b0a798314f40c7598e18e7dafe14f306638639de40c1a67c83a9de938949d6b98b99d288c1a093849c75c7a3ce90475beaa38dba76b08186336df9ab3b55f28e02bef3c664dcc1c7aad931a0326ecda521376fd4f1271bf3369dac2093b6f0e91484dc49c75abedb94d875ab19b09dc3adb8bf94d49de71ab28e4eca699b19b72e05486317943047c94d02bf0eb6ef289c9010a156e050b9a0264864cd5a023e65ce0553521103139081c063adb720507d1e74cc1e58c6056ad3923111f05098632477a7644e036dcc13ea13b28e60db73eae79da1189ad79ce9c061189ad79e034e48c40c551e417d5cf2310fa9e551d0109d98336c6b4665f551cc549c0c31f63ac6d93a1d636c3ac77b0662a4e1923b4324c54edb73e561048818e899f21924ddf51d4c54454508a9f558408aa4211514d1aa80a430eb5613b1d70e84859b49de7794192d68d6a020698eb6ac8892ba630a18cd5b66c5cdcb35a21e5fd995341923b45fc1541550f56cd5202908508d55851581631565b9 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2034 : Impossible (0x1000000000000000000000000000004000000001000010040000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797cdf47d9e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 191
    (branch 116
    (replay 8 7 16 0x80857dab101b329d9733b45ac9d906b8229a4edf94542263ac9d96a16a29a758a6a768f8a693b13b47c9d1ab2767682d65cdf93245cce993a3f29da2ad68df8a68df9e787df901dad59cf22a47e333e674dc11bf7e47e5e783410f44c3b44f94d49cdb0db0a6a4e1132d51f2766e8dfa2a5b85a85352714d47c9d9ba0c3a3e2266fce9a4ea693b454c314d203101c9f06844c6fd275361f0dd22a3b53b7ccd31d702b36226127276df9c10f913e3245acb7186db85cc2dd6b32474c9d6b5151731d63322e63ac454c36dd3b0c96b51f774080ccb18bf224e13b24e5a836d273251503a69d9bf4563134c276648639da115324356899da5783b5132765b8325150cdc6680ced34d0f09d3ae050b51f9276648df93b06835a536317e437e5363109d3ae05102b8227643cdb9877e47e43b63f2e6f3c1a08893b2d47d1222763ac325872743b4648649862abba8f88089d8a5cb (by decide +kernel))
    (branch 136
    (replay 6 6 9 0x30ced23e3f20f913e31dab1d6af86b5f941ae5a0215f276d5824e489b616e81b9630c26e489f613a35a488276f98f96ac6ac4f8af72c7534cc5 (by decide +kernel))
    (branch 91
    (replay 9 7 16 0x1de3ac751270f2bbe70477a767686489d90f1d613b1da619031d6d5889864a063ac3246ea1ef3ad6db80c31d702918ac2cc9da0e0ad62d702864bf2cca9adf8b08ad97353441624e24e698eb7cd5b10179c8a8b0c06b5880a762e629ab58a69154ecc56b43e4508619031d662847c3250356cb0b7e05cc89c1ad59373e5c111513b2c262b5a0d6992ad8eb0c937418ed59031d6628325bf35a8aad621e3ac325036dddd0768206768dd4167cdc121f7e54d6fc2e639e1dad58d591f5cd4d36c53439e585ab14d6fddf13b24eb98535272762bc9bbe67d86b54d21f093c66adbbe2762768793780c0ed37ea6a4e4ec5351f26ef99861ad5344ec5363123180d0fbe66981d57318673c14d2847518ad589c8b9a9adf9373ae050ed1031d66291ea1f584314508eb4ec0b09f63ae2b43f02a9af3b3643e7e49660d20b1036dc66df30c9202314315e56ae310df88c4202dfc7e87e597cc284dbbba202f3c1a19235636c24e5a90f30c87c66c9dc6680cd33b42025a9d70283ec8998e2bc834eea066acc54e40509da1863ac7d98a1a664c630285abf2b086acdfa4e05cd4d6ac6fdf3834fc9dd40c6fc585f9231417029dd118c0a40614d8c633834585f93ba61a1e1b67741b65086498687b6e46214d36c5360d40c14d36d0311896a30d0f8cde747c35a808c58a5cb (by decide +kernel))
    (branch 97
    (replay 7 8 14 0xe9874d871d3466db919bce15f8cce9c2e73d1f1ab3e641a7e5d31d33f264a4e0d59ad36f32c2e16a1ba2025aa6939e448a114d1421ab3b48a9bae08b5847de73e65a86eb8236e47ca17747447ccc38578eb6ddcb0795ab7448fbba36e40472d1f43ef398b068a68b51bf35a16a276e89da1d331c6990f454c914d28483443e8ccaf13e14d34c758eae898b02a7218a3966fdad8a45344ec3827ccdd66c75a3e31537 (by decide +kernel))
    (replay 9 7 18 0x62a761f23b475a9a2763246282d4f918aa684f9dad5836d991923322065ccaf10298eaf9da1029f913b31ced192cca9adf8768db07b4eca68769150698db2e6fca9a648698eb27636cc56b424e6d8478639421da4f9f624e37418e4789393e76a061b61b676836d270fc893c0a24f06bbe1275345360d70449df313e6e9373ec37424edf8a6bce76a0657831ca113a2bc16a9393e75849cdb0c73ec1da7d95e3ce29a7693b40c0f6638af3acc50ed0eb6fc9d90f9f923143f02a9a40a2770683e5f387d019f96b4534536051198dfbe6a6c1a1bf40af99d387dc134d9b09d83b6056fca696108a9f6d699224e61c24e6d95e15f31c6ac9f18a24e3a68a8c52bcfb1271ad3a69d9a617327c5cc5cdab57c629d617336c3325aa7634c75857d7320d43ee995e879b726e7cbba0c73b431cef0ed15f24e6d89386dbcecda060b536c2e67685a97336c093b7ef985360d79cfc9dacda0657829a7799208f31ced01ecef2066486d86fcee9e7834fca067695e8782763d98e076a4e8193e09d9274629c9da2720ef24f02ac26495e18e629f63f21d314d82e3121f1db018a6918b7e37e7747693e1dacdc670286491fa033b49161f2593f21db18a9a14d41624e4ec49c9d9f6f99f966c356769f961e33834d30b50c715f2bced0939da4f9d611331c0ef61c939b65784ec5098e18e628c392720d79cfc83d8db24ef98d598a579f607b1b67e444c6dbce5a874cf3c1a7e4332ee906bce7e4fb2bd0f04796a0ef24e5a93e0c65789d18a758e0a310508c529a5858777421f9660d7ccfc8fc90fc1af39a67c840411e775613b4d69a61f26b4c58a5cb (by decide +kernel))))))
    (branch 155
    (replay 6 8 10 0x3ac6dc462d6c0a35af899236e1d6cd8d5b06628cd85bb7e60d010c916a16a7c866cd59dd3e4c54e435660d011ab1f256cc198a8886fc7d1ad2d42d4ee8eb184231202e7b7e29ac19123066fc6fceb1030b73ad9b274e9 (by decide +kernel))
    (branch 173
    (branch 136
    (replay 5 7 7 0x3b5873362be0a24f8b73f28089398713b057b5630e6ac9f57cd30913ecc5 (by decide +kernel))
    (branch 91
    (replay 9 8 16 0xc1860d0f24ec387686d8dd1da8f87598a1329da8fb7e1ad05a9b6e5abe09d9dab9893986ef8899de0ef6acc561d390eb1da1de272b98534b09de5cd0332457c759ba2263246e89c9de29a75b0e0ed2d60915ad0332460c759ba87b6e0489028c54e5270ed103315ab57c3b47cc315397dc0ed1baa6a4edfb820c957cb0bf20649e53b46e8f398a1da36c7593b814704fc905c6287c79416a375c10c38c6053f319a9a93bbe1617e48cc49e5718394605049e578c4c1cca4ca85cfcc7ae7877e31101c622c2c1bce1e51e5536311bf3ce80cdbc7a586170285f70808897dd4d1f75842e6a6961306efc63028df8dfa9a0af96a16aa6c1b0b836cb094d0b9a9a509da0768892d54d3e429a5a9d60ed0b55343b4534895acb0c661212245096180cd3815c106fcd309b3be5a9122761d5617e429a6e6331e542e7e63d1df60dcf0448a11f7704d32c2077e0542ee09f92d54d27660cdd43c1422725a9b614d6fc6fc37e314ed4e4b0be61da585f923129a585e723173d030534639dad58768a68a69616acc96dc6fdf923129a585e72311df4a3029e7076ac2fc8fca06e798637e0f2b56df876a72586051617e46fc3b5392c2f99328f9a51814fcb9e1da534b0bce698f99cf3ce534dd47d9b (by decide +kernel))
    (replay 9 9 15 0xaf8c536c6fd9961c374628c30db1862be30d27325b710bb8216a3142d51f7e423e43e051839951eb9e0c193e73cf91cf3f264a4ecd8698e7a4e0c3a7643e6b4cda4e6491e16a33236cc92842d461c818c39a664836c9db0e30e1f33ce73cdf9a693b3676861ccd95f31c758af8775cb35a43ee0b0e1f757c37e939877048c519b9ecd9a67c93630e30e6d861c7d99224e39e3bd8736e7c8c381a69db0ee79da3d83ecc91271d637449c49cc3b8240ae79a67c8818c39a607b40c1ed7349c12743ef98f9c67068938d38149b3b59b2bc1e73ee6fc3246fcdd1bf3b60549c24e9460573d9b13b037e7dced1b69382d4f91929dbe637e72c2025a8c94eccdc0669b0e03b55f336819ba1da3bc3b503325b727c49c24e47c57cef6b4276698ef13b2bdab0e5c6624eefb7e1bf20d72cee9f2e9b0e1df6fc3ee16a2846ebbe6fd2785c43e8f82861f49de7020387cd361c87de747c7dc8fa1f1b9284dfa4e18e1c18cc2d46ec62938939d6efc0a24e23e49cefa51815cf66c2e661cef0a69de5087c5189d157cc3881881936cd9dd375b730c66c0eb3e449c278d209e3a98618e6d86d86d8c71de7c8f6af8276b5a1f39f0689d87963172cdc9d16ac57c9d87dc2bc6383487534d8736f18b9614d61c9d95f744dcc0a36e1f630c6acd361ddd13b8a49f31539 (by decide +kernel))))
    (replay 9 7 17 0x89abe2023bc1dadf9dd0ee9863245bb5689b0e2be0e92223e49f16e1d6af84ece9222e9a4eb98af9270afae6d58e9b9e2beef893819237527276b096e1b65cc61d3b1d6749116dd8303b43ac62a221da74cf398311573ce949d7307687693b30674a4e584dd66c57c6fcee8c31de0ea774b70df9dd61e035ac1ab44d870c92be61db772c61c93818e396699f230d6b455d308c4ed05b9da9dc0a1da4edf966c6fc30e6dc6dce7b7e64a2a1ba396779bf3b461d4d16129a0ed2c2af8b0b96534dfa025b8df861cb509db0e30e276e7b7e64a2a06e96e73d5f13b6fced3a57318736e73c6dce78db8efa0373cb758474d059e70f3ae6e585785789f3bc758b76dcefa290f88eb406db9df73ce960d0f1870eb37e53429a29a64b5a7482025a9d6888b75cc0c5192db8b7584416ee8eea29534e9222c18769059e73f273d4d15f0eb61c8c50fbce044ced1ad34c142768c53ae058c5cf1017e56110118a88824e5a8536313241272d54d30c75887dc11bf8c4c39a702882d4d8341d634dbf2740a6a0382cb9c6302a0d17387de71bf14d585f905cd28c0a2e6fcc3e41a7e6652053f25cde773ce906d9036dc995cf3f21036dc1da1da878d3815cf0809dafcac21bf12777e051617cc4e8b0bf21227e44eb6e10f1a7029f92e6e79d22e6f396e2762765b86fc6dcb77046ddf9534dd66d1f (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2061 : Impossible (0x1000000000000000000000000000000000000000000000040000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787cdf47d9e5f33c5e6793ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 124
    (branch 192
    (branch 116
    (branch 238
    (replay 9 8 15 0x15b17f2b65ccdb15b15f53cb98b9b9a2be56cb9a4e64864864ae6192bf8bfb9a6a53b1ad39e462f28afb820db57cc1b9a6a53709117327630e49cbfb9a6a4c91c11c15fcd48912dd330d598339e739a9099abe61d6103526398343d3b0488a10f3b8277c9b69caf8488a11ba5ba660c31e53965bb366dcc19ab2511ab39714b5293ae61136ac704e69a972c0618e711e27dab5351366c49c6e59b39a39ad4b06186336698508791225b8cd9ba99a9e35a15f24e5b85bb9ecd831c4f8e70939225babe2e61ce0f3a1ec998e1bf244b757d4f30e06d84896ef9a4e1bf05aa4eefbe6739b7024e6d96a12273849c9134df353d9b7055b1732be15f6ac44c57c2e62a96e87b96e688988998629a1222a8508911acd31731e50a7be6e0c1a73b36199382af8cc9c139c7e47e4e7029f069cef9b82cdab6192192e68584d491e5a8a14ec1b666c5b922285335fced06a4e716e27d9b1d336c2e66da6e2e674c9b86d8d30db1a6e6afe6a53b1613524ec36cdb9cd3529bb0624e1ad49d4f30e04f9b639ddf16ecd85b89f6dc6dc738698db53c284739731a65bb820db276c38d69ce29a7047e5069c139d9b5fd5b1d615b14d0c769c6ea9e6d8ad8e0a9e69893893ac212736c66cd353c2e6939873366dd5b0db0db734d4a6e64835a6d9a957c9d89db4e3ac7e506b36bf82e6102bbe53dc156c9166c0ee2459b5fcb74cc9d (by decide +kernel))
    (replay 9 8 16 0xdd27d2766c9bc6219b705e514d05085b50f1731deaf92713b24e5a91203244fa26d59835b4ad9731e43cecd9ab05cd2779c19293b56b598329a48bca76860cdfa4e3367054d40a1a73366dd6d17326e29e4dcb9a0237e40a73d9b0b71cedbab674c3becd9b74cdc18349d6e42fe6a4fc96e4627e49b04cc5cd27202dc8998b0a4f18bca6a4266a6b822e63cb18bf25a826e4cc5852774cefb723ca24e3ac3253374e2935222a37e8086d93b1b9336ad93781474c5fce9c5306866c9b8b536c6a4a696b2fe66cb74cdc1075a6e0b54053b09da02b98b98db99b4dc2d42d49f4ed5b1a93822d45ccd499299bf24eb5a13b02753731d6b7042024e9d60bfbf229e5fc13aa78809862762fe939a6137274eb6fc5fc87d4f26e37ef290f9e513a2fe4896e999d37060d66c8c466c5cce98a7b3706b823f21017e424ef9b8306afee587e4b724e24e3bd15066cb75cc9d96b40439699823cdb98629a6dcb76acb585aac205ab8299827cafb5693ae629a8c4b98a69731bf2e63be6dc8c5cb1732c30f8af96179d332dd1366ced06a4e99a6b58834a69cf44c27dd32e6cd89389f1de9d84f973276758704dfb0e5cc49cc395f74c705a906dabe3adb712714d1c187c7060d53c24eb9864d2753cb766d3327416e7596b0db1d6cd8c996b1731d6cda669bb721de4dc37e33674d5f4dc6fce9afe4ed151ab3362e6648bf9730c34dd6b27680866d330ef2fed596b3b41d65ad010eb1b6e9874cd317336ccd8df9d69b874ca69b666c31c8086da6e3bd6b043e57abe6d875ad666d7f17336e1d640679d6b5fccd96e9988088993e2026dcef0fca0d34d7f0809b69ba764eb5a20524e0eb8150f0eb24eb9c62372e78e99a90eb43e290a6c628a53760dcd (by decide +kernel)))
    (branch 91
    (replay 8 9 17 0x1bf36e99ae629e8ab826a47043b462abe14f21ee0836e66de744d5f5846e456c75b6e6ac6dd6b1ab36e47ad4b960dd6ddbf1c1021ead937705b90dfa2afcc3e2050c5455c183422ad5c62cda9ae684ccb526e1332d4629150c54dc26eb98ad89bae653d9b027462a66b982be77d9b36e18a879377347cc43db70c566c315ab53d157954d70444c8a9336a433266d5b15f2fe66cada2a17f352af8d497f69c1e43249d6dce582a8c50f21924eb3699ac2ee8266e69a94dc704d4ad63ba39a808eeb522fe66c099d9b7cd5b36cb9bba3bae08eeb525a8809a93154d05ada92fe77415f814f3a66cd9012d4628db9011b71011a6b599b4cc9d585ad049d610c56a5ad080b5a66cdb9a919b36e49c8a46de1f0b52021b662a4ed6ac2e68a689bb9a10f1b744db9452b0843e8a4a696aaf8c51ba4dda977583 (by decide +kernel))
    (replay 9 8 17 0x1da6a446272cb993b306768808df9ab2e660ced6e48c46ac938fc99219b26674cdb27462b72a6bca0df96b09d992d59011da1da62b724529654d79416a3153909d95f6ac3b445476b7edc8b98d5831573815b9535e57060d0779270f39bf31c628f39863ad0f1bf3ce69937704705cb1271c17453b1152023b462862a6e22a404404c57455f0c521f1d333693bf21e739687c9a60d57c5ac3ad5f0814d356d9b49c9b876b7e0db6e4cd9ab37e8ab8260d4d73418666de535260c6484543ce85d5f0bfb4f14a66e08999376a4db1992fe3329b839c9babe8a85a933276648308142cca6e5a831d5f13323c790b507b43e9d9926285a9da2bec1a72132c625a85a8478f26289993a13a4e4ed192b0bba18331449c7e59b2fe3365ccbfbca30677899899c52d484ce2940a35226ee6bf2809922026a4404bf8ef352998e99831f93ba6a477a664e83063069ba023249d314db080b9a3b40b6c0a2fee6a9a0e99cf57dcd4dc891376a4db19b106b36e6857cc18534af30661ab6ee9929c87689395f36c13a1e4db3141a98141b6578ad8ef26cc74cc2d462973202938314b9a4e0db31533774c9585ad (by decide +kernel))))
    (branch 176
    (branch 214
    (replay 8 8 14 0x3324d8c306d8c151c0ccae66d97f51cc92bc40a7d50113b3a680c202759d22e6faafe638bf98a2766ac6d8c9026dab324c71833328789d8db3727d8809995ccef0779921e4878fb079112bf90e840464a8e6a60508c605324e7b32775732dc404314c11cf182a38d483bcc5304db0324629b6ad84e9de0fb2743527d8e79de62982dc83a8e69b91b960cc515f062a0b60dcd40428e60dcd1836e4c96ac34e73d47101074a8e4e9821d14044cda92dc080ba673c8c5cb815470e9b7218a8c5e56ac30714bba64ae61a93141f63ca738f2860a02e9b721e56e4db2741ce3ec6d8c10c1241405d36e46e4fa920bba40a0eaee9d38c5733259949c6e43ba2da809832d5ab039c75774769929c83c86d8e90b98a21e4b72745cc3c9822be1f6c199b06d8796e4e70c519926c664ef1992dc6080f2305b98142d61de99c0a30720bea182275dd49d73325b7 (by decide +kernel))
    (replay 9 7 15 0xe0c5213311351caf98330f14c3ae88bf8815472054ccc3b8221d51c875330e9c3ab5b6e6648146a5994edf514730e60c5346a51516b19951c9da020d4ae69988a9b744c9d9da2e63323a63a6e5b266dccda6624e9d93a3eac19d23f249c905c1036ef39477e63d0f3bf270493c3e3a62be70474d27905f5665e50768a6a4ec39b711524ecc82d42d457a8e89856cc1b7e0e59a6b59131b63add349c3a69c85cdd349d9904ead613a64830d5b0c35ac2751361c22630d0f1ce324f3b3618a3b4eb076ae63cecd8b99e73a6b598260db77d56d6e41d21bac9a8e26613aa3a762662fe2fe60a8e26651db73561ab51d878744cc2be8997f51c11387474a8ec3c523364cc266cd864abef28f2a1d60c28e1125bb364628758344c944748998a389f44ced09d16a5b8d486e95f6dcdb118a454cc7948c4305f560d27325730c513a0c144c56c3a57f2be5ccdb1da5089c96a0af1cd3ea6fc579b6a38c71ce17309d5fd336dc2fe6d9832e6939929db3228e57c51d8704ed472247689d13b24113924f28a8ef2b3219213b2d48913a4a219320bcaad889836d390c53043e693c52a388a8314c949d990ed1b632424eb987684e99289b0e226cd9836dd6d6e5dd (by decide +kernel)))
    (replay 8 8 14 0x8083ea24e74c2d462a26f2a02c39b76e416a2be6e49d973305016640b5874fa83c98a9c813a2e627660c6acbf8eb51caf14276860c60c89a8e7698b0e90ea297d56d305a90276c3a8eee90ebea2d630c898cd98736c3b4c16b40e744c6d96b2d430c7396b0db5cc2d6b99827688998adc814744e1d11517305ac3a61d1351c9dbba28e4ecb5bea1e761c1f725161cb551d130fabceb5b72f284e8d5920bea76818609f15ed59b944c7396aa3836d730b56e47393b3b5dd3a40ed8142fe5aa9f0687690ba0d5fcd4bea41ae68999138754d665c1 (by decide +kernel))))
    (branch 220
    (branch 182
    (replay 8 6 17 0x3ca49c3140fb7e5ad3243ece9b0e80843a794db3141e427c73c628f65a9da1e519930efaac222a509929c8c385a98633261cc08cc89db025a85a94d40429a332ee8cc9877d56114d6049d02d5e513b7e581454c907d48a94d665c11831f54e43eae7a2ab08df84f8c31e54ed8712716161cb5b366dcc18db9ad30687914b9e382105b5664bca192fca2a1bf099c2e7e59b0245df66d2717341a1ce50b56f2a9ac09da7483a43ead4ac211e2bc9d8a693b5cc5ac4827c50b9e72416ad6b5cc44847a76cc836c18e998d366c9b18713b0ef5ada735266c5a9861860634cc792bc7ccb58a6ae66647d45cde56ac9f3a40e7a8e998fb2bc9d87d6b449c7d84ecfb31c6ac7590f26e09b0f63c9f65786dda93564dc2bc629f64fb069c9da127276b583b4d6be29c83064ede53b461c4059949c3b45ccc199b2d64edf56dd61324c1 (by decide +kernel))
    (branch 192
    (replay 9 8 15 0x8a9de121734485c156d391c13f28c44626dcc39bf56ddd0c96b4485155843366ac3064f86189f7946fdc135613e705cf1deb99a91ab3bab0a2a1b74621cb36e3ee87d991b7462d5abe4524e49dbbe93bca20539e8a82253936e0918342c2fbc0acd8449861429d96b775c156ce93b4202914c90cda9e4ccb9937037ea7b3676c8a748808e9352d68768c90c51928083b4e0ae674c1a0db7041de5ccc9089889b560a17cd5b2e6768b999290836e99abe61c2be89b36127325d30db1d33563ac404e9a1eb582263ee87d333b5c166d4f0c919b0db21e462638e7a26d59dab99373a5cd81406dac2d6992076ac2649a901b702ac264ab6908cd96b0ed1d30ed6acc9584d4836e8f843cdba3e739da11532429ecd9b73523826a4e73b5ab5cc6a53706d8c31ce8341bf36ecd9da15f24ecd91513a6dce70b984888966cb530e057055b3a5dd036d7339c48456cdf8dfbf233621e39db720d36e815bf70424228462abed5a02768774db2420578c336dab0afa1f36d8740487c74cdf8e5c7afc9dd1372bed5b5226636e74cdfa053f239cc3a2a29e57c2be7e51518a738899dad5ae6462775613244545ccee95b202454c9061d612b664836dcb33661c4556b1c156ce727447cad869869a1edf8b994f14f1e75cd1f2b67385adbf1bf66cada4e1030b74cd0696157c29e3966dce71dd6fc40adb8f38e718705abeb988a60d0738774e730d7382ddf56c53cd38e08e0c1a72dbf1b73be40a3badfa3e53d730e096e56d2715b3525cce744dab3b4e97954d (by decide +kernel))
    (replay 8 9 16 0x142768c519290822af29f93a4404db1011e53a4404db61c3f28091311366429a44c77b9a3ea664534fa8a6c0acd86d8d49b73365b8ef61dc13a415b2d447c7d13a748b993b28e2e657c9d94723c47ca39a927423e4ec5b9a62e660cfb1f4c10b723d28e8c4693ca6a4a14841e713361dc1099ca23cf2093b794e903e9e530462a42122304241454e911f28e28e8a8c395f6dcc16a51377473c6ac7d9121de2be8f8759019a93a287a8e4e43bc31c628b996e306779f6db982d69da1b71390b99f64cc899836dd5f3047954d3ea43a814fa8356af9da6083ee051bf10fa662670bbe22173bde5206d5918b323e20db18299c0adb920a31099c82fab9e49d736b42e65a89d1ce1826aced29a1da39c7d839c7dc0adb849e295cc39c49c819f648a39a36e41814fa90ea417959956ddd32561 (by decide +kernel))))
    (branch 100
    (replay 8 8 14 0x1b71616acfc8093a333971e889afe36e37e80ae690b36fca9a1730dfae6cdbf27485cd3b0b6be29c8ef8efa4208157f37efc86fcc3bf2835dd48422706906a1f37ec09d2e687d52103ea875d361d215b5f10c0a451cd30ef8bba3e2faac2a6b322c2229534734e922943ab0bba13b5ac6654d229229775617d5a9039a13ab98f284791f7357f455813a4914fa9cd3a236e28eb6be29c84e54709c97f51d1f1015cc272a3be26a4c1077b9a19b3961d2b9bca27d5cdf10bfa023a457c9b9875cdcd7e477c40a30677b02e68b6be2cca9a0e9b26f88d49f174415f3b41b6af8c129accc6229a28e768a388f9ab1b740c2dcc1a1e76ab61b67443b48fb021da16e818e98a57f775cd1997d439a183229f5664d48e688f93339a1cee9a9ac0b3636e1ce326699d31b63bcf88f88578c1915f566573585ad (by decide +kernel))
    (replay 9 10 19 0x1f12d4b081baee9e566cd69cd1d2c08fa860c4dcbfb6eb585fd6b61c31430e1364ec89ad662a02d586984d8f22fe3bc75b0e4e416e1ab57c8f08f9cf5ccaf9363c8f89ab2e61d6e9b0e809b70eb52062ad62c26a547484748136af8f89a961c50a426db321151014edcd0c3857b5644847cb53044549d82b5f10e97342b657847c5fc77b56a796e4ecc19125ab029c840a5fdcd2da5a8f89cd3a47c4c166434c6084ecc105b94764c5fdab3064496a1d23047c420b21e5fe05605cd2d5995842029d85b4bf8ee869942a7b827c41c12842b48912761c2766ad6b3827d4c1a1ead88f85acd32843e706849c5b8d35ac16b49d0e9a689b7e60cd58b591330702912bfb9aa6817f16d2fed5bea8a45b45fd870bf9cf0c56dcc3b56b9c3a90a9a09d9478745cc9d9477d56d1270a6c3a28e4dddd39a09093777cdb9cb5b5f56ac49c5fd8739a1275cc6648150eb6e6ad371873566dd7f7d53b5acc1147356b0b5239a61c7749db5217330411ec39734ed99016a26c892055fdc13e211f093c0ad5afee6a9a2da0b55fdcd2e69d8f883eab6a7702879d6d0a3ae628eb5be30e8c3861d3b5b41ce4ed871f56ad6b8a5a909db0e1c123177cb993b8143825a8ad94f965dd66c38219b37ec98cdbe65a8c556c66c66dbf0b518ad5ae623166c3ac704d35ac814b518abf8db813623dbf2e65ab0e08f1c12b4d318a3be47cb710f1c134c9b2e65859b0b55fd3b735814847942c236e61c61c9bbbe30e6dcc15b61d17f26e452b6bead4b0608f982b68b69613529d82bcc11e53e26a53b61c61c704ee8e09dd1dd80d6b5fc1a6bf8ef585cd6b539744ed (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2091 : Impossible (0x1000000000000000000000000000000000000000000000000000044000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47d9e4f37c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 182
    (branch 220
    (replay 9 8 14 0x3ea1cb37e4ccfb7941332d677c0629a16a3ecf90fb3b4bfbcae8827c791471f4354629220e930c6a9429b8f89927e40aa324e90e97e457cdf86494d06d8ed192c38c19bf19b37e61e1f4dd391d337eb0c822033b43a43154d19229a4e427cc93b443ecd85089f6dcd54cc534768a69aae5c2e1f236c7685099234e61c9655f26e14269c28587324d52413a4964b99873a66ad4d82c4dc69c9b9d258466ce9873a316ac5cce99cb8f447b0b83257387dbf535f9795810b505526630cc90c1139252b580ea738f928460a8ec88748c95644b2e084dca690f90f986a3b8243ee9c82050a722026a8c97c55914d2c23ee74c285391bf26651d610c3a1f0738ea9c94226624e26f01b7e1da30d473a61f4c15ae41645f515920230e4a499992202324e91820449824a250bba74c47a6a88f5473b4284c97c44ccc385085cd5f2d660b6e0ed57c61cdbad6f88508c11cb17f396efa178f45cc3b464be30fa8e2175ac7d54743ee9c829c96179599 (by decide +kernel))
    (replay 9 9 19 0x4626fcee8c3c0a9484dde516129b029873e485c1834e5298340b51338159b30e94bba25230e9cba27687d428e4e5617441cb57d9315f26ed59cf37e2be38273cd5a3e4dced1df51c11e3b4a395e1d4628a11d1245873f2ee9f21391d3585d109c8284ed585d181414302bea26e42eaf81daafb83028c518728448bba9487746fce7bea18a2d5df814e886abf27c559644382948c89f21c11397c5871396455909493b1a6a78a7933276b9829afca9e1d2b9a421ce565f132426e5a8b99df30e6496115f18113e83450a521ab69c9b93328ea6b821c11732d53907513b61d4d0e0bba30e0bf9871f130e999123e29d96a9cba2768b99d13e2534c948430f28851d735848342c290bba535c11ab3be18a41a6e8e0b0e40539744076ba25a8a14e461d4d192f8ab207c8ed2849c8c174430421e4cc4ecc751c7c9422b2272584f91d5dd6460515914f1ce565390e7534b082e62d457c9d9da90869cc3285392c21420a13b4284e99ce909615340e89cf57ce59bf2d461c739429c8d50e70815df37e3bed5abe50a9a3ba74cdfac2acb821da5ac2849c8c3a76ac834e9dc0a7e4206cd9872d70b89da66a381429ca52565732c2c8861ce9a9a29a6499106ac1a5bf39eaf8c51429c850a9a089404d51bf0e72844ecd529a64ab2f8bea15909c9611d4f90909d2304f8992ee8e082593246abe2acb37068608d5744182706591917e483474d399043224cc9da7210bb56af8c514228e6dcc918714757c61cc9355597c428ef8ac2fabcacc81dacd8578c561c74ab21591291f2c3c3a1831470db4ecc1b0f0e9da585d103a4b096b2e62729bb2615948474c1da3e51f80dd11213a423e60cd5ab25aca3ac2c3c3a16151c3269dab2c8bba187139836590a7ba64dc6fc2d67c8db74d8713b050a6e7c82857f139276c39931472765adb7396acc0b289289611d3535f910ea9a062b5651c3b4b5b6e0db2d4628ed61d39565f17d5a9 (by decide +kernel)))
    (branch 204
    (branch 212
    (replay 0 4 0 0x0 (by decide +kernel))
    (branch 176
    (replay 7 11 12 0x7c843dcb10f82c44c87b365fce99d318c0a2310db6e40a21d4f96460577482c0f90f974d278c6050f9774faab21599143e4acb223721f23960d2cd9bf21e74b021f221e7483e63174c3e41a6b59d287dbf49c2d61aa3157f15b0e95fdbf07cc62e9a4eacb9a7d5f9 (by decide +kernel))
    (replay 9 10 18 0xf98c90eb1dafa84ec879da18335447ced2843b430e43ced0d59db18912325818141d63b5f503acd51da5086d81da508c97cce9c62c08758ed6e6055fc1dacd88f94f20543e9399243c325bf2055fdf91ab2d621ee59b911599b15f24e74dcb37efc830f18be702b02748908c385a8c90c396a87a430281b77ccd5bee74e0507cce5a1edb83550f6ac61dd385c6e43e47dcef9ab228afb57058fb9d335635705ba21dd7cc77449c758c0864b068789395f6ae318165128460cf98d59d17d41922d52106e424e7db5651ce9c626a8ed0f99833a61d63b5ab8c43b5dd944a11ab37e7cc8c5d33a6055fc0a366ce9a4e16a8783e66fce9946939029d30c96fd211d2bfbf2ac83b444b0240a6482be73d0f1da508df992acbe220d56c56e051d31da3ac47c36c76b7302afe0d591474bf242e112fb97f0f918323e76a9e6e43bcc18ed0d50b519b36e3b5b91b737e74cc1a1f02ab60d50dc94276c0abf9358cda2660c6dd059da0fa3ba6d88fc0abf9d2e6b022fe2fefa8d583145a90689384f87531c1d4eb814a166c1d3814a116a87ab641673c82ce78e7a1eadb0613a3141f25786391f1d6af8748f9186879cf2d46ac43c24543dab1ab66e17416fa847c47cdcab64ec758dc9f66a84f9b93b6052857f735597043b4284f90b59372be11f357059bf30e7cbba0ad9da50b72e69f103e98214651c0d556db90d574d0d9de3ac154f918736e5fc3bc7d3b4a1049c24eb5a263adab0b58aa7c83e9da50bbe0fa1da3e43ac7c8ed14722624eb5c82e6942fa9f17440c727650c0a3141ab5fe170c394305843cc393b13a748d59f315b2d62d6c3ba636e51c56c51cfb1833ac89abe1861476e4fb1d6c385fdb730e9dc1650c0ae685aca17c55915915a3e41f4c17e591 (by decide +kernel))))
    (branch 192
    (branch 242
    (branch 252
    (replay 9 9 16 0xcda9e5fc252565b757c1d2cda4e4dc56cbf93717f24e1d29bb7f0fb9a1f2c882fe5849b95f1371ceb98b98b98d353c9bb36db8cdc2eee8e9a1790469d0b849d9b3a7209cb814945bf030d5b2665ac9d864ae672ccdc0a073b2666cb993b0c94dc2c2c9a4f20b7f0fb7237e6ac3e4648739371df0b839c9b93b26330c64b7f0fae61d3356af8d5ae64dc2525655b15f5cc3a53766c5cc9b83e49b8ef5cdbf0ef24e0ed34c808ef53c9b95b66e172171275ac4dcb9a76276df8dfb370fb9a15b3b4186df93b564244f964487c3a6173221bf87d0bb72e5c7a2e6322e5829e47d7326e85db740adc87cce5a662174ccf8a052053257369c15b2fee5c0a1a781456dcf131a6516ead9cb85ddd66c42ee588f61740adc872e1766c815a774c72c3ecefb7218a0f22452716b39673b221cb1cebf83c88939e8f8ad8adb9e2b6ef8815df5fd272172fea7b364dc39622b735df066ce9ab6405cd86c9bccaaf853d291f21f206123d2444498e6aabe29e739371291f26291e937325736ae31 (by decide +kernel))
    (replay 9 9 18 0x72cee9bf7355923d10597f26ed583be6d9376ad3915f10babe18720d5fd5f6acc5565cd744d4874e411370db61d0b8b9b366a52cbba07de2b121beedf8b9b362e70fbbb209cb815b909b902ab24822b2f8a05645b713715f5645fc73cbfc0a1cd1da2423b5df3970bccae8b561b71df23e15b77ca79614cd9b7cc87dd32176ac0a3186cd9733a70f90f9612e643ebfb9702b731887759b3061836dc87d9b396f993282b65fca793766c53dcb995f76ace7832276929191565dd1b739601ec4f8b734ca10b71e42265b922768154a1112244c30c703cabe5fcdb089122618ad94f2dd3366c5cda709d35635639e30d9b56c315734de310ac8b70ea2fe61920abefb9cb2416fc24566c61b6e19b7cc13336d612e60fa66cb9986dbc830f8c9821e4cd5f1de2c25cd1f8cd9b35669c2e720b7e72c72c3e734b365cc4ece599b37f20c3e768d385654f24357e411595cce5872cb9c830fc16dcc0a0ed0914dc77d198d5c2ea255966cd48734a7ab64dd0b81daad93777c3be7c8e985d9b0c9be6df89b90f8618ed99d5f04de4187d9b37e3366ace5872e4182d7f24119b87c33672e4182d4f0618ed27672c738db89bbee87d9b0ed6fe410ed27639ce599b82d73815b9835c1 (by decide +kernel)))
    (branch 258
    (replay 9 13 17 0x745911370c742e26e4a5f356cbf96115f0ed47c136cda5223e18687ab20c724447ced25223e315595cd911ab2fe3366fd5b0af920b7e5fcc708f92139db70c556469c0eb7dc8fa1f56db726e5fcdb5cdb970472cdf857ccd8c3a7290ba217f26e0b556d5f36c224644e93b42b64dc224ed66d297043a64048c430c808809d6afbbe06d8eb57d18bbebfba23225fdbf0bfba26fc3544a54f2760b756c61a1e37e1f356ddf1ab23ebf9cf1cf42e77dd31cf322122224e9afe74a4ecdb822b660ce59dd11f29e21f4ed7f0ef1f23ad5f0b58b59864edd330687ba2dbab21912b25ac6dc9b8c8890afe4049babed5ba236e74cb98938eb5fdcb056474aff06a311df1df564bf9910e5afe74a4e43e1d35642b2a797f3a60d7045cc44c698749d6a785cc32472cb753c779d26453309390f5645bab64620aaeea3edb819306a1f3a53766c4845fc5fcc8ad60b0b36899912fe769d221f9455921f2e641a87d21245564c96fdf90768b983b4a156d9b1931889393317387c9b84a4284e930c142768b766d9190419349c13782c82c90beeafb6e356242dbafe3e690449c8793766dcf122b6e36efb9210fb21e4dd3b06391f21edb84892149c30d3766e1f36c3147dce78e7849e456fdf30224d31d661b6e6aab21de37e43e998df99164cd5abe2be6fc77ae620b6fc24ecdb9e12243c3ec87a7657c2429391f21f19a4509190416ecd846687cb766e6915f9049d8ac92130ca16dd5b13b39e46687c64e0b6fc484748a16ad7f3b5c1120922bf2df887e414621deb9b6e1733bd87093b828c449cdbbf23f28786fd27087c62db882d0fc62c3a42ad857e2b46248464df95fdcb6e5cd (by decide +kernel))
    (replay 8 12 14 0x120812957c9b9bf15f37e56c9b94f66df36e49043066fd732fe1bf30648a6ef9959735c11c139636e704c8bba32242e42edf9b7735597c4396c88d5874ceead6db8d58d5afe1f23230bb6ee586e43a444bba7040b719274be61ab1921dd4cce996e74c2ee58d58e5c2eaca9e09b8ed14f2dc793a4774f91731373a4c910bbe2acb6ecd890875876b365cc72c16e3cb6eb59d20f95ad011f1085d7f26eb99d20e7ae674a02648db8af95b2fe0e90c33be1774d27565bf735f9 (by decide +kernel))))
    (replay 7 10 14 0x1f1118a411da4ed7f04edf764c4cc9d8ed6ddc16e6051d12520768d59d38c49dafe5cc82c4eca3b265cdc1815b9794814c38dc86dcc3c0a508c55cc3726ace7987315dd0fb16a0f2628618d31732be2e64f9d650862889830d5b336698eb1874eca16dc2d434c7d9430eb9a30e18adbbe2ac86a8b09ce4ec36e72cb5973244f91f1565f917f30e73c2fe43eb9a416e4585f57e5a9 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2110 : Impossible (0x1000000000000000000000000000000000000000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf47d9e4f37c5e67c3ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 192
    (branch 258
    (branch 182
    (replay 8 8 16 0x231315291f233264826e82c5198770461d9977446244b5a15f1df112cdc629486b4891189876b4f9324336ee9990f930ed6839d5b2e65847cb2224e47dd11ab2b660c6b4909e747c939332762c2276efb22276c3866cd5a422036fc69cbfb5611f2766ada77cc36c90b96242325df6b55f8c4ed1d10e0a521c166c36c24e6d8c71ec7449b9463ad5f3e40f27cb22ee833644866ca31e4112cd96a11276a523361e730e6dabe5ac57d373e631315391ad25219b6b435a80a7632215f704cd9f29c9da3243b466d29101047c999271b61df56cc31f734e77c9b11272d3957ced09c9012fe76a76d6c627484e8f909b94f2fe3be3d8ad93366c12766ddf28c39ced8c5392313254d (by decide +kernel))
    (branch 98
    (replay 9 8 20 0x908488768f212216e3cad6c889b97f01a6b5847cd30ed6ac77d0f0ef8f699b4e26e43d834e45ad7f1ab2b660c47d2121f4cd9b8c57302b64cd5f26c489c11370b5a1e1a69992177ddd4e5910cd8f91929387c8c94cc9d7944dc13e7c911704fc890b3218e16a3f23827e5f356ce9a4e3a63beb997f0508892bc77c9b1e530d5b48413a7c85a93730ce99d6ac84dc51b2248426e4a5c105fc3cb8294b221da0aa4f82249f43c649114859b7745cc0b527d2756c665371e543ec38ed0f907916a9c9212dc8886dd4f2fe61c74c2763add35fd271271f661c618eb4dd5902dc4f8f29a6938638d31d69bb5661c6ac4e44ed2134c758b989c85b93b48475ab630e999de4ddb704ec4f9f69389ba6626e758938908db89bb569c93e69890b32bf8c8827cd33e2db84fa426650f5ac0489b6dba5233661d2101277955b23edb98736c90a724444b2ad8b591304dc9391336c7c9a6ad8eb6dd5904dc518b54e4db10148416a9c880a42ac8eb6acccabee884e4879875ac40489abe29e22224e6dd2957c3bcb9b0e665210db9ab57c3bd8706dceb53c34c75a3e61d7356431c336f2a4e1ab57d330db8889f961d9b33290890a1ead8638192564d37952707d8d5abeac9d643c3544f9994857f72c2d44dcdba660770f264a420794850f60dcd1590b71ce3c81ce48a523e49d16a0b50b54cc879210b5242ac901734b084cd737c4c96b473443c5187964428456c794842bead93711f5cc7054f2fe66c6441b6a7b4e1424fa662fe226a790f826e4f9a6a7ab6878192cdab6908508510cda9e738f91613249d795b9 (by decide +kernel))
    (branch 90
    (branch 230
    (replay 9 11 16 0x266af99330e60c24246299a9e47d9b1933061293064cdc11592259b11f09c9124cd9b3065b8d6887b7e23ecd8cdb0693811318a1f66c21f462d6ba630685c462c9a1f77c8c5cf66d2757d1303366fcc7705130dd306878638cdb8218edca661da3826ea426b4c3ae633660c242fc88799b704225b90648a3225ad4cc35a66dbf1ad60d270909ad4cd873bc3be2e69d93961c1d293857d734e4ed0638eb30e66d1f1131d661d0f089ad60fb226afb2660c5642beef936cd83edad37e66cc3ba693a52c88382cd8afb2663847d9161c3e4665b9075b329484a5c115f0ef74d995643243245b85699930e6da52074d292dd1327644b5a1dd6644a5ad382c1a1e1de70487d1889db0e44a6608f9da7c873c9b09b74c2b44db7e0a126c56b36948f98e5ba61d33be462e78ef8489baf99297046fcef9cf0ef7cc8966d5904d9594a4648af90f21f66c43e649463a6ac847d9b10f61cdb0c3b7e77912d684a5c10c96b58349c46243c66ccc94276a42ad860caca52252e09189d2061d0fa1eb98c19d32661b69c86d98327687ab6d68c39831873561a631c61918b9eada723be09dae6d6ab660d0f564894dc4a44a5591290d5a4e76894a667487695b26677d210e96b456c6d863a261da15f44d290d68ef18e898d69b6ada1e1da21e949d623e3bcc3a760c936c3b513276908908e9063b7e4ec4edad225336644a42844a50f1d61d69384ed0f30e49c8956421e226938eb4a40ed44c7753b43c758e09dd13b7e476a4e462c3a3e7492172d7f (by decide +kernel))
    (replay 8 9 14 0x35a3f28c5f1047cf908fb3294bbe0c22e63baefa52d6b220b9a423e5dd1992b27e477434d4f15b26e4dc6212721ead9130d6a4e79cdb6e489056a2964457c57d730e71d63ed7f044cc71ce1f639ccda4e35a87912adb720ef90f64c21ec9ba672c3becc9cb5fd5b11f0afb32bfad60ada4e44b3718a522b61910c8936b9a3e306a7a7217344c18e3ce60d0f56d4f48404db262be1f24a4af7cd9b56cbf8ad8cd9ab2b6dca9e939da35a14f1df56ce90ea3be0f2a797f4a444c620ed1dea78768891deb9837ecdbe62be5cc87bce6b55b1ad5fdb94cdc1 (by decide +kernel)))
    (branch 144
    (replay 7 9 13 0x34c1d20eadcab66d8c8819144d5f2fee68e6ab65cdb93b4791730ed6e449c60d3b1011133b57305ba3e18eaf83b49f43c93ab60fabfb9a6484a54f23e226af894ae632219b3a280b9a1291d45aca797340449c9d9135fe3177c6dccc8e098333216e518d31990cda4eef9b730d91051ad60c966ce884a59b8c501734735b956ca10b99920f22be49c3e99207d32433706a313a57f734dc8666311c1462e69b928533 (by decide +kernel))
    (branch 230
    (replay 9 10 19 0x9f37274c3b49b36d5f0af11327cefb7e46277d0fa1b3a64d2944e9ab2cd86b435aaf9bf336f2bbe37e7794693ab616b1b935a56428c2849f5ac146b5b7eada4ea783a4ed5fc6fc6fc6dd295ac0db2b464c9f53c4d8dc8c9b6e618c995eada6e1da36e6645b8dbab20911b73b5911b7565b935aad876928a33565bf1874ec61c774e0ae6118ba319afee5844d732b20b99d25bb2243ebfb368f8b599b11f0fb57c3ed7f26e5cdbf0e89ad3220eecd99923e488c999b4dc4dc76b72252252cc9b928427647c9119b28447ce797f24e38279493abedcc62ad98e35a3be48b0d9d20b71b99155974c146b5b220b774c13eefb2647c61a6e27630c77d9b0d5bbeb5844ccc9b63365788f8565993725085659922430edca0261880a76e9993080a761d3794ac920a33462dc9f64665ac405df44dcb5fc3a6e088f991774336e08c896b276e9877d6b26e0acbbe80abed5ba23ba29e31c4ece97043ec87cac986069b82b5a1b44c9dbbedf8ee83ecb593b1e52b24dcc382dc16e47047048ad7f23144de51c13cadc864d3b0e08c2154db1ab37e775133a5cb5cc2dc4f831cd6abe3a677ce09ad2dc61cdc8ed1d366caf0fb0ed21b21b77d6b0ef6b59349c35ac9879e336e53b28c774326e88a7b36e081dd49dd3795cb0b7664795b90569f153c8ad93276d6874dc10e0abee88f8b960dd8c59919b2fe73d0f90fb26d68648791dd33250b72579b60df98e13fa1f794d36dd6b19b0c71d16dd6b35b1889d8939b65addd1dd1c13badf9ad73c1ba4882449f8c4648ee8b5874dcb5663128456472cd6c6244b321cf4047045191243632319844beeccb7289ab687819b8c4dc9429482b44dab65fcdc9da758ee8af834df741a87d9b2fe3369b9b970457c9b824444bee77c77e1f66ce5c62118a0221e87d18912ad8808895fdad0c71de4dc7746e5188cd9bf31c2253770573034c4487966cd6c6235a3b4794896e57f3a533 (by decide +kernel))
    (replay 8 10 16 0x1f10c31bf13e31c9b8ef1bf2bd3304ec9b15e3321221e4af4cc0894cde530e3177c3ca618f2a66bf88f90f2662bc3b4998225d116b10f1d615e3aced6ac3be618af4cda70f9823e5b9a687db739ead8578c31d6d590fa66cdc62f2ae6e08ad9ad15b26e1da8f8899374cd731dd4622b64ddc1069bba3ce2336dc7790bafe769349591b71de396bf9db05b82b9bcadc885c30db713b34e85ced70447c87834d1f3b5dd0cd9bf306e090fa316b447c39e37e4dab647c27674a1e76bbaef8405ad7c591 (by decide +kernel)))))))
    (replay 9 10 17 0x1069b946241a664835c135a6e466c41a336dfbbe3364ddf76ae3136c35a66dbf1ad336a793b0df8fb875b7eeeb823966ac3be93be6dc84d8a3112d68eeb32af844826d5f315870e0991835188835e76e4d6ad67c8449921c1914c38c38c39cec88cd813b6b54f85cc8b56044b5a9db0f1887054f14f14f5cdf30c1a9e24eb9b56202c38ad9ab13b61cb9912dc8644704c89f2ee83248f0f926c964f8912d6853dc1066ddf08fb4f019362240a24788961dad1c12036b480c80dad3970b8405bf3366b46484787393690bbed5c6238272c53cb9be6136c388a5df2e6d58896e55f3b42294626d9ad3141189125aa520c3c6244a72769189b93240ed0c55ade730e3ba1f76adad30f18a7235a46261cdb1ad3252713a7cac210111493b3b5dd3e48a48a50fb5a1f96b4e5c7a83529066d297043244066ad5f276769f96b6310d5abe66cbf90f0cd8c199b7cc60dab3b4835014e42e666c648c315b39673a524ec896e4e9101229774e889d86b4890e8912d590101a49b112d681a49b112d59daafc62173276f390f8b9bcec38d5983187356449da1cb57d016e44521395ccb5a6ec882b62d68f8a79f624e31d734e42d6e090696b306ef97343ccdbce5fdb90cdb8318a526a94d (by decide +kernel)))
    (branch 182
    (branch 144
    (replay 9 9 19 0x4a4ac836c3b46dabe39c8342be69e0d56c57ced6ad291cb1cb8c427657ced6442be42ee5c6217f8c53b61dad4e40c91872253b3b440d290e0a52748acac20e7202ac8c38e715b3965781b62bc73912f88fab56af84484d8897453b3b46444055f38294a72cc894830ed49127687d53b32426cc38ed1ce35244841a20d57cb58e772d1f1d12d672cafa6674c3b47390f0ed0af39d7f05adcb5fd5f6ada90d59da4cdf16646a439d993254d15903cb2294813b2bef8c3ae891253413b1eced1f13242523b473b2229af88ac8f895f2e60f6768e75349a529704136af9731ce2665acc18f3abe4a2c39da4a45ac36d4f2fe0db266ccabe25273b96d4c3afaa7241a2be3ce6ad4f7d45a9ad20d13330e1de53dab8f5a90a133226e9c853caf9124f9da6086a43364dd4f2663a8e728464858453499be223e336a793330ed49924ea2213b564768665273242b2325ad0f8992cca9a1992762bed49da6089d9330ea09d9337c59935264a2229a2523e2fa9423e235656c9d87797f1eced14d0fa986ac8c9018be276826cdb1864ece596a29a3a6e58eb39c752240aa0738f661c9b1e529039c9b1e4ed0e739e88b220eb57c2243c89d9832bed5873b96768cd83bed5abe759cb56472d116a539814c5 (by decide +kernel))
    (branch 156
    (branch 258
    (replay 9 10 19 0x7c8b9918b56948744ed0c39da1da6ad5f3e44d2915730af93377dab4a60d080c620ef9f76ae3170413b304d58893b464be2326356af9832522529993b0e89daf8b222b61cec98efc3e72c7c823e76982224224f927718b0ed68769291a730e4cc4a453cf957c29e77c47d5f3e59b7744dc66d1f1ce0913b494c1a7c5cb1cb6b4404e58ee84d9da4a411f2feb98e7874c39126d93325906d8eb3b4e5be239699a8e32261d3b129187089964f91923827c43825fcc393b87461d33224db57dd1664047d6b2e651c23eb597357c9d98e18e61c31d370d318e14275abe3ee5fc284eb51dcb7042be51dcb1c14ed6108fad651c5ccc3a761df6ad5f14772df15641cb7c51eab22523e5dd04a49d98709493b2d55f4044483e55f27660c3ae8bca1ce3361d62e651a9a1376ac6ac9db0efaab23ea13eee8ef8fab6e4883d830ee08ea738f2948fa9dd1371331d6a39830a313628e60c7b47c4dc3a82b6ef8ef26e47d931ecc19ce18e3bd3b74460826c6dceb39c6dce782bc31c9b39ddf1de3d8f276811f18e3ab8250847c61c57abe1541f661caf0c398e18731ce726c75704793e409b57c28e4db4e4ecc70754cd1164457c4a29d8eb51c948e09d1114a51745913b430e57cdb14f0ef57cbf8cda3e69928860c98cc1abe79dc136e69879cefb3660caf39c5ac61d5f11f1e736e77ce70db9ce89b063063a27c5991e711377d874ecc719b1b739c66cbfa8e3566dc6acc1bbeaf9d6ac829e57cdb073a8e89866d4f09b3b4c3a76638a3850abe99a221a753ca3888afe08f9a631c2865116b3ad5957c2d6c191139dcb6a4c5 (by decide +kernel))
    (replay 9 8 15 0x3966b51ebe27440f94dc73906906ba2af9591591594a43e4564ed252e8ae6e086e85cddd3e439c9d8f92311cb39c9d9dae8b0e19236c28e7693b3040db20b18a89a8e5ade71133cee59f2dc84489b9d61290a7a3e14744d873e5dd70451ccd96b2be4ec4ec66d5f28e99828e899f2c3b7225177453d20b82276276112af8bfa8e9987cb0edc88f9370e71b6c38cd96b4a2a38ac83a8c9933224db57c1da6088930e9dbe2e8b330e8e890687394729e29e9bb561c17746449dba629e645ab35b22c623824ea7dc3bea38e09cb28e5fe173eef28c88b59f7795376ac53461c534e70b59ce9bb966b6459046b43253b1ad535f1101b226a486cf3b823523ce43680d4f70429e9bbcad5853dc1202df86fc79dcb565f11019f74044a591241794565f17455f09b89bc364d2b9b8229e5ac36cb58f3a1772d7306db82738e0abe33657c94a66d483a714b2215f2770bbe2d68dc86e457da99441b6f39f19946e4d4894a6f34b823827c5ad61c1cf189371913524d2e0c1a482352e8ae628e3cebf98709dbce56c85c38273c753ad475cc79c40428d473ac9d8b5b220e09d6e79f75cd5f17330e1d618736dd129aaf82e6579da325348c8a9a2fe15e30c4f84d9dab99d6a3a66dc81ce8fad64ec29a50ab63964ed731cb29a4ed870898eb5acada6e20361c6e4e5890ce59b651290c899d6e7ae6a38e79870534771cb48651ad66b4c157c2be4dced29a3726b435a578eb72ca68779132e66aa8e325337c599875f5 (by decide +kernel)))
    (replay 7 9 11 0xf628c5accdb52888d69e529a3ca5347b3b4794252bfa9a29aa38d68d6a9ad496136c04055f794d69b620247ad493e9483759b0c3b52a68c88c8b52af8d48ed51d114cc3e258480abe5ccf287450114f2fe57cc90c95343caaf8fb2e6a3a666a85ccd4abe5fc9b94d102992137794d494d1e53822027055f3552964cb5 (by decide +kernel))))
    (branch 204
    (replay 9 10 18 0xfc89d8eb3062bebfba224e1b7396bf9d33066ae315645fc5fc5fcaf93753e1d119a3f7cc9a520b07068486457e45fc5fc2d475a6eb589b89c85ab72bfa9e41a16b229837355970426e51cbfc2e35718a1d1399045fc9b893911356af85ae3f0afa72d5a7d8c44e6417344ec998244e9a76b588985aa76e6bf209cad6272c398a272e6ab2c8856c57c9bc3a645d1061d0bb9aad85ab222be3bc9b991315597c424e306a3be224e62890518b9a64522bf2b08875ab1de24e89843ad5abeb5877ac23e27e59125919b2be5ac47c22273a8e5adcb30734a3d41a1c12d43223acc713939c87ad643643675a1d57dab5fda918322203545549ca1112276fca4227623e43c75862a4ee9893b06ac82d5212b20d54845650f73421b3a60fac36af9377dd27272e8810f56ca148460866d2726e43c9c98a2725ac1aa7b82077a3e31418a3bdcd4ed390dfbe6182182508628dd1d6489117dc9461b0eb1b923e6a8304a13bdd33e21822844a4910c11212843e49486e8e747c91355df49c4dc2451f21b3eec187d9aa1331d6db92722289abe09149df90c50c50c549c87bbe03bd1f1843ac87863a3e508488c38938aa5098a9cb9aacb221392d4565b905aa267e432294899a221d26460d0eb0c71d69b89c9ceacb82ef8e0991043ccd9cb0eb5ad130ed19118a75b5618a2d53b0898eb0ed305916e5d14e47e4e909ca264cd110eb050ba20c544c284eb11347e0d0693f29d8f395f0c5142999d30a10fae5b726aa4206e48f96ae088f9123ea33672c9d8224fb6ae310e9c62dc9420c24ec8885a8fb18e1cb6ac3ed3b0556e4eb284c54e422464818b28834c518eb156310556e4a135521565cd5fc1cb3a693a422661215fd3b0c549df958605 (by decide +kernel))
    (replay 9 10 20 0x888dc9115fcc3bea2fe1aa74b220f2a4ec8c0a0d6be235ac3ab216b47cbf9876a426c8f84d84db5615b3b5b9734f885a8d312728c7c55b2e60d336eb98ad2445cc5cdc126d3b1b9056b567c41ba8fb9ab581f634d017057344c26e47dab36e5fc7c5473061a623ec9ad623143ca397f17f17f28eefb5673c51c76b6e3bac3a763e8308b59f130607b26d3b1e40eb47dcd3e20d33be73d6b1c130e73d734ec8992262821e09b47cd31f673c3ec618fa93723e69826d733b5c12442d47d8eb2e63a456c3bc698fb5ccb58c395b2e674d3b1f4610834fa9b930d0f10f1a70d3b823ea6de1747d732fe698eb1f661ca173442ed590bbbe11f2be2d69b84fafe6984dc8f2be3e4eb30ee698aac88a56b30e1c1834e88568c1142182285210ed242bfc6220d3a2b5a26d5861d1f0c9c1a50ab22d65653b15b3361069221f4c130eb581a6b58dfc5306914ba226e3ec34c7d8eb74c2444d8af16b28490ab71883ac60873cbf9df8c4a15ad136ac10f0c113e284eb05087d304284eb21ec998747d6b0912fe2fe61e1f0bf9f37dc26cf9c3f1892c869df743f1894237e43c37ec99b75fd1356db907060d0c31d65ae316acdc870518b5623156db9285590df9df43c43d931591936e57f30e9db9a1ad8c5f11c10c21da73c8c4dc94237e66c8c4a11846e4618d31d626c6acdb8dc9470cd9a63adab8c4a17055903ea3e1420fa60a8e61d3b5cc1ce27dd127620d04f9a656426c478773ac9dba2d5ad611f5644cc87a76c183ac27dab744ac83ac564a16ad6b0d389f5ad3b7344ec24416e758a3285595cc60cb59597c45fc4d296593050ab2f39b75cdb9315e581539 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1786 : Impossible (0x1000000000000000000000000000000000000000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210)) :=
  (branch 186
    (branch 224
    (branch 250
    (block1863)
    (branch 214
    (branch 252
    (replay 6 7 10 0x61cd48396939155cd4720b3529b97f4520e91f228e6a4bfa23148a68e90a2abe20253c8fad67c8bfa2320b9a37210293a2442453b5fc9a49b8dd09113a73a8e8889d9b9134ae64d2dc9348c3973374945377c5475661d (by decide +kernel))
    (branch 270
    (replay 9 9 16 0x2d4c393709bb266a8f92229c830445460b0e9cb7224244464cc10dc88191f11f2d49b9b902d4db1a68f93b61e0319326651c406afa3e4ecc13b40e5a1f80d87305114e44e4f95145cc5cc4049c9ce4449bb2627226ea381de2d53957c4e5871e739c9bb26f883743753922b05bbe3e26acb988197351c404efa6e1215cca78909f64ddb91370db3be2423743ad3764c16a90a06a387c93b2060f92d51f1ba9cb0f01ab228e2d68f82269cbcec180c151c8fa8ab9b0e396bf8c396b4dda902b69c9aa5655f26e06d86e9d6b9a8e2d68f9377cc11f37487cd54e41018a51f3e4b99110bf8f8abeadab21da5640f23064cc91375114dddf0f914710157c80d4f0dd4dc49c4055f26eefab2d58d495f26e306dc851d1130720b9e1f21f226e769116a47c41aa3ac76a6e485b95640db3bd5b1111ce4cc39ced53c72d7f0e70b51ba1ba60a8e1f21b92bcd54cc3547c85a9d61b63ac609ba8fabe23e44476a6e0d52223b54f3be5fc0dd5ace757c374888ed4dd834e5e70a397f6ac44415b1ba8fa7256464c9d89cb0672d11815df1b91a9444ac87c8a387794f4447698207cc60a8edcab61f2af96b47c3541a6a797f23e768ad91f3753b4e5e7088b523be47c6e8e589dbbea38f989990377c53c8f88f9ba9d9da23e375114e43ce8f8ef89145456cf389d93921f51ddf375597c4222d484453727651c3727c5473569391f20611f7c42ddab1228aab20ed51c51c77ce7b068886e4d51b91822b4f90e7ab653ced4ec81851c888f956c9d96b06da8e5ac3b5834dd1f26515f8a4dd4e60361dd1 (by decide +kernel))
    (replay 9 8 16 0x2b64dcc090580899031d6ada1e6a93711f206c3a8e21e4dce59db0fba223e4dc82c61e1f7451120b56423eaf9372da374889b92b322827610f91561cd551cbf88f9da9c8e8a29241452d49f2352888a3a2b22aacb9a0d3a66b9851d61514534888ad8b515b3547c91161c9b87cada056c56d0f51d9315f2d61a69db0e19351c769114dcbfb9ae883a2afa8e4ecc0828ead96d3b47c8a7a7608a8f956d470d34ecb5a3ec38c98ed4dc18353cb50dd4dd1180d3906055b1a71273adab0b6bbe356a79f22fe56d3b13b21e51cd58a3be277dcb15b0e94ed1561c356fb8bfc3e72c73c69c9b94d6ac61ddf397058f99df14727705a2ab98b69372227c435622221e6ad3777e0b3748a8375f151d9302727ca22416b98ad874a6e9d86a8c51a734c618444793ac3a53b1393e51f0e9455871732224ec27288a6e1ba2229ba8ec9c06acc6240626e9c880ce956428f20911036c99b4eb984ea6e2e687b025fd4d0e9a9e58443c89ba210121e4ea8a0a7b0e51c60de7905a93e43e47690128e28e1aa44886c8f90f60c61cd3a7621f3ed473b53907dd393b488afe1f22be2c2326ada762030f69da3e0c356c99a411d14ec80d1f4e4ed22213ea7264d20c06a3a8a30e27660de718718379cf90fb51cbfb526089b94d1da43e5fc3e54721f34e73c9b89dafe76ba26a42fe5ce0b0e928f01a41565156e605 (by decide +kernel))))
    (block1894)))
    (branch 252
    (branch 214
    (replay 9 10 19 0x3264ec6484ed151155fd594846e4454c92521cb3b49493b372bf9d21b96646ac56d4719915eb985b8ccb7e8199224e51c2bc4d8608c949d733e451c51d7f5345fc5fd1f11f79c66c45290437301c7aad8778eb5cd4749d290d5c7a1156ace5afe28e3571e97f66c94518918a2a1ba16e3a4f9231455ab37eb9ab280851c939731f439e6ad7337eac94d14d2b2948c98eb3364a45649494d37e808ac8a69a73964ed4f5fce94441df1df3e52757c3be93a1e1f757c9d89494d6fd372510f92220dfa6e47d015346fce5a5320b0e2b61d2444a6a6647c9b84ddab57c9dae626e3ce40b18839e4a50fbcf0d89b9e780e4109495f4041273b55f15f4a61f1f726e79e038f55b66c13781473c15b835f322980c514a693782dbf0adbe680de70a6a6630e266f3c7e28a4a6030db4ddab4055f13715f8344a520c3e21f534ac911253028a685650157d0f8769338fc94bce26e4a60366c57c8154d1b92229092972c56506a054ec13a7c8af9155646fd4d14d4a429b0f89bc0641a87c94a0379d9b093a262be3b54529ee58946054ece95fd817340405453e48a94d16b14d5cdcd605bf086ccd87ca1b72d3329a20d29e76a7643e39a80e3d4a58179c1375ac535871cd5cdbf1f537228e266e58c39370dd3ad3b53de7445a914d37230266440464a9a4ec8888789db0eacb9a3966e4734c3a2239a6e477d594ed73093880a1ee689d8455b977c24edc8efc62e5ae60769123745ccc923d6e521062ae688b26a38808c922227647b01ab230223f72d01a1f56460426e4ed5b564a3bbeb98808a69924444dc9d9cb564a39b95b59b14723d193445b96a5f1 (by decide +kernel))
    (block1922))
    (branch 200
    (block1942)
    (branch 212
    (branch 250
    (branch 182
    (replay 9 9 16 0x10689b95f0e734e57ceb192375118141ab57c9ba522224cc72cdba1b6ac6ac2be51d291923b4c112928e15f29e61c73b564ccc519288c1b2c84ecc1b6e37e60d27075b6ea393307cabe22a4cc75a8f068a28df876b3661d3b03e9823741f43a9d6af8f989db5672c3b46e9d6a3876a6e3be1d6af875b9699a2302cd20648f92b22d64ec998eb32688c0aef81d55914d5aca38c5062ab251c49ca38c55acf919235628e6ad6b3b4534a396b2be28e4e8a398a35635651c9bad676a222b231460ced0df9da9d947585b78a4326b09111472d660c1da57cf91923a6356af98356461cd3a223a61d143e03222304d58c19ab22275a8e3a26ac889475ae05205455b71bf15f29e39c3053760ca39ab14726e999e740ae5ca218a404c3872dab0c5202dbad6202a38808b993b0cca4e6acc38c19ab6dd6b3049b8b99871ce4dc62a721b735672c6ad449829ca8e7685a8c50b99b718b0e9dadc84054d28e64821b6adbf15f1ab51cdfbcecc8b98dc93b21b57dab1872be4dc4eced80c57d933061d33bc3250f0ed18aaf8af90ec9ea7836c738eb74cc1c7e4dd6b6dc24e3b55f1271ab57d4f1272063acafa8e35651d3772c66cc39933564dc5acd5cb21372be64e1d81418a44d5f26e336a389d95f18a90c7a3a65acc18c195f26ec9c52efab22be1376ac26e99bcedf8c989dbced687583ad7330e9d89d8eb57ca38a69471874ec80d5f6ac61caf9ab1d351d6b6dc61c1d6b593b26e16b3155f6ac8142be4de3d79d9b19b0c557c9b8cd96b2be2d71fa3ec9844dab187089bcecd98243a818eb51c57c61c9bad63ce1d702b363364dcafb2620537475a8e99bbe37e0a13b45acc557c5ac3155f0648c56ac32462b26a79ce4dc6fc31c284c557c9ba661921924dc819333047586488198a3ace751dcb445f1 (by decide +kernel))
    (replay 8 8 12 0x1831b6332b59cb0c1bee79d731011f20db74cc186db96ac8db8ac92979d7344c77ce98acbe261cdbc0619377c4ec49d1319b4cde736e0db9cea38778e712729e89bce1b644d3372d110808875df12779d590db0ef9cb40ce71de88a9ed58ef89395912736e7594772c41a86d8311327618675a5222634d1121b1d6998e5877c90e333ad831df22299c5235a6e4485cb1334465179c29a20577d5913386c49c878a39d661c79d334a5d10d314f40c77d33445ab5fcc5 (by decide +kernel)))
    (branch 262
    (branch 98
    (replay 9 9 15 0x1d14a41f28f8909152063ac455b91131031d67db96a38c38eb22a9d8d59e70a3b965acc3c8294ab2051d0114744e1d7c44cc44dab96520a9a2666dc4ccc1829a75b06db84cdf173c484ac9110e8c829487452922260bce898e993316b6dc535cf269036d297344a61d90460c648ed39714bce27248207772d0f53413e904ed305f74055f0eb1391216e4e712111374444cd6982768c90d688a9336e5813e40b9a336ad5f3e451c6e4e71df1f16dc6e50e98379d5f5350106adcf1d6898c3a2a3066ac226af9b91d4356a69153252106ae3335ab984e42bc63a9a39e1278ccc191e75b56afa02ac857d131b939c64899a0222630e6ac61cdb49c1b6afa667c8466b98938f8a661b6f3abe8098288a9e30647c47cefa8e39e3a6d38e78eb51c51c9990d8a38e772c9d98353de75cc306a78649114ccefabe23e23ea39d33ce2521d6c1875a8eefb0e3be28e768b9890b0e3b46acc187591551cfb0fb35677ce756461cc918726647ca38e7187325117c4304888eb2031d6c3853488b0e4b28a5df6ac8a48a53979db95b41cb2764a48895f3042be9c877ce7abe949d629a39677d5f1592221829cca2f3ba239661c5359b21b3be40d5f9043be4443be949d6c18618619d61f2444948818c19f6ac87c929127242ac9d6efb5625249c9d84edad3971f8a6929272758ac876a4222688ca26045343acd69cb4a64179c66dcf7347448a50eb9629a44514a1d77c80e410444c16dce789098312151dcb8143062b2d69cb2033063563ec4e4c09d699bbf148c09391832889c9df03ad5f4a45cc4e51326635a758fb51cc1905e76e57f (by decide +kernel))
    (replay 7 10 11 0x11523351c60488a9e13922a26651d9319b444ed4dc22aac8e5a8ebf84459b10129a4a429af8a22b983b4534c95649485ac64be288a6f0e837e66d4d905cd1cb14d0cd95f4e4f92d42be51d2922225216a4e9153e43364dd473b4c109d8ed15f4a4c1147454c90ed0a39da60851cc144457ca68a6a2264be26e56d (by decide +kernel)))
    (branch 270
    (replay 9 8 15 0x397209208e59cf47a1134063ac7d88fb3660de70c15fdad815b906ad736dc5b5df090ab24448f5470ac91128e76a6e242444e59df314b6b722025b451c8a8a38c990357d013961d35ac51d9b3963eddf56431477ca39b930453c9b8df94f4cc40c60a8e64a22d6be229e1290c91da4453b81413979ca39f6dcafe13979cf8b0e2fe2fe75815e779da3acbfb960a3b972092979c1211d6e59da564b59111592d69494d6ac1335ac6accd8eb396a393b3b43b54d7c5730e99cb14d6ac53439c4ccdb252f3ae6808304818eb51c94a2609391320635a75c0672cefa8e4cc4cd295fc2d68f8578c736e9d8578c31e74a477c3ec88b6e61dd34e414f74cc1b6e61c4a5ab40c9987c851cfb10361d293acef57c86c26f01bbe22247ca7864a6e12747c9993777dd31018c12764453309d860a3e37288c06c3bce1ce47c6ac9491f57c4a5731ad61c3747393777c4ec4ecc9a66454c912917f29ec18a78ef4ece589c8c151c9b8cd937396ef9da1da4526489d95f1393e6c18c195f4cc26e76b561daef9ba28e5cc77ced30511814304272244535013748a816a938eb206454dd51c29e7d97318357c6b5871ce1f661d473155919211f66c276609390c149d731019e76b444ddf61c4e460a6e04cc81b366e8b51d63ed390cd97326e2e640ce79f69c982a39da13328e0ed3be60d3913951c753742064e44e481a8e2be3bea3a666e98a0fa274628ed0dd18a14240ced51cc10a79476b4c9445f15b5d1 (by decide +kernel))
    (replay 8 9 17 0x20390427320860c242e5a6662862a9b14bca22b73c74c8f95f29e3e2a39e72fe4de1f0809f314862844c7794f79ce79f214f904c1060b26f88628b993b0629d6a28e7a8e3cea79f2076ae60ed3ad1357c9d894ad62be888f38f3a22a7880d730f8b9e898b987d3bc7d83e2e798a3067d9d6a3937305b71611e7304909392fe0c54844853329e5fc305371f151dcf72e3d815b9051caf9370af8585131f61f675a8e5fc9bc3ed6b732090f87c9cb8141b75ad0d98a87dd10998acb0662c7a0dd324202759f2565ad8a5cd (by decide +kernel)))))
    (branch 248
    (branch 220
    (branch 182
    (replay 8 9 16 0x27249c61d05947332878cc9cb39c891427685084cd01534534535393b4c50d68ed1429c82d6ccbca272d6a1e4cc43a90450a72fa94d101454c9115099992b085091502d448b320fad68d68284db57cc195eada1e4cc226d58489f635a8786b5874cd4d404d5020673cdb93a61d4526630e4cd4d3251108918a332a68a68a68cd8c39275cc07b1e59b3bd3b09d8448794a31f56b664d6a1e3ec0f5374e4ed1bf33661c8a85781a55f23124e914faad66b43d30606343c6acef4eced2021874cc3b53b584c90332b98fa8ccbca914d6a1e4dc7da720d223143ef2a453ea878a11f6b09da24e40c8084f84785a3ca86d019031de584809ad0f4509da1393bc43c3326b50f40c43ecc95e284ed080b326b4fb1f4c951c0405bf49c49d33274c9444c1 (by decide +kernel))
    (branch 172
    (replay 9 8 15 0x82c29e51e3d905730ed4ddf508a9210d51ce3b5275cc7d9470ed4de1d1210ef324879378147d48a89c90128e7d851d0130627d43eadad68793709399243c87d3746619243c9bc06dbb9a1da4e4466914436f3886de743cef9cf3ed5b0ed1199df49c4ed0f56c4044ea6e51dcb8344e4a389c8cc850a7264ab64dc1012d46b4c956d0f80cf285089db0e24e30e4dd0339ecd8af824489354794c96dc7dd0d8fb893bcecd893905a06e58142449aa4368ccc96dce7a1e2421216acc95cc242768b510114235a87890ae664a8ea684e8a11220739aa50a42142332878d39df063c06db9cf356242df850a8e28e93ae664a2b18890901080876a6eaf844a8ec98f399303a87b1e440c75a3e1da3ad376ad4d0a38898e5a6ed5a9a0909013ad99396fab9e0c951d150809d64556103b5370c3a028f8c3a8e818a38c94843569b82dd7349c9083b473df56ad39089a724847db0619b30e9382be739221e439c73df528539242a39d60c951d1577cc5 (by decide +kernel))
    (replay 9 9 18 0xad9aa3245cced8141da6089d91315f4054d3153906498a1aa53631484324534c544418a32476a761ce3ec244ef1daa3911584049d015cdf713b2be226a698a9c8a68769189aa3255b484325111011f70608ed192dbc661aa3b457ca6a0262a7219288a9f068242768c96dcef8304efae6a380aadbab63141f49d88163156c4624623cab6908486054043144627d5ab17349c914dced57c27676879cd58484df9ab3b5b724e9d8648c121d485478c5610c51cb2448c462b5621b43f18a4e18a1923a2b99df8c521535e5080db7664ef83c8a1484d5920b9e1ad1016fd2126e3062e6c9a4e1ad0f2ad8488790fab983e9de2b636cd683c86b06b1f4b747c1e52118a15a1e462a6e2e637e69cd6ab69da7210f09118a5ba4e4dc30cd6a3e0c526eb98b991f11318a9096e2264f8f218a508348790758fb56d390899cf3ed614edb71ad0f2284628fb0665017443ac5a87594290a4ea39820c724e35a35ac995e4ec4ec7d8b98fb6b547304c90744619733b4c118a0e71dad581ce3d8aa62a0243a1925ce3118a90a9a10113a748c91397d420264982192304c544545 (by decide +kernel))))
    (branch 172
    (branch 214
    (replay 9 8 15 0x36f01864a0366c1f736e5b9da30e6ad01101b5640cc957c404407189011226e8449aa29a40640cfbabe64a1e09d22a15b28e93915244e90d54044621d4a3a4244427501074d5f15f51c3eaef9474ed2722a489ba21e406db9ab0dd406df94722a15f34ead8769ba454a3a4e64ae61471473257311f090912a38ed2021aa36e6acf3843c75b566dc6acdba07019dae684e4d59da51cc91930d51dadbbea0b9c1610380db707690327701b56276cdb9a33664dd13a66eabeb086e91539626e24e80abe11524e80ba62028f81d4758c9a02af8758a310131cdb1f518772c8abbea389d91f15f10366cc9a8eb098a1bf40424e80abe1ce37e7dd0332424e8091528e081a8e80a1e0e757c87ad6cd8df9012221736fd617d479d1499318a1cb1f5396a38d5404b514719b30e30ea3a9a2762454d30e866e31814750b51da3c85a8d29084e49b93b13b51c9109d1e51137436c834e72e64e449c579069ce908404dd2b65350f1734541ba69ca691543d4706fd4d484e59610d394d2d466cc394672d4740cc977d6d (by decide +kernel))
    (branch 230
    (replay 9 8 16 0xadabe4ec49c9d89d96179c6ac8c52713b79d5b66c049d9b26f01c6201924489156d2766ce9c3a2e653c56d3b26f05b4e1614370588750d857a1b82d0351c80d3703555f2843543749b9466482424067dc5b94318b364ddab49dbf13b10118a9b84ec5ba3e4369ba7216a0ea404a118a4dc2b69d937604eb1d33363bc3a664a6e04ddf38c50d8c1a1b80d9b6fd2779c2029b8cd94726f188405ab2e63563acb9a8e4dc4547cd0d89bc66adb37069f573d9911515b1de6384ed1519922a4661998c60b1214670198e33276ab68a5031131115cc6655b0c51da18a1d4ef0750793b55b6aceb1272c22e67786fd731737d4c18b98b9a032dd9b47c61caf8b09de9d84044ed1523122a7d5390753ac29a9393b23e488155390f223e4629393b244759126aab61b62e6462adb4e24e24e8182855b15f7d4b75ac834fa9151da3ea45476c063153b53cd30af9275cc49cafab639e61c6d93b53c6ac9382bead9a649d3b3bc28e49d7315f56c57cef173276a7a06648206d5983081b5660e032e7188088ab66da06af881913462c193b0938eb206276adabe24e4ecef089abe16e698af9d624e8193b3cea7ad6e88af90db0621b57d6b7d47d42068f881a4e206a3c624ed9b3741461126aab60cc9871880ea618ed8c49dba27d4dd0df9f5374628d51da13a2446fd8130ceb4ddb707449dae6462ad9374361da4de3313b4664de0366c1da1dab0b360fbc6208913718b6e462f3b36adb9629a3eac19a71f520333636e8cd8356e0d0768c9454455610939b76aca685cc8f94f80da712736ec1869d7333636ec1a8e34e6dc91374375370a10ed30636ea68913741daaf8374a316edf8534dd6dce79923a26fc53480d3b2d6db89cb96142648769bf3966dc9114d0c9184488a693b39651cb5224d556e316650f (by decide +kernel))
    (replay 8 9 14 0x79437e1ba2be1da9b93b28e5abbf02adb1e84044e5cf0ed26e24e40d1f14d1ce1ce5cc9b9da27249cd52244dc77d3b12757cc906a87dae6938e5a062be75a8eb6ba30e8354888142245ab3b4a3a4e6e8a39920b54843b4c9222b6c6228e28e4049bb5609c9013acc573d18918992454276cd9372722061865cceb51c09b9da32673912908a3a025a837e1462d54740d9b061ab6226e58768909cec9a6e1cf1cf69d5b39636e9d8e59cf51c8aae664adb0681f777ce7a8e14f3ee9c92760d73072ca3adaef8a78e5ad6e7a6e10dad6f38436cdad62d673d3728eefabe39624e4dd8321b0a14dd5f0af8748ed1d6325370afc3687b96a78af921a1f436f29d315f21e35639e6990f1d69bb961e53746483bc9d9d662b06b5b6e06ea4ea68e5a8e1929d90da1d57c1d4888889da325376fdf5 (by decide +kernel))))
    (replay 9 9 15 0x66ce58628a69dae889d8a6992022528a8e86c40460844a1efb9aa3255f7442d460816a374ed57d81040d8157cc9022547192afba2b0836cb50b50a39bae89da0db5343ea878af51c57cb53541123a222547354744ed30488840ced1cb22a739471ab0e9b36a3ac264adad68908d52e636e6043eec096a2726eac207cd0e9834e57321d3ea41a874a25f54e5cf0e7ae64e53b3b5d10909df13973d730779b726e3eae7ae69d8b08b0ae6099ac2c08b08a395b101b6f0f89bc16b98b9982a28b9ba2afb5a648336182db8a3b561aa87a73188e59cf41a64a9a1cf36e4dc4e49b9b757df5073c1a464b6ea283a9d627251cdbab6e6c1a2e60c953c3bc75a8e14772c9dbeae7875875a4e1ba31c75b6e8350e81d43498ae6840c31ceb51c56c9bb6e4e5f557dd144416a9089c85cc4dc7d57327660a72a3ba21d14ec4621732be3ecc1874276b9beae8a8e6a82d4d51373b450831439cb52243b4694854d0cda061e53ea14302a4eb989b97372c4dc73c3bc638e76dca3ae69d8df8939336ac4cd611011cb585476b4a699209b9daa683b4c151c14d66c9b8938eb51da71011d651c99abe28e535ad3741da9b93b2064cc37473a8e1429cbea35a3364ddf52021376fcafa6643a14631c77bea0a340c99bbe30547325115b599 (by decide +kernel))))
    (branch 230
    (block1986)
    (branch 242
    (branch 204
    (replay 9 8 15 0x2760b5b6e94ae61335cc276202afab2a7b561cf6ac53c4a5371732be4dd6b43706cb214f1835ac73c9496b2be2529b8ef9378cdab836417d435647c99839d271d640c99a8eb68fa85b4ac94260c202e7b567693b2529b881520a0240a16d4cc4cd4f1df49c9ba02d5abe1420d5a4e509f20a393b26e49d59284ed5ce1d2031139441275146089cafe6ac80c1a7d641120bce4dc4820eb51c9d8a3a4f1ea520fb49c1d4eb565d12421332431e9e70998f3ab31ec820c12426a8ed8157f43b348939330c94544a40a123ef3ad608929ef3a767687c8449daa398225290411ec827693b066d2723e43c73c82b59f248221eb5a52f3b02013ed59d349d451e728a73ad64cc7d4905e73a63ec74cf39ce5654f14516b1f69c877c486fb96b80e4149c72d3325943a23e41a93c821aa3247692ca417d54f0769f579d336ad5f15f1f639c3ac939131f51da878e777d474046ac8f5470fbb56938a38ed13b28e998ac94727693bce7d5615b5b9 (by decide +kernel))
    (branch 182
    (replay 9 9 16 0xcd8b99da48b6e948564d5129356768c9454080c64c7acdb6e949821d328e72db70a2873a721208eb30503272a39330a2ad656456c83444e3d09cc82fbb7e4cd5f0c31923b473a8e93b361134e493947266bf82267ca72c3860cd58ed57c2bed5a9a53c13e758ed081b366acc1a1e21e49cc91033561dac19cea3c62efa0218a2be7686fced1275ac56c3b53b3243244eced09da4eb5bce948e986fc9d9da37e31c44d05876986878eb4a5e75344a44a49d9aa41674d4d0dfa9a4ecc9056de71d6af857d9b15f6ac2b6619131d633693b7ea688aa767682264dd4d6ad2c90fa0d9044dc1d6949372762764dcc343c5349ba3119b1d339e0d13b5cd2779d6b77c32479ced15f3ce192dfa9a1923b53b07c89c93b3b5e75ad4f14d51461c9394f2fe30eefb96c08648455ab2316fced0df8c91bf3ce739daac87d8ad8eb3b52ca314a432474487c898eb6fced51c8f4768c14ec4061f70fc8210f18223e1ce9d9a627651ceb3b4482949f6f3b367d427249cf972d61 (by decide +kernel))
    (replay 9 8 16 0xf3a0540607cc522532cba21db20872c3e49dba61814e42bc75a424ede70ed6acc553db7183266276ac879cd5c1ac091ea42ef89c84cc3ed272441476dc229227588187da4e0ea114eb564a6851cfb2664ec938229d660cd20ed13936e7c915129192a698ac08564751923a5215cc22a4042fe94bce2b2514a78ada7651e058f4fa879dcb24276ac21a726e64c8ab7e2423050e860e3d1bf586416dc0c9584e5843c75a6930651cfb87c21e3b44ecc122a3ad611291da37e1daa38c9455211151d23b475a6f01b6f02847a3ad296dd0283b5392c22c2609210ac92130c3b53b05726e75844c5aceb8ccfb4a4875cb64c1a63ac9bc0643f2083ad612694861d66de721d0eb4848a434e90c0a0fb4861d483019cb09091f29edb919c0a9044861d79c96520890c3aef851ddf2051921da3244550ecd290b6e0908c19a5391d624302890a66242a7890939266944a79daf39de1333148a8ed0a13ad376ac22972d209209473362429063d77c1ce51d21482fb8b0877d9b0e751d21875ab0b0ab62c2a38ac9290779d6a38c19473b43556180c4a4af9473060d556d617dc5850e94787c28e4cd35c3ee5c0a19214228e43ab58ed4a451d613e44e43b4f904d275a8ee881ee0d0ed8f4b587d6dd2916b2766a9821cb8144861d66de749c77c43aa6850b3643a3a4b0b96f3864de735660c26edf8b0b061375645853b29ad5c3a396396ac93b1736acc190d876a422434a4aca4e77c3b54f79e0d0af8dfa424de1d07693709b9dad5abe3565853b15f26ec1c823066fc23e18636d271d676abe4dc5cc9b95f0584c7121089305273b5bf4ec2c2769590ed4ed4f79e036dc5cc1daaf93b25222a26e80ab20d55649dac2c998309babe0ad9861da75abe4dd293062c2484744b090e961354c14ee030d58fba1f49d730fba4e61e0372e055fe31 (by decide +kernel))))
    (replay 7 10 16 0x8880af9baa7ab2050ab2444223029cb51c9dae6ccc3a7d5d10c10cc9114048ac3a43e35ae79e730e30edb8c38e5afe4664cc73cf3c3ecd856e2b22b43e56ccdc06dbbbe27230461c998c50c530511945f56e407c84ed590b9a4e47cf922302b5b0eba240a4821df19b30e1da1a666d1118327619b30f0fa8e4a4c96de03905148bf8c1a4e4443b488a66f3adadc9d17d561 (by decide +kernel)))))))))
    (branch 162
    (branch 200
    (branch 172
    (replay 9 8 17 0x1ba1ab1831ab6a4793b40ea699831834dc9db0e6281ec8359b13ee68c187b7d40bf8e7ae6e68f60f26e9da5a8a107b0f215f39e61cd30c70793b4284eb1cf3ee1cb7357f1ab3069b8c18c1a76c39a6fa8ea62a720e7987306382509da37411f26d0327215e18e2727593615e2727586d8ef1393adf560c75314790604e7987734142e69a90d37054d2c27686a54d2c28a818e19b36e73dcd06dc6ddcf47d73306faa06a68f213944c24e6d8c34dc44c61a3e3bc12744cd6a9a7d8ea629225b85cc7b30620209f72c4e493b367d47534c3e876857c9d9da13e3a9a660c9b0eb0c1a4e1273365fc7934ced28435a7698318115b33630e73cdfa76d68c08ea6993a13e24e3d9f50af13934c753151107d4d49da2d47d0d49da1f9534d68638b5352fa8fa30857cdc8939a72fe61dcb0dc93b7d5cf22ad685a861cb99a972c6a58312766c462e5afe699150898d35fc66cc1a4e6eb9a10318e2dc1f56ace7a3e69ae626ed6818136e5ba1e40d731730d59cf5cd9b2fe6986acdfae68a8b99bae6b824886d8fa8fab9e818d30b70fa32640c6a4c1a4e09b66c37ee0ae624e1cf37e5fdf540c49c37e69d2739c53461dcb43c9b56c6fd3b306638f60b71731cf37e9db5a1b618147d9b20616e9d9837346b5f1244d4a2a1bf306173306938b9b6e122c08b998340d9b7342e64edf509166dc13746b473da70fab0ee58b0b7e60c7d4d6afe0c1b9a12730273cf3b9a8f922cd9a934ced274e9 (by decide +kernel))
    (branch 136
    (replay 8 8 15 0xe688142a942073cb9bf256b5a16a3adcd18473435a6a4b51ce3093a74874826c173705d12b4ed0808276b993634c9f5348142b5f91d61275ccc197f23e69b3674b9a2022742747695ad68f20b50aa508ad93b2be0a27695a0405cd7e4b5073b9e57c5cc39e3bd732fe4ddcd7e4ad2053e2d48c213b1142e657cc71272063ac9f2053e2d48ad9ce3093a04f9a639cc54e431c13357cc72745a86d875abe39cad04d8b995f2b4ed4e457c9d8af93b61c37efc9cf66c3b57f057cad1731734ec39c2b49f57c9b3b53934c797d41da2dc7d14d2be5b457cb6bea07d13669b5a2e61a62e6e7b062dc2b49f04f9475b46b58326ced1e4c1 (by decide +kernel))
    (branch 118
    (branch 116
    (replay 9 9 15 0x12723ecd9a63d93a15b73c73dc119930e462d588f8a183430e60c4dc61ce772cd59cf90514beab68b68fab824dd3b0b9b9e3366acb98d5beab68fa9cd073bca1b7905f55cdc15345341372bed5a9a127534814af98347d9b34c4542417d5029cf07d5bf352939a6cda9a7389b91f1de1272b4c1a061bf5ccc388192713764cd4abe60ccd9a6069a6e569ce288d64886fd5f15f60c34cc38705f55348a92209db7e6a54d102a761ac2b9ce4e8452905f540aa686fce687393773d4735240a4dc9105babe60c2dd3b35269a2a508a393b09db5a5b80ae778b69a94dcc318310f24eb996e50873ce0ae61426a4142b996eaf8c98d6b0e30ed58b0b7e16e9c9a94ec5b47d5cf2be39e2e6af96ec19a6608fa06ae0d40acd93640a8a86de053eac18c18c1a264f8814d6b261b6db89f1bf3568a81b64ecc7139794276df9ab7d5c15357310fa1d40a30634cc122940a1ce40cad17335661c7384f9a64db4e09dc0702b9ed68815c12416ac7e5871f124180db71f93566dddf093d4780dcf7d55b0db9ab69c31d4717336e61c31c73899a8e6a431d736ad4d1ab127136638a698334c9f09dbeae786dc4dc77b569d87946ddf51f56a4af11319b4cc9b51cc188998327cc15b479 (by decide +kernel))
    (replay 8 8 15 0x2e6f28b68b6c3ae88dc9ab3f22e66ae297d43cab98b9bea2dae89ad3043ac2e6fa95a2da60c2b8d58b9bea3d98a15a0d5c52818c351c9d856cb98f62b54d24447c5cd3b35a0cd9b6578e79bf3ac314814814551d64fabe07b3ad47077b7e9d83191f60c3acd593310f1f64dc62b06b68f20c1c864870e8af93b8c5e51831c15ce0515b1de1a68fb5a3e98218326c3064d9ba0dd26d3b0ad96d3064d98a2062bce78d69cf4ecc18e0a9a568c19ad1f54ec6e86a5ab14726e5fcb9b9e7054d24447c47c77ae64ec5fc0b6b566d83bce7a667d95e26e2dceb5cc16d5cc382b9a662da7595ea3856dcf1d624e34c27ceb1271d634ce79368fb061028b523d7315a1a623e638ef20530e6dce796e4da763c82dd1f0af1d6a393b1f4c174539 (by decide +kernel)))
    (replay 6 8 10 0x4784787da8e7389996e1220aa0e726c790fb30e39a61d5b063a6661d73245b90c709b3ac61c7583acfb6e4e751c3e260c790b53525cc6e4e7244b74e4c5 (by decide +kernel)))))
    (branch 172
    (branch 212
    (replay 9 8 16 0x43a1c18741f647d6118723e8898ad6866444cb9b0e1872e6226bf937535ab7440ed4e488ba21116b6518146645fddf1031872fe4dceb6dc61c40c75b6e445830a6911315ab8f424e629878a5cd08a50f73460d148a3b9e6fd730749116641612230eb3243a445b760d5f0768dc8a3c3a8aac2c38c18c3c3a8a48741134e4875031ab3e2e7a8e18a1d27696b49d99076874a4f0eb6e37e8aae66e84e4889ab87443e1d688b6e2e649efba1f6ad830e90eb1dab091161d1f09c9ab2841429c8b59d2f887c87c9423e24ea229b84e5ab139050a7257c5ad8786c5345ccc3ac28f89b91f241585ab87418739e454c9a8e04dd031cb2bc72cd344ced22ad5861cdba415cc1ce5aa416ad1f874e911f0b59ce3ecc540a88a295fddd11f20523eaf818386c4456b7751361c64c6fc6fcef14d222afb6e37ec3861e33101b6f1ea1e2bed5ae629a0b59daeea22222356b5b82183356768c99d2444a68d5927093b0642ed5abe1da2746e84e9d6dbad6f8a6e18740a222d598a27618a47d117745cccd93b37e37edb9872d64445349b9b737e5ac6fcefa23348a69111119a5ab7047742d630675b6e28ec9c0b28afe3965fcef9878a5f5 (by decide +kernel))
    (branch 230
    (branch 192
    (block2034)
    (replay 9 8 19 0x13970462831c878d34e4315110faa8e21e202314fb24e3255b069a4e8886d8c30ed34c628eea3132422a7d5130c53ac454d366d1f5843248790dba21924166dce7a1ef882063ad5f2848084060d3e2e78938939a673cc54444449d9028648d31d7189dd075b6efaa3e23182c277058fb0b756c416748b747ddd39e878325bf1189928790eb9e21e73c6de317d527585830e7b5a66c2847c8dd103325b701a43a93b31466c9d8815a743c063336e09121a743c7b404e7818c3da021a636ce78eb4ddab2d4ed0af18a41a3bae896a7c869c9dc0a0db1549dbba34e5ac6d9cb276f8881834c63c0b189dd03ac62faac26487c81ba3be053eb189f1324a14e41ba6487c93a1928a818edb9de462d58639cb1376ac4ddf50db06db569bb36e09da41a7d40d58eb814f8b4e73cb5c1a1da5adf57041d34553b7e5013a412766c7d4ee8ef09b57c508c54e47d5cf34c35626e775cf34c3a6336e79a6939f203a9424e847caf9cf4e4b53ad115cc0c52bc5a9da13b2bc6285796b029011dd2457d431477430c898eb3970296b06b821dd101b6efa864c0b189422457e41832bcfb1bf3565ac1a1da15e7d89d96a0dfbe65ac1b0286aced10327624e27647d0f08196e30c47d5f6dd13045462a267c9029dad5ba25086283b6053ea508454f99141dadf84ddab15b39626e9dbe6ee83b5ab36e26ef9c0a21e6ac3b4dd39eb5c1ae0a9a3ea1da0753147694224e7d4f91f548a2e674c34c57b561b60ef31d3b6dc5ccd58fb49e053263114d27677480bf2b081f5391394042029c8819273b4a106388196a6d881986137244579f61ab4e41a49d0d5a9a2766adf52443e42bc48ba21376adf51d4d3315111dd08f8879031a6768b53246fc276939924e85a8818eb18334c9d4463109b9131271d640d4713b47c8abba16a915f50dfa057d466c37ecd93a8a85a88a8c390f47c9d72e0d704e95fd99 (by decide +kernel)))
    (branch 224
    (replay 9 8 19 0x1baf286e86e98702b361e51bacd9f55fc3743e4b508f9da6287c8cd9ab40a7684898a4041e534c819da2d51f2dd7307945360566c18615e1ecd33b430c699ce11f15e1372bcb7224509b6c3861c36c758c357de543a1db0289b95f7d57f07cbba2d6fa83ea26e7c9122859936d732d41422443b4455bf60423e454285995cc5cdf55fc1ce1b639c8fc3a2feaf96a245872d6ee9ba07696a284488af877c39c5cc758db87940cb77dd5f56c8f93760418e05a818eb1a67d55b5ac1daad9370ed47d87050b3261c284fab560e78750296b1370f944c73b0e30e5adf577d7f774c54e40dfb3264cd5abe057ab68791f61ca38cc8a39ab61c699423023eab58768e723ec397f314244c08878910916dd6b2fe0af4e587375dd2051810bfc3ac99dad6816ab99810db1da1da6e8c51a63565cc8996ec3bba272d69f2b08769010a10a113a7cbba03ad5f2d59916161c5857f7d4604b59870618db1a68f9615fc24e5a8af13a1ab5fcd316113ac39f219b28e5fcc3922d68cc8ccafe6ac73cdb97f5ac0d24e8af1222c269b0efa98a888455dd3ea17f454ed08abba05857f3b4b98b9a3eee9226e830ec09611275cc302b98d38dd61d1f774302eea6e40a3f28155b3360db12726e61c0a3ba7d5615fc44c8f88ab5ab9a9a5a8374c396b2fe07d4ed5fd0347ddd0b59ce36dad1bf075abe36c66c36d8747c3a66fc49c8fb9eb98b9b0e23ecd97f34c2d53710296a1367c8df8c998756cbfa2a73b5a20b30e6e88a9ce40c6991f77581274e9 (by decide +kernel))
    (replay 9 8 14 0x874fa857e316043724a250b32b980fb1ab3b4356af9f9454c904dd5f6acc56e5735344623f28c5730a69120b530e0aa939928a88f88a94d57c7751880f62a9928aa4e76b72c09d224e3242fe51cc384e86eb0edb9bf91437f22bea120a5179439cc52453ea64b3213a142768768e731436c535ab1da1b612761cc31cead87d56b40cc96ddb977479474cdf8a3afefa81d2ad87485ab32a3828ecca4e64ae60cc992b9a3e43a13afaafeee8b983ea3257349d5b1273567788c5e5064ae6ee9f55fc2247da8e20634c775ab47cc56b5611208314e70dd18a3ea64a4e47c3151161c1ba3b4fa9920fa9376aced18716e6d96a1ab2d68a905a1d7d4a10a13ea3743746ddf5325611cf36e1844e85a89d454482e79b77d4e91f5445737741b63bcc905aa021bf6046ad93080bf2c386aced2d63265aca69de2ddb70d3b6e36ed5914b961b769ce5b0e08096e16e27d036dce9ad69399274880a221df23e1dd3246288088f9273255f6ac23e49cc9088a4e80ba6127324c9a8e101147325936fc64c3ea8098a11f36c898b5a0640677927325b75cd616b5f1 (by decide +kernel)))))
    (branch 136
    (branch 192
    (replay 8 7 14 0x2dadc9a90b988f94f4cc61d5b26edc82b64cc9d18adcc1ae085cdc1028c0ad4bf2d684cc9d0750f931430e5cd9937223e13a72d332e66e645325610b98b9a3e122a7b361d261d7f09157c3a814f66c66d5b2d48f9d24e87c98ae084e8c526ed4bba16a1922767c93a2767689bbba10f9371a4489a630e73d3b31440a4e84d9da0a262a421dd32419235ae796e8a4c510113a028c524e98a7c809d8a537775a960c0915cc4edad3065a85cccd89385cc8fc1abfa9a5a9da33635a8344dcbfc0a999068b98b990fafe699372020d318e19b31c9b276b9992fcb7e26e3f29d857ceb27617f8359b0af1d62c2698584a7b366a4db96ee5a667c9832745cc2dd4f23e12711f16e48b36af88f93e6a42e63366987cabe27657ccd96e998cd9a935a2e661dcb47d7f11f4dddd3a5cd (by decide +kernel))
    (replay 9 8 16 0x3061dd307068909d330702afe0ed5fdf505687d0c91a619b40c6d8eb1843e93afc9d2306f8874807691f34cb51a43ea4220d2d48349d3a5cd70414d0d6a76b9ba21873be3052106494274bba1f9284609017d411f1daeea426b41876dc9ca426b5f57c599031c753bea683b47c8eaee8748508c54e5f57043063a81d4f8bea1f17d4ed2841ad40430e2e6206b5b6e4cdf57c4c90a11dd3ea649d24e8245ad3066284e5f51391f61e4274c96b4c1982dcada017f2d54d3a5f97343246d8c3034e0b1da3bcbf834d3b405cd17f28e18e18eb98d33b462a421b716b61ccdb9a64b32fa80b5274910c712139c39db7034d6b30e5cce749c6dcd59b92e6406cda0630e26639d9336e14766d037d47c8999b70739b757c7d54f40c6291f0f8b0e939b664b32ee8c98bf899bbe1f23ba6487c98a0c53e5276ac14723e3bd936e41927cba2e78488568f220264b6e0d318a36c82ce7a76fa8405273e473cb51273e22064cdf51470c549c8fbba64b32b98dc902ba226647cdb8bfa0618a34c5b922ee88fb8208f94f482ee9cf6644068f94f6ddf566dad5843b48141db0eba23f31eb9a2da61c7342d44e91498a7c8c13730286e56d1bf5cdf90dcadaf8b5a23e2da1f6bf889a9e5ac5fca791f5cc3ed87314758308c188fafe61c9b93a74928857cb9a4e0b56ad374d214231539874fc8508d698a2743ac527c84e82856d07dad6bf98a60bba0768ef37e226c3ac20ef1d63054726eb58b5a055fc2bed58c90c91da608648c13156d48426e13a13adb914b96bfbba1d630e396999932bc76836e266c9ca302a292756d3a426ebf90b9331827e4cc8f8864bba7e460b6eb9851c36eeea766fd731dd024f0da0269b7e1d61013adbf3bd6b61dad7d5a9 (by decide +kernel)))
    (block2061))))
    (branch 138
    (branch 214
    (branch 172
    (replay 9 9 22 0x4ec9492232604d8f2518c88dcafe61c9116a9da0233264cb99813e26483483493618a3ca4230261c448604c3851ce716e28c7940425225273b02252c39226284628797f60430248b220ef1aa3a65fcdfb9ac0b827c4d496a0e9c62c086e4fb0fb734e9bca404d48c0829ead96d3ed872e6f8992a685a85a99209db328093a1f164432573244244644e696a053ce7245b909dbf3188df98710101b69391f2d44f8b766cc38c99cead97f8146eb8206da4e5fc6e82fedf9d34ece7245910dd322f8861cb9b7e74c6fce9894928a763b6055fdcd274252a79733e224e46225302afee6992c09d21463721bae083cb9ac08734f8a9e09b644dc8dc860631735cf1f1206c39f62da3021936e443aa7b9ebf987704c89ce35661c6ad5f37491074d5f3529d8814fab9e739913721ce3230bbe2205744c88a3b527c4af101118a430684495f322f8b321b939a80840518bca202e6ba2704112814e77c48142db02be2c8b561b9101242afc6237e15e30c4d889aff0287399b1df37302a9ee09911f729e102beeafb22f8823166e0573dcd60448472ca39ab0d347ca684d836c61ab65fc8948451ce59dd35611290a27028815e532273482d02be31e8774df86acdfc2ef8cca2fe3a272df11ab106afef9b9a13615e2fe9d9ab16d0af5fce71b644a43028e0811f80d5b1912029d8c09ab27689c0ae68b699116d32289be305c623526448c5df0e79cb416afbca32672df11a93e2a6c8232211f774905bf6a420334c66ce5a268f90370477c80d917c61d61cb503badc9028618df9d32176ad031cf36e42ed59a6a7c62c0bca2fe1d33e718834ce91f702905918c2e1a63ec44d870fb0d313701a1f02ab6c0b9a081b6e416c386ddf741615f0b9dd43d811875b5f132539 (by decide +kernel))
    (branch 166
    (replay 9 8 17 0x74e416e46e41b660b3233264be207dd911015fdcd382dc8c896d7c5d101333a6af9872d6e8c3eef9f11dd39e21b77ce996b1f113970480ab65fcb9c3ee684dc9a4ad073d5b2fee096d2d5df3e207cddf1934161f64ddf37dd5b31ce7826d5b266c3b9a074b22ef9f1077c2d5f743e5fcdb1aa448e9735998c474c1738fe1f15b3a630eb991fc1718b9a4ae73dc16e447e3a618699874a4e202ad8c3ae718b9a2e6f8992c089b9876a43e217f21726eadbe673c9950db5674dcd053c9b97f2e6d59d385db905fcb9b570b8486d59d385df11f1904c98c487c77d910ad9d32b46acc39370449aaad9d373464864be31890f8245ab5ac7dc6dd20c3e82d810e5afe1b70fa0b20b3e6c8b0e187192c0ae6dcc0af28f88e69f1352cc8bf85fce9244ef9a90e97c5911a90e92053527cb22105a656fc77ce7932b7e809158dfc165fce90e5afe252ad83a4bfa6647cdfad70fc820bf94f6acdf880ab70bc7ae68d488ac3e6bf8bf83ec23edb97f36df349d5b87e410d59bf2b70bc7ae69923e21f21aa808e97343bf029cf1df436d584a30286989961757c9bb567c85fc793a5cd7942db029f1057d7f8143a5370f8ab62b705a4ee699318b023226a4182314f951c3e2d48d497f1cf51d3b36c6483571e9f235681447ad59f21e56e4814e6a521dd352f99cf4de1f36c3e47487c4bfc2e26f0f8bf9df814276f2b9e1df8143e4ef8efb9a9bb566dc621ab37e815e50e7a0b43f20882d0fa6f1eb9a42e7c4e7932b5626e7344dddf81631325815cdf9 (by decide +kernel))
    (replay 9 10 17 0xa38c892294918894b026e4302949476a4c91993e26a4648d49c14a4c10c9382122c89aa3226a48c41229b86089161e1d70410696b188304704efb563829dc62644ed814382af8705df61c61c608c88fb1ce3bec3a7676c3ae88304306417950eb723a26e4c90e8882cb51f54cc9b15e6454713b13b2bc3364484d98753caf8c3a8e609da28e64be215f7348c46442d57f2b702b7240a1cd90518920a3128c6e605225d10e71e50a31d626e48b8240a6444cc3ca705333ad37099b8264466434eefc0a1df3adab39e9b96a0698ad9d6db9ab39e9bb9a6dabe16d19b20516aaf93730f18bca6a4483018488ad8159139ab59f21dd644e689bb822413bec89cd1377055f1a9382382e6c1a948dc90d9df15b2da5fc7c4734d5ccaafc2e0d21363c838277ce7ab65fcad4ec2fe5a85a85aafee691302c6216e10ba7627702b82bf8b682b448a76e0b0e382e78814bfbba2daf88d58568b761c6e60539ee0a9ee89da08155f259482b6b7239e53c77d3289bc822fe36cefc0a3be13372d019df81532b56afc62f28b585fcfba654824de31030ce94cc7d820343cd321f4cc74c9b8e9a034ccc38c55b8155f7345b45b5ab7c4c960539 (by decide +kernel))))
    (block2091))
    (block2110))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1.H2 := by
  intro w first last support red134 blue154 blue194 color210
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000000000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000000004000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 ∨ i.val = 134 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
      · simpa [show x = 134 from eq] using red134
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) ∨ i.val = 154 ∨ i.val = 194 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩ | eq | eq
      · change x = 174 at mid
        subst x
        cases hm : w 174 with
        | false => rfl
        | true =>
          apply False.elim (avoid ?_)
          refine ⟨true, 0, 174, by decide, by decide, ?_⟩
          intro t ht
          have ct : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by change t.val ≤ 2 at ht; omega
          rcases ct with et | et | et
          · simpa [et] using first
          · simpa [et] using hm
          · simpa [et] using last
      · cases h' : w x with
        | false => rfl
        | true => exact Bool.noConfusion ((support x pos lt h').symm.trans off)
      · simpa [show x = 154 from eq] using blue154
      · simpa [show x = 194 from eq] using blue194
  exact block1786 w avoid ⟨hv.1, set_color hv.2 color210⟩

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1.H2 := OMA.Green14Packed52286.checked

import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H2_R1

-- Credit: @n1stal (PR #175617)
-- Adapted to check this branch separately.
/-!
# Physical reflection class 2 on the 349-site board 52286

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
private theorem block837 : Impossible (0x1000000000000000000000000100000000040000000000000400000000100000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 162
    (branch 181
    (branch 96
    (replay 8 7 15 0xb995f44c49d5b0e7a4e1b637e0ed6fcc1b9e74d1361cef073d0124eb98614b760c834fa8b99838647d45ce196dcdd53c226768454db14d13b6b4ef1f40939923e824edf9cf2bc4f9da89836d2760c6b4fa8a2568405270c96b4c184052735a834c1be62c227649df335a8a9dd30d7f21921a1b67ccc18df8dcb9e6197f2b537086449cdbbea33306a020556149d906b4e8a84fbba6e85cc49d5b21935a7d57f404202e99852193ea7757f4547d1011d30ed73d73093b7e37ee08f39bf6e444c2263329d9de3e874cef30db71ad0d5a2622682e036e438274d1305580e0d69d5b26e12722a35676893876a721da835a77cce78aa35a7d44048a8fa28afe569ce30661c2b43bc7d1d318373c53dbf1dd730b54dceb (by decide +kernel))
    (branch 191
    (replay 9 7 19 0x112639da1b641a7746d8aa226332113664f9b9e8a9012d4dd0db0c73bc2262d50139c43b0c85ab5a774fb0b9c320db865f53ba8a8fa063a2624e834fb0534c744ce7222f384ecc774c44c8348895f49c1b635661c8a9ce9db5b01816a9d9019f922a739116b4226639118342be31d1308998e9d86fd27022b2b8b0c8adf98e9d9f64dc44c31c3e8c211331c5539c45511865f315f1f3865cf073cfb226444c760cad0a6a4e0c91012d4896b5068d5bea7740374c76ac2846fcb57cddd58515115306889860c29069ba93a021da2d42e70c9ad036e655cdf53241738761910126f06844dab7d4dd06d8d63b4192d68a689db5b0c8d5a750db995f51f4e74846fc535d31dd73c864fa9dd585150454c330656a220c2c3b0c8648b98dfa1f21f69df33a660cad0b51923eb5a1a77cce9880a9a60c665cf22306874cf98fcae68a911774fb2bc6fc35a83487d19c32f9b6e07e54d1bb0c8ccbea6b5c179c2e6a68fab06e782e680dcf585dd40c3746a8f98b9bce73c898db08739e61cef2d429a454b516105aa0260cee8ee6e9860db0f6638f39270b561c35ab09923b893a220e9abe7d5b716179c35ab0be618e29a77b0e1bf3eadb8a6a1f61c40449cdd79cc18ee444c308998e35a834665f530c888665d31b72314b2835a77ccc39de4381dcc1c9e3eb20b9e5682025a90c9bae090c9f5173406d69dd58449c69df336e2193eae096179c44cb9901bea775cf40cb7044c5ac32332fa90c9bae090c9f5064ae6d68dfbbab090c8ccc1a4eafa8f9bbae79112bd33 (by decide +kernel))
    (replay 8 8 15 0x864fa9ad1b726e1dae7bba0e9a9a24e868eb0ef4cdb91cf1d3536191cf37e41673d333a6fa8768938eb0c92bd5b2664dddd61d6106fc40439c81905a761f582ca1192adb6e74cc757c6dc999bf12713361c63ba67784e4405e740c6fcd5881b6e638202dfa4e3ac285b72dd4f061dd311324edf95a41a6e81f639dd36b4375dd45429ef39bf0df9de1ba20664a9edb9da20b6fc4e5e71bf080b7e77ba6445332bc6e4ee901a177d44cc80821ca798e199404af3b488c1a3ba7d62973d85 (by decide +kernel))))
    (branch 193
    (replay 8 7 13 0xeb44dbf12720b4cc61c4ed330c39337d4dfa728a4c709c9b637e81905a66259834ee9f34527d95e0d52bc35a7d9332b44443a6d6a025a9d60c744c938939d660b4e15f1da44585322e7844cc70afa2657844cc70d5a2657a9e15a888c895b222618939cf15f2bc6b50114d1912246455b30c614b99373b41426383493e322444c31ad1da579cf53d031270551ad3ba3e879dbf224202445bf7cc41a8654d30a775ab31c49c6147698ee7832488b5a3ce2652245351495ad68dfbe70c9dd1dd3e63b5cf2bcfb1910ad4442226397373c44c8897339e578938df98e8a4835cf10dbce222f99cf2bcfb4cd7f (by decide +kernel))
    (branch 191
    (branch 153
    (replay 9 9 17 0x6d9aa1b603eb3214d585f330e479ad4ecb506d9aa35a2266b53b1b65a90e089a9b0c8c28899ba5347048899106d888b825a8b99c13740b99bb18b7e444fb17312bc62444fb965f369e0d089abe41680da77d42036fd617745cc8193b6b4b70af8b08889611a45847b4ecc70b0a2936c44430edf8db2d461e294edad0444b09b61f69db5a08998e348c8cb2444272664db1de0d2594eafa836c36d3b406d69f58a5a7106a26226a686fc646591c11271ac8888c4692227da597ce0d2037d5a71132e6222c3893888b0f1490f94d19143e462f991169c0d2445df0692227cda78a4fb276d696e0b536c0db2d55f0db3ce9db5a0e9c3ed685aa59834fa874dad3eb149110fc86dc52d691124549e4452cc1af9b4e199875188cc991223068b08f99d38a42d53b222d6882d0f9d323143ef9b5a4446652c922a597cc88c1ad39f64395a41a22615f44c835f32225aa9a16157c103202f398757c5cc405874ecb56b461c6ebba61864488c1a07965986e19222a68354618b09b62c264abe2e69db5a37e445dd0e0991834ee92ca51406fa8584c96b47d4ee864b5b1481b664b5a1f94d7228b98769423826eca23232cc1a37eeebe615a88b4e0325f953619080b3264488c1a2c2ee8b0911161325ad3ecaf (by decide +kernel))
    (replay 9 8 16 0x10332230a76c1a10c8d584edab8351331c0c97cd730d5a270695e7d8f2831dab44c44d01044dab1614ee197cc889862b6432b989c8ad973276fc96a2b6191865732bd035340af5ccfb057a0261880a060608b51d34555b30c0e715e2d5f36fc2d4324644ad2bd8744c37eb988a8b9a4e226c396a036d852d489173049e296fdf33a656830df31bf5cce98fa579f60c922411218680b7e5a82d4649016fc7d40d5f0768fb4522e64048a8b09113ecaf2b422a898585f349c405032e65a82023e9ce5ccc101bf455131f65795a30418e30df32e65ab0e9db5a1152bc057a02455bf1613b5ab44c5cc44d874ec36c30e8998e036d73325ad027c50a2676831d1337456c1a6081b664b5a2e60c915a89b0e2e674c15a89b0f2cc1a0db1876ad13452fa95e0cc889b0e5a8899994520c744d872b5ad19925936f01a297d4226664c396a22666444d872b60d03e893889b0e56b5a0a115456c1a60840443a964ad455ad105a0396514bea19930e898cc9872b464659834af39d5b0454b996a1731152229d98e56b5a1150c95cdad2bc35a6fc16adf82d469374568349128998e1922e674e592221bf4d72283b5850b98866eca24445346e8ad2232cbe657c1a7d84487b039d5b6646915b2e676836cb50b519227c0aa509ceada9e04f96a3480b72d4698342d464b5a449f605b992d68a7bea3e90689d88c5395cdbf1992728a41da9cae6332644e70b09ba2d4834fa9ad3246b4fa83b4a1834e753d5b0888c96b429a3329655b1a60d3ecaf40da7024e29a5cd8739e5aa3e3e637eb9a2a3e66b422adfae623e6495e444fb16140ddd (by decide +kernel)))
    (branch 211
    (replay 9 8 16 0x8091519120244cc736d7317317361d3b09cae60c91da4041923b4155015ccdb614c8a9e81863903231061d4d6e62b093a7274c4e4c8b7f0686fcad0890fa5a8c28cca0661c93992d686144e44fa2a6386fd61375dd5cc61c614e9b5a83429a74db90a6b721014e4c8c1adf8585bf77416a80880961325ad5ccaf3ec3a635a80ae60809b627c648374e7b7e5bae6a7827235a809916fd733ec19235a80ae64ed873ac6fcee8c39bf452638df95f0e98b9b7ed59ce1b60308769426a8c93bc454834ad36c406db9d36acaf0325b73a6d598ec3a260c3b7230eee9bf09dc16d686148350120d2b44fb5635a41a56b0e8998e10eae641620b6145358739ce7c56dc882c416909398ac82c82e2b40674e59614c8c1a1395cc324e711327ddd1011872e62e6202c3b725688a4b0ae664b5a579f60df93931c16a37e50a727389f1992dc664a79921931482d4db73c2d46fc5a86d8ed2855f1922020a10fa9ca9e7381da73e2b6e4ee8cc93920b20b3a715cb306880939161325ad3ecaf614c8a061732d435ab989d97335a7d8e985848f5cc5cdad61cc904557332436cad0c895a449aa1cf5cc5cd4f30e3ec9f3ad5b0ef2022e66491110139c4e4b99874ec2e661c61cb9be630e5ccdb4e42e6b081f53b614808834fb1874ec5ccdb4e4c728435ab08774fa90586aa2650a720d537f1886a999834fa8e9b5a80ae62c20dd1dac2a021733240ef455392845cc1f587404d50b9a02173584c9101161324fb6b430eb085858707d61430ef29429c9059d3383149cead95e15f6148885cdad1d37d561044c9d98e20336c7d95e7e5871bf6646645cd616b46641f40fa8998ec38cc8e09d361c87105b8223182ddf18774caf0b0a033a6d69f58a4e756cad0ad64533 (by decide +kernel))
    (replay 6 7 10 0x2e6df8b98b9a9edb837ec2882dbf645e70c2abedba660e9986ad8f2a661dd44c2c2df850b6e3ba9ca6637ee9abe4ed8720d432276c390c985036d5b322998e98eb44d8757dcf (by decide +kernel))))))
    (replay 9 9 17 0x11316a29a2a9150819336fcc19a71b949c27661ca318ec2a0230a2e622649cc902d51313324e2a863a2ab99421270a105513b2d4892bc30f0fa0b30d5b29e7383257310139d856e50d14d0a78b9a9a05aa26e0ab63ada714f1735345cd331d622b61d18ab6ef853c61c2d53357c226c39338ae0b127276276808535730b5146afa260fa29b18a6622a7583e83e96a40b1883e9d6adb4ec286ac6ad135d4416b9889c8a1ab44c3b4c3a455cddf5345cc6ad130a116a20b20b5cd7530e3ea060a349c1b6d598744c15cc386940c5cc43ad5a260ae17353c6940d0591986910ea0b0ae3ea26c395eefab61428c4536450a6c668c4536452bc28461c44c64ae63e8648af9428c4536452bddf4cd7f6e52132220d1151273ce614ed15f1a72be5fddf4ce2b6e456c9b9cf36e5fc8ad87066ced48466d1553c6dce795f4cddd03b5391cf4cd6b16b83423f6dcf3ad732932a75905f535a29e2be4dc57d4f15f0ed53c9dbceba83ba6b4c1a06a789db0e2d63e65acd5abe60d270cdbce57d335fc66c454808cd8eb44d5f08095f44d8373e196645ccc38c389da7248461cd5a2a22a999da2d661c2d6db8b5b9e61c4ec77db94cced7d45accd86ad7f33673d3b8644cc61e195341bf5acc3a4230e1732fe61cc91ceb59821872415fd6b37e4ec6fccd8df99b61d0d2d461c4ed3916b276819da4322e65fd6b0e79b75ac5fd9b53c49d0ba4112742f0cb7e8a9059f31d66dc455274cddd0dbad61e70ad3ec79cb54ed7f0af9d6df837e64afe43eb9a4e15a2d419293ae699b5ab08bf90d199864ee94d0739dd69c69c86b7e192a68535151aa0c121adc886c1a6b44ccc3860b7ea6a0214d1832d669c69cb59833b4d6b0a908769ad29a434c13254f1f407d22a40c9d9333b5b90b5187266769bf86461c0ed40d87266bf89d88aa9e27699b6e15a17f2b5271750e99f349d7f2e68a89d8939155fd336fddd585f9 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block864 : Impossible (0x1000000000000000000000000100000000040000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf1799e1f33c1e6783ccf0799e0f33c0) :=
  branch 100
    (branch 176
    (replay 9 7 16 0xfaba62062fe9998745686420649c3b51361df51ab2663a64cd871878640ef5ad877d54503727da666ad7f12122640c4e50d10337475b0ee8c3a051ceb5ac28e75b0e4ccad09095a8f82b5213ec18517377d213ec6dce79bf2fe332ef8242ada0340d870a6a422d62245aa8a39e6dd0330e11e75b560a391f2769096b266206c395a1f63ac2d4578eb794c39456ad8544ced0879da13a9984ea9e2d64cc865871df2667d87693353d210fb2e61dab58ad97361d453746141b739ea293324ecc81851326616a36d270610db2754561d5b435dd105a9a29a8095b10c95f1473ed813747cc4e8a38ed13a759ab22b13a998a7abe40a8a50b9d105788193339dab5155b0868dd1333bd390808fb1de8787d90d1ded5a295156b61424e4cc8194d7943a229ac0856df33a610f14769df310f74d6b266a295a24e40c3b50f2661ab1b6f99333a640c3b4af5143a2f9a424489392121e28e819331f4fb103081c2e51c999f61da1f699828e578fa81ba26eafe3a214d4cc56c779d62423ad277945fc5fc869011d6e9856c80ba616e86b6ea29bf5cdad (by decide +kernel))
    (replay 9 11 19 0x206d59330a39bad69aa1270af44c739036646eaea372a683ba7d428ce98faa655ad994854d22230657ca794d1babab520a28a3a66cca1d35a0ed1d63ba8782bc613bc8f95a14640c999dd0a79467694211329e3a2fc97f3b47d484d51032263ac56c19b56cc1c1a41715bbe73cfb0ee8e99cf8ad6b0c71d65acfab5222637e73d3311e0aa51a9e6e815e508578fa769aa1031d66e881ad661c5a8e781736fd1f6ace7a063aced04ee196fc2e6d5882e196fce79da7da8a30e6046b49d073d6b30edc873d6b30efa81f657a4211e6ac834fb13a2d660cc744c1844e9d6df9ad515015343b456cbf8835a739e6fcad84edbf5fca78a7ba2769f61cf37e3e8a793b744ef21906fe1951ddd15b0eb51df52191bf36eee85ade57d54f0db98751c57d5b0eb3f24cd4f35ae89ba0fa2063bca13546a437f06b320e9b5aa390689d16aafba21471ad57dd10dfa8e43aafb32758d686eb321152bc374553545a8e89ad1736fc41acc9f92062663acfca2a43da710f1bf10f6dd035acc193aa7a02ba86e85688f0ef2765087d35466c7756b081a9e3bab58eb51c5ac3bab5b7e998d5105b7e4cb0b9cf2fe41673c1f63364ecc71d60aa51c1aa79ba29ed6a2ac081b63adbf2b61d6c19871033ea7756b374774c19f60a18350e96b15a0fb5adad455454e409997553cdd1131d35acad6a435a35a8756b2b545445850615816b46b54d1270938ad89d4cc8a96ea78df874dad1bf35613a13a8ab4e534c1c1aa7b0229e535a95d429a455810df9158348348351528575053d758345addd0eead6d6b0a9c8a2853483533275a91a9061515854450d (by decide +kernel)))
    (branch 136
    (replay 7 7 15 0x133040d6b53d752262e61995cc89889a66af86654d2eacd88999b432226eeb06053499b9ecc9918346650b9b77d4226cc93742e645dd5ada93744e50d28444c9c844d5f0c8b7eb989d8db14d30c534fb5fc35ab9889b0a6443ed7f4cc3558310121ab5a8a173266a690c9d111f774fa9375acc8b525682e66a5753062266a5333749d (by decide +kernel))
    (branch 156
    (branch 80
    (replay 8 8 19 0x57c307069dd3ca6a56b173206a788194f14d44d470c356c40c7d91345429a778e7118b3660cfb22a99824e774d4881a9eb585addd5ccad9330cd96b49cd48b996b53d751e71f6c18ee98329a898a7857df315f4cd7f1dd40a4cd731bf30657e1936d9931c794c1899573073ab6d395f10f22a4056b18560e0d05a85aa06b986382a95e18681ab630a5cd6b22aeea8a07d96b44d150c34cca2ac26e85cc5ccc1b0a5d4dd434028d3b614adbca8682e65acdd834874c1c328088685d4dd0c28c2afe639f6435dd1dd51485c5fdf37942452fe7dac228a4ed858651511506145522430e89a2a868869150819332bc9da022fe89a9a1611615ad15080b0e30e90ab610136c7db0a60d456e4d5 (by decide +kernel))
    (branch 106
    (replay 8 9 14 0x14d1869998324e1135345acb982fe61d135155b1612e611e77d5b4cce718705cd757456b14d3064ec8f96119b1135ac44c81a7660c51cb0a66bf85fce7206103336bf98661c61cb0a6660d5b23cdd2bc60c2b69996b0a6a1e7da262b660d270bf9f65cd3b28c36c5cc5ad1f30c0fb1ce47c87ad65694d0e76e51317311337449cfb0534ad44ce74cc6e58307d8999ce43d1324e4ec61c61d471b90a69badfae612712739da7372ad88a99111537229e5fcc8a9a87ad630e5ccc8a7621ec18fa0dba9e6e98516b64430d750dfa263cea7861a1e1baf282ea87b7ec8a9a60c5528c29eaf9333065142eb069b9039d332064ed5b6b430eb59732b624edc93b28c865831f41baaf8d69756e4c318512716b40d9105198349c899855d4552d489 (by decide +kernel))
    (branch 86
    (replay 9 10 18 0x3ac89856db90adb22af93b6b4e718315b664d482e66387d8d49ce69ceb56c5cc5cceb535d10ad96b306bf85aa1d5cd451d13ea3a26a54d1d10f2aea738b556d0d0eb056d7336c9984cd871335fd6b0819335fdad5140795b739eb99b61bf3ecc756c31c3ed035fd3b58416a778ad9ce3ed913b43321cf5aceeae62023ec20263a66332b5afe1dd2beb98a6aff0cb026a4352638eb14d4cc0c70eab5a263ad4714d3b449c20566c8155f6a4c71029029cf3e66dd0ba655ada92bc6a4eb56cc885cc818ed9957f0938af5fcad8819330eb2d55f1911333e6bf8938eb56c2fe6a56b53464416b2b64cc6930d7f2e61d6d4abe63a02e882029dba62d6202bf9f60dba1730f0c9f6ee856c1da99afe2b644c77880afeb5b5a2e65acc3bbae8ac205fcc75cd011bf173076a06bf8adb0e90840ce7b7ec8abe076a7641a874fb5fc43a80ae60c29b6818b99d60af18e404fb44c73ab620244d87044dd1874875f51131991737ce598353369c30a5fe1960c30a5fe0d43a60c638bf9d310f30a10f5fc2b65fced485c18345845857f16b0e8876190adb826144057f1852fec1c1a1012b64b2bfc1a875d13ec8906fd7f29a89a1d06d98e0c7202898eb2dc31c75847a1e6183b5731131d630e6182e6df96e30e619f6ad8808ed1f6bf9a92bd212192193ed831856b514dd (by decide +kernel))
    (replay 8 10 17 0xb5933306c2889983266bf95b3520d38db5cd4f0c71b6af86fd732fe61d3b1a90d4a0661ddd5ac226d48bfa06cd853d5f4540f99cf3ceb5a06a7839d035fc36c3ceb599b16b39c6da06b986b4faa1d5d46a4b98534e75fcaf44d472661733ec5cc5d59b30e1995cc3ce77e1f39ec385d48f66d030c724e2e6e78bab3635a77cccb0e7d986adba21333ed6115f2e661c5ccc39862b657cfb1031f6b58d48bf9f6c1a8a3522b65fdd128a5846a45fcad933744a28ee933584fb3b41ad2d6998878fb1b90eb21adfae63d98331c69c0fb6643edf3206c8abe0fb2b6336644b99d6639da1ba206af93b16b2761e55855b1f5ad06e8578eb226ad95f0cd96b6a5b95d42d656cc38fa2bdad434e70b999157c6e4c19da13b1910639033757f2b6afba258461cc1a8ad686a4b985ccc3bbeadb7260d0d30d01 (by decide +kernel)))))
    (branch 144
    (replay 9 10 17 0x1612244622770cb0a13293353c9db0ae886e4d48b55154d0690795b91b73e673c8a94d30b0c8d2578332a68ad9b63bc6928d61284ed1cf3e62d6c38c39cf3a24cafa889a173e673d6b5142068985fd0317f19b44d475ac30e81913186ad85fd13266186ad8899a919b306bf861ab64ccfb0c18a79a95acfb1a944cad8c297f07dc5660cb5b529998e16b18e8988995b1135fca78cd9832fe5acc3b527d856cbf9a944d332d46966420530d5b1ad53c49c75ad62b65accd9475344dcb58b99f631c3ec99a9e1f61f644ca798ea6829a63a2622699844dab1f628e99a9e5a8d26a5750ad90ead65cc99bba1133b499a9a0eea196ad131f62fe74d4f1dd5141f6a7a665aac26e85a94d06ea8e1baad94d30c1bf39e5aa6e13b2fe4dca69f66390c85161d7d4d682d51f0c73ec9bbbab084dd13102a4e7d87da662e64dceb1dd3ea18e8f937057a2617349c44caf3ec382a39b740c75ba210cb6eee8e79e736efabcab5844c5ad4556c33689afea6851dad0b5a8eee83edad0fb775330df9019d35adf55156137469073ce99ba3a6a2a9a073d7330e2e69989991f3e620640474d1f85d6b3743ecc387d9870dd5fd6b2e676a9ae88e884cc76ba23be4ccfb09961973c3a6cc8e9c2eb5a3e6ebbad48515856e4ad06e8a69de8a8614ef0a7aea29eb595b1455fc45458451cc3ab614756cb99831ec57d7f375131852c25345fca38a794561d5b3bcb53b4d5 (by decide +kernel))
    (replay 8 9 17 0x744b53066e41ce7441e57d4e735a8345127444c09b8fb2e660c7b31d473ac53c44c4cc89a193ad5f1336e4e70869cf2663adb930cd696accaea0638e76a53316b43c8a843c9d19131c6ea8aa681f6a28768a290d30c515ad2d5b91751a5611872ea2d65d4d6844cc18dc983226ad8cd835a73b72ad874cdfbf2b598327651a4e3a22eb06853d3b3a66fdad40c77cd687d8d394f2e657ca11bf1ad20b7d506b4e73ce75d46b5614cc6b50f2746b473c206d398718e1ad69ce74cd5b10318ec18d68879331ecc1a8e3e64cc7450357c21e4cdad22626661db930c30a999871156b53b2d461cc18b998316a8996b11330637e60c9d16a11317f29e5ccdb17f43cdd5ae0d08190f30e914b56b545664d5 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block882 : Impossible (0x1000000000000000000000000100000000000001000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 172
    (branch 134
    (replay 9 7 15 0x9db0b06a3d3ba1858f40d572d856b50105b8a31bf4ecd5b0a648e88df8e89bf4042eae89bf3260d1d110f6fe3d060db737e6ac356db9bf30e2742bc51a2a6e992ee8ef91516a74c3f24e8b56fc2d6878d59031852024556b6dc5845154d74c5ad871611cb5d48a9876fcc96b5730df86fcc96ad730d39ad0b5186dfae61ad37eb9992ba837475b0e1922754d0c90c912235a774c343c75a3e41a534698eb186774c55ac5358305ab4e16ad68c51d108096ad69a7224c19aa9b874c72dc18c419216a5356b0a69ba3253961445422680841687905a06df987077b7e61d3b1bf4dcc9615758342c23be5ad731d353c9113a48a5a8b588c4e9aea5357313929aa7835630d6b1ba87ac220629ee5c8a64b5a1ba45474dad0648dd1ded6ac236e57c7ccb9b7e2e657dcf61482c14d1bf3a68abf2d3be63a6c3835676b0ae788a88a90d9226e8454c980db71273a660c9d53c0818eb2be5a89d6fd854de3d66c6b591 (by decide +kernel))
    (branch 200
    (replay 7 8 12 0x1ab514a13b437e069b7e61d0153489354404614ed314202f2880bea28a3a237e1dad38768c35fd454e40a7bce49dbf34e6dd013560d3741e7225610fa2be30c4ec619225344ca5aac26e8c51851ba07d1bf7e4b5224d50b5ba60b59a6df9331d320b6fceb1bab08375bf266a693ad69dd (by decide +kernel))
    (branch 250
    (replay 9 8 16 0x27235aba94d1ad29a808a68a6b5a3754f0df8e9ad653cdd0e99baa699b0db9bf5cdad5840dba66b59ba31476901105a02d684ecb994f19280880b5a2021b739ea7992406266a79732032e62c25d4f3abe77942768e798a37e6dcf388fb9e6eb3629a5146a81cf226b99aaa6a021dd5accd94f0e5ad619972d4f2e6808ba9de3964ec7756b39e1ba16ab9a9a899da3ba61cc56ad8505846ad4d404dd022650b56a685ab5a29a6b48935466cb5820b4edbf6b41873adbf5350105350170441685d019ba5adb760c9d13b1ad3bab58808eead6535ab14d60cc54dc6fc30a86cef901534332a68665e786cef9ba22a404768c518742e6eb82cd84de332be1872d630e382b982d7158b577c66e1b44ced3742d64ddc106eae637e4dd1377c28a768df9ba7449bc3674d0111326e202618e8ae662a9ad5874c6fd4d4048a857dab0ed23ecd82d50119942e79d1f5ac0b5995014ec77ce993b454dd0405d34ecc56b41926e8b986656b47c80c6fcb5c3653c89b5676847d3b13b26ed588991f22ab598aee82d5011148c3a9a8093a11f36e79d6110111f3258523f29a1856acdba8a23e6dcf3ac2509da0809923e861cd5a0210353c206a79136aced2841de8a861d0118724e768808c39dad5a261d347e2e70db6e11357cc38af98753de740c22676844dab3a680a1e4486ad4d35a43628a904d6a658fd19bce3a686c276c3c7edba3e6a8db84ec8a8a6a06a787694d0a69426aa26d5829a6da7617379d6b47cc572d7f (by decide +kernel))
    (replay 9 8 18 0xd69920d69f66487d0bfbba509da3ca8a8a680fa2e64ea9b22b5a8085088909d9aa8085082662e6df8b59bf1734ce45275ad4048a99235a0b594f6b4ef43c29e35acd86fdad57cb0866c9990e336af93b354894046b4416ee9ad3ec2e6e88b98584b58fb72e456b5010fa648ba9cb1923543549d9330d56ac34c535030cc85bb0ee59b7336999ab324ef1731732beba94d404a13b5851d114d10116b16b66c0fb77d9b5d453464b5676b0b0686dcc399230ed5818561d1f3b430ad59153ed7f26eee88084dc7794f58430e2750153430eb997f1875ac77435481a9e4ddab1752e699b0a2fe8a992d698a0e09df1c143d33356e89e507053335661c3ecdf8c38e08fb3545cc324fb29adfb5630e37e61cd53569dafe29e4ccdf9874e43a6db8a68448912026ab56356df9209d3272996455ad858345cc6dcdfaea37e73c6ae171ab3243566488aa9e4ddb75ac5acc3a7211f13323e87b4e41687db71ab2eadf98726ee088a9bf082d87704dbc8ab085ccc2a0343c61d1318713920643d6b47c584c3a2abfbba26640a5fc4883549b922809156ac4048a8818eb4068f8a69614cdb709d09d4048aba62fe26e6dd752c2df81aa5fd0594d5cd0161dad0c297f3b48c5c13ca1031a6404448914ca23e37e226d591f2768a8276508914542d48943c49c382879136ac24edf857a1e34d1f276768325150c90c92441548943cfb05aabe1da5792712735679d328d39e747d6b27681afe1059f33ce40cb513a8f90110121e202a7a0b4cc64a9a05aad611521ed3a66cca720df912f98808895ac48440448a66202275d353461cb58905df4cd39915858341738a46153929a584276769c121f74d7f814454999d38f4266b997f17f8f57516138274e6510f975206808452ef8b5bce85d8529e999c1915ad66cdd (by decide +kernel)))))
    (branch 100
    (branch 250
    (replay 9 8 17 0x1b7266a789db0e0c51d6d3847ad59da21739e6dd6b1cf42e47adba9e4b28f520b0e8abca9cada53440461d4d036c75ae666c40c7591f5ac999ba0b5a8aee98a9cb0a14761c99872c915dd1338f520b32f2ac20eb14f3749b9e5585830436efa8e18ac296114d1d3406c29613bc41629a375e74cd7f069ddf29e73c43cdb9cf17f29e8f4e7b56c29da1da77820b8fdb739ea393306dd058eb10fc1679e1b43da7306a79ba23f6dce7873ce9b4e4823adb753d150e9a4e1cb1d71fa8e1ba3ac3adcb53d015cc60c8a9014dd995d43ce85c60d1984045acef82dd361c18774ce5905a176ad455cc61c1d361cd5a8ab99377954d1731e71e751c6dcdfae634e535873bc72d7f1e71016dcc3a9e105a9a809059b7455375d5a9056ad63be61c61cef30a202b997f0c54dc34e72d01b6e79d4f5d453c3a677ada39674d7f2e64054d11f1de36ea78b598361c375854e43bea38ef16b47c4cd7f10ba036dd4f16b306405372171cb82d73585ad (by decide +kernel))
    (branch 214
    (replay 8 8 16 0x3544ccc190d5d440a3a647d6b3743ec1d369e0547c3a66ea9e61d154e472c85c85e0574d4d13329e43682d87133132a8e4dd8721b53d751ab1f60d529a27486b0e8f886db753c23ec39b74dd6b11f21a21aa787d8b5a3e53c4cd0d10d3bd874e585011e21cad454fb0999f60a295a8aa72c286ad4f1ab3a6879028baa0543d3323d4ca5d4e9a066e8998fb29e61c354c2abe6fc47e6fdf372c6ac9995f37e28e53dcb5d461c8190f535015fc42e4345354f99479d0190d3a6356a78a78f3afe99c7a1ba40621ebfb9674c47c3a680d6b10fbbe72cdba9e878e59d34cd0d815610d5086b96615010809aabf8df851431480a9ed5880b0ec28519bf4357509d5840c51f61f6314a3afee5a8a77cc3823e53d873be28c4ec0a8090d535738c477ce98a39d35fc614615d31015fd3303ede714785c6147594d40486ba6b585fdcb06a61f77df3043c99c3ea6c2e406dba9e05a89d5d501101584c294d5ce45 (by decide +kernel))
    (replay 9 9 19 0x1130a33ecaf8eb22a1d323e3e66dc66e1753d1526699442ee9a6530ea6882d0bc8ab0bba23d0e7a1736e8aa732284eac2f28266af84047694240a6e8814dd23d4777c4cca39d33bc9b81d3815153ec22a7d9e74cc808815bf266203775033757f1dd5842da76901086ba26e83ec86c1a1df39ea39d326636ea7bba8aae6ba83b49996d2d6090a8e28e768e987d9b67e515266bfc7a434b0ba22c21cf314062b56ef9cf51c999bf5cc146629d337e42e6dd3357c2b49c96161c5346a8b9b560eb51cdf98711309d3ad9b0518eb0eb20645685ca35ad736ac999baa78db9ab37e0c51f36fdab20b09d53db7075a9ee7876ac2cd8a69cf113356b0b0e37e39ed5840dab21b73d9b1392c23ac27513356c3ad68f9058f99cf1baa78e9b0e1ba1ba73d730a2a3d7cc72cdfc1673d874e453cdf8146508ed18aa7b564164628adcf1cf7cc6fe1711513ac3a3eb59059cf42e374c3ac27d8569614dd217740a39338c6050879bf4043f2a39da4cc8a88a8cda6686c7a0ed2666fd73076a8e10d57cbfa66cdc1ae8851db737e1f30fb77db739e61c77c87a6614718a3be73ced5cdab0c3905abe51cfb2e6dfa262e63560fb6dce7905cb2a3ad61f682c66ddf1734062e680d0f69d3330e6e88a866cc39ba3141157cdbf1bf2313f28a5df1157cda73ed335fc3ac454fb266416db9bf0dd1da0af16e28e59315ab53c2d661cc50a7b566fd154dddd5d58504e87d8dd30e08f94f7cc5cc3154f73c206e99730ed53e179149d28aee826e4ec8af2a9a14d22a3b462874d271cf3f2818d38d38c2afeef8e98b6bbe5fde74cc9d1154de0d5d5a9 (by decide +kernel))))
    (branch 156
    (branch 80
    (replay 8 10 15 0x12122647cc18e7879d5f79477c5fcb0a8e4cdc166c794cd88684849d94f3759b0a29334841f62d63ec42ed59b6a7933485dd19b0a29a61f64cc8698edfa76b9b0a0fb23e53c2d66a8c318eb99ba8ac6214d3bab993b10340a53d9b15f21739e79d033bab5866573047d035ac1e736d035cd8506d93b1455accda06206efafe585470dba3e53d8315f19b534c19dd2c2998d50d51a73be30ef28b59a75d461cb994f60cdd175535010a78e79b75ac47d9b374a69a9455f5 (by decide +kernel))
    (branch 250
    (replay 9 9 17 0x3ad5f22423e6b45aa0215a30c6b4b5224d508f3be5fc77863a3e3be35ab08a696d2053ce3ad6b47cc32050ef5853303ce81ad65cc206cd97357d990dfae657c9da8a3ce47c5ad4f0eea8a34e57d995cc35a39d033bebf8b599b5854711f60c66466cc1bbe585332d428a30ef28c19a729aba9a9175175585ad1a46446445357f16b336a78a6b0e29e5ac77cb525947a6fe1b3a6afbca37e3ac5cd4f1df14f86d6b080ce9ad62d66fd737042e63adbf86d5f044d05ae64cdc1535757450108fbba6a42d64ec815d35fdad1cf19b2d6ee96a2da5fc33216b85dab39eaf8ef9d361c10bb5630d3357c9d8eead6bf88f5ab53de51dd64457c9d866d7f34e9998729e1df6ac80dcf30e53cdbad624575745153741d12fecd875875ba2b5a3e0cd89dcca5cd6d0dd5fc5cd452c23365fc2c2cdadae8a3e2064ccb98b6ba21466b5613bcb517f06fde53226b4d4abed58e5847e0366d75028c80c913754f06b4ba9a92b45d4913751f5acc182eae8824575704dd0db9cf37e36e6fcd4aea8f95ab98cd8afad653c5d4d49c15ccc193b15f3062d6644c1b9e3a2a78e8ae67596a809da3523525357517560cc5 (by decide +kernel))
    (replay 9 10 15 0x794ee83e6d3c0a13310d05ba26a6b5614f3b4405476de055d43cf32899c0af2ba23ba0c7815751457947749db0adf848448b5ac38f29ad1dd3caba8909ad814774d686a8d6ac30cc8a1851d3266bfb5a16b5b4404768808ed4cd7f7442be9087d91f774d4a2a0f28f28d6a3ef3a035acc2c62ba85acc388a9f6ee8c19471d34ccb58ef11327640c3b50f1e74cd7f6b5612b440a61457ca6afe53e312193a2ba80c39954777c5ad852c23e640af38534db13b35461a661f64cc9d90374d7f23122aa7b5a48b361ad61c70479ca393329f188a68814f3a3e3cedf9335b4a7ba205bb5a7dac2cd82058c461d4547cdd16d2e635ab09de11f29e6e9872e6e88cd9a90d69bab08e89611616b57f3eced06a93b396484ba9872e618617341a75aea19b0dd1d6d5c62f2abee882055b5df2c23a61d379d0ba0577cb0abe3be2beb590f902bce74cefa66bf843eefbe621f77e1753e310c2c62c3b5a8096a11f2e6af85cd03173226e991f1126a866cb513b2d661d1f03ad5f2d5010d320610f22640d4d5d42be5a8afa064ed4508196a2065349d9462a9aa1ad53c74ccd881b7ea68df8d6a06af9068baa9a6b56b2762765cc5cd4f15f1b62be534d698eb59871d4913742da6b4d518736e28c6a9ad3ba6e844d029aa56a2a07536e6ea1a2263ace996d27d39646243e43ee9abe4ece5cca535e510d1cb24e7688689d91324f0d8a7903226f2b7e0dfb0e69c7957f7cce59b74cc24e6dd3b0af27649d5f10f2666dcc3a9ae9c7a29a57c40674ce58699aaaf96a2e63a620634cd516aafa8a39629e5aced06fcb5a266aa9abac1a1335acafa3d0a29aa26661c51499afe568b59cb0eb57cb58a5ad14591 (by decide +kernel))))
    (replay 9 9 18 0xb53ace5c1ac88d6a3d133206206758cd9cb44c356759865aabe1329132d55f8642da8f45acb9b960b99d637e72d132d55f145f55d40df96b834396a793b2be30adf9d316b1ad5fc2d653d03155478f5910a38e58dbad6a784cd7f30e53d3b1ab2662662745aa1b44d5f7943963968f5475ac1a6b58b591e96a898bfa6630d9b074d4f266d392ca3d396a3ae6051cc3131b7e6dd4f82d032e626390479e3d4cc4b2b5a3d21b6fc72c86de74cc436df96a89abebabeae89aa076a9a0f3ae6df8dbad660ce5a655d5f56a429e1ad9951ea055acdd0cda060b540acda26a68e58dba175ac2d657d8517f1333067783ceb5abe3368fe6547a89a9a2265fc77932c32b0b322e653c406cd9733e64cd610e98e9ae62e644cdb9d35acc1bea33614f33660ce9c32fab32a68ee9ad1ad1ad8146b502b3633660c30aa38f3abe30a3acf3a3e4dd6b40afaaea0faa06cd8b6b0e33618e30c75a3eb5866d754cc7d861df574c336faafea682d64ddf55d43063a685d6b7d5456a4ad14f2665acc199b0cdbba26660df535ab085adf52fe48a74c4cd7f29ecda9a1732d660d4d19b1e7306306efbeabab524e9ba1f55847d84caee9f558444d4d1e73965d5a92847d443ca3840a995df6fc6fdf557d85063a3e17331d0f5b41cb37eaf93b614ef1f50c78f451c5cc5359b47c7daeabf8b5899947396bfb52568132bbe89a8e53ddd0fb6b416b1132e65fd4726e56bea22640d9b5d429e5fdab11f1ad3ed871031d33bc7d8865f544c28e4cafaa26bf88f9331f6a7b36a6851460e651833323bebfbeaa68d68df8b999b79df55d5a9374b51a43bc15a898ef4545cc53d9b0698b9a06a7ad614f1b6b98b094f66c0e0ae681a3e33636eb9a9eb5bba60cdd16b0b5a1e66d4f0dd5fc778585f544d4d35521 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block934 : Impossible (0x1000000000000000000000000100000000000000000000001400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6797cdf5799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 214
    (branch 195
    (replay 9 11 14 0x13b23e7d4a7a8a1de1b943b0189dbe629f0f8f9bbe4550d744744dd0f281aa0ea618faac96a808e08baba2382ac9babf84481de36d4517543a7394d22a8090e9f656891456e6514f0a347cbf8999cf0e9da034cc728a8f9da5682b6569da1f43b4753bcc11131132064ccef13322a7d9921f38741d17ce1f406ba8f384cacdc7ef98f99e786c66e035fc7d52288091507d52295a3bcaf0fac82915329468f89d84ec4ec73a26e88c928d0d77c7cc43e8a605063be732bbe40a90522815e8990323ef9a1b87501bcee0ad66e81f623d1504ca618e71b6cc9ba2b6664a29de44a4219928a768dd06b11e12223d150dd1d45fc22656c7523c6a9121f4ef018c6d9de44a1a60822640ddf332744dd22a1133063b86b2761aa3e87530434c818b5880d6b2b63a9018ccab6df8df90d4ec266cc90d72ce7072d3b21c56c9d9466a8ad80e772d3b77c3eab58efab6dfc163a260cdc8994cca3e37260d5b6fe1f1d137e6e4e593b5fcc3225012d56d (by decide +kernel))
    (replay 9 9 14 0x36c40444480ba621a2b48a9013ed6d1ab13b23e48a81ab624582d3357c74ca3827cf39828f90585793b79ca3a662022d6d395a28e2da4cc5b45b53310f23ef3c3e13357c7d53b375d35859b07d95f0fb6dc36e8190f902b6e7d887cfb14f66cfaa264627d501795611110b540429edc856db7324ed19b3741da53cdcb4e7dadac18888d58ac94514580ca7a06748564e986abcb0289d8a79590e71d421740d994ed5f2d50111f27639c18349c57d3b6acb51b72ea80d033b480ce98c90cc8fa0fa5aa02998569331da11319974c99c0a2c2514b54050f0ad1155b41332bc90ac25b410bba29dac25d435480874d0f1ab85d155b4ad66c2ea448f28d58808ed79d0bab27483e8405ab10179d0bab26a9029028fab087948c4e8c0ab086ad135d4ad10122ab6b727d8484c19331d140481b321e566474d612b2fa83ec15e7da761e74ed330779f64cd0f5848745843bc7dada2024555912721e28e44477c2ea78b096d4cdd366421e3ce74d3b10f0ed4ed3374479cef8ef93b74d595d59b3757f (by decide +kernel)))
    (branch 182
    (branch 220
    (branch 270
    (replay 9 8 17 0x8686a91222a22222ab98fb30e5198a22228e80824ef9b6e202a38a3ba67791f33660cbf83ec4891322a22639c454fb69c75a025144047db32df824434d4522628aa6a024444047d91328a3251561cad16a2221e734ecc9cf30e224d516a3a673c36ea79472665fd991731cf86c5ab0ea694209db0e49c62856c7d11f22649cad3545d42bc518c3b7e0fa999aa314e719930e147226cc89db0e61828c89b32276c39aa113266cc844c75276c39ce5aa0218a2d464a1a15a88837f32866c99aea738698b561cd506ab0ea69111111aa534534b50a396a0f3b36ba91985a88982d870baad661db756ce743416ac389d8bab365fca393336e73a2a50bbe0771012263489f31437e5ad9906a9dec38fa19930c2767785cccd9832fedfa3e7695a18644466c3bd5b37e60c8a856c9db0e66cc1a3e768ea0b98d54042d644a1acd8b997f2022e6868ad9330db51d1366466c27647a024342069d98a36c1aa4490d1b67786a83a9b689b0e5a85ac444ef0ef61cad0ef0ef61c7d21a648ad8ad9d32667784047544c4048ad1361c22480b7e1010b5a3ef39cf1aa0b591423edb88fbceba8ea448ba8889de2ea73c5d56b047a024558744c226c39b739e36e73c5ade75d51f2b444c47ca791114f44c753159b0b9b7e2ea45462a9e0db5cc173244a79a6cd8202c3946b58b99cf36e75a3e1e75d424e77911202c3849dbf30e1276fcc39de24e30f0189d8fa3ad1f6dd5b1730babce6dc47c8ab9eb58ba9cf18aa788083e8b528a8a8c561d1369c22622647c88aeaf388a91113b1868f8df99b40c66d1373c30e9d9cb1135adb75fce705a8752d64cccc861888b36186b58a69aa0ea4ccc90a696a37e4053336d873bc3545d59919b2d66dd1507d444404202b984058736eadb4e2024556b5141bf5ad010d522a4459b4cce7284c1 (by decide +kernel))
    (replay 9 12 16 0x30e5ae5925904cca1315dd56645047c3ad4f30e8a98a2842b4444c51427d82d68f888a9e628a10ad111314509f6f98744a295a45488860ddf3a66fd0113b30630666d6b11122ac398a30e7d8628779134545ac45480b7ecc94221b2d68783a677a1e8a9110c186aad61aae9a1e8088f888a9e61c1de44d870891011a56b43cc510134e7d8809151a73eca17cc3360cdc7eefa1e07d9732d63f6fd0116b37e2d6f9a031f6768628a2d3fb7e80862a230dbcf0686a9bf19928428462bbaaccca086b36905df0a38a121acdb6e43629a4561945687d8710f23e23e7d8864c93bc86515c161736fd0f88096121aefb361f622653c7d99243e6fc5cc808df9dec38508c93ed4d69df3106b7ef390fa3315b22b288405e79143e661d0b9e75ac9961b9641aa10f2bf329872d5010c91428ac32ccbca23f82c3ceb58af97f4ce172b208096a304890c12221128798a34e6dcdf9872b45348a942ba8dba1b16128a5087961b1e598c87e456651f9e71871155cc61c8fd6b44cacc2f328456a26454c6448e9a6326323eb59e510160cad1e716b2b244dcf3560e7202b98648b544d8716b3ca44d0f3143cb0fa2b28479617905f5 (by decide +kernel)))
    (branch 204
    (branch 250
    (replay 8 7 15 0x1da36e8687598ab9886b0e39e1033148690161c1e53bd5f6acb51b71133a6c38e99b753c85cf3afe73c35670461c6dcef74d4d1b7144c82e78bfa1b10d436dbc2eeead6099b3621b4c6565335adb7079d6b8cc53c81485d6b77e630dba173ceb58f3a1706993321c6198abfc361df12185d6b26547b0dbcad5880d6b120a175ae6373d5f09ad6b8cd0183cf35ad6f2827705ae666c80d0bad7318226d58dbad72c879462a9e44c795478f61b21f45666c9ad6b0db61c8ae050a3c7b0dba6d3a1e3365ad1f90199b3ce4cb0ec3613361dd3053e0b43629e34e6dcef80d5f98dbf1cb18729e47ddd40a1bf40c72d332e6406b5886da739e6dddd5d423d40d9b21a1872d6336a38cd9cb4ccc544480c3a36e39ecd8809154ec4048ab962175ac9991557de514d16b0dd21ab9bba72c2d4998df9b7454454c51bf3555f564a1 (by decide +kernel))
    (replay 9 9 17 0x1cb40662cb22e61cb28477c8fad62d636e8fb3618a18a50862b0eac89d9211421150dd51c2855b6dd6b0eb69c0a151c7d95b0dd2222851f5ac90b3616a16a90b0ef98c39bf16a2e6acc2eeecca07d1b726636e85d6b3740a79128a99262853e172d466c56c9991f5ac5ab0e19216ac3ab2eec8a07d8eb36e0db1f61b6759da47da7375d10b50a6a1a2fe5a9bacd81dae89d32b6d39bf0891df36ee086fe3174d9b0b99872b41da4487531423eb595b15b61c47c99abe3e99241a1d32b64ce3166ca11cb0768a788fabe56c999ba0ed1deadb0f18ba25aa421ba48b0681ba3e9920dd5fc4ed7313b61c34c7593357cc517f2e622a43480abe21a3b46fcef61cb57441f461cb5142e5ab3028374ee9329150e79b745442ecdb0eee88ab970cc8af28ad888ba62421d628e4cdb75ac74c81b361031de9089da260dd1de2b55b0894ecdb61cc910d1da22611f5ac769873247530439ca388184047da76af82267598221a484db5cc10356cdb1212063ec3ec869b69d89d89d9b689b0ed396a1ce4cc51ce9877ce70b51de23e40c88ba66dab6d38564d510d222404db080a4273b960c172c314ac8d5205445a75cc354774dd1c118742e3bdd313323e81a9a2d64047754729e11172ceea6660847cd3276182898868ad94744cdb09095914723e6db0e818a6a665ab36508448ad1112023ec998569dd5d4dd0d51753743bc8190117f4ccc12842ea818bfa662263ec5fca7942434db2d440c868998e5a4e8087cd5b2667786a8ee9ba2d5131031de4042b67790144cc110d1f63bc1d144cdd40481886872e3f9944848adcb3bc7450174c44c8696a6db0e0dd4442243be8f8ef1df374ad4845649088f8ad36d010889ba2227790d08fad680982182182868382ad99b374778fb48440c77ceb43256430c738c1485012d55f6fe1d (by decide +kernel)))
    (replay 7 8 14 0x1031d718834e72e0508ac9136c81822663922b58ad8db2d456cb59821110ad44cc71f328c3b4d318240d3b875d10dd8643b4609150e99f623f019baeeb0e3a24ecc18e8a0382c466e8c3e3a621e3068993b8cd0d84cd5f37e77bce081a76c38e9a6320539f199029cf8ac60cb5c0640a3ae1b43c5091169df5 (by decide +kernel))))
    (branch 186
    (branch 224
    (replay 9 8 16 0x21a17f15b13b5cc60d0129a29a86b7edc84ec73ad672e19794202df91529a1bf30e3ec7392229a5a8a69152850d1733750cab224e24e3ad4715b396a797f12712772c53ceb5cc51c99836cb556c2663acb509d9da2063bc759132d4c15cd0d1270690fa99844d3321b075305271d6b58df9019bf1032e6dbad6af9ba1ce1126a9150b530424e5690d1f639c2668090d2d48188f92713353c34c6da1a4ec81982454ed1592261b674c49c999ce40c89ab623e44c44cac89393322680cb756d6b0af23e2223043060356c81a766eb0ee8c3a3060ad18a454dfb5622adbae634e28ed58f28d59d169cad0b58449aa3ec739d22844b29050ead6744ad6dd5b0e8ac20a29272d4e90909aa20b69d3b113744ad56d870ed1ab36e534e95fc5cc1bf57c6ada756d6b21d5fc60cb9866457dd1173206a2ab6b5b6e16b27622a89ba22b301b0e6ebba14f10e9cf7946ace79b780d5b57c82c20357e436dc47e53e0b36eeeae637e3cea784050d103202768af98a10356c6dd733755960c3060d29998a3a2514ad0b51d128a568c19333143a2514ad0693150f3b47942bee8a666eafe3a239686cd58744ad56c808ef3b41224edd10db5150d14503ba3095ab5ba2564dd61df5 (by decide +kernel))
    (replay 9 9 16 0x1f327640cc193337e2b20ed1baf2afecd906a193ba2311111ba0eb53c6e85a8db8faaf93b3061d435d15cc23f69cdb9cf7441ab39e79c8f5b757d4f2d6f2bea0fb56cc193314f26644d4d0e7a661f6a28eb13353c1e736e73d7f3ed3b1873a214561c3149d88a9f6bf9daeeac240a09393b22a488488690a38aa3543496a2261274ccef324890d522a27649c488b5927276779da1bf28e778779da648fa6083246a94518a608c3a2a508d390fa4105091366cccc16ef896520ba2e790f8938eb13e24177d0f1130b556475a3eb583045a9123be72cfa942a7bce1456dce79e76fd0183439e454fb20b39e4558708896a19973c1136fc9d9a63eca7b6e1157cd872441872454d28573007d4ede7794a28a38ed30ee88c39e7222515bf1e506d88aa2942b998201f56b276608e7bea0b530456c9166c35473b0e4ea50ae60cd9822460d9148888890114d28460c37e584629d6a38cd98719b30ef986a8c96dce7ab6173226c3a2a3ca73d33244fb77e1d435b9 (by decide +kernel)))
    (replay 8 8 14 0x1d2bf862823e39c89b0e23eb99d286858444d6b61c39eb59875ccdd06e91f2e6226c39f53a57f5141155fcc508788f901bea81afe15b58587087ad61f430e9096a24450ae66e8af8afbea0489ba10b98e8a9423ea9141ba4888fa45224509b65aab6c386dcfa99228573435590485b91ab24e43a85cfab4e1927d5b739e7487d4c91823ea50a1a3a24166dce7bea898d387d56b6dcdd5cc5846e874c6d86dbe6142699ce868ad85aa3e16a21eb59ba73c7d56144d870e91823743b5f55fde5 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block960 : Impossible (0x1000000000000000000000000100000000000000000010000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6787ccf1799e4f33d1e6783ccf1799e0f33c1e6783ccf0799e0f33c0) :=
  branch 144
    (branch 106
    (replay 8 8 17 0x9d9150ba987454692742ea6dc5d4c393369c18660c9997323d990f38b9a036dd750b9a02c38699035fdad3822d4693746b46b4dd0a6ac26143322e64ec6656b6dc5ccbf9876b49d374c91f461c61db726e1c14054d0c39615d5151a719b29acc9ba1b75acc38b59ba30e2ea6656b14f0f3a0d3756b40d0f069043d3b6dc43c36d731d317339ead98339681a9e4cc53c5cd3b1332062069d8d2c382bd736ad4d4041de28a81992066cb5a4e69a9e1de51881877b5660c3d96a34824e40c695cc2066489f56c2066489f053d0324e34ae63d95e3565fc745b702ea81afe648578b598327c51b326acef1f4ed15f10366c9d86acd35ac15ed399b27607b5ccef3b515614a105cd4d58460c8f843a6635aa793704ec9f40c7d6144ec1f5030ba9ad5cd4d22abf8a797f03d99217553c29eba987356b9a022e68986adb95fd4d284c5 (by decide +kernel))
    (branch 98
    (replay 8 8 13 0xbf93740c8a87798515f0fb61d6d0fb5fc57cc387dafe11f61d735154d07583e9ab36e9db0a11f1de53db724ea6ac210328a7691514508ab322d661cb9a8a64a9a5086dd8504f30661c3bdb753c9b8fa8ef30a0ef61d6d081ae6a2a9a1372dc534e59dd3ec40dad5845b466cc19731330ef2264ddab306c29da30a4dc30a7689d8fb6b5610f43a660cef2263ec30e60d031133b40f4fb0af9836dcf38cd95f306efbeabab524f8374d694f14d5acc1a061461372bc9f13b3962e6a6a260a2b52fab06768a68325a70dd66d7508a8e9a0664b5a29ad48518b09752bcd4830e8196ed6b96206c19f6bf9120939136acc19da33661d031d61d15ccee9ad3743243b45fccdb3261cb50c1abe61c192dbae63066ac6b5730d361d7f5154d0d6a9a19b40cd68375dd2da0c340dad0f48958475 (by decide +kernel))
    (branch 110
    (replay 9 9 16 0x102b0a43ad682bd7f0e8afe74d8710ead661db751414f7d58310366cc38d5844ced66c43acd9f51e739e8fad61dac18e782a983192519f6146e985ad8721d3a6cd8ad9d36b479ce798729e324e9bea81afecc8d69831871ad5ccc1a1e2e660d7f1f56a46fc30a6a54d276e8b3616e3526644f9860b76647d2843522a85ccbfb826b46b5a92d443c9d18335a808d237e1d330f0eba277434eb99876b487443a73d6b245462dfb326b59b1d45fc534faba65cc91477e3d1df7d5a91bf2665cc66cb9ba6d699217369c0d243a3abbe5fcdf8fab9e08f39e99ba6cd98740c614e997f1a766cc3a2a3a64dc3ea3ae1b1922dd73061ba63561dead889ba65bb0e185744d6b362e60c956ce99de1015cc0eb69d7330e66c21d40573336efab63a66a4ef2dd6b1f530e6642b6f9a1b16b5cc6b4ee8af8afad64edf574c6b6030d6ae68f96ea7b6eba86488a857dd187443a8ab36e0860c61d9b705f50fca2a3245cc8a5871995aca7899992dbbba069d7374d9917f099b4ebaa062024cdb76b561 (by decide +kernel))
    (replay 9 10 15 0x20660ccda6e206bf853c81b6e77834ec3bca39673c3acc1bbe3322d6dba9efa8f9811eef9cb69dab08973c17372dd11cb39e6aca149c47c47d4f6dd8507d039d853964496ad6a0205093a64a2a33211343c0fb49c8187db0f0e84785fd5f44df50b510f0e59cf7d48f3bd8566435272cc19a63727da8a50872c519031f61f6c2847d0351457c7da2a5099207d1852843ac8ab0ea28878e719b40c998dc9a95141b77d5a935a648dc9a911532587275015340f29f5664396d39cf5d48750b9e76b47442bd870df9ab61cb9a1e8a91237261cfa857afe3ea3ea8f5e52eacd8bf9871de1a6a78ba9850a7aea6995e2b672cba986db8b98b98898ef6ad6b061dbf1d1372d59cf5ac3a2d3b96bf8e58a7ad6db83bc8716ecd86fcdbad6372372c3b562da5d59b30d15284ed1871cb664a687d5cb3a23a230a5d5b914d30ad594217f61c7d0e59dd3eaf2829abf8fadc8285ab0af9463ba5ba3e1032dcd589d95b3066acaf3bd856dced12717316a2067685d4ed3ec890c2881afe7d9731f5ad32561 (by decide +kernel)))))
    (branch 138
    (replay 8 8 15 0xd698710d19116a61cfaada6b59907d5995b461cccb5abf861cdf8c3ba2c28faa1947accac230e3366dcc38618e76641993a673ab661c7e4ccad63eda71a73361f674c89abe61d0d2842be5098a3a23eacc8c39b7332d687593335ad39baba83157f0a11a93157519135a35a6a4c561d4d0fa8285e53eac3ada3966fc6fdab23d43ae786b57329e435b720547a875876143b47d41845ab0e0b561cfb5b43eacc8b9b0ed6afe5340fb26637e74c99abec298723c101664e70d53ec10f26661ced3ed852843a6cd8cdb6e61cb99ba1f630aaf98712730eb997f099b4e34e3ac48b566dcc3a9e628638e98d59bf1b974cd4a061bf7e57353c2d6cd8dfba66a4b9a4e29e74cb98b58ef9f637eb98e984f8b7173285ab53da743c49cfa95f2b65cc1ba8797353db730e2b66146a5872450d5d4c9 (by decide +kernel))
    (branch 162
    (replay 9 8 15 0x1ba332332c3ac21872feb99a91f51a96e4df9a739c5ccc187d573284738c56145cceb0faad66fcdd0bf9bf6b5614043226a5830648c5405731ad1d369d610b99d33526b5a71830b5614b98dd6fc2e66a5a706ad852e6808c195b435bf3257506655f6145d4cc9ad5cc14234e73c6ad4d35a80b0a192584534fa8c9306b9a1a3750f0ccbead4ad629a29a5845d5851e714d0c9615ab39efa9913b4202a68fa9a960cc51a93226eafe8188184cc9d8d4ad65b9035346b4405750878d6a3e3ac6648fa061de40c75b0a76ac264881881a9a0b996e40681aea30a5cc5cc7785b8c29de87877a06b58938b712735677b0eb09928682c2649d608999275860c64ae619229a73afe81ad6202202b0a66628df96b2ea6a430d911922662c25fcad88687d575405735acb7375b71ad1a7356c28a69c102e644c1a939871b9061112df85cc449da93b56c2824e44b0a106b4eb99bacc8ad96b0896acdf99902dd732765ab0ed6a0229a6b440c896442b630e43a7d5ab614c88c2869cdf9833ecb59bacc8615ab3326fc2d674cd31731f94ecb51d313b2d4fb225ad4046fc53421ed39bf37599037599405751bf10137eccbea332c886fd010c93325d48918ad6a06bf88991f1d633247d0335a142c288194d1832260895cc899da192192449730a11f543cb9ad6818448a68c728432440672c63b4e5093a99b0a30e1731f4c90bf9870db5cc8193a44b5a8085cc192b98899835fd6b40c7598a1035359118716115b17320643d6b40599061a020af8b995b69d33276c28ccafe60c2e6f28b9b827d56b40c91103644dd6dcd5 (by decide +kernel))
    (branch 186
    (branch 128
    (replay 9 10 18 0xcda1a16d6e46e5991ad1d3665f53541a715f664a13547ccb98779737e4c90186dc9a91b94cddf66c30dbf19b18637efcba635a6fc61c4359b6e5f339c9d06a90d6ac30e6fdab7cc7d5df0439aa1aa39da7704d48999f310d37ed59f96b4b50cd8f3ad661cc19bf434d68999ad2741cb1cb1f6c18488fb5cc9996e0ea51942768738e59832e6768638639ce0c71ec2e6d696e0fb57c57d6d11f3a63ecdfb5a43855354892d40b577d331a916ad598ac286ac5cd9b35230e2e6cdb7269ce706acc1a9e6a469314314c93ac30669dc13521d32bee89bf1cf37ecd8d59bf306fab320b56ac8c5a71f574c5acbf9d36fdad374089912df8f290d2d6142c296e69830d5b061b7ecd8614d304e8c356cb70ccb72614a35ace7074ce730cb99922b634eb99831bf66c5cc5ccc1922b59ba1ce1732dcdd192758df9f530e0a69aa2befa9b6b988994d30e14d30f0dbeac18c29019f521ab9b360a13b435a86ae635ac38fa9068ccbea6b57353dcb20510d26f069188a6937834d518326e53c82cc190684de658c4c1c361831d3834d58cc4326b5d33258527477d3189bc361ad3324e861a6ee993199919986d4f7d56b1d61d669c7d58317366c17366de71733a6d69f55acdd43db71f51f56a46fc99b5a1059cf69d5b15f3ea4ddcb1cb3ea73d8302860d3ea72c7d5c1306db8b982860d47a66d5b3eae78faa1eb5835464a1e0c96161d1376b487c21eaf8afa9e4de0b39efa8eb1badf866dcf21d1ba6b5a74cd990e7906b96b587956b66cd686eb7efc8af98316b66c2dc9bb9610d0eb664d6a6edf8ad9bf07391240643b363ac1d366cdfb563560dd192d5b7ec2c3a3e66ac759f9834615ad0d5abe337188664d5087a26cdc1a1852ddad1d6e5b4e0d4b36ad80939126a87d96b39c75a3157e0d47a19239e1d6146e856da73961d66146eb7e9b9f573c6a4c29f51f917f80c11e0893ed7f2ddcb6b5872d503 (by decide +kernel))
    (replay 6 8 10 0x1ba044c9db0a778dd43db706ea661a772c315ab2193eae798736e0c56acdbb5ab0a060e74ecb593703b49d56c2e661d5b585270dbabe1cb69c7d5cf36e61d6140d0d (by decide +kernel)))
    (replay 3 7 5 0x30a374614fa8dd58501 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block980 : Impossible (0x1000000000000000000000000100000000000000000000000400000000100000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6797ccf1799e5f33d1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 162
    (branch 200
    (replay 9 7 18 0x3142bead840dab5ccc388918a1f5010315b73ec8a86fda739e8192229a1f514d6fd8551c43eb985cd4d6142c224eb986147d56c1225ba6673982db8628608e720d43a5093b3ea30e7d5cb51c3be6160b6fc416dfa062e63ea305130c11731825089139c37eb993b1bf2bcfb1730c144c37e579f7018dfa3340db75d46fc30aad906b7e93893906b0a7d5471832e6454609331f516e818638af3ec614b9850a0356c609cedbb4e1f551cdb98573ced05cdbf10fab61d64557361d4d08993711326e9db0e2be4dcb99d61133a6c39733ec226c39731f6a39831bf06d8eb1a6938f2a2a7d449c8a9cec38698e73055b69c1732267d4e5a8e74d870579da3ec39c6186ac9f44d016fc5cc61d13044d016fce7101b7e186909f63adb71a715b101ab63ad470614de0b265406dba06ba8fa86fd73276276ad8898eb1f67cd0da8e26e26e30c9d9ce30a2bcfb1d6dbc0ae795a14d1f449c9b9870c13b48a95a2315d44ddcf29a40c7d5152450d6e460c0af1227db6eb9879dcb37e82c8185ccfb37e2032de1f6dd610c387dae63e8b51830698af56cb99f62e6c395a30e488b998722a17330f059d322a6988a87d15a7398216a0eb17318756c9f1848a95a88b4e0db1863ec0c32bd5b61c9983ecaf26616e818d31f5115fdad (by decide +kernel))
    (branch 220
    (branch 194
    (branch 231
    (replay 7 6 12 0x9045ae170ed6fc6fc99853d035ac16aa79d636e12136d2714736e36f0d876a42818a39b73ad5b1059b77d448449cc16fd1357c12756cb59a62e6758dba660c9242dfa26c3856da7115206b598314d20d3ba484ed6fcfb0dfae62e6356a39f629a6dd331bf1d345499906a0342ea39b75ace7 (by decide +kernel))
    (branch 211
    (replay 9 7 16 0x5cc12736c454c961c1153258731d13111202202508899153253306482dd131f537e77b320c783505906b6ebaad637e36c3ce6fcb740421d4056b1b6508b58776030b782d753f264ae6818769110416b98f6b58c3a76808b98d586d882dab3b462a8e416c1a9e0b73ceb986fe0b1dd11329f06be637f0b8b9bcea3ad6818b08d59bf1de53d6b16b1014ed73454d30a78db5cc5cc2e680b0e9d8d58dfa060c744c202b98df9de81b6e3ba74c18744e036fd155ac454535010b59732ddb74cce705aa021012d49f17318737e454d32b41033148a9010b713e88ae6649d63f283449c8348a9276fe0b17543a15a3b431444c4848f9832bcad0ad15448aeb06b6e20d3b4d6a8e0c70c52593f27695e26660ceb6dc3248886491127d47774fb0e72061dd41acc86fc834b999239d4f6ac1da909f949c33213b5cc77cad0ad36d873251582c119a0b3b4d31d636c7d506a06f388cdf537ed58324939b643629a3b42dc4f8db2b60b1ad454d309f11511213e3095a324eb61c2336fde721b40c24e41a775036fe0b3ed471330b58b598ebaa0611536c44cc715f2e64ed3305bae616e29f01aea8182e6309111f457cc395a7599216e1221f45088760309da594860d2b4c709d9832b4eb1030ee9b70588360b2318142b61d118c0a4070e9f96b4c92bcfb0dfa331bf86d130ed22a22a7d95e3f216e48a060912dd331bf80ce76dd5b0c395a20222656d5f02849dc1690ae676827656ced404e70c9454c1 (by decide +kernel))
    (replay 8 9 13 0x77d471e724ec182064cc75992b98e70a7b967db6e1ad3a6af89397310d4cc53c49d4d2ddcb0ed2265353b61c2c2c38dbb06df8535471736fc24eaf8fb60c2b63ed4d22ac38998dfae61d6c38a68b0b7e1036fd753ec37eb985b9870ed3055b26617320686b9673b6f19812149e0b0fb0b727673be624e24f05b7ea38404e70ef1d624e7da8e14710149cfb6fe17086ae62027d8b9886a9e1734359940de70889a644c444869de13e6fce9a022e68ab0e2e64cc7750305ba063acb98638eb1dec39920ad0fa454a11731bf41b1985ba064888a8ed0d69de18a3b54f324af3ec18e89880ab6063a76b9a2a2266086fcfa8c53ce3087d1f52450326622612724503434e76dd6b (by decide +kernel))))
    (replay 8 9 14 0x1d644c69c3ead395a18686ab629a774fb0fb0ad21ab5ba626e13713780df53baa38a690d15ae9a0615b44c31c61a6e39c2031f47948914240656ab61019a72b55b2bcfb01da434a1192a7ab65ad030fb3adb7082da743ead901040c7591543edbad616e3be3bceb1f6d395a0f3ad6a390fa4e4540b753d750a7bca4544048a9333056b6dc7d4305b710382c8ab4e3bae79da3ce82c87db739e36e69ce796b3042d4eb22a86ae60ed17335a5350113b3141a64f8ef88fc3ed68fab4e1d61823ad475cce984ec89844c7db4e57ab63ac40464982db95aba8a68535e520b2d672ce9899b6e2e66dceb7d50d0899153b43250d7756161c202b086dcdf95f1f6b095a1015cc9b9821271731f6dbac23043ce7cd0307d98e40c60b6e73ced0df98711f1872bc888fb2061f6758c16dc90502987182d3b5a56ab60eb36eb08c143583 (by decide +kernel)))
    (replay 9 9 17 0x185876193ea30e5fddd2190e7a2216a2d6c3b7e2e661c454875035fdcb83417369cbfb9624e2e640db7865e50dd064a064443ac3148f8dd40c99b6ec288886fc60a4e898889b74cc3147687d16a375035fc24e85d470508c949d0b9375ac416e59d369c51d0c93773c3b43b49ba0616b34e50a2abf8206304a119276848a1adbae61f3226df8dfb9e15b26ee7ba619244473cb596126edf8325a714d2223256b74d150869132225089b9131ba578c10889610895ad852e62c24440fac2a2663844c7d3ac2e63e9826488890d18544c6e922db87691f24545488afec3bba39e21adb8e797340c315111375d40a1206db90d5ac2be4dcc3b6ec190582d6818eb2671eb6ed3bca37e73c73d0b840e0b69d731cf48a416e9b0e34e306df8dfb0e1bf21ab5b9e9b82070f886c2ead8afa9e86c9bb6e2662e637e9ba06bfbbafab3241674cdb97f0fa90f87dafeb9b32332306f39a73a61994065bafe818c29371019032dc3ec8190d2bca68eb5cdb7585ad (by decide +kernel))))
    (branch 186
    (branch 262
    (replay 9 9 17 0x3b44fa264046dc8a90153c1f44f866d274041a449c4ec9f184ad56c4ec49c49c89b0ead86fcd318706939d032263149d9ad306a78c38478b724e34a66bf9370819da4044cc80abe0fa2b51513b24544c8086fc5cde73a6a793b118bbe99afea683f2819011f4416af905b0e4ecad56c75b4e2761423ec79d5f0c90c936eaf9114ed851151e5372939bf0dcbca99afe07694237260a4e07d6e4fa864b4e6fc21adc9bf0ef222d394210d5cdcf4548086e5e518a1cf7946298237e18212718e5097312718a7d86fced39d2126ee589094d26ee7a060fc8dfc1618e416738fb72db91f46e4fa9bf73d155fc4843725ccb715f285cb13711fa336e4f3942b591f8bfc36fab6ea7b321bf396bf8d59cb0a156cd504883e98228c1226160b2dd6b09096e9983ec9bb5679cd3b963324dc7955f6fd012222022315acaf9bf2450d075a0b21a20b16eb586aa9ee5a8e11121aa39996fc242665bf1990e713b29e6aa42e5afe1215fd871f94822fe6fe0b406276e9820260a8e276e9be6445a740c226af837e2851357d5b1d643e9d8a793b23156c75b4e27673a4121a1cb53d9909b95f6fc916dd91 (by decide +kernel))
    (replay 8 10 16 0x19106de0b05cd4f6dc939154edf5049dcf06e89bbeaa7b6eee8b995f1e712722aaf85ccc914245481b6ea7b9660c57c9b9b713712722aaf87d47d50322a649916dccd9da9dc32cc869c64a2634e3eadb9bf0db99b30e4dcbf8df8cdb4e34e4dc64b6e61d5b4853b40c7d49b8d3a42336276f39b71f569c40aad9372e64ee1f665270c889dafe568c90a1276325a71b7147122d5ac28a86fd2722a1a710fa4eef9bf51c66c49d4723114719b47c9bbe6d3893b7e43e4b22768ac16c395a43e15a9b8dfc660c2462d3ab619245519a9edba42ee89950f86ad5f09db6eb999b17361e0b2fe4162e6f9a3169d2153437e5349b866db730e4545cd2732437e26ef9b4e37edbc62608cd8698e75ac648a7a6e534df864a2a48a1adc834e73cb09372fedc8585bf276c8bba14f14f5fdb96b5f9 (by decide +kernel)))
    (replay 7 9 10 0x30a5fc5cd4f6dc774905f50af9931e89db5af2829adc9ad7e4372d6bca9386dc7d8d6afe6444444cdcb306c3b3237230e6e4c8bbab08774a689394d6e5611271278f4768b997f24ed6b32f2a42034ac2665e50cda9e17f6454d7e515 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block997 : Impossible (0x1000000000000000000000000100000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6787ccf1799e5f33d1e6783ccf1799e0f33c1e6783ccf0799e0f33c0) :=
  branch 144
    (branch 220
    (branch 52
    (replay 9 7 15 0x814ee97543a29e26ea2837ea3bca3ec61c7d9cb53c3054530a3ca8aac20adbe64cce989dc0a87429e4ecef2fe2174ec5cd45324fb6154d28430ad6869cb99cf3ec2e650b5628a14f2764e9452c2f2b0ea684549993a0fb206a68534fb0d58fb53503514a107dafe5ccd694d1f5754043f29d89d8eb13b3bc898899f6cc849d8758451cfc8a3bca3ca61d6135205a89f6151313b5fd1f16b0c391889f61513794d4a6e28e57c51cb0a1e6a48f8d4a6e758a3875a6e74c6b4a685cda726e75b5249d010759271272d4ed10153424e8089da6e1d1276db9ab39ebf8939872fe4dda92c28a9f6ba86643bc6d8c19d63a6b5902ae6dbb5a060860a1e2d44f9cf614d49da15b226c28eb47c60c206c2ad65cc49d87405750c2ab614706489f57c49cd33b585069b0a6a4324d49d6ad8db9cf12774cef5ac1011deb5b6eb9874cb9a0216b74c74d273bd875346b41e711fcb2d39b739f069daba834e2d634eadb6e64b0a25948adbae61151155ccc911540587534fb514ad (by decide +kernel))
    (replay 8 9 15 0x15a39e22ab598a1f9057cad18ab58e782b4eb1ad3ee0b11f1bf796335cc6acad85cdb7356df9cf07d8ef29e14f3ed5b1e53bb19b6e73d6b40d4561448aa2b52a688a94f2661d475829e81a8a27629e819333bc7d81f66ac53d01b6e73d03514ed2844cc28a8186dd034eced0ed3ec18756c7dafe5ccd694d4047d03b4ef4ec16b16b6dd3b3bc9ba0645418756d274040ef1da61d130ed4ec6acdba0b39e21d51cdbad681b0aa287683bc89849cef61d45534758758ed30e8ab52276202a68d694d6a4087b56d389d8551d6dbb0aa289ba2a7d95a30a0af1b709f51c6ac275b753d0361545044c36d731f640dad515a9315751dd30a24e53dad12710ea2653493b0e2064ec20b466d59da3147dbbababca0eb0c51f6b9b5a534534315ad0508a398b059dd062b0ad59cf5ad0305cd5b1ab1d62063ad5b0fb82c8756b615ad07d9da315dd0d58fb82c6fe3330ea685ccb59832744047d305b751561 (by decide +kernel)))
    (branch 212
    (replay 9 7 14 0x64416b1bf396899dad5beaa283228666522b3a686d05834ccb1e8939033366b6453740dd86d7f1838cc46676c2e14f3a6db8c39da4560b7d599534055814404a3c7a40cdd2054541a640d4519928a40a66ddf44c5ac4ea6e21b3be3be79d1f1e73569b95a5a90c8819b78f433322b5a10f97f26ee0b5677c34e9994f79c61c5cd01a1b69cc189b8b998326f1fad647e47e3565fe3d86d4f6ddf5374695d428a1159159918721741618386d19a0b3a6c3b32faa9a0a690322a13a62c1a3e679dad91469cbf8e9b0e15b2e64dde71730ef30ead937077a0b5cc4ece58c53ac81a9edbc7efaaea6488a82b6d3c1a3071ec0a08ab3622ab5c8aee88a9757d424e568ba9ba2ea1876b461cdbc0a19b6b5753749d0b595a0c3b4f028d6aea6ea2a10297537515040d4f17f4ccdb8b59d361d6d0d399b30e6eaea4ebea648c38c3903099a0661d4d0c3a9e8a93a51429ac38a69a73966dd6b09999b2754f1871ab36e61d6b515f531511 (by decide +kernel))
    (branch 204
    (branch 182
    (branch 136
    (replay 8 8 15 0x2d61f630ca7b6e4cc53c6fce799b1dd3ea1f67d5cf27d5f0c715b3042bcad69d151dd1d31dd47d6b1b722acd84f8c356c27d332740eb81453db71d43ac2763e8b9a9edb830ee9a4e06e8eb53ddd6dc3bc27ccda063ada735a30e3bc758e98eb49e05077ba637e61d030ef3bedbbeaad85fcb9c8a173336a7bea815332742b414f39c6dd7330e19b2e67ce0d22b3e702b4e7d9428a9920438a696b30d0f2743ecb595e28c20639c9d4cc15e21cfb454c5 (by decide +kernel))
    (replay 9 9 16 0x17333681aea4543368198753466caf860c7a8088086dd5b0dba3d57d0106eb3657c9ba2aba8cd8cd9875acada9a6188f50123147a8a94d39c2e634e61d9b47c5ad371375fc18e61d1f26e26e39c8aafe28a57c8a94d43c89047b6e24e34d370c39378744dd0cbeab089b9c130e26e13711f1deb596140d9b874514276d396b12744c77abe15f6ad377d481440e1d15f1034ddf55fcc107da4e2fe8187db0e0bfa2642f32c32faa9a5087d5ab06dae6d3837e81aeacd849d151e523e878e988f52712740d9b0cda9edb8eab58d68b99b666c45481ad64cd7f1ad1b75d4bf86aced13730ead8fb69c3bc5786dc93824f18bba81b7ebab3617f40c34c63a4e30e73c6fd0b9cf49d9b36e1f53b424e6dcef06389b95e49d9b3ec7450b9f510ea4ecda06ad89390e9cf40d1f69c1f65792712740d0b8454fb0efa4e85d036dddd5acad0d59331f5266b5b6e0f9a3eb59335fc47cad847c99ad6e9b0e1e739e6ad131ce3e674cc30c313e998d5861be620530dd309f4ccfb0fb29e1ce8f9336dc1de30e479f5186ad90da453ea61c8756b47c3826189f4cc3b4998fb5fce9a06cda9a6e8d2101454404405151d487499874d874543bced3ea1daee94224e3e876873c6fcfaa0343d6b1d353c57c4dc226509decd9d31d30fb66dcf56da707dabe53c53c53cb9abe808bfa663be73d5b1cb15b69c9dba619b202e9b7e93874d331373eae78a78a78fb39ead8faba6d387d9f56fd15034c75a6e3ec4ecdf9de5cc86df53a6b58af9370eea4e4ec9b9f63a611e31d3b3bd5b17335a1cb5ac4553b7d54f6dd750e72d629edb9271cb37ed689150ea3d6dc42edbb0e24edfbba1d324ed38a795b1dd39699b6e23e3a693b7efaac218a26647ca7b361bf40c99afe2d61cb47cd6a063967d51561c66c47c66d4f6dc47c999bf61cbf9f640a6fc8150ba2a1f640c7d51561dd3534c9 (by decide +kernel)))
    (branch 162
    (replay 9 9 16 0x14d16b2066e8222b598303ea9e3bab5a06dbb0a1dd088888a6eeead615e1f4888d31113ad5b6141f63146ebbab0b0e1b76147589dafe35a1ab36e6e8c57756b1dd60c10136d5b0df9cf80d6b30629ae9b0efa8819113962be72cc1b9e15a103614a11033063acc55d469c6ae0b42e356b59cf30e0c51ba4454f0fb5adb72c2ee87d5616b573173061c74df53bd851f517f2761deb587dae60db9cf5ad037d5853b4a10b9b0a16a3a63ac7db0ea68f29ad454614758e98b998726edb8b99373ad5b22a36e14d9651eb0a76bea56840d7f2e65d41b6b986da063ec61c60ab65846ac7d8faa063eab9aead3840c878c183440cdbbea1a6382818c143aaf8818fab6ebaad660c37e73d473a61922e623d4740c0db5cc5ba9edb840d5b10360cb98b9b0eb08fa9473a61d3584b9a2a38281851d8726e3ecb0856cfb1d6b9887a0621d5cc4ca9660b42efaa9edbad6ee83ed7f0b5a26db9031ab7d460cb58ad96b74d87534dd1a42d6db8b9ba21da30a64575834584173325a7089b5643c7590372cc1812744c75a6e57cc19da40dbf5d43b43743250115f0c51d69b90f1badb857e0b39e2be375b740d755adf51f51b73ea1473a6df851c87be673c51dbf5ac818af882d7353c5cc818878eb206faad6db9baba86dd6b30e6fc6ddf50faa1e324dd585dd17506ddf512716b6dd73325616b43e66dd032fe1da36c36c7d56b0ed6fd03614c88b597f1de74d871850dfb0a3bae9b0e644fb53489 (by decide +kernel))
    (replay 8 12 15 0x509bf19219230e5ccdd6dddd35a14749c56ddd06dd6b26e57cdd7d4375911b71135fcc8a9a37e69c13377d47051ddf4cd5f0c953c47ca78cda261d69bb7f05851c47c9bb7e898b9a9ee78898ad8965133744ec75a6eb594f6dc3ec9b8a79da6460d04dca7a0d82e590ad94f6dc80c7afa82d636ecda9e336898ed224814b59871d31d33bd3b19b1e742e878966331e737f0da3d1b723d6fe0b57d137d54d615d108190187436eaf899afe15f49c9dab63561badba9e5cc2e617377c77ab64dd6b0eea1d07d8f5ab1736dc1736dddd3754f7d4c91059cf14f6dd1ebea1b769c874faa8e1f56dd5f043ab5a3d6ddf553cdd1a46dcfa8768dbbea11326f1e94f48a29efa927325dd58432482df56b5e5 (by decide +kernel))))
    (replay 0 2 0 0x0 (by decide +kernel)))))
    (branch 136
    (branch 138
    (replay 7 8 13 0x19b3ea7e47d5d137417340a7d9852840fb69cfaada3eaa79ba0a313ab98b68451a74cc374a31332754f314c905acc38274c953cc58341df69cdd0d3a6636eb58d396b53cc57d5a93221df17f74c21c7594f2053eda71876fc17f16b2b64dce9c16fa869cdb5cd990dd04eae6266bf899a9e62aea7e5a9325ad (by decide +kernel))
    (replay 9 8 18 0x64431431429e5ace997f6fc322df94f2fe998a78e9ad6202df93343c9d5b42e6a786eafe5ab5a09d5b43045aa1a0819335b585103266a688190f10353c99bea628cd8a3ad619b274eb0fa9ad51c3a2a390f5ac69cfaa9e2e6057ba2a3ad63a8ad9331f543ccd93a818d69f53362e643c2750309d3add16dcdd1a709d081a6662bba18a4047586fc9d40c40451c6ad4f3150f0b9a8e53cbfa66fa8878fa83ad011de40c7dab62023ed33274274275330df90327499bea8683ec73a6643cc56e413ab686153329e62856cb9a4e24e99a1b0687d43ac7da6610324eccab64e8c509d09d3050d0a38819272663ada75cc0eb5cd2726640d5f37416a31499a06c2ba221a314314778dd1d64ec4ed0d5cdf93244043ea64a1a4b22be999ad0b5b4e40cdbbea6e840c938eb1f5284869922b64cc66dad0b9899b36f389d875a9e56cb5b6efa9ba4e8fa830661cef534c914f2d63727d429e5adf537460c9d43db70c91cb39e19272d8327503315a95d418a36e86864834eb984e875324c15b4284568c553416a62b0b0e83043558528426660d8518322616a2e664b0a8198a435dd03bc8090d18a648434c920209ba9ad58d59cf5acc540c40456c8093a19286836d730db40cc51010c943486c878b9a0662ad6dbaeafab3206082e639c7dab6db85cd011f6d393ab68818fb2666281f4c10db9cf5ccc3bea86aea07d07d3157508198a1131b653cb5a063ac60c3adbb0adc80fa808c50c11d6c197f1a72fec388095b1d33ad730cc8fa2e63a60eb69d0f60c2b656afe4e8b59832e6614c540c18280860a1a0b996b7d5990eb61c6095a0b9ac23e8ad1834349d07d8ef5acc19872e6614c56dcc96b46e42025a8914869924e8dc95a077ad65cd8730a62b5a16d27430e5ac40d4726664a1a34e206db8afb5635636e8193372c6acc39b75acc508a49d16a808b99871872e65adb72b461c13336db75cc266dbad662b5afab5264545 (by decide +kernel)))
    (branch 176
    (replay 9 10 16 0x1f61f62263ed836ac1aa30d131b63ed8707d87d8db96e6fdab21b4164370fb0ef29f50c2b565cce987db6f02b220fb6ddad5143ca81877d870e8b0e938dba8a3a61f6dba9e868fa8b515f1b630c6a99b1e7914faa1e33674cfa8fa8e9a4edf8df9cf3ce3366aa6673ada28a1275b5bf6b57512710d5144825d50ebeab68a292713324eb6861c87843cc398622a7396a1ce49c61cb5a4543cd55b6191b716b5149384cc905d36e50f08795f79ce78a2b6e30674d274edf57943543edb716b8644cc4cce721e37487d1e88666547ae9a4eb683ed4521906a8e76461f3ea93bcad6b321035fc40ab9a4e0af99b5b61921d8f4ee8dbbea36e7d5ad1f52053ead686e4ef4352779421a30487486b56c288992761c49c6dc938dbb7261c5ccc38bf881b6ee59db0c872c61e3d44c86bba34e21eb597f1cf30e938c38d3899ad6482c19da30e1b6b9a1adbbeacc82fe6fce98bf9bf3a6faa023ea434e9ae6cc81cb82d7317374c16ee5905beabfb328187d5011850bf9d3266b5bea878eb1831f55fc3ea87ad62fe5ba061f640cc2a1a0b709d3ad995cc60c868868eb5ccc16ddad51428a0fb1ce3cad59da4351329e3ca37f01a1b1ab53c86a763750f18337e6b43ec14737e779827d58743474c7d474dbf5b42dadc873d737d50d10d1b77d5e56652707d54569c7d439643ad59cf3b4fa851cd39827d50d6e41473b5cb3a2774436d3beadba9e13343a898d59011f47d466ca3c3a86b0e34e5fc6dd4f6b5035d4c9 (by decide +kernel))
    (branch 204
    (branch 186
    (branch 100
    (replay 9 9 17 0x8fdf55ad4515f1b923f7d56b5b46acb690dbeaa7a1e1cf69c35234e73d850f99cf44d7f1134de0d3eadf821eb6b722dae59f51f56fcd383725cc6e6034327d5475b4d4b9eb5857c9bc3a2be60c21e3adab3e6d38bf9a772c5fcd3b7e15b356af86161b432b99831d6e7c1a35673df553c6a451d6d1d628e4dd4511305b90eb0a16ee5a2635b01a8a3ad5f0b990f5b4d48ad8adbca6a4eb21d10cabead9735142e656e3f7d56b0ad83edab6fc75b722e6e58ad8eb57c2bf0ead643ad6886da71cf47ee59ad2d6faa9edba06336336b58998898dca6639674d6b5b4c11373e660c3ecdf9b91a96b5d30f99b739e3e673d9b5ac74dad40c1f6d397f39e1f64346eb7e3be5fc1f6b6b7e73db944c7ccd585fdbf40c3ec3edbf6e5450d6a0d69c69cd49bf39eaf8bf9cf6e53356c37ee98df9d330616e60d4f1bf0df9cf66cc18eead93a758bf8bf9cf1df21adf8d6a0d6a55b0285471df56c4347db7eb6b72518dc866c998d4bf24e8a319b28e1f4c10c50fa75c1a3964361d651451c3edb9029f977c2746e8c109d3ac814a374dad5cc2b6cd84ca5cde75ac4dc6dd7356c72c56c9bb4e60c60cd3ae675c7e3365fc9b89bab63a6b9b9efaa4e29e8141421d4dfadb1e87d817f49cfb17f4cdb926ead8b68d59a72fe99813a7d88f5b5bf57c5b475a9e352b9c1a6b46dce79372fe2fe4dc7593339ead8db9cf352b98db8d59b782ce78db9cf5cd4f7d515 (by decide +kernel))
    (branch 220
    (replay 9 13 15 0xe716b10f44c99b0a17317347db720335660c60dbf36e73c60cb5882e3f69cdf8818af6dce79f6c2a8a19b0fb21ed397f51c21ea3840cfb16b43d4510316b43d4f6dc0b5bce7db4e2333e67e55b21b0f9c1a3063351ddf1b706a9f639da7306a7860db73ce23f25986df569d5f0e5c0abf88155b0c1bcea7899aff0fa4ef28cd96b2e63be6fce78b599b40cdb89f44c24e3ad7326ea38875472be514a79b61f63069b882ce79b77d502ae616a3a9862413f2b58e597329f0e9cf1856fc49c9d14f2d4e708aa260aa939aa8690281ea8a7e5ad02bd2714540ced05ad27081933305473b4a106fcbf95e3ace7a8e37e73c759865a836eb5a06454999270819b636e49d13266af8454898618dba268193357c142afa4edf9aa04b26b43d1d4c136c226df8faa8e3ea79c79cfab6eb59861b6336df88999b4cc6ace990cb9e69cf3844dbf3ce432e9b6eb59aa87905882da774c49dcb1d328e3ac51dcb73c73c9652722a20b51c82dd336e482915e714723f7d5cf43d6b0f399b0608b551dcb44c13adb9150db9e730418e898a33552756c6dc5ad2774dbf2591e73553339d6d (by decide +kernel))
    (replay 9 11 17 0x4cc24eb5893ae624e73c0a13351428e99b9706b2205ad9b5b4a285b8e73ac13adb9cf44c2261f639ceb51c32273a9e4ddcb40c3365ccdd2060dd266cd874d330154b73756b5cc28ab98a796b644fb3541e7103226dbad62067d8a785b8d53edd30f28dd77ce9a66ad9ce0e753ceb0ed16b1b739e7d9aa1d33ec74d3336e5fc40ce9a9e1915ad4739dcb16b3a621a2633a673ada3759b26edfa4f0e849c87889a663ac28a3adb70b5a8a4cc8791f9d7059cf5cc2d4a285a9d69bcb224e4cca38e7ae64de3d0cd9738fc19b2e68992787663904436939470df97f1b78fd2728e53ce7036f1fad693873a9e51d7323347e21aa7a1e10f28a3ad0d4ddcb7d48341822d45149383e8b544cd58f42d443c899273560d9641ba938b5b6e16b40c1b75acdd11f2066aa4edfc3a06dcb9c171f8939b709991382c40c759138cdbf876590b514526649c51473d3316a899ab1e88760b1bf8cc36f0e86dd0322a37e2d6dba2705cc720beaaf85acd514729e7380b598e2664e8b591339e5acb28f4d55b55f35a0fb1ce6a853db71bf49d5f87619 (by decide +kernel))))
    (replay 7 9 13 0xa2a2a22693ada093c3a0938ef61de57d56d35a6490e8c8a1d1f543ab591222ad6887469c865b76e4fa839693b367d40fa99b72bf8d38adb72276fa8609f549c7d51523d3ea3eb0ef29229f52453eabf84e87d69c3a622a7dafedfb5a1276447446dcc3a761b757cc3b9611357c1468a8b54ed7f13b0a78fa8a34ed4743c938af98718714743c938608b557dd144da77943048a8b56b4895b4d5 (by decide +kernel)))
    (replay 9 10 15 0x7d4d6821e11e2265b9cf40ced0c711534cd56ac87c8a860a6621e454c31a6c38b9856c2ddab39eb98455731a6c39aa7db72a6a8a2da864fa8fcc1a4361f335618e30dbf835371851cb22621d51cdfbe630e6ae31795d108f9cf74447c7dc1a3a21a61a756ce7794c114f43c26e37e30dd139ceb6dc0a7b6e61dd17946fc7594f26e203396a7b6f06a061e545441644de53f281a9a0a1063ad68793a21e5a80f666d1f6dc6fd2721e1da3a9821bf2be93920a1e36e49c879da6181d4c116b37e73c73cdfb4e40cb51cf36e24e6dc51274e75b428e14756dbf396698eb1472e672cfb0fb1d61822b54730c2e66d8eb08996e7d81dad5a1e3ecc36dc81a8a39e40c6dc81ab60819f687abe20628c898b588990369cc388990357de549c7e4396938e5b6e396396dba06f2844dab37e72c8188191f6de0d53c794fc87e423edb88fb7f068ef919b7ef2ab693849de53f2818207069f91037954d43cc30db9a661c61cdb9ce0db98756cc32be16b0dba3ead986df839689b7e73a4e15f284518939cf36e738e79b730e618e78df8e7ab6d39872d50305ccdb53c3f2ef9cf20d7cd019d33ceb5857dab33630e79d6b30d0f5b4186ad869d5b2e67d861841ab99b61136acc343c21f069f6db903514d56e575 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block832 : Impossible (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 248), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 210
    (branch 116
    (branch 212
    (replay 7 8 12 0xc2abee7aea5ac8885fc89b9e39e6491118316b85d059d37d54d11310d8ed26644d5f73cbf85a8af91f2b4994db9cf37456cc95ac22a4ccb5445dd016a66d4f39cafb7220229a0eec168a5df57c775cf4cd1113914d32230e49ce796a24e73cdb9468a89386461739e8f84461739e18e324fab6ea7a062be73d3310b9cf444eb5ad0d1d34522e673c2be73ced5ac4351177545 (by decide +kernel))
    (block837))
    (branch 96
    (branch 162
    (branch 181
    (replay 8 6 18 0x4044549d080877992448809427683247750f5fc5345fc36c73ba6d6a0230a778fa30e1b621e2c22c2bf9852bc43c9f44ced012736c64ab6064c3ae8a19186bfbe62e6d6ac20c944d85088b0ac184e5851f4ef0ef1855cc0ed202cc93944d7f26e20230e192c28665ab5fc2fe80a728986dcdf9870ef4e4192b08dba72bfa26f9ab673880851c76a2660d731832e611e27d130b99923b84e51339d5b1d32429b9d6568898899016648a83321733b43e9d70eba230a1d3535992330535136ae1b3a680c3eafefa8226e890117320243c89536194842720ad2fedf9391131731377cd4743dc1202ccc1a1d64e4b097f7743b441a879d64058337418e1275cc3bd8732436cc3a7289844d3960c2262c277b0e4dcc19861b627511061cd59926641016fcdb080b7e5b81922ab0a4fa728986d83e9d33bdad0809b66e5830ef3322c2d698330d0f19907d1da1135ccc19129c9113ad0d (by decide +kernel))
    (replay 9 7 16 0x192d390fbba4ed6104e488b7e9d83242b486a2230e325610ed0ed14d44d0d113775396acdb1b70c29d307d644dd02d5392226d9ad435a716161c404e79910dd21a16a808e990d645396fceb5cc1da3250d0c96b41b6d39bf2be3a215f28e76876992dc9dd0354d6b4e77a72c3a260c958437e61d134e430e8a8405ab1dd61c49c1f4508d59baa786e88095ac3a7289b4e738332d3b5a1ba39e16a3b5a76fc17329e6e8b99912b5a739c69c5cdcf57cc3a2637204fb7eb9a72869d60535d11011ab44c87ce71d643e86b7221aeeac2c382026e8ad21a9cb2261ab61393b4a681f4584ed0ed535ab44c44ddd0ed2e6226c3a761016b4834d69bf2be1ad3bd870db1bf0874692d464b0e579da898774d686fd996ac4043e9ab36e9ca2606661d27289ba2034942768a68fa0ed0a153c5514d2763e9ba0a6a26df95b0c844d393230681b6808fa3324e46d93b2b5ad3baf99cead844d5f029a80911644b0b7e9d858474d015cc58480880ba69db5a35aee8808ed1011da568b09ba2022026eb227744043a680992d686648753974437f0ec32834c89b70e9a02d69dd39d5b30d7f1bf1f53b48099137218636c23e568dd3b53906d95a88836c5cced4e436c4ea2286857d851731394346fc73e193a66ea9e16a30e37ed395a3746e50d56c445913ad83 (by decide +kernel)))
    (branch 134
    (replay 8 9 13 0x2be15f0fa938b99d6b583b42dc6196a26e2335ad0f2e6a3b7260d4f00db5ccc1c1a878879b740d4f07d49cc93220b99aa1736b50f6e418735aa7a061e561d27325610691733224ea222c2306af81922d55b4ec5851361c22674cd6b0e66cc1a9e1870fab09910615a7306878c1abe75ad6077b7e3e8eb07d4544ec374eb24e76ae633633636c9393b22687d87057d3b057dbf53ce9ad677836d5f0cda8e49c82d0fb0e60cc356c1473bd8744ca113b13b2d46fc7d07d0ef4ec939da0349de44c893ad736e461c61d61061d3b1d64486e9010b50b537453c49c9d8eb5ac5522440cb585b9d61d61ba51a763eaea0dd404534b50a69de29a4ed011d63ea26b999174539 (by decide +kernel))
    (branch 62
    (replay 9 7 20 0xa78819831bf3067591357cb9a0d35a29e1bf49c7590ca26af97335a2e706ad6cc8768af8d5a9a35a1d130ead9833a6a6a9e2be61c1da1aa81ab62b640c6b57336cc1a9ebf8102a176165110cb0b32ba2a397f037e8f98379ce7c320d3be679dd125173d473a65fc745b753d6b374568d6836c818eb0eb44d5f1e722673ad680856b7210330ead94d0cc9d14ec29a6ea9e3726fc3ac39e5fcaf35a81a9e744ed614c94841ba9d89d91339c8648645ac49c73ab6dca02644d507756b865990d506ea761aab5a2ac28b9839c6196b276a79ba29e202b99d62e610dae653c34ead93b61c5ccc3ad6ba9ba8986b4355a70dd57c3b4ad9ce81843cef1461ce61c3b48a90153d034ec2ea10351c9dae66e8ba861c81b6e36e2b5a756ce744c039c5b9baa78ed69d730818a347d5f3ac40431c3e69d9468f843d3b3bc0e79bf57c69cdf9cf39d0122a3b4f3a9e47d031e71ce8986e90f0ad39c1de28d1f57ceb5ad917453906e430e818df9876acc944ced073ab65cc6d893ad68a8dc94d17f6b50103ac6aca3a1e2d61d6a3b0e899da4542d62e66d8eb61d01073b5a2066e8808819ba9d8d68ee880a7620628c8aad66ea263ad3974424ead8e8a3e1016e5470142768e751db953c2b6535136fc534dfae62028743b42b51f7756b7e561 (by decide +kernel))
    (replay 9 9 21 0x8a8455e52843ca348879128080c961d1310f2069d8774d6ac2c291213b202c2881832587187432cca26b0942768cc91114d35a24e64ac24e82d475a9a15f44c0b557d1330ea6857d1330ebf90156c11f40d852020db9cf48218ea6aeac2a264327d46dddd7956b0e9ad616b40d5b1d33cabaa9e432614cc84047749d9da2e64ec2d5135fc35a8088aa7616a89ab629aa7aeae8a72202202b58b9881840c534eb23d7353c5cc1aa44a1e11e2029393b28c8185cd4f0f9b9e8f9d6b5a72c88404769154e56137433237e80aea11124e3ac9dabe13b1d144d4d3b5850c3abe19239c47cdb49c454889014ec3a2908b98809d14ed393b411329a80aea61afe2e6c8849c9d89db0e9c8c920237e26e4e4db0ef13910161cd6a069d8cc8b9987745133b40ccb7e93aea20237e2ea9d9913b53939c6642e651cc88898c38c947da77449ba420b998347ced4e4eb061dd1187332809375d409da0220289ba29cafe644c356c4e480806da3eeeafe7690113944c4052710122623e44ced3ac3565fc76a263ad8774449c4ec93b7efcac233233280831caf88a847a8ee8a26089a8ee89dec28664665015d44e43bd991010899276fc8cde739e768c9222e8b0a8f831c93a020c744c0c744dd130c9d9ba1854e44ec93b321133b474444cf28e79f32be49e0d664dd7050306650149ceb037e93b32809ce332332276808cc9132763ac64b0ae89de33218e336818374c31d339c8993b4040dd704751991753741bae0b9e3b9d609d98e73ced1ce325857451f13aad8664e8a722021731854ec89ba27681daa683b54d44c9dba26ea42bf88083ce898d26e5211213ad37073a02c88779010808779da4546b45fddd47d397441db0e9dd7e5615acad (by decide +kernel)))))
    (block864)))
    (branch 192
    (block882)
    (branch 156
    (branch 212
    (branch 250
    (replay 9 7 14 0x1452022666446acc385d5e735661e3d4050d1d11ad1d2a285ad850dfae661cf3aea47ac8a1a568a68b98dfad64cc80abe16a29a6190160c4ecb98b9abe66c5d502b0642e6dd6b4344ecaf9730c360c5cc61861b06bf8bf9131de74cef8ee8eeaff0b8999151225fdb75ad45075aea2da5d5331870eb2fedba1740ab587058723d664b50dbc523326ac8fd870b9a6661ca797f17f5adb78f5017445d45d4774a166428448a1a889ba30a5b45ccaf88a457d836dd6b07791f3beb5b0e115664f38c3a8abfab2142114ad6db98714f23d4cde7405751910868809135349111511316aa68b599b374695d51131435661ccc9d22da808534910b99835fcb58b99832d648a8a23d66477ce0b0e29a45286cb9bbad58a3973276808535e5245d137460c60d4f0ef0e09bf35672cb5405730d59b739714b22868644ba893b0e3225b4b98d59b74ecef2054524a236f14aea8fba22be24ec39731910349a6c39733bc4cc9d9732d6bf8b697f3068a51f51429a77991434ad0db9df2be69cc19cb8143be69cbfa6660cb58869e75cc564489ba1e736e8f834a9e75aea13b1d6db8af8afae65fdab16d2295ccbfb9660c36e6acef29e2b29d57f5ad45314ed (by decide +kernel))
    (replay 8 10 18 0x2b6132ad6ef94d39ecd84556b19b44428448a8aee887dd36b64516d21a3b45346282031fb326dcdd2413967685a8664b530e5ad1f0b9bce72ced16b3150d0c54460d1e71cb5fc8a58716b2fe61c45499b6e6e9116b427657d06ada47a61dad0518af9d64cce729a29b1e829b32b33068bf901abe61dad06dce769caf96b3ca2d65fdad1e535b1e85a97f2d62d72cc1a489ba16d35a534a2a0244456c5b53b4548695a15f337028a797f30e35661d6b2ea2d720c1a20228e1d62023adab73d1316b30e869118f4c52050db9cb5fcb5b5a40a5d45d6418346ac6b58736e243028b994f2b6815cf8f4ed74423e53c8895b7cc5ac47cad9116fe171111b6c391577591073d012b44cc8a8769d662873ce918a3a248af39cf18a76c8214777c615cf0e7ad657c628b509164450c828684058715f06da027455b15b322a295a09055b11f3acad18ae89453b4454c885a8c3a3e53c53cc56150d815b9 (by decide +kernel)))
    (branch 194
    (branch 214
    (replay 9 8 17 0x16121a374375110e92024346eab21bf266acb222da565f510d24521a29ee98fb0df93339c36c6a9f6ad8df86fce756c7dc7e86da710110143cb08fb266bfb722024cc267059f611260c3bc49c579f6df93311153c2d4569335fd915143a65fd0f0454449aa7d8354d353c5647382b44487d354fb5fd91111133336ac9badb88083550103e982868f3c06b5879d335fc404ef8485069d2089122ef90f405a70d53cebf9f62fe5ac354fb1333741d243443cbfa025a8dd5659b5d423eb5933101a175ad0d07796d51c2eac1906b5620543a4356151c51cef106a056dc815ab56c8756d69c5850ea0542ebf9f62c22661b73bd6b43447c99ab21121bab0899a1aa7b3664837456cb544cac91505aada16aaca02444118ab6dcbca22a16a808404b52243eada0dd22a4887d09994d2025a912ac9aa3721ba1ba3bc4487d304112dc96ab690e8875b9396f3a9e0dd2444548096aaca1a1331f634d011120ea608448699823e86a8c10d397f39c0d53ee0b16e5fc88a765acc72660af2243e8750fb0fb1bf36c5b86da76808ef244bf96b34cad0ef086901222535bf2fef98888e772c1127d87488947c2227dafe11280a760ef9f6ad87dafe15e56cef5ac0c22fe808808ea7385fce5be65b869cbf9cb39c0fb80d752ddab08097f39c2242248f07d21c72c1d4e75fcd317f2dc1f63966fc8f82c3557f17f2dc8898e9d87d84488a8868ea739a60fb4ec2024387539c8898e22a10f79ce5857b7e5fd01a025b88a9deb5a2628e774a68a6afe406564adb4e1f63a48097f4ec3a4224bfa023bd6b0404e723e276222404e71012dcfb08f10e2dcef82c80e2972d331150752b429a484fb11f242534ef224db2d54510d0fb21ab695911f0dcbe63040af224b510d1d41830595a6d872c51cad34c1d4439de2dc0af224b50c1112569b6d5a2610d0fa22234c5790f2b5131deb587d8ef4cd4532587 (by decide +kernel))
    (branch 172
    (replay 9 8 16 0x1d23220c89a6a2933154664d590eb4e61c36cc1b9e2e63bd332d43ecc384cc639873ec6e50f23c21e3ec69d336e443c7db5661c43c7d8b9a6661d45284514894044556d3541aa448a10d3a665cc878b69dd61c7d0ea454c90d519234e77445499b7273840d7316a16ac38c3a02a6847c80933113202d5ae664431c80b0ea28a78ea628c19f51df2661456ad0eb7e0af1019b6ad93327706b0e43215b3061032d5bf1059cf47d6b05a90f69ce7a66cc8c19331df5acdb89db0f22c1a0e7a3eb586dd1f24edf893811257a3e5b877b7e9982bd1f2664ed878759b1332416fc332999b766cc3beae08db8fa9b726639e6dd6b66418e28d1f26636ead86391517336dbf2762762064f862862a66578578e798e40c91192332faad6c3991774dd0f39cf1272264ed872025a840cb58db276644b9b7e32261ddd1730b53bab59837d447c5ad4d66cdd0dd0451b93ec15e878a31b93ec55284244b522a16a37e5ac9d89d96b72cb998328431cc1bea3083ec7d4dca1e2a82a96a449aa3be11f4ed871831de33616a16a51b0e79d1f5ac61cdc9f50e72d472c39db93eaf3a9e628fa88150f1f6dc872cb59dd47d873250d (by decide +kernel))
    (branch 162
    (branch 220
    (replay 9 9 17 0xa7b6e36e77d4782cdf856c998a68a6c7e7d547073ab644c29a73ae62b65cc89bea9d851cfb24e16e16a6d87d5ab3251307d8db5b4a6a661f64353b6fe0b61c37e79c434d353c1b618a404eb79c77cdf9a699818aa79d6878fb60c06ad4f1f661e3f96422a3ec3250d6fe3183437e61c61d5b3a4434748a69aa7dbba2e62e64ed871734cc4167cce993361cfb09db0e0c95b424e56b067d836c9db0e1aa7dae6dfc3a15b306905dd06dd736fc6fcba86ab061832766a8c96dcfb034c644c7354fb01a6454d53ed7336c0d531c69a7608f95a2bc5a85aae6df9b689b0f0ec360778648d53ec759016fd731d31bf7943246a9f6ad836eb99b62e62665ccef14f3ecc94360516d276202314434808c536c192629d62763ba8748a90136d8702d4c549c74cc70c93ac3a68095e7d87d8b690d6acdb8569d64544ec75a02dfae63ca10d9d35d5bf17579e0d0df97579c4446fe0b61c82c326031823adb7874794405d306d9d21156acc943419257863c623adb78155b0d59e540462a6673922a33105ae636ead9838fc4166dd4f30e1b710140644d878765186df569c41a7da03106c830d83bb2083227593a9b70dc3adfae64d6127226c38869f65ce3f044c51cfb2e66dc3b2886d8fab221b6b98eea0d3ee4156c43ab9875c0a4828150f24143a814fb60dcf05aa263ec9987d4999ab44cc50c390f1f66a8c54043a47d8998a397313e7d5ab39e62bba1922026d98706a89f30e80880a9e6986d888b0e324ef0808c53ac41a7d4905cf5d4ef43c4548083a844e1d73c5d444460c3a3e98a738808c91ab11179cdb84fa1e43a905cf314fb5b453c3048f1012dc3143bc759823a49f2050fb1333be1d14f21d3bc62bea648454e919216a21e34cc9314e74356b (by decide +kernel))
    (replay 8 9 14 0x875c10b6b4e35673cdb9ce36f0c8c972c82d0b9330c534e10d3260b42ed590eb9e103266738999b629e6e85ae17325b77748341b681886a662ea6e82bc9996b775ab8c5bf0adb8221a2d4888c920d0d310d36d994eca6b7e1c18346641de4045a9b65361d86464b96115354628a696a1150c544c99ad66e90d10d0999f617f3ed6b22662a2223e2fe7487490d10d0698af51cc544c99ad60fa435bf0fb0e71b621a3153b0c55ad1310d22218a89a670e992eeb0e088c1680c4461b6dc774a69116ac4cc73d6b27620b965209330c521ab5bba15a31486853c999ba434c960d991bf16d1de445ab073ab6e58649010f2911406d3a6645680d0d915a03436ccae66d88090d2221012bd730f2a024343cacc9ab42e779a6b59018ccae61924066acc51e5404d34ec192445a7105a3325949e9ae1b406b5b56112315dd1c120b406db901a0b6fcd5a7689b0efa991 (by decide +kernel)))
    (replay 9 9 18 0x1baccc3a21a3366ec6221a35661d3b187374375997d41f647cbfb6e61c66cdd3246acdb8b0b7e61c3be6fd4712c875b56b598747c77cdf9b730ead836e43ad3a3e24eefab67da4243623e4cc875a73554d0739bf18aa790ea055342d473899a7637e898ef1f61f4c90a78b989d8eb226b58809132eaa79ce6283ecc38a79873be1d32475435b979461cb08c3a1a18729e3823bc484fb29e15e31c2bcfb29eb9b4e0db98e40a938ef29e909f5079cfb34c998d394740e1d30edf9bacc85d5010a793318e16b3368a85856b16166d332bcdd0cdb7e4ccb096a9085a8c50c572d0d39c40486415a39e6dcc73ceb59337d4dd1011f617331c568911012bc609bb0e9151152d4d51b720569c40abab7e20d69d870adc0a5d59b0d518a1b62b67383e9aac399b01223047566dbf08f98a5cc5cc7756b3364cc62a4250b330e8404a11754343ce4cca143a6a8ee8a389992139dcb07381157543d4f69cc57d4c8a22085d0eb6eeead6044d0da8f1eb9e23edba662662598350eb9e3ca875b753c19b53c85d6b7742fe69df306ace71d63bd4f07598e88c16815cb09654f835cf5cc23ef9853d1582ce79e5113088b4e73cb58579f640c9991336c39cdb88f94736d3b8758716b266444794baa1a1de206a7843a6629a17551da743c3bc88a763acc57d41baa785aa3e105a8e22abf9f6ba87d90d23f0e83ee1d22ac3b7e64862841aba96a738c91153542d42847d8b53540b5224d50b51751d4c539c41a7d5753250d0c50d51de4341ce9987da1e629927d5110c51f616a8680c544d871bf5d4b5039e3ad471d4c5434e70c50b58b5b0e3ec999832d50122a6a829e61ce71f68699218a15a0e74ccc521a1f4c94461d6e56d (by decide +kernel)))))
    (branch 200
    (branch 162
    (branch 214
    (replay 8 8 13 0x37e3b41da999821d636c7691106acb540c6acd353c2b4579f6d381d65aa023b43541d6af96a1da16e2d4d53ec8910310323e7583e90d2060fa8f9a634e7d9d213343caf88fdb711169cfb2b58301de699aa3ec18636cef1f65a9123a40e744cf98288ed0ea2be2023a47d8ef2bc890e71012bc1b6808ee1ac779226993356cad61c3ec818454449aa2665a9d20b50e9c8a699aa0c340c23e40cd53ec30c74ce59b740ce7099ba6406e59a6748739328e9c8a6984ecd3266778e93047d1d32063a41d33e6739030512bd5b222454fb0e89da445332b57f (by decide +kernel))
    (replay 9 9 17 0x4327d45b4628ed21a062b56b68ea0ed0e7435cb3e61da9985cd0d29a7d5ab0404db2b644d870e74cc15e4cc2e66d91f61d4d0b985793357c69cafb0e6d8d3899abe34e57d873bc0ad5358739d0d3ead5ba62fe7d50324447c47c1aaaf9de202c3a761de1de9d830c6db0e5fc8cda718772d1f4cc7cc3cad58f2b0e9d9333ec2dae585b4d529ad58355bf07d9aad58b6b0e9da262022da3ecd51bf0db1d672cfa8628fb535ab13ac36e79dab984ccb9a023ac2d4c3a2629a6189390f1d629a7d80db61d6d69ca6a2637e6acdba766aba61bf0bf9730b553df56ac37e4ecdd1f6db8e583ec5aa260fb44d4d6fd753543ec21e1b67ccfb69c6fd3b10f1f6e58d393b1bf72cfac36bf9733b503225d105cc2264ecd320643c35661cd35cc69c30e698c75ccfb224d579453c9983aae66285cd4d05d5bf40c878a69f64485cd3b1d635673c37e748ef69c27c77b0e20673ab6091874fb306069de539ce90d33bcc11f461c27c698e59ce43c7da661d60fa73c23dab53573306629da0df89d9f67684050f20644c44ceb1010893acfb51d75075bce6ac132c36d3a0b11888ac827dc3e44de53eac38898eb1bf1bf7ccd31bf11322adb889b4e7390f8df8898d369d873bc74cdf8c398337ef986fdf343e60c37e769832bc6fcc19d6db8f29d31132761da39cc195e15e60ceb6dda73ee0539ead95a2665345090f9cf5cc46246248aea699f5053575244e790e8fa73a1a0df9cf30e5a9861bf39e61cc318737e37e61cfa8dfccb0d9a63ca86d0f3b453c938759059deaf88986d9dec38226f3a3e49c3bd4f0ef0ef44d8734c57c44c9386fd5b1bf6acc1a9e69889b0e454a11a737e834fa98343cd55b5b9 (by decide +kernel)))
    (branch 172
    (replay 8 7 15 0x29a3a6d6828d6d14d1548904ed870df83bd5b61cc31ab37e73ce7056c8734c61cc33555f6643bc1f4d51a7132c2e4ca39722bceafb320b707530c34c819aa449150479da0fa5b8449aae5b0ed696a133206449150c3a2a2254d044b5a3ce11f79d7f0d569d0b828b0e1336654d2d4795151f4e90a687714d14d61cb50b51f4e94346b458461dad0186f2abe03b90330d5f6b50166414d6645a9ad154d5014d44c8fab64ecc1c0a2ab6e448e98739277cc534af93b61c73cdf86fe0d69ca6b324caee8878dfa061d330c0ea619032d443c34d4f27640ced22ad58cc8cc9e75ac3bda74cc37e3a29d89d8ea809150c31de99b0ed68a793b2e64cc3546197f3068f83a6d6a763e8d69033b461c751870a6ae660c9d9da1d50d22adb9226e8a68dd22a1ba4547d1dd224534535871d4c50d51990b53556d19b3746651521a774a1 (by decide +kernel))
    (branch 182
    (branch 80
    (replay 6 6 10 0x106b321825361d2224548681f61d16b0b59bf49c57d1f56c18e618154c343c6fd1343aa691220644c85cdb94636e73c56d873bc7d83ed8787515355b9 (by decide +kernel))
    (branch 68
    (replay 9 9 16 0xe78eecc86fdb933263872d6b61c664e5857d9935a19957ce798772c871bf15f66457ce5b9e2b6c398e37e6642767794f1cb44c3ce85d9915f1df02ab6d58b99134326e5cf1b902bc4f332698a356c9db0e3a9ce5a84ed271271b91d136ed39cb56ce706acdfad6dc8b543c40c878ad94d49c1ce998485ab34e6dcdf9cf40c87849c49cc36ace796a9d9de07527c1ded5887d336dc61cd58b9a1f466dbb9627ce721b42e72c86482dd1396c3839da735637e1d6d5b3672de721973c119c1a86d02b4e85cf3b5673d992d51f3b48642becd90cae614f43c8990c90c9f39951f5ade70ef2763a2d6b0e5848149956b0a7b3661c4b23eb20a3d6ad5f11f2e644c0ed53dab132c828f54743da72411f58f5cf7945acc38879871bf1de73b4e535d366415b57c9d9860adba27d58726673839c768a214f30e9da190ed8c4cd9058d3c36faaea81b6e6e86e50f1b92263a98a1010eb1bf35661c39c7593b6dca305cca339de747d750c30738fa8993b1d61131033bc9050ea3e1a6a7b6e51a2a06fd2757ca78698a339d0114f0db61c79c53dab30e20251dcf39d1311324e10173c74dab4ecef044dbf6ac29accc2e41636c4053b61c72d20920abe864406453eae7880bce8f96a1de1d3226a69b94041d644cdcbce1a753c4055f25951d992d40c36ad4f18716b39ed5a2653515057dd13ba2763ada71016e46ac30dd32310e76e422674ce7835e75ad7514726529ad58c38c32be2269d869d751deb5ba68a8fa1f529acc8a69d385c534534ee880c1ababe643e91486c8982aa0674e0d0dcc3e619f56dc864ee9f573c0a6ae6df861d131d6d38afb3622630c75b721821f5374a31d641a61ad6babce8f8c543cd5 (by decide +kernel))
    (replay 8 9 14 0x1d381461c30e7794f22249dbf15f30e3b5ad874315dd99435645061d3b0e769c4ec30dab57c39c778518ef61d6b18a3b5d18a456cd68ea1aa48a994915992d41de6082d43bc8f9158766548a6a8fa10f0dfab6779da0fb1ce3bd8740a8a95a1dd3eb32a0531429a0db1ce1b639d5f436053ead58355ab1f5434768c3862aea1822d462a1a2026a8ed7cda70d510d39c1aa7d8354fb47c1de47cfb39da70b98618fb39d010c347c99abe15a7d53b206db82065ac9db0ee88e89da435ad8a491 (by decide +kernel))))
    (branch 232
    (replay 9 9 20 0x1f61de9d824e2e63ed0f16a6a9120a340aad9331e5120a3eeead65cc9d828ef29dd6ad018f29dd7cc10f1d66aa8ee7833281c164cc206d5c3680c86dcf1e53baf9b4e79d4f103276436a7b6eba96113b226276c38ed16a58429a29a99a1e2e62be2e690c36e1b1337cda73baa7a3e44c29a89ba62e643a7751f0df9cf535130f29f53bad58406a3a1e3568990e9f643a7d51f73c43c39ced21d47de753d6b276ba9226e8998fb0fb3b4244355bf2c235aafa022663ec06fdf35d4db9cf40cb09de769152029d8ba85fd75534534ba8d6b0e8aa265681bf44d7f39cb58eb14f0c14ec43c43c7797f34d6b07596aaf9876b415b27644c56c7d9030699f60f3a3143dab39eb5a26baa9a808eea1d45434cad90327637e28e09f6ace7ad687a266b413b0b5b5689bcaa6a2a449aa1f639c998b0839cc15d5032e60479a7304e7a0635673cf39a6b58568d59b739e61d011752e677a76768c399913b74c6647749db0e5a9611e71e744c1ce444fb0779ce99901a061f61ab3ce74ce756c35656ce72451315b0d522239c5ba9e75b4e2e64cc3bad5a3e44481abe0f2bbed59a723179c795cf1cf30eee851cf29dd6ac8150e88990f20701b9e462875e753d6b02fe69df3406f2b561737ccd589161d3b1030c13a69db6eba9ba3e8d587d87db961ab1335cd4d28e8986e8ed4ec1da60ad60ed51c08f2dd4f69c73cdba7608f2dc9d93357c79c1da60b4eb59d603aae65fc356b59cb53d011ba0a68b9bce73d6b47c1f6a68eb10f1f63ace5a661f61f6e790f5ad4f27676922ba82e69d8759030fab5a3e03554707d1d68fb4e85c9945fe3d4b29047d6176ac96520b9eb598744c2454f774c516b0faa2647c2b6899ce0b5a9a6fd136ac44db75d50d (by decide +kernel))
    (replay 8 9 17 0x39c8181877cd5b266ef9f647c3ec73a9e0758fb8cdb70eb1f60e72d63e8d39f66aa4edf8c39b737e9d8304ed14f30e20b69cc3ab66abba43285d0f918c0ad68462b5873b7ebaa1a1f67cc7cc0fb49dbf17339649d87875029aa2051f4454a14354d6e40938eb3545ccc3a1b02bca06fde712212262879cf9b7e809aaf283ceb58818739032255b07dab6b99aa396396af8d59f321972d6b66461c0d53ec73afe57c8f8ef6ac40c8fb6e482dfa761bf1012423adab15b1d6d3818ab5a1ef39aa3ce21e3ce73b96cca9e76869e594826649652099953ddd14d118ad6534905bf2450d5d60d (by decide +kernel))))))
    (block934))))
    (branch 172
    (branch 116
    (branch 138
    (replay 6 7 10 0x1a90a16dc18a2d5ad5fc5fc509a95d4644d48c897f1733145ab5ac386a4c50c8afe1bf39ebf9a93a6c396a2fe2fe6a4644cd9a944cc706196b276c396a50b323322d62be37eb986a57353d7530e8694d0b56b4c9 (by decide +kernel))
    (branch 162
    (replay 9 9 16 0xdd18a4359935a1bf34ee08dfb3230e39660dcf10d23d3b5a70dd1ab30e76b7ec2815f2e65ab4e6fd850b9b96615876b5011730b9b7e37ee7b0a30a5cd6b0e99377d42d6868e9b9edcb061bf083599396dfabec2849ce0a3d614d6ae615f614b98af8cc9ad5cd3374da740c61c535bf12730ee59cf14d1736fd1e8dfc1a72da71bf1bf30ed3b5ac88ee9b91832e642eb58b59df086ad6535d361df511eb4e47ae7b221ab6fc7d57523d69c7d56b39e81b5230a53430a809136fcee9f51871dd5d5a70e798777429a73cfb30ee586e8899da20d375016fc37e37e80b56fab32192314112d59da0df93b0b7276e5b0e5aa02d68ee9f56a43ead48534534244d356df340637ee9889844caf3ec244d306d94d7cc16e4ec9134d8772dad64437433280b0a22685c9b8a6bceb98d58f3ae63529bbea0449cf3554d14d30a30ae79da1271ce30c9137591093b7e2e62e6e0849d7318aeeb4e17345237e8a5f369dcb0cc9f5704614fa90d8f9c7ee5a036b5e70df9733eacc9a973d6b40d7f17f30626e60d1306e8c53069b876864a1a3ba6a4dd5cd6b0b5b0a56c649910b9991374a14cc4349b98308f8ef28464b0a0a13b49bafe0ed28464ae61423961f49134e0af09139ced5fc26e768e773d9118506d8c3664d49375fcb9861b226e872d850c914d285730d3ae66e8628dd64533064b0a14230a64864a1aad879cad90d24424e768f3a1a5086290d32573077b0a332775733526e8314c29733240fa4f8a68f2b4e6b4d48b9bba7d49139e314e71e53ea3ea5cddd3526eafeb5a063adb7 (by decide +kernel))
    (replay 8 9 20 0xb595f2e62e620b57d8566c0a6b7e69ce5973874ee9f535a6a4ed0fb352628774d6ae6352fa8fab0e6e89b9ad1f969cd496a11f6b56107d5a924464a1a1df6e4355a73326a45acdfb0a2b674cd48c2b7ed6869c1cb57d5b6fcc19873361e717372cb75acd306dd6b33661c4ddbf6e4c1986868d39831996fcd48dfb5a6e86fd851c119b2e6c2a1a37447a3befaa1ad48ef8cd96b34ee98615ab72c77ce5bf215b7cda91ab30edfb5a5a86e8b53ad011611b90d569c7e5850c2b367d5991df37e6a4224185224d569cb096ad68dd405330534d68c21457f35221a6b4c918518313772c665bf13773c7e4c29cb1d6d384ddbf13773d9b30e3ead4a1a3ea6e8615f96b50140d75 (by decide +kernel))))
    (block960))
    (branch 116
    (branch 212
    (replay 8 8 14 0x19902d688b2230ed684cd7f0e9b0f05beacca2a0445918344ccf98f9a06375ad11e8b58eb87db712ca3d69c47c44c8fd0357c9b845481c7ea78b594f3adb782c49c9983ad4f9951ebcefab320d39873be79cdb8a39373ce6ddcb445f53721d67d4e59b9122c8864a2a86aea1cb8f420b61c87c8190cb6ebab722e607d445a71111e723f7cc40c39df36ddcb5fd916b418714f6de595d461c61d6b2ff3290f8436d3a2328c0a1735d4c3861cb9aea5fc3ac999035adb717572c2d65fdcb4463d10339714bea2d60b99376dcc3c162175ae297d4915b90c2a2a3151177545 (by decide +kernel))
    (block980))
    (block997))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1.H1 := by
  intro w first last support red154 blue230 color1
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 ∨ i.val = 154 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
      · simpa [show x = 154 from eq] using red154
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) ∨ i.val = 230 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩ | eq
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
      · simpa [show x = 230 from eq] using blue230
  have hv1 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 248), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := ⟨set_color hv.1 color1, hv.2⟩
  exact block832 w avoid hv1

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1.H1 := OMA.Green14Packed52286.checked

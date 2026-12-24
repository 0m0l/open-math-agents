import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H1_R1_H4_R1

-- Credit: @n1stal (PR #175617)
-- Adapted to check this branch separately.
/-!
# Physical reflection class 1 on the 349-site board 52286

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
private theorem block675 : Impossible (0x1000000000000000000000000000004000000000000000040400000000000001000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e4f33d1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 219
    (branch 117
    (replay 7 6 13 0x891d212953cdd26e1123a4868644c1a4e5cc6650d15f44c77876876b0638294860d735ad0f10d3224a474a9e252564c88e947cdd27c1e45343b5a72d660c8f9ba18620237e69d1f3066e9d22026e460cb9be23e28f8809b92e674821db91861e535ab998317330e60d1f49d613243241e475444ad (by decide +kernel))
    (branch 97
    (replay 9 8 18 0x47c1e73e20fad5a1e909423e244444443dd3284ef1068b999241a87ad680b321d32845adc13e429a808808665015ad0f0898ef2d62d660d0f284f908795a26e306878fa88b72b68a78ef0ed0c18f277b7207d0c39833bcad0ef077b726b4faa3e1f5994046e4ed3240751de769427cac20405f11011da3bdb93256143419356d5f25226e2e62c24053756d8311f66c2b653cb98ee983455211d1306808e0a52b59ba0405273245ccdd29e1275ccef1271de2e6336c39928fac20faabe1de9d893ae62c21f530e66d4d43f18a3ecc9069f53ba1015ac5cc99b3629a29acda3e6eb8224e2261ab44c77ad62269db0e17349c6fd4f66c49d8304ee4173d1f064a2a99b72b685cd3b1155ac5cd9b1152dac989d893ae65b58316d1bf3061e56147d370648998c93f2b985ccc93f29dac241a774202b59bae0830e5ccc9584e0a3e4168cd0189db0e10122a47e1972c60df53ba2c2d6be21154ecc18585cb3068fa6ebf9d20c91f41923eab61da18343d010ed47c1da57cb994261cef5849b8648648ef584192b0a3e4dce90b99d326e26eadac21011de3ba8c4f3a1eb993710126e3bd5b5acdd0ed1274041f4e99de1994051f1151dd20319922a591dd945f33ea79cc186650174c3bd1f43c9b8e99151274042265cce9ad68793713730656d1f3745cc3247d0c1ae66e8b98648fa3066ea3e20213e8fa6e74afeac85341da3264fa3e60d370d529a0ed06d85ba763e9aab989bb06c9a1edc8778ed076ac22c277882c82e053ce74d611618cce798347d0f26e09da2a879375fd5915f30624e3bd5b0a6ab260d1f14d4ecdd0a791f02bb26778fa0ef23ec99cf1834dc790cd9832766e86ea3e4dc226d591f39660c9d9375fd593a591 (by decide +kernel))
    (branch 153
    (replay 9 6 15 0x31c31c584c90db2c26447052937424e6d836d61324e92b424e6d8639f21b61872e66d86dac2648f93a57f0db53c08f0c9584ad36d1f0db0649112526d95a8786d836c9d9d21b67052906dac26495a77831d130ed1613245cce92b43b418e7695a64444cf90db1872e6584c91f274afe1b6a785cc6e56d0ed645130db2b43b436cad32222660cf95fc36d4f43c30e648cc8cc8b5b72b686dac234e585593221b6324ad43cef21c18e898c89130ed3250d063a2638294824eb9a26ac9ba1610db5cc2c2648e0a521da315b95b41bab58ad1dd130c89612226da9e87843db9161324888768dd5651f0af93b12760c5ccc888c519b72b08c39832e62c26eab2d38b09852765cd6b43cef27c5cc3b436d011133155b1136442e68088998a584c8afe1851733141da50ac2898b9b222263144045ccc51f2b59915fd0f0509b6a78768b097f07d6441f46b43c3b45cc72cb9b4e60c1f59143d591928f836d993221612d65ccc1b722c21b65acc1afe7ca1e3250d0a13bc1f4649d22c23829487794f2c25cc5859b3a41132767056b56cb98b9a1e3bc2e6d39830e966d1f5643a591374b7 (by decide +kernel))
    (replay 9 7 18 0x1daaf83a8dd0ed1ba568c961c63a260d595b61c13ef386e8c5372adae625205355b5b5133b4648dd49cdb53c37274c664c8b0631c0ea768df95a16b2fe7693e2221f25789f60d2736d37064ab609f56d831831d11836642c2ad9833256b1b957c1b91f4acab61da2be60c9495a6e8ac9613258744c3e422293b069b89395f09f4dd3b3bc61c0c894260d2757c1616fd834dc32663ae626e4ec938648808374452b43a8c957c34e77ab21da4dc8fd20992b084830fab6564c887693723f3256160c192c990db9e87d732bd8736c1921bacd833676a4eaf97336d4f18326e49c0f2af8bf9834dd1303a5272e66d81da584c944c3f229b0ca264a4dd0df86fda729b06a2674b36a793e1cb49c0d693b06127644c296166cb98b9a9e5ba3e0b6a764dc4dce998321a2dd731733bcdb1bf04fa9a5851f19907ca032b2d3b561612b21ec5ba3ee5afe0f92b22c2dc8d5b323329b9b6b9841686c8f8ef26ec9ada0f39bf64cdb5cc2dd61050b3208736c5b9ad5840a1665731992c301ab21733564dd596447cc586037c57f4ec5cc24e6d9f947c584585f94ecf884ed616e466436d612b29b84ddf9101a3321a6d991834325f15fd833b41f969cdf99911f1bf585b90649011c14a4284629f26e437302a033e27e56169dab0d3b328cd7336c19947c1dad58cca3347d612e66db960508c52c2d58b0a3e20231486ae66d8645730b99b66451f2526eb36a784ec5fc396cca9e33240573284ed0e5b3217336d011f41b9284db2b46acc18cc94237e74cc195a0ed325f116d10c94244480b3230aac8df886d199d36661970444c64880b06f88fa778808405ab4a47c87921b0f2c198a0690fa89858474d7336d15173404c18e0a5222a2261b6b9b321da5cdc1564dd0cc9b60db584c906e8ed1de8993e332324b70fcac27c836db960d0d5ad0f (by decide +kernel)))))
    (branch 201
    (branch 200
    (replay 7 8 15 0x35501034c878fa15a15b3a6c3a9a618b0893ae624e30c75893831c7b16e30c4fa3e69869a6ead9833b41de9d8db049c555ccc19861b623e49c60c6fd7343c60cef4ec7d0db0768aa69821cef1b63e874c86d8349c6fce9b0e4dcc356cd5225b90c186d8eb1a6dfa9e27630d3713b1ab30d733a624e3ac99886da7173173245e747c24e6d8e790d96e998b99862e6698eb53c9bb361372e6e588f9376fc2e6a78f3a3e4dd9b864e9 (by decide +kernel))
    (branch 116
    (replay 9 9 18 0x3bccd87793b57c2026d880b0e34c7583246ea261b6998d31293ad9b53c49c49d2110166434c6d861e0b22974c0af36c5b89393e899298cc8a60366dc110119227ceb47d850648778a791f24e898eb27d2105099b8a415a93834866de73a6938eb0aa90b720d213e4ec9985ba4e228cd9a7155f940486447ddd0488c969cdc8f39b986501665731a70c91867e52711324e1bf36c61a3ec38c38fab4e6b57308989da4e27636c6186d8c361d1f1ad5cd0174c3a660c192c3b564cd4f0cc9cf5cc2b5f90c911334c324eb80c3ac698568c31da3ba80cc944d870eb0868ed80c4f9a621a21b01986f3a3ecdac23ea35ae081f4578eb30e9d9730d689d86b51f36c75b4eb9ba6cc813ecca4e0405e720d3bae7b3293ae62290e798636c5cdd32313eadfb32938948af3ac24ecc86d8eb114a5261b8299a9e2511278c599080e314a5c147d9b5b422a2d637e9da021734ec4056b27cd311508966c6e50130c454cdada37e057584cd8dc99b30d1f3ad3709d91f11518ab0844d276643ce8fb3635a664d586fd994ed8713b29e58466cd6b32b99b62e62e62e6a7b3617349c24eb990e1275ccb726ee598302267683ea02dfb3222a3b45b8769ded689bb069d8048c1a5a8ed0ae9d8c19b6cc89394d0db72cc181ecad4edad0b089161c58501bcecd8e587e5cb584b71131994ec4edad0b0c062459b3064fa3e698cc8664b097336c5853b6b41b6ccb0617323e6d85ccdb2bc438b096ecda66101664774cd88f92726e9d84dd9b5cc2029d880ae63323251f6b56130d7f (by decide +kernel))
    (branch 220
    (replay 8 8 15 0x3ce23e27cad0ad44491422ae9983444ef01d6e58ad14d1272b5bf44c222f39cf60ce9abe056c3af390db9e6fc1430e9b6b9a02c28809834dc2b429e6fcc3a9a1bf30e6d8df9873bcad39e665010a121a0ea1f47784f9a66283241e49f3bc698c31d656a224dd5b02b650a9a1f50107d31411e27ced1bf3bc80831c4f9da033243b366d89f3b51f1e724e61cdf836d0174c49c20293b0e4f9de4dc61827ced18a75ab656a420ea1873ce8f9da1da5687683b4c90c3b3661a1a15a73cf3a3e10d2b4eb56c0db61c75a9e1d6938758db3061d630c664e58ad9926db0e8f834ed6a3eb9a0234e0eb20337e6d8c347c93b0e18ab99de0ea3ac436d382b8b761ced21b35a0eb49df30eb1b63ce7d61b06d8eb61c3ad2774dcb0d3b5ab9a0246237e69cb9b5a10160c37f01b5a35ae7c3277a1e0449da1f46287687693e569a630c0f621c768c32b4eb4dd61 (by decide +kernel))
    (replay 9 8 15 0x88a4511503e86995a88c3a0889d6af98711343c77836d9b5fc30ecda3f19c320e8bce795a705aabe2beb9b5a1a737eb993b20347c1ba315135aca78d68a7b7e3ce794d6b4eb6a1e18a2b47756d0df8eb43c2d6698c32661ba75a4eb9869c6b4f9c9e8088650137449c8895aad8b68b68879d634cc510122243c404d32b54f2332313bab6a0347d9b15f10123ecd8dd06189f1dedf86fcdb1bf374ee8c366d6d5fe2905ccef18a23e23e1f50f1dd5ccbf9da908df8eb05689f0b9c6287b5637f0c97f3b4891e504dd9b2d66e8939bf15f27643c9f18610f44c9d81a5852fe8f9da3acad485c10c2931a1b56c4357326ecd9bf3a63cb208dfc3210e9d35ccd5ba28346fe199440fad6a2280b320878d39bf4dc93876a1a9d84ecef2841e41a743cdb1d4c53e418a7c922a417d426ecd9830c39da3bc8090fafe48a9bb970c8915f511f77422444c779371734543bc284568df9cb5fced47c69865216644043bc49c99ae60f21833bc7543cc510d2023bc8f92284ec87d01a3ebfc328790c8c95cd996b561 (by decide +kernel)))))
    (branch 138
    (branch 204
    (replay 9 7 17 0x898af96b4ccc187d4d6a3e3bd731612d69b86a8af9cf37e0ea1863e9deb588fa7627647c325333066d91161c20b585cb09db9eb981b705ac21910db3cab0c3227720b9ec183968f9374ec58533306276b9b4e3066acd38f8ae634e60d4f1a73069b8d384de196ad6109b9b62c2c187d3145850d5ad0f06ad6d69c285611ab5ac16b284808dd16b4352756c3564cd0f1330e973c2848090d04fb9e74ad693ae60794fab9e5aca12024345acdd1cf3a4c30b0a265ac27c4386186394227c27d5b10eb5ae669a9e34e73c569110ad0ad61d610ee8c197386444cb9c82e786d85b89393ea41436e793e69b4e74a3e1bf35643e69d831f339eb99b62c23e6b58f28dfbe6e79869bb3606d98313e69a3e1cf2d6cda4e14f5ac1924627c5cb5ac8f8c1a9ed3a1e07491e27c37487080a1e6db4eb980f973d5b30c1d289ad60ad95e27d272e64362e6e7a0b47cdb61c2c26d8629f20db6fc7c866dcf1bf5acc309d9bf5ac27669b4e4f9d29b8d3899ae61b673d831bf1ab222d3830d275cc44418693ae6c3880a6eb59dee98c38509835cc09f2b52109f2311738656160c31486493ac2ac833660c9f2b4e90c521a2b42b4e94ec4ec60cb593704060d60d1f2764f85b96b0e94eca115443256474a761d25b8fa0f9b3660c5adcb44c778fa9ad20d60ce583a8e910f3759b5cc888629010a10fa27ce94ec8734c3bc3244cc55224568750752020939a62c2878fa905c3223f0fb0e2229bb7e569731f4db16108921a405ad3222022d62e687dd30c956c60d1f375590ad0f89921925687c4c9284550d330e3e9d232260c3967cc2d45687d4edbf3a53730d7f (by decide +kernel))
    (replay 8 7 14 0x3722225fc2424dcd3b722fe47ad3bf2d58445b973d85026ecd983865ab16b30636c27c6dba61376144dd836ac6148c50cb061e55acb98c39b617336dd30d5c36c1b4e8788993704dcad18e89b0e14230e8fa6630e30e8f9a622669c30d3743d9b6e561077b0a3a239666d6161c57cb084058756c33693849d017e57306998361cb99d33bc39637e60cdb61cb98c3ba61da2e680d069d2374e7922bf2cda3e3f21de47cfcac287b4e1da1f45cc72c77506b4e87bf2744d6afeac8e789b83e8ad9733a6a6b0e6d8a68a6b0e6a8a68a69d361c1b68090f1de1130dd1da8fb3674c60cb9a1efcb4e0c39de698779863b47e4e9c8abfab218337e74d8711f29e2053ea7e51f29ed3827cdb16e9bb361875657f3a591 (by decide +kernel)))
    (branch 204
    (replay 9 8 16 0x1011ba2023740eb79d8353c60d375ac5ac5ad73306e78222ad9730b713e80c80de747ca79a61da222ad98311f222999b61ba222569d60b713e898dfa9e15a79d3330608fbce53cd3077cb708096e8fbce998569d6b99d232223e37e89928ada60ce910118a1d656a2221b34c75875a22b9b9e30a4dc34d4f0dd14214237475a024355b0ad21a3141d450a02888314509da18a1da50a02434748252f38aca66879ba3ea73d0f8fc9cf56c1427690121a39e74bce698868e90888ea569d6b9ad6cd8b990c9b93ba4056b27643ac188f9371dedf8748999de1d22e68094f064911202b59de4387c8e913b2d67793e0999832b43a93e758c3937062ac28782664f9d656885cc1a1e43a47b0b91e9f586d873bcdb69c09bad6f983a83a8c52b4eb60c10e7494f03a8438fa77ad619b27660dcf30c21c3065687527ceb5ce1f74c133306b990f5ac1f30f887df356c3b4744c19bf3bc569d30509da1de3e86489f2b4e94ec2022a8768ea13e21d0fba61da2224f95a0ed15427cad3a59b1a73ba4ec4edf31e52423a4df8dfba62421dd5cd0691166c7d506b7ef99e78cc564cd86fcef7cc08785cf99dee9c3eb590c87485ba3e4eced2195ac74c6fce91d321a3a56b87dcb34c2c22528f886a764449108f9ba4342761a68f9f13b4e90f91d2434a11543e423e628a13b475047cd3192748564b59cb43c72d873bc7d0585bf34e8798708fa527689d9d22b61d2999830e974e1f2b4db0ed1870fa7788895a0552843970c9f51f5011290ed564744df8945ab37e2843eab260d0137422480a1a252564434f91bf15987c5653b30680ba60f9b067684edbf405370f89921b6202df847dbf66cdd19b202508f88f89923964ed011f44a4808808b999b47e1f2b4e930d7f (by decide +kernel))
    (replay 9 8 17 0xad8cdafe5ce292310ad96b39630c759f54047e4fab3674d876e44045ac5ad8739e1011de5ad8707d1ab5ad730899872e6d5c6208994f43d6b8641f361cdb5fc2b45ccbfc327e45acbf9011ba1bf36c69cdf9a656c52462e7b36e0a520d31d64f87596e0b713e758ef61c3963ad873060f3a525b827dab2667c93b30630675ae674da7013e36d8747c6e474df953c16e698eb5cda70dd29e1d6b9ad62e6e7b3630e37ecd89d99b4ccb9afe74b0a22946301a1b2e61d22020db5fc5fd8326e629f2c28df8808c53e41d61de9984ccdb30662a1e3062dc27ce9ad630c30c5b8e998327ceb405b961d6105ace798a1226e8e900fadf9d35ac5acc1b9e69cef094880d373b56b3061735ad9b1d169cdd43c1a64dc778946051d6b99da2264dc779616fc3ace58ef37e5843ac779bf69ce9b0e1b95adcf405850db19b34c60cdf8f91d240407495e6d8ef1371a64fa2634eb99dad5823e6998a18634e3e69d9a674d0111319213b0c327d1f34c325733a5ad5fd590d510f0dd4041833963e9a613b3066e9861a7396d5844dab30c44c3e6ad99b23372d1f13721f0a16fdf34ecd3072cd3186d5861bceb98fab0676afeac830e60cb9a76d3844ced053cd322604896e27c439a6b99dad3b36013ed5a265ccc19da113154c35657f3a591 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block700 : Impossible (0x1000000000000000000000000000004000000200000000040400000000100000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e4f33d1e6783ccf0799e1f33c1e6783ccf0799e0f33c0) :=
  branch 200
    (branch 136
    (replay 7 8 12 0x44c9b86a46a5a727c3146a8778b99b63adf515f28e1d6d383ed3b1ad3526d8a39a93ac1de9d8d497336c28e6a55f3adf51449f2d418a4546fc6b62b0c39a94edf551c9f34c7d06193b1f426e1b634d15252288872b47907d08087936c778fb2bc10e3c9a61f3336569a91472fe53c638d34054d063933099ae653d0321c6181e4db241452948818ef354af0a68f24a4d37d4814fc853d0311f34df5454a1 (by decide +kernel))
    (branch 148
    (branch 276
    (replay 9 8 17 0xc50fb27639635a35461c1a8f86188723ecd8224c374c69c30dbf0eb60ce586188766d4f0c33a666d732d416a27636cdd1e42768988fa061bf39e81ae63a65ccaf225470fb1019732dd031860f630c628cd9ba57afe12718e3bdbf20d3ead38d3830c89a9a1f5cb1ab396fa861a0d3ea1df01869cd324e61d136fd5f07b1e772cd389dbeab9835463879d0ba3e6187d93b3bd5f08f9f530c77b0e13b3bc4ea7d4c349d7374c4ec819130769a6406818809b930c44c80d0334e6a93abea0fa0aa1f42bc7b3541ab1fbeae5ae6a3861afe0b994f354af18e0d531c49ca79a67d4870fa9ba1f549c5ccbfa3ef398618e2bc73cf39863065ccd30439da30d0351d9b28403bd3b1d6af8779f60eb1b67d4515cc7d1032763a679d730cd8fb0fb4ecdd19b30d271147927c36c18e899420db2d53b08930c36c4f8b708930c1460d3ec28e49c50ae616e7d8ef2fe81828ef39d3055336619126982fe1acfb09f17f40d130d698660c9d9d30fb1f353d9b5b42d14f2e674c2e63ed035fccd85cd132060d67d93e288f256849d730c2a261b6b98b986d8c34cd9b53c36c1b6d699b4cc44cc35fc77827cdb10db7e74cef8bfb9661861ae61b63ca79c72df52e661b368f8186cda4e14d30c5bb9637e2e64edad3962e6cd9f385d018e98d6aff069f63a61a774cef21941a1ab1ab8346adf539661ba68f823ef3901b7e1e747dcb39ea3837e72cc347dd35cc69c80dbf1bf34e37e69ce5a0d47dd33ec3966b4fb5fc0c349d731f34067d8436f39df86428e72c77cc38fc8fe1b7d51f66d030d5906b7e9393b1bf47ca78d38fa9a7396f3ae615a535d306fd131a735a72c86ce5b7e819cf1deb9837e73c61a9ab9a3e1cf3cf0c9f52193ea8fa9ea38a790f9cf3ea74c7d5e749c396d387cdbf39ea38769731f630de747d9b34c91 (by decide +kernel))
    (replay 8 8 13 0x1e71f615ab9b720d49132d4758af8ef0791228f8c1a9e6984486112237e72d4f2fe7dc8a2be6e5e50cd869b963ac0d3245cb915e55ce192310fb28e14734c75a3f0c8698fb1d6dc8df82d48acaf36c5b8d699b37261a661bf3370c8d3c627d866ca386fe190f3c32cda3e3ec9134c75ae70290293ec621b92e73ac82fa882cbfb3230617f1f6ccc8b0c8898b50b52e681831cd50bfa061dc809860796fcd390cb064f9f634c7588997323e5fc9190415e899871a734c6fd031d637e37edb9f636e3ac6dca39a703ec9128f0cb9705ae61f61875cc87cfb72d7f9660d (by decide +kernel)))
    (branch 220
    (replay 9 7 17 0x2061121f93ea8f8ef45440c24e898ef4549f2d4db08f94f40c3064fa266286fc86cdf9cf66d030432e798737e8f8ef18737e73d210911bf27c2bc7789f61d152d4db5cc20662a6e14f2b44f9d604f89147d87115087da951d875cc5cc9b98718760c4dcb0b7e26e0e7c5290528bea2024edbf5ccb0a8e35a72ce7b5211379ce78a3b7e39e6fc0f25789f79c6fce784f88996e49de72451f66ced1bf08918aa384f879d4786d8310118a75860df30b99b63acc1c36d482bc509da2e64f8f99cf1cf37eb996e3ac5cc5cd1f24424ef99cf0d64548766d4f34c0f3b364496a1bf5cca11832e68345cc9d9831612e660c7cce79e766cd490e768b9853dcb2e6df9830f9a9e24e53c352f98d4bce8f8a798ab9b365b9221bf27676853db70e59f306112222a9e4dd9b14f6fcb7053d9b5cc454db21919b815a921c53c9b89b96e43e83474e054367cc7590ec195a07d5cc2b5bf1732be24edf88f86a51f24eb9b3676853cad21b41a76b064f9f611214d24461c89115103224a11a6b08c18794dc28448430ef2a9a4a2905f56ac2be6d9cb044a264dc14211e48c7e16a2861b25743644a3ecdbce13b1f3436cdc0a356fab9e1472843ea31c698b52250106990351c34d4f0791032446988939e11286de747c9bb36dfae610114f09147c47de739ecd9bf5cc7cce5a1b6a4c19f661877869cdb9e739e24e30dd347d030c18c19d349cb511494d40461dd322939ec195e8989d880a263f257874cc349c23ecd92ca416dc57c86d4f69c7d5cf1b739ee985692291329e80b7e81ae6089a1b69cdf90db06a78d3ae629a61dd31271a7079112f38938b9bce48a3e39e6fc4491530634e73c48a3ea7b366985688188a95e60cc30df9874ec86ce9844c329058334d370b994f0ef57c9b8a7b06569d62be2e6938df8cd9a640d4f1733a68a9370a10a116a438508b50f26186fd731f40b7535cb4628349147c75879c759cf8a5833ecd5 (by decide +kernel))
    (replay 0 2 0 0x0 (by decide +kernel)))))
    (branch 212
    (replay 9 9 18 0x137115444fc8fa829e5cc30647ca3be6b091193c2228fc570dbba045499ae643ea39373e426e8a823e698c75ccc5445dd0fcae63f25fd3b26e3a608f9a6b6c362d666cbf88fa6e51df3445f5816511ad2d672c66ce5c0a08ab72b090185086b57f16b4dcb57d418377d370b53ae0544659105b5a43e3a622a9bad63be5fc9bb36fc873cef97f1d353c9b8ef8d69df436f39cf47d9b14f27609d95f1e48747c2e661dd32764f9d639e3f2a78e7a3eee82e686c9bb36f38cdafe73c1372fe81b370b87794f26e11f26e43c2e73c2b46e93e75a8e9087e5ad07d7d51104dcad0fb1a662bf24366ac29e4dde70ad13e4dddf2fe698eb1877d521222c18b988f93b6b447c9bb0627660d1181651864076a2647d9b4564de050808b99de5fc9bc0ad68768449de4dc73c26ec1bbed68444778998ed44c1df229f947ca7bce466a388f94715a3b5370ed23379d02afee5c3240a79c444c191f61c9b8e5afe2fe11347d87080d1f60d3777df50c918730ca38a385783be79d9b2444f9a68f9873b414f51df337421f27646661be63b5130ed35a66d032663ec30649ecd8fb7cce5a3ebf840c40c6195ea38ed0ed27d3777409d91193de740ad68629331f347c2847cce78c51f318a8f93e90857a22ee8e988f8cd98353c66cc1afef9861ccda3eef847df311f77d37077ba623eefb4e0af26662a22faadb1491484048f91314723e60ceb22a8ac9bc0a7e5b903b48a88aa3f4689b94718a2e64dd151151da2fe62a3f22ac2ee84dc2d4bf8769154dddd17f26ecdac2101b6e15f80dcf11f77d616b43bcfc83bd6179c43ef3ada14723e5a8fc95a77d3711f0b521f47de728e23f14afee589d856bf239677c245018a58386641 (by decide +kernel))
    (branch 176
    (branch 252
    (replay 8 7 14 0x445228c2844c8b3e89b9731a730728889860d2747e290db99b79cdf834cad18a2d49d93760e4506fe452d450a22fa83369b91f5cddd1151da3063ea30cc19bf4543066fc5095e3ec53ca39a6768638fb25137ea39de5681bf82c80d9b53c15a23d8706d8d5186c3a3e53dd334c904faae624e7da020fa1f534cad4ddb90b98a39370eb1a68fa761150dba2a8f94228e44bbacd829a899014372285aa76df811f24ee990d98711f1d6f3a9e6fca3cc73e8f2c8ae582248a9421420d326efa95a2fe61c9b96a15a2ac8a3ce33613e7db6ec2b060e79bf51c73c9f0b52851311518e2025a9de30e0d540476889b0e8f8568ed1e724e80a9e3ce18a24e80b0e779a61473bc8a9015cc2d44ec8a8af9cb2768083550174cdf9832b4fb26edc8628b59bf28e3e84dd1507db72308792b429e2d6698fb454a144619 (by decide +kernel))
    (branch 220
    (replay 9 9 16 0xc386fce7ae66496a2e618766cdb2b41b736d7312227c3a66d9832b4d50332ee992db98330e6182d4e79921d61bf5cce798e6a8cd8d539e61a66406a39121472d45089111887d8a79d328f0bc3287cdfbca3066fdf52b51505cc7db6e5b880ca796e5a8c186dcdb5cc192ee9f6578e79e729e6985785689134d870c939e39e30e6d96a061df339e449b62846495e35615e23c4fc06244d351ced047e033ac0f26384cd0d2bcdb0758af36d87024ee59472bc49ca391ec387d5cf1e53eadf9e70c374c1f528f019b6c3a3e30e60c6fde51877cc51c6fce7bea332c39b6a79a60818df9a6cd8449863ad1f01e49f044a3e434af324db5cc3066fc74cdfbca939f6808db9ab1ab61c72cdf836dcb82cfb2191150eb86518b563e66ddbf5cc2be5cde70db61c244c3b7e3ca87c5ccc3c3221a1cf8652136d470db1d61863ac2bcdb5cc36c1e4eb61c87cdf9833edb780cef10194f40c31c60c8aa31794f99dd3ec2444f8768893544ecb58d3b063baa3860d159224f98a1e56fc6a8e988916ef983c83cbe64f95a698324c51aa112354ad3ad37 (by decide +kernel))
    (replay 9 9 16 0x4cc8f9471118148acf2c8222afa83ec79ca3a263bc0c93ec69cd347c778759019f693ada5fc1f5371ad2574d701856a6f228648324eb6b5738149f426e5cc8916a2666284edbf13b26ec195b22beb18a2914f1ab22936c9db7e0224ad1da698dd2fea3b3611153c3ec758d347ca380ed8a51334c82cfb5fdcb02d46a8db9142d457cc71d62be699378adcb1330c51128f88f8d59db02866ca397f26f0e851c8917305551ca11233e847c86d4722448c8b01bba42e73df513b047ced22ab9a4111f26e23e64c8aee92090b9b71b7202f385693782c82c7585ce1736d4714723e4561f915cb79444c9d91f26e82c1b73ce61e452054de1b7d5836644d6b985cd113970b8e98698eb4dc4d70fae715889889a761012d43244f9d63ec51ce78e983c93e66de734d1f1471df39e93ae644416a2251f2021da4048f91134c1843c8893ad3786c44c09f2d464bce8f899a4e2fe7d899ae60c322430cc198a13b6aced4dc5fccc922922a3e49c23ee593b24ebf9f617f28ee0a6e1cb5fc23e9b92777d737960b1df3a63330d8db9cf14737f0bae622986d377d427d8c60512122b4eceec3a15a24460c51c4ed372d4899142e6222c199215a0628891a6454ec11269b069bc828a6036b619 (by decide +kernel))))
    (branch 204
    (replay 9 10 16 0x7d06e95a28e4dcb5122a68f29dd1117d40a7ad64dca69222d511866590ad0fa2d48a8315115345fc74cf3ada0f391f69c6fc998f9a3ecd87791f74d6d053c6198ef98dd1cb3ec72c8cd9b34d7f2b4534919f43a66fd112059f6458c457ccd8cdafe0c50c50fa77906a02c28af9a7336b985688996a7d4b9afe14d3141dd1151d6d39f623e454d327c7d0fb1d31226995a1cb337069dd34e53434c3bc8f9863ba7d87d454a15b4122628ad0b5a2a3ea6e88c8214708895ec389088753c444ef088a9e0ed6fcef1b930614f3b41844893e1b949dbf30706a027d84eca3813e8996a8fbba11f774c183b54f6fc11366d1f306ef879d1f2270d83bc13e6da26df96b0c821cc18db14727cc50c53bd111f9080d9b43643715bce60c192224324508aa244db6fe0d1e70db436dc983093bbedfc3280abec28202f3c5640a202445e766c242445e71111da9dc320c57cc79d0c85a9f33f315a02dc80fb1a6cd96b2841921e747ca393e8996a90bbab9902a31091089b363eca108931479c7ce0520522b44dbf2d60d3ba6b44eceeae6bf87d8eb15f27629a4ec9147c4545088895e3ad4f2fe73c2d448a6e16a86c629012224ede7115057a7680853d0124474ca795a2d42d5374368c445480c1adf8809d36b419b2beb9837e4edab27d3703b87d27d1f2d43363f293a2a16a8f9420af11f244c5445dd014f3e4871b629e5cc7b09127cdfa024460d062c0b188454a109d91326e41a8f96a3149f047c9f31511775a75b651 (by decide +kernel))
    (replay 9 11 16 0x614fcc8b0c8568cd93e6b4fc83ca23208835a735a6fc2d5d30c508fa025a8dd069a9e27640d1f285471111ad4049f0f39ad37e864e9abe17344c778fb0b9b7e69a9e56862847d012d41b631c5ccd353c40676a3e5085a87927c80c80d1f37480c888f29034068f8899112033ec914d353cad66c74cdf9ad0df8af2845a86fcc3c327749f1132223ec69c49dbf3a6819330e9b0e69c6fd01a068f844cc72221b6578c326637e7d8df9a6a795acdada04f9f6d6844cc706d96a8f82b4db2bc36c43a6616a1b6568af0ad21c4f9f630c1b65a86d95a21751caf0db1f64f8c340d9b5fe2907d8d32b41b62d666cd353c60cfb1bf22b29ef39cf5cc2dc1ed270228f666cdf98313e74cfb09f49130666cd30dfb3660cfb53cad0e9a0629e698eb1f6a6a020fa22618e8f86d8fb53cad03c95a1f49f44440c8f893ae62d439e8f94f11e1b64f836d1f147202df8691920fa4f918a2973c1f58731d1306dae61b6c39de07d1272b41a41f4568f23a651dcf27d1320b17311361dd30a393b24eb998727cef0b51011543e81da8993b2b43e93e8f874c0aa1f64582cdb30646682c7cd0b9cf2dd6b05691e202454b7056a264f8808a112722a5b8aa1bf86c49df321b73c8766d4f34c1a60c534d4f2b4eb05aa021de21c184b70ef36cad03095a1f4184c527cfb485b9 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block733 : Impossible (0x1000000000000000000000000000004000000000000000040400000000100000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f87cef07d9e4f33d1e6783ccf0799e1f33c1e6783ccf0799e0f33c0) :=
  branch 231
    (branch 212
    (replay 7 7 13 0x102ca209b9136fd878a45ac2c289903101a6e44d6b19135ab99ab87e41061e1b40b288c3c5217361c4dc87d734564177464514a418f46b474c4ecb589dab3019019d32e616a889d629e4dcb99d30db2762663ac915131de1d69bad7019019d31e55ce41455870b999b8cc6b44ed5917311561cac9dd26eb5c06bf8c397f08ab5a35a6fe1b5cc29b14ab21d3436a691117f0fcc36b98b9a6e8a85cde70b9bcf0da06cd8eb64619 (by decide +kernel))
    (branch 200
    (replay 9 8 15 0x17326b6e422a618b9b5a17f4cdf557c22626f01afe13736d736fc5cc5ccfb17317374d031734cda71870fb2fe93b061137e486c6fcc196e3325083c8a14441112b4db14f2fe47c88986222564b74cc37f148bf9833cf0c8c1ab23063f27cd6d6e4fb10f90dbce7dae69389ae1b07d6175b5b923e44444486ced1e73ea948b70949ba43ae61132e613e8f91224e08fc3657a8e24e51c9f2845b8a797f2e62dc51c6e4b9a264365cd4f2fe5090e8a9a62294327d4f3afe5cc5ce1b07d57349c3ce7d5731df3ed470f3c327d47d5295fe1707ccfa9222192e70d95adfa6e81b361f35fce992b9d360c3ec6e474e193ea3f22230cb068f90187d91f82c7e5275cc5ccfaa035fc0df95a88be66ac34e6fd731bf3a66acad34d3745426efa874df560c80cfaafe81a760b54ec5b9470dfae666c405830a6a8e30e60d1f1de24eb9a762249f0c19731372e661ca3849d731f6c1a76dc861ca797320560c53cb98f28a8b98fb185112b4eb (by decide +kernel))
    (replay 9 9 16 0x3e6a389490174cf922a1124eceb1f360c7d416a7591561c22320b72416b0b5a1471b90eb74c5fc77b7e93ad612774cc187756d1d660d470a3bf21216e417f2dc4fa02ac98349d736ac7e48a41f617321cd313e3ad01229444405216e440514ab29383ea809c18a520818a4a44a44fa0293ae6252bfbf281b36c2816e2bc69a8e74d6b11f29e1dd2dd1366c19b34d4f28ec189460333640669afe21f34c5ac36e1f2bc2d63ecaf1de16b3066993e16a3bcdb69d7317323e44d8711f0c3c06bf88646d9f543e8fae69d82bd6b2414ec2d701afe1b65ac36cb588f2d49dae69b830e8984f9f6a39d305789f44c4454f23ecd8a3961222c188fa761014ed7316b276276b9a6e7588cc51ccdc3617366e1f16b1ad5cc37e6e56b74cbf85cce9bf2cdc2f288cd8b9ba65fc60cc390bae629e222b993766c66cc19871375cdd306fdd33370baff3ec620fab360eead666cdfcd6e989ad3b2d701afe3a610fcd686df966d733070c8b59871ad1f36fd7f0f3afe1118c58566c202cd9bf19b2766fd7f30ee990f9a73a6122284e98eb4ec404888a166d738745cc2ff01b563365ccb5ba643e80d8319b26e5fce9b7e26e80cb08f9afe19b35a794c19a6b9a763ae4149d99 (by decide +kernel))))
    (branch 191
    (branch 129
    (branch 204
    (replay 9 9 17 0xfa82851177428444c9f1f53bb01b3672c484e58fca9a09f705dd14d21766df509ad3ac0672d5f7c5bf1f51112e6ee8eeb3640629afa880b9619180d9b6fcaf0fca3114d7d45360d904444508889359cb1cb4aecd97351caf0649422451f11127ddd05ac6d9cb57c72c72caf3edbf018c3d992af8fb4ec95c9f7c5a707db362422848c6031f54455f0ef066e1918aa393e18e2bc51c9f3ed3b2192317d4eeae61bf396898dfc0637e6b4e59f65cdf1047b9660c32231e3f4aecd82bf1fb7e66c53dcb0894eca39dd3ec18eb586455f4eacdc060af34e72cee9f2b9c1a05686d9120db224a10db23c60c9f18706a263228c5069f61f2b9a5228e15e27da71ad57c3ec94ae61f636c61b964327751897341a80d9b47de70df8ee9f169c2d4202448404c891223cb50a6b22568a69912860d14d306322e5be2f3a26080c1a7c4c8a8e3063ce80d9b47cb59a629a3ca834ee9f169c276ac8834892b2cd8202448ad8356b79c11e0c8c3322a0d1017c4890faf391f08f14d2244ecb58faa3b967d866cee9cb3ec13369cc1a26242b58d39dd4a47b1213ba284f95ccb71ad3ea23c568e596e4067d49f09d98323c11536c8f2b466c9d86b08a9014ecad27c11ecd98330c16a448a68ed2443e8ad18330cb76fd37 (by decide +kernel))
    (replay 8 8 14 0x2e67e42d62e615a6d8b993ecdb0b149149f90f3937864f8b5ab084ec7c4b76149b8b0bf21857c6295642444a4ad1421375641428fa527684dd3b0c72844ec2529394f18cad09b93b564949221596fcaf35426eac8faa222263e679d1f24e0a6be693818e19229835e73ed2909b9473ed3b27c5647d493b7e37e7d61708a5296fde730c14d26f0c866cdfa9afcbbe3f226eac856585835f33ea3f241a7e5591292b314849c2e705c56ef905a6e29a1bf3ed47093b7e9bc670cb9643210c9f582d734a437e30c769ad53494a295642b237e3f247cc32b2e5c323f2fac66f389bc065bb221912b27043f23e62919b32280c9bc823f2452904f979dcb86438243ef99cb8a5dd2297d5a9 (by decide +kernel)))
    (replay 9 8 17 0x1149610405595cc2e618a578e596a18e36cdf95a2e64fc525843362e65ba3e585148cd914b4e6fcc19cb404306b986127d593ed8504cd5f26e6d86fc22714b366e9861011133b429a44986ac90c8fcbea1e51134c1832dc37e66e191a73066fe0d79c77ce9906be6a6a521bf37420d7ccc3534535f90df9bb14ab229a29b068a69f9452ac8ac86a8ac8f705874cf2c167e54d865cb3ed9108cd0fbbe80e191c120343ef9bba4528f40c516afca26452904f9865cb1917d5a907d5ab2663ba3ea82da75cddf01ac644d495ed593336c352644565ad36c0f9485ad4eccd9a701866cd30f90f93366fd2136c6fd9174c3ec5ac202484ac9f69d9149f25342b2a6c3ed6877877ad61132248f91495a6d90f9f632234c87cfb4edbf1590db8a59b0226df91f87ddd12cc3e276776297d5a97cc05ab56314f936c5cc1f36fcdb0c53e4af3ec644c31bf10118a7c847c910f93f280ab206fe313ea48ab243e80e19644d372d873324625ccac9611f11bf3965cc5cc7d8d34849bc321421860ad1e4d32e688bf2c88fc9f50cdbbe72e190b99cb86444c69bea9bb521297046b559089973406d684ee036fc1b634c9b9e5865cb6447d47d4eeb565cda961c4ecb99069dd43e72c83472d13534fb04ec7d9a9484891a90694ecad1f51f4508f99a91138354d34c20227c34a264061a44447d34d370d305687d4dc2b4699cb51c834774fa94206495ee5be20fa41a7d4f895a0f895a1f4c7285bf44d3b04066da76e5a3e1a619134c7d91f72d730774fb5cdd361c1a92b5111a737ef88faa1f3e283487cfa91141a7c4ad21911f774fa8e0c1a7c4a15353366515 (by decide +kernel)))
    (branch 211
    (branch 212
    (replay 5 7 8 0x2224dd831155cc80c82e1f20b7d47745ce1f3ea8a81dedf9d32b460c7d5d32e64f8ee8b9c3e7d5153ad87 (by decide +kernel))
    (branch 204
    (replay 9 9 14 0x80c1f180d33051cfb20d3ba8c51f80d9b6148341b9484888889f6a3bbab588fb061297942263d96b7c44a5f50dd22647ddd044c94bce226eeabe7c8835189f13ba7d88f9291293e2c88508c93bc226f89f54047b1013e4b70649012dceb5cc1f1834fab962221ba405f15ac704e59f51113e57317360c5acc18648a39832227cae6eea9e0768c5122a390113e2dd730fabcac1a6e1f657c15e3ba69b36336c8a9e47a444c8a6611f5846454f60c1920fa80a3e2762768f8404a115a0af80cc96fd1316120d4068f8645cb53c77a66111584a7b0647a2d7188a786da3eee86d88f9113adf574d870579113243063da021f63ac77506a264047793e10e3bb2888088c4f8b566488089f1927d95e1aa77414f40c9990e2313e2d5a261f172cef86ebba7d9922063ec8993e6394211f1f65787d93e3223227d864a266386489f3ad3b5cc3cab99830fb0b0b0674cdb0889922765cc9f20237e3e9a616e2b45ccc93ad874dd15 (by decide +kernel))
    (branch 195
    (replay 8 8 15 0x10db0a87cfa8b099180c44c21d7317327ceb77c36c16180d4734c2d669851cf93ec9dae64cc15e0af584fb23e0af5acef26f019836fc2c27c87dae64cc404b69590f90f9405611110d540448b2269b960b70b76fcc195a2e660c9f3ae0b1cb18336c704e59a615a3064f9d64060e59a6438484af36c5ba26226fcb0a5659b0870871927d810118ae590e2bcfb3e41f27d93e22237e26660cf92bc60c9f36c2b42b49f3add3090918be23ca7c56116126ee086b5e51ad7c59196515 (by decide +kernel))
    (replay 9 9 20 0x41615e9b8eb101840d3782d616b45844891f29e1e540640e2911f16153df910118a53c1bf4056b30656849dd33bc7748a8808dfac29384f9d6a390190182444f98a405d349c53c8a9dd062ac229e74cdfa0293c16b6b727d84368f88fc06cd880ba60b747c7d515a313bc8c54f82c405c11213828a81f63da022440e08ef3ecf921c15a3ed210372909da37260cd52bd0109086a9834060b3bc7b2840eb2b52122237466c242dc8dc9f13eaa7c1633682df9404b7022a020eb202dca421a63ad1127d270cd96e1149f90f3b368f96e0f89222862927d0149d595cd851832e643680cfb09bb0608092177ce59f6b9c1613336c72c998f3b063962b2374b75ccfb11f06e86e90e244b75cc43e834b9bbe29afc90dbea37e9660353cd366c3bc535cb27636c5cc9f74c5cc4dd3b15f26edf86fd8515f2e694836c77cfb6142be5ccdb79ce5837ec29da698dd21c57cb9bea15f1f65cd293554713b74c4dc14723e4dced2bc890af12711f51c7b2842bc3ec7b0af4dcad17305cc7dbcf06894c067d6291bf4dc82cfaa3e4885cc6d8d522416a2e657c9b9da4528fc1a2e64ddf52442be7d9149f93eab98faa521273eab99da508e98dfae63ea94824e50ae6769a6374226768fb1f54a49b95a43b363a66fc9489d8f8b7e1bf82c88a9ec2882dbf3063f2cd8b98c18b98fb26e47d9b3a714c1af38df94f1bb018af93729e5cdf527c1e7835019f50a3906a313826b51f26ea68a69f92b2e59f582d7320b1471bf4dde73eac185ce0b42e3060891593b462a758348c60b5cde7106a17416b9b967d472c1f947c6fd378a5e73eb0da0366cb740c3728f5e51737c4fa8e9888ae622260d3b1836fdf94542d46a8b99471831015cc9b888a9ecd96e3063548895a2022245cc444fb1151154454f2b49f3ad91 (by decide +kernel)))))
    (replay 9 10 19 0x888eb53c9b864488a2653c9b89bb52ccb06183644d4b0e1a957c0d48c528ee5890527c1a86462a3166de76451f26eb98e58e5a4e45472c396d486e4f90898af3e5cb51e0b37eb986fd270a38d59a953de70dfb569b85cc9b8629d6d4a4f05b060b9c164dc21a6a57343e20b5cd01a8e1d687d370b74068fbce81b3628e07d8db3e54772c1b6ccb063063069bb7e10fa6ec1b5243672c5cc4049bb06d483e5470c9069a8e7cb961cb3ad8382d2761d61093c5224f20882d20b963baf99f54dc15a3721c12b49f404fb0434e0b7eb988a8818eb1612029393e7da8e12142e24e7db721295cc93b7e77893876a0b40c3245b9d610e0910938f96e488915284c71d6a38372775e740c6e46e4f90ad202dfa4e4f86fd0106e4dfa0293c165b9f604893e2ddb90484a113e244835059152dd0b9f56e547127416df8a382293e1b93e44387c93eb98b08b085ccf97060b40de734c3ec0568c5485b937e7d8568dd2226da4e13e22a5b9d624209f16e202508918a5c11c16fc5851534d9b53d8506ec0621a3ac438b772ce08e0bba09f27637272cee94263a2a29e3ba8ab7e28e08f13e202374a11292bd4715f147382435012dd730e59dd0a115e27c43a02b988097360d4f79c27c69827d732bcdf8eb4dd992033ea37e0872d44f84fb7e77b0a406d68314f93ea3721d672d01614057b563be69b0a1de27ceb405ad1211210d309f3ad016144056126edfc160ad484888484af5b49bb361471d62bcfaa264067d4ef0fab563560af7cd831d701a6e5cda90a6b72202e58618485b93bc32472d0114766caf1c12443ec9b8c29de3ac9f3e444c3ad0126edf9990db1de1b660c9f29a15a2e64f9d63be1de2e64f9d6fab52e987d9731de4dc908898939d328e6fcfb1de4dd6116126f208d6be23a63a627680863942585132e6222222e99733bc77cc19d337e9bb322c24327d4b9a6e1b92226fe193ea77a416a51561d6b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block757 : Impossible (0x1000000000000000000000000000004000000000000000040400000000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e4f33d1e6793ccf1799e1f33c1e6783ccf0799e0f33c0) :=
  branch 148
    (branch 276
    (branch 200
    (branch 129
    (replay 8 8 15 0x15f3066fc3eacd83ecd574c44cad8ef6fc202b995b0d33bd4764c5cc1f6b9a1e1f61aab9abe3bc336ef9472be3be878ef1f701877bead38b983bd6d14714736d731bf3067db262be3ec1158afc1a5b89f10e6a9f6b986aba6d38af8e09d31c16fc835831831dea3b262e60870af0fb21c3bcfa8f2b69aaaf92c87d667915318e0a0d95cd30d574da756c18a3ecfab4e2662e621ced0873e67db26cdbce2038648ad0ba031738fc416b99d33bdf573c15460ccd8f20fb13ef991fbce28873cb990f15f15b72cf998666ced2457f (by decide +kernel))
    (replay 9 9 17 0x15f17349c24e7694289880824e76a2650824e31d132859b53c1e73e6b6b3660ce98938c19aa24e90b267d87d889b3674c0f20b9a8e15ecd9420af1e49f3b513069ddf1276ac49de757c49c9db7e24ee987cc8966cfb64c3ecc39831271ab37ee081e49f5cc202448c29010550ee6a8f2a38d39bf3ed9307d9421121da30c404af1e449cfb64d9b53cd311330e1dac19d30790d55b424e5083ba02b9844860cc30af36c790890579b63c8448b98f2cd9a6a783c8f39832e6449f6c9a1e0a164c3ec618a6a4e27613b64dbf1932e6d38a6b0687830651caf0c195b2bc15547354154c18c19f64f8c364cd31e464c0c334d5b1e5d33bc2e6878fb10f3eaa69851271933ec77ba60db44c878fb21b3eac2877d5b1f69d8ef93b5cc49c326438af3ec44c3ed7343c354ef0fb4edd369c19315e7d857a265cd2711326607907957d933ecc7079ce9a264cc3a680d0dbce618f39f33ed9343c2e644c49cfb64cd302a9f31bf3e6439f649e1f61933ec3ed0f0fb31c87615ab53d9b37431c778638af3ec60c89a4e1da30d0f0c2b5674c49df33366eafe1133b45fc24e6d860ced2dc6189d9cb13b6fc3be53cb990e1863bb3674cd564cfb0a797f21c64db91131f63d8b993b1832e67d9aa1b629a7688a878899870c38939da898a3893b36a78898b98c6226228b98d61dc1ec7cc6b1e737e3ba9e87860cc70c730c30c6b0c31dcfb64c5cc2e6c99f60938c34047db26ad844c82cfb64c6acdf9837cd4f2dcd30fb0d351c5b50f0878fb21dd33bc91 (by decide +kernel)))
    (replay 9 8 18 0x37e0b51229d99b79ce98485e737eb98af9bf56c21e6d87cc93b7e49e85dd3027c694841e435a3b9226d98379cd353c57cdf9831271ad3063e6cd893b7e306a78a7c9ef3ab67db2609f40686c44dd356c43a6d8fb24493b0e3a63ec74d2773c51d6d090b260fb29a8083b477869cdb43c74ce59f6c9a4201e55f1f6c98c3ab61f69d87d890a76b99333a6d39ba093cfb57cdf86a8ef0db49e49ef3abead83ced39bf36c6fc69d5b2dd4f10115f44c9d93e2e61da3bd5b036d27bce808ef53d4715f24f53c0f28995b1e753dbf044877a4e24f79d4f6fe190349aa1124fba604f9da898ef1bf27d79c6acef53d228f394f37e93d22ab6a388992287696e8f8ef1f6e593b4859334c276484d5037ef9a4e909da01e52718e76849c9d98e2bcfb64ce79872313e6999ba2421da3543ec9f0ed1131f34068f850a9e49ead9aa30e3b47d93e90b2669b36c287d847d9b49c5a866cd39b630d0f1ab06da4ecd9babf8f39bf21e74c354e9b4e37e37e101089484e9abee58874e9abe4ecadc9ef382428986aab63bc1da898dfa4f47c77886d31a576fd27ab6f39a6a38dfb5637ee78df83b47dabe46293d5b1d15cde73a6d3b0a1f669c64c484a6b7e69c3a66fc3554764c6ace9a0369cd339ec2b361b66b43e66d8c366d7f40dc1 (by decide +kernel)))
    (branch 200
    (branch 129
    (replay 8 7 15 0x30674d13074d20be63a70ba26a3886e414322bee99de2be7cc3366995f77c34cef0551a690ab637e74c77c57c19980cb7245b70ef0dbabe5bc2e16ef98f990ead9f637e3ec44c6acc99f6af8af857de52dd732456642e637ead8fb2be2be60cdfa4e1473061f628e60e0b6dd732de1d7cc905f507dabe7cc1f6af9bf79c49c57860caf122afb6e03cab9c16d5abe416df8ad8fb0fb5cda71df2571937cd5f0fb0fb5ce3f6de5915f1f63823ec3edb756d998343ec3ed931470c374cd307d90d8f99f70581423d89f187059a6ad9d3664ef5347d45cc95cb9a03876190cd9734070c9f5905cf1733320665d13ee1d06fc665cb3ed5b19b306b9a03864d511ecfafa8af8fb0fb0fb5359915b1995364120319942e3a63edf31e717319979dcb1ab1b71e730dcb06a8c33edbf7cd4d8fe598357f (by decide +kernel))
    (replay 9 11 14 0x1ab3062e6dc99943c39eb98438af1ab49cb5285130d49d11d17ccb50d4b26b98df9cb1731bf34e72d93964615998346ac24e57ab661cb98579f30f3c32b9b9e2e619b79cf99cf186adb26dc9f67687ccc9ab621b73c0f660cfb31c31d155ccef08a8b9a4e24e31c8a942898638e9a2a778332454db5cc5b4b9b722265fc779d34ed0f093a2660c60d15043e0b4557314d39e66457c66573306db8b98e8b563a2f9a2abf88a93b25933274c9dada5cc3360f24f93b31c2d4e994d8347ccf2a0d186dcab6c99f66a85cca3bbe406a797f3320fa983535ab07d880cf98db8fcc76ac43e1b6663148235637e37eb9a9a1f615e814db06aa1b8c5ab276d3cb207d90f0fb22693b7ea68484fb1debf87db060b9c1686c6fe333a6a682bd5f276bf87db06db82e644c998fb0fb60c638f63088796acc86fc356af93b43c6fd4764c20b5ce3f19386c36c7dc064edb70df8dfbe620b57db72771fafe105ae62e69993b8fc1933ec89b6e4ec5cd0f86c664878fb80da70c9b5669cc3ba72cc1a6e864c64e594841d414d224d50a69aa5b8aa5087d8778fb74c49ce986ace598348a16c329040c2c166a54f226d58c2987057bce77d930af7cd5b1a921e3527d8f9a2ab98615271938142bc7d8df8fb49df308990f64de766e59534790a3a263a6778d5a9e1d30ee898e99dead86fce98c3ab63b9f61130d61dd0f0618d61dcfb08f0cc9cb3ec7b0d598369cdf98739e35a4ea687d83ed7353429a29a808fb64d5b1831852e60a26fcfb64cfa8a68c99f66a5f353cb7244d3 (by decide +kernel)))
    (replay 7 8 15 0x7d81f68f90f29f18b56482e784890e95e43c56c1e45b843af39cf36c5b922a79a63ca29ef98af869a9efc920b9e7db2610f36c7d8489a6c38908b68c9ab653c22643c7da038357f794fc9bf1ad3cb0c9d31e5905991f5482d4843a3ceb6cfb188508b501e4db336db906b26878f29ad0f9b366161d40c8a834e6accd9b63c9a937469c821e70462835933ecdd91521665c1 (by decide +kernel))))
    (branch 144
    (branch 212
    (replay 8 7 15 0x1b91d10c1b6e455f59460504dced22ab98b9b0e5343ea2bf0197314d14d3add361d6b1ab14d19b3229d8c8b96698d589149bb322ddcb40c6ac9d94d14d18e1f6438b71a6e5ae6bf832561064a2a23e758c59458314d0faa9b058c18f39df66c60ceb06dd27c36c19b939722bf21d36b45cc7d8d31d635a77cbfa06cd83adb73beb58b98afc8a24574d6b16b51c9151f72cdcc2ec98536451271d6456051916e5cf8647e45345ccd6bf21995cc66449d5b5fc16b2265b9a64dc5ac53e1751d9372cc1c331e8808c51da1733b54d1011a737e74ceb3e6535871730db80c645cb0faa7672df30a6ba272d035fc29ae58a697f7cd8310dba21d6d683ece09d3535b92da21b7d5831b9101a1b73c73dd36b42da8f89b9d666c66cd6a76ef8a3b963a647e86dcb14f27623e4ec75b0e4dddf60e1964e29 (by decide +kernel))
    (replay 9 9 17 0x276778bfa3e2d67d85fcaf44ced14404558736c8195e3ac610bfbe23147d07cd5b32660e0d37e5b460cc38c19f639660cf986d95b40c60cf99f6bf8b6893afe2b63ad8774df153430635640dcb2e61d34ecb9847d9b40cc1beb0c844d3b13b13b0d69f569e1736caf13b39e75857c9b9b734e1f643b961376ddf535a819277c5613247d440c5fccd9f6a68faa051bf1f640c75c32c181f33ed4d9445fcc987d593044b263adab2e672c31c5ce5116a9dac223e2d61f6b6864cfb5fdab106b828155b19386c1472d593021c4f96a24e69b56bf9cf44cfaa9b0c857d5b13718e3ad611ab30ea6918a193eae782e672cc1893be67dc7a10310f44d4d9657f7c4ed14d0bf9731cf56da729af893e9d311f37e3eaa685ab961737e49f5f560e19585151a5991932058cc64e3f06dd858cc5ce3f534193405853222054322e66ddf13256191429e4048c55b614c897319b0eb118b3281b6e462d597307b1865cc7592761d611012314327d561322c9cb20638f636c18ea79bf30e73d5b1f63ad9310194f614c3836c758e79f6c28e7bea30a7cc6b4f99f6768c564d618a5b9 (by decide +kernel)))
    (replay 9 10 16 0x3f2c989f34c64c7e51499360cc318330e21e3ed9336c0792dc9d8db6ac34c93b0e0b734c6187d82a9a6fc8d69e543c0f2638e79d330e699b6c981378659387514b066a887887a0621e6d8d599330e43c24e24e69ab664c7530c53c8a92736e08a92787cc361c36c618ad9733364ee7d73c36c61b267d8c989bb561f64ddcf09f15b29e13740dbf39ec99a60f687a9a2e61cf3ed831834ec2766fd2726e24e0b753d1369c29e7d9376dc34c53d030fb49c9bb9e4b249c2dc9b92734d8756c4ec30c9d95f3ec585bf3a62764527db061cf40c40cc1a4e12779ce788994f1bf49df33067d9370618db31d8712720b39e7cd4f0ef37e74d8726e69ab6c99aac88e794d08a9b72c8456051910d361d4d3a222a3749154d8664147a0819b61d636d877940f26db5a10f28e3bdd326e39e1cb436f39cf43c75b7249c9151e86b4e599b79cdf97f39f0c8e98b6bce6acbfbea81b223ea29a36c29a3c9d70cb0714b520fb1a60fb4dcc3051306306818fab9e6db720fb21e2265ab720bf96e34c206a797f31d1317f13b61d1507d8aa1f628b26e89aacc843d6b2fe2d673c51d7f30e9d9b91b957c23f0c721ebfbe31e92097f835a709db4e34ec98bfb0b0e98315f2fe69cf8a516b432647caf98756cb983d847c9999357cb998756caf13b2be64ce7851d3b5fc43c9d84795ed388f5a7372c39ad454db10f828e64db90af2766d9836161905ccc397f965f11f1905f56644828643b63104060b8643ae055ccf8826ee7c064fb1885fd0f7c5f5665ad1830f98c39cf18330ef99d66db260d394f615ab1836dc7d5cf40c3eac1a4e12761c1472fe61dd18a5f30db30efa920b5a60da90af24e306306c298736e7786fcd69838a430661cdb7d5a943479584c9 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block775 : Impossible (0x1000000000000000000000000000004000000000000000040400000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e4f33d1e6793ccf1799e1f37c1e6783ccf0799e0f33c0) :=
  branch 200
    (branch 148
    (branch 191
    (replay 8 7 14 0x22a779131012d435689831d131132be0d1bf35674cc19de0c71843c98716a8f877a761275cc24eb9b0647c4548087923ead93b12723ecd9866e8b986d96a06659336d732dc40474cef0db41a69cc199b3746295e0b99b6578b50b99b648a3e3a69d874d730e987930666cdd18a5785a8cc9cb36e48a3e3a69d9868785082d54d2446ac9d97343c29a6393b2e68a879e1973c24ee8a3117346302849dcb33220b5ce0517379e1917327666c31ccd863a7647cc385c2845a8cca1e0c713e47cb9a9a48c1ac99f60fa2025a82e6578f616a448a692229b06a1e1132242e68c5f33ea21e0a151d733ea66e170afb566660d53466477c7d63364d019b739e29a66d0185abeb0bab6332173864ccc8a0c55ccccc1af398614d332e8a311cf1ab8c437e9048c46fd9b482c995b7ce3d85c1cb2454d0e7922665e786453429b2c86654d905f319979e0d3ed03 (by decide +kernel))
    (branch 72
    (branch 276
    (replay 9 7 15 0xf9ab666c315831011de16d14756cb9a0231440462a9e2e651ce99de06db4e72de737e0f6a68a6ba639e60c6fcfa9837cc3a6f99f517379c3bb96a389387d5a772c3eae58e7be6a392b85cced12730e3f79d9b47cd30c50c5202b98b98c553c5cc9d9d33bc5cc276b98b9b363ce2be466cdbbe3cee5c32768ef41a8f836d730ee35674cef15f3063ea835a73368f8356f9a3e74d3b5b50f0c31b935a2e679da73961de5b5bf34c10e27d2774c29ae9a0b41a5cc5cc44c0613b306f989db5a41ad3ada878b9824ef99421dd6d06184789f34ddf3e63e6e58b98b99a63e6b6bce8fb367db262e62262be5cccda3e2be5cccdab63be72cb98b9c1a7d9d369c30674d5f12710118aa3ae60ef986af9bf3a624e31449ef38c530d9b28ead8d5a0328e74c57cdf9473a6ad9de37e06dbbeafc320db21b0db23343dcb8655f79c6ac36d7374c37ef386fd5f306f98df8f99f5036d7314de78fdcb51c69c30c69b7e186e98df8dfbe6a3ab63967d4f98af96d257076abf1f9a656de721b1f31bf7d63f51c51c1dcad88979cc366d1f15b1bf7cc47c864cdae634e66c9164f5b46fd2788fb36ad9058b9c7f06bce2be2beb699b80cfb64c86451d0b8b9c7e17328f19a3f42e8f8e99defaa0373d03 (by decide +kernel))
    (replay 8 8 15 0x57d1314715f30ee99de356a782be50a260cd9473b51334c57c57ddf40c37e864e99a677ab62da112df9d319915f8344eccdbe6ad9f614240474c60c6e4cc96d64c905cf47c62818a4059336d7343c6646284b23ba3e809a618332674ce7abe20231573032661a8e808af877d9342e6198a48224e51e1973d5b050ae657cdf8b999b17315f66ce9b7215f0e5ae719bce14772e17865931470afab705b323065cc74cb9c622e720843cb9c6221e5ce19241836336dc9049061973d1f40c61457dd30e7b7e69ce58e7b3660cdb8e5b268f882d1510f64c69ae628e28eb98ccc620b772ca3857de736e73d73865031cb10f1b72dc20643c69c62c99cf5cdb90938cca06ad8dbae620256c43d7364e0d3ed4d (by decide +kernel)))
    (replay 9 8 16 0xc3374628698b995b15b04ed6d2b645256d831e59330c69cdb9cf061ae60c31e55b306c99f6818698c31274ec3eca38a3ab68196a4488157323356c206ad8e59f686ce7b321cf1f61f63eb33228878b990cb9e819150cd9cb3ec3edd3105bea898a38afc1673d03306ccc820dfb2636ec18d3b568989150696d64cfb0698af20651ccd9e5103336efb261a640df356c45472ccd9a63ec40c69cd308a9a640d5b1f61f6c3c16b9828e2dd7344c51c51d9b1132e6e59a615e43c56c56c5534d0119315b2e62e6c9b722e621ec996a0f272cb983cb263325ccc98aa699f642e1f6a39bf0a398366451cad9836fe191472b65cc7db6e81c672c874e5919990428e28ecc8206dbb37018afa0315f74c3cadf99b56c22640ce5ae6a3c2ec99cf8663d1d3306018351c5ccc1986228f20c19863c8aa8f9a60b557c69ce5ae615e2e66383ceafb9669b36112a3857d6d08961dd344c20316d74cd330e809de1b944c14f0bd018439da3c88cc871122aae62be60c5cce9b4e0af3b474cf3986cd8d59d34ed6d43c12730c5b86fccda9e438e99de69815cc31a72be60ccd90e6386e4d3983336698c727c57cdc9a73962e680d9b30634e406835e720d7cd6d43cfb64c5ccc1857d5b2e6835a7093b0620379c80dbf0fb69ce98938f99f50af10e155e747d9b5cc57c6fcf3b361e73a67d5730b9a0d79cfb69d6d05b5c1306f387d8b9bbed38e08ef6fc406f3a1737e15e3bda774c186ef8fa9f306390e2bc61bce8fb36ad90181e43e8f6b9837e66de747c6fdf31f321949ef3b82ada8ec9880e191d310bae7198b9c7e80df573d038a4a1 (by decide +kernel))))
    (replay 9 8 19 0x16a89a063e28a830d5b15b3ec56c7d9132d4e9b26e884ed5b10324e24e2b6c398624e9d96a1cf40c6dc7d2dc28430c69caf9372dc2dc4dcc32761bf5ccfb73d031d343c416d391534c1b6b98d3276c3a9a0c728406dae64ec8a50cb063e96e878396b08dfae62260cdc3680d19bce119ae6dfbe622680dcf40d5b20d432c196e7d86fccd91356c1a739e23edfae67d8ad9bf53c37e4ece58ad87dbcf05ae63e96e698b9833674d5f1bf3a666d7321c86506b067d83b4c71030fa5b860c873bd5b17317317343cd30d33bd3b2d43b41a6a6ba62764dc4dcd36fc36c9db0e1e71bf86cc71cf15f2336fc80dcf31c791e72d426ee78e99bf336f39a613b2d46fce99a6c3ab61e786c7d9d322956c0fb8fcd34dd8330d936e48914d026e3c8e59f93ed7f40cc1844c939f6b996e0875ccc181f5032dcb506fc79cb740c4b272c8749d7f306618d38bf889b7e19b37ef99cb2c293cb26982be4ed7f1132dd0308fbce454d309dafe60c79d7343d990ad93b29a8a8d304edf934d2761c74c86d5b0fb5cc9d89bca22264ec9bc7ae78a69bf14d2b61e46eb4e1ba939878a559 (by decide +kernel)))
    (branch 144
    (replay 9 10 17 0x34c47d9311f40cdd40458430e375994047d03ac81ac2614af1851e4c50d30c940c6dcc98c99a65fc374bfa068f82be81ab61b922a6990353c15b6aca7a06a68b991524e37281b9e2062768f810e698f64ec874fc91f36d7308f9a608734c34cdb6e55b64d0105cd0122a6990306db4e72c9d98312707d114be287a061df39ead9d31b953c4547d34d6b1030ed34d616ac36c53c1db0cac229e29f188adb7e1276fca78b595b61e19093c3ae9b721f4d364cef089834c819bab5a9e22a6dd730a7a0623e3bd9318330ef8877c7aad840c89abe34c47d0f11311517322660ced43c7cc1f4ed18a44cb98534db27616a1da578f687a06f8afe0dd0b53bd150d316a768374ad98a2b63e24628f5ab44c60c66d5b0dd5ccbfa0634ced3256106dae60eead6b9a062b6206bfa3e2e660cad8c70c29da9385cc37eafab63156b40c74cad8e9b065cd153bc2b62fecd9832d6535150c18ee98334e6ace7ae629abf87750313ead95e1155ccbf8bf9731ecb53b462a27288ad889afe3a6b98938aa1f4f883e8818550fad397394501664a1 (by decide +kernel))
    (branch 172
    (branch 191
    (replay 9 7 15 0x1b735a30e74c0a115ee5b56b0bf20d316a808db9a745474c8ac8a13b404202df95b3a6c38b9b6e18526ed5a0636e276535ab47c8acb2e088f91510327643c66ce5a3e74c45651079d03374917041422b63368f9cb40ced11f31428462a2ab0857864850ae643c6e89dba620d96444cb993b307289c179d030b99121f51520d73d0166419930d0109d9cb30635afc999404d3063b0e1b6b988089d9422d4d69860a1324af1733a6332332e99f356c404e9a760ef7cd6b35a30ee58cc850992d39a68a8d58d6bf2061ab68f8f38e5b4e89b3234e089b328096e2d6fcae62025cc7d58373c11e18a5b89f6ace7a6e818332808fa3323b4a10af880b06202b5b326e84048a8fa101664dd1f910116b2768ab3250b4e0df9cb8c4fab5634cd68c18e5b566b5f911505aa7660c4edd340599080b3260dcf2250f0a68b9b0ed68404404b722449ca11011ad4558772c226d587e4891874544549148ce592250f72c1cb455ab3f2b98fca06d38648d39cb28435aaf84fa7611327680b7e202e586393b13b03ea025ba1ed3a06cc83e674d27665cf3edf1 (by decide +kernel))
    (replay 9 8 18 0x1871132b6cc9836142263adb75cc06eae6cc866460c578ef13e74d275cd874042e6cc9877043743e84f98a14d19979dc119903eb3277a02b9b6e33206fcd33a693a02c38664dfa02199404664332808cc879314b74ae0dd18aaf92980d0379cc38c3b82cd83e893913063b3222a44d873bca10c39de57ce098a091664dd6dd5b034c4fb566fd0136e9bad616b07c4e99838a527405850666517042bec283bd0161cc18664c3a02dbbe2ad836eb599b37e80a6ee79028454332b99ba48b820b990f10f5345cd378c5ab0ef0d35cd870d59733a660e512319151ebf20c39d33bd5b205093821cfb43e5179cfc9029f91f573665010e9889b0e10324ee99f633273c664e79f609995e49cef61cc1ab6089142fc88a9cf6657340440c2bdb74dc40429a332b99158fcc7ae7a02c28456e7b0ac185cc4f983224e7a6e87be217313756ce985cc77942374629d349d010b99d30dd18a74d27405f18a5a710c91e9bf3bc40d3761447c6eb6e23d0af1a644dab3bd870ed22a3141373064ecc396a44a02fc8448c50ed061c7c5a7284ed0509da778dd43c18e40c75b6e8f92732417337469c8a96a4486dd1f30e3748a90ca4e3ea02cc86e83c8c198749d010c2a061e4c58a561 (by decide +kernel)))
    (replay 9 9 18 0x29e6ac1e4b5b0e30e6ada739e60c6143ece98fa9863bd875b426646273d031cf3edb708998e0a136caf21e29e29e6fce7ab669873c0aa4f9a6ad9f6c98b9b0ea68c285088795e14248afca0634d01027d272061d169ccd82a9125aa0218739ecd90104f8d395e2d42bc5ab5a80b26b6c52e0831c2be5b42524ccc9abe61d5b2e6579b62fe64c41b28b4e0c715ed3c3a898374db1a744c5503eda72b62be56d7f356f29223966e4454c9ba210f7c5f50b99f5374bf85cd0321ed399322a6d8fa08f8b75fd030d393b5fd0f22a2b653c5093b64c2dc5087d4b9b4e63a2660c74469cc705098e4544ed0f36c7d040cb717f32663a265a9120fa22464cb56b501664224306454870aa3567794222a60c72cc1857a76808c51e46487688901858343c3c98a027da744c3e8a110f6dc3bd18b2676843c910f2629920f237e2dc2443c9b6d585ccd30f9112618b717307d2bc2bcb9a2a6db0e11524ec3905a196ac7d47960c3b4c18c51833ec244579b6c9a02dc81dd3727694289837328a413ea11e0a397f2be81c32432e796e1936e49f0dc93e3e8dc840d7332673e1947a482fa942899da648f893b087be2fa816e43c7d225b94059901f6c9a3e1d61f6c9a1e1f61f6cca064483ad0f3142d48a460c0ef2fec9a1e5ab327d83c98a7c83063c8c1a4e1731f5936e461456ce9860c7d1e5938a416e2d489665016b561 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block803 : Impossible (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf07d9e4f37d1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 144
    (branch 201
    (branch 270
    (replay 9 10 18 0x1dd18a37272e191b90a791f0f94dc15a1f23b4b514289928a3e1d23153751c3ec1a69da9e03ec69a272895a8f93766ddd0ee99b20222695c80ba65fe2b6e477c382a3a454aedc89d8c3844dab4dc284fb1374ec74cc39371f6dccae3ce61ca78a798724eefcc6e5c32b082be8991e9f64dcad19220287db911f0c916a30e50a264dc1a5730af94726e8ac47c9bc8a34b960d2dcc32ccbca74448b06888c3274474457c758e58c53ec13b2b4fb1cb1f206295a7c8ed4ec88a9e11518a3b4872221f61868191127d370ed1d23141f636c759f256a3ecdbba0f96143bab59832450eb1de61e6366ddf1371a63145a8a797f14f23ecd9423365fcef8cdc2f22b970cac21f611213323d291f223e4a4e908f894a4e749f66d928a3d14f7440dd21d5f864ed12917315b66c5accda9e0d226644abe4a429a4a44484490ecda3e6e80d2af9da1d2949f623e4a53730c30c4a4f91da0c32243a2449da6093e3a20e89bf57c699130c8948a7ba260a0210ca3147d5f1d61d29d81d23a26fd010e920293abe3b9861d61d29d8c34dc24e0d65fc1dad39611d14328097f47cc757c4a4809f60c747c94a6e43843223e74abe4483a4894dca3076ac21f41dab09f62c29b93e64823ecd9ba04a48fa9ecd9b632413323e49d4f66cc33a43e4b0836da73a5730a6a527d8e89bf08772c3e44f8c93a2d3a02508778db20d3a24f85343149498753c61cc92fe6d866d7311f3a233656e0d69c9f31c1da4fa6e2523141de4397f3b461cdb0948ed21c518698fb1de1f48f3243144a48f8ef2840a377e192527493e30e27c77a029d8b981619151f1de44886573058619914894055f0629019146fdd361c15a3044492991418a2256156d3730cb56656d (by decide +kernel))
    (branch 138
    (replay 9 9 20 0x61d6d35283448a16166ddd0610fa285115b4d4c2e22222287875a6e0ad445870eb16d2fe878a7b0ea68d4ac216d8c51e8ef9cb1872c21421f51123372d6d866177d41421f56d0ef97f26e2da4de1b7463d0d4cb214213b27c4395a32416a11143d4f0a307d27d3714d2b621edf91eb6bbb28c1af98e9a5104edad3970bc3221b0a17741421a61772c0d30bb730cac2f2843cb9a9a584774df9d334e14f774a129a44429eeec1a30ae8872de50d3b0a5a80c72b4f91daa7831cf91b73b51f15b2261f23b51f51c2da7cae650911586510648a142ee585accd8cd93ea79cf7741f249e4fa9ed387754f1425ac93853ddd1d38c5a70c31922b5376fc774df8871421823e8e0a528886a88f8af9bf5b4222b69d6087c568350cada2d4691131d337e27cef19147cbf85fcc196b3a54f051d1357cb516b37e878df89f2fe7d8fa14f27630cad18a3240bf91e89abe3bcb50ef2fe3ba74c74da737eb6a1e32241a6fc834dfbe6ad906afe7d912cca9a3ea8c40349112b51f0eb4dc57cb98629f61869b83ecf913e30d1f0a1445b708918a87ada33627c44d0f1cb1867d8ef83e46195a3746a8c522b2d669b6e81830cad18a35430c6a9a68f9111b73370ba9e49e1b747ca793739f15b52ee8a38a786a8f22240d56ad5f28e50b9633222247e0b6fc53c535bf0691122855f2d660c53cb58349ab57c82dbf396186c1a6e396416dfa4eef87d9731d621e51d6b30636f158b595f16b372a38b9b7f0db9e0a7b6e77d9b1cf6e44448fa0b4565cdbf08fae611328440d371f6a783146a8b55cd4772e17865619141da3bc889423a68087c91164434e7d89b95f28ee98d3834e60cf92b46e8d57743bc2d4fb72d4f0ef10f1293a6cda261833365b89f0e5a9e618c19cb186939f6509110eb1bf3bc87887b4e1869b8628fb3961f61d6e98d569d275cd618f5f9 (by decide +kernel))
    (replay 8 10 15 0xd50e0a520ed11234ba21291ba224748d29393b614d480a3a9e629d23e83747485fdcb3067d8ef1a41aa1f46e8e94a423e3363363ba6da8e748d2448d588710f0e951ca31833563a49f3b51309487d8ef2846e85688f8fb1de509da11f0fb23e879d369c47c7d8ef66c892193a4694ed8507d07d6e50121f1cb187306f98e5c572285acc3ca2fa860ddf07790149c3bc76a8e4dc5ce1772e19060cef72e3d6a56108fa9a41a914d4a521a73966a52910f33656c47c7790f1a69d9120d31de9d98a1de72d010d326e26e4f877821d3743c3ec31444a1e63a7676830666c6a4cda3eeebe619b44c8f93b77c27647ddf69c225bf03e51f1a92fe7d90ee58ef0c721e3524f93b5ccdb0c52022021e79159b22477c77dcb6a4c35856d (by decide +kernel))))
    (branch 204
    (branch 90
    (replay 8 10 14 0x5b49d9613a627618a4055913b5b59b16d0d6abe60d4f1ad05b9deafa76bf87c41de64ac2374375015646e4eea0d1f129e5fe3d795a71611e539660d4f2e6a38c396118713b37e72c43afe1b6d387cac230ea6ada1da3546a54d564324374808ef5643bcbf9d22065cc6d8c186dabe7cac20f9aff0b87d98721e9da9a3ba2b2b08c39471a91875b4c9534462b69590b6a9b068a25789b95916d2b2b08c3a9a6191235229a448449a937437418e898ef0c75356d1116a4a109b9a71a78c56d3a45b46e5e5352b08d20ef0ef96e7da9e1dec383bd6b16b2227d86aab62b26dc2e09f3a53b16b1ba30e77830e619d230e5ccd544c9da8e4322db188899592e64ee5143c30e564d540458461d4d0b99873a47793b445a91f515 (by decide +kernel))
    (branch 138
    (branch 80
    (replay 9 8 16 0x744d3abe64827702a9a12957dcf30c3b43a4a68a69f23b4a31110898ef2026aab23086094d0ed1bab08cd9bf3a61dd6dcb0bf22d70583ec8799b2524ecafbf2e7ada6187a29a354748ed12934e10e30ce92c26e88a23114d0e91f6b591e1dd5ac3bd5b073e513a53b2513e2a6877873d733a55f31c3b43b4ef2313a412723c4f9a63f27c50298e794fb69d6d0e9093afe3e2e781dc4f9a6d39f613e778748fb0ef1f6438e796b0fb6fcadabe0fcb4e74a7663b0a12727c3ec2065cc899d23ec9f31c7c4fa97330c86502b5223e53c7c4b995f44cdcbcab08748864e9a261de1dead8a38faa3d69c2b55f44de5584d517f14f15e10e15a1861eabe638c15ac8c4888b5869b3660888ab6d3840cd556444c44c5ad4f40c56460da93ec34e6a6515cd61374690dd2023bc4a28c4c33a413b30c31c9f35274a9a3ca5b416b43c44d4730ced07d8c196b53d0f3526eac229e1869482c25cd4730c2e66993b27ce94442c2206ad88fad66e86e8c18fa9cb13eac8dcbcab0a2616b47cb993b11f276bf860c372afbcab09730518d35acc19cb276bf89f44ce90945595ac5355b3bc809aa3e85ccdd1de06fc9d98eaf99239e462db986748d50a78439f619b51cdc986748dd093bca564d55843a444cb68e90bfa667ccc18e896d74c2666aab6778748c93ee0553455 (by decide +kernel))
    (replay 9 11 16 0x18726edf861dbf30c5cc30c75a22d48d38b59861f16fcf98c3ba66a54d32429ad481e8a69116a4e927c076b4e5348f5b429e74ca683e5dd2194edcf0e9bf279480ce99e5815a75b4e905194f0f9a76e7902b4f288fca9ad48619029f243c8ad0f915a1f5cd0cb523727d50ca3d795611a40a7a1e349ba3246288994f26e1f96fce9b4e5fce90512311a4618c105131437f0c8c1b5237e7d461887ae6ac9bab0814f23e5fccd9d34ec61c61b527495a1f230cc50ad18a87843cc398a2da749920d397f7e5a91920c9564c53ed4d224944864d48c51bab09111872fe60c53d6b0bf96b34c30d6d6fc0fb31c6d8889864046ace9901869b0e41674c5fdf34ddbf27d6d4ec4b2fa8445bf069ad65fdcb17f17330f05b070cb527484f8ef1872e660cb5a9e2762e660d4f1115ad910b5a9e4ed7f1ba372809aa05fc5fc938d2479da9d8ad98314d2d69d9861862dc5653b17f34e2b2b5983375010d3ae623e4053b15960c6fcc187791174d6b0b9abe0db5cda70bfab2c190c8809615656b3750f3047d (by decide +kernel)))
    (replay 9 10 16 0x40457c3ad730c2a76778c297353cbf9d247cad0d3889afe2fe615b72b42315b4893a45fc3a5851851b95fd611f4c91131d653c5351f18334e2261a723d4f13e3065ac89946db860d4f51c56cb68f2a26bf8d68ac9d369cc19dd5cc56c898ef1a713e8fb36819ba29a3ca1f5610c911f29e1f22dc3247c8b76ddcb35a60d610f2ac2d386d8c1a261ad56ca683d8f96153b0a69854eca796e21d7f2b4fb0769124320c33a5291da3823b45fc5fcdb1b743274d6b33630c893e4e8866cbf9da3e46e46e619585e52b4864f89d30cd8efb7e5fe193a46a8dc8dcc32b0a021013e2b68f2ac21d2432b08748b09f6f29120c15fcb08fa64a4e0a7b363e46a8dd5841baa78a79de3ed4d1130e953c6a9010cdab22e6a79bad3860c9d8b73e46a8898d3983336a79babf8375612e6a381d2568bf87cad62d6949bacd82b274494b3660cdd40420d3e26ea9a1f2375613ec3e48096107c9b9794e91013557349ca101f643d7f08ccf99df3ed5b0fb5fd3b1b939634e72d733062fe9dac21f21f20f95aced1445cc69944ad0f8a9a202b088349da9a2e620260d0f1bab09126485b45cc534c1a3e6ea1e3a24ec865cb37e8086e4dfa02b087c8b099206db56b69833a65850f16d4042e615acd93704ec64ae6b69d27685ccc19da878b68acae674501945a706d9121aa3247d0ad16d44c1923e937944ed0b69da748fa8df93b86474466cdf93b3970cca280afe608608f91aa3747ccc1866d6d16b29e3bc7dba3198e5906be63a4324fb5fc72cef9d31de29e3a660cef43c3e4ef8bf9df324fb0f91de56c43c77ba61f277c649f70fc62a681b63ed7f0b59731a72e6ad95a7c87c8b9992336bf9d244856da70fb5fd01944a149e05 (by decide +kernel))))
    (replay 9 9 17 0x94ada072d6b40474a521ba2d669ce58b9a76809aac286e87d1d24a4d4a9a3724a474486c3e4db69c3e65cce92263a644cdb6e40f944ce972c77a8e29a57d0f87cb4e1aa3e5cb1f32e672d2905cda737477a8e60d0f06990e354619d107793e0fa6ab4e6e5010890893a4224748dd3ec77b7e16b77474c74cc1c36fa8d5c3e40682d0f8ada1f86dbf21f07c95b1dedf9837d5f36a56110109d9cb1de809aa0ad6fc77c5fdf34ec1b6bfa5232274ada1d23bcc89591f33a63ec77ba21f33a6c8adaa680c36acc19cb2e6879121a6061ada8f8d59834dcdb3145b4e90449d15ac8a47cb4e60c77c8c5f35fc5fdb90f930669d7310f72c649f61a7396c194737e7783ed5f16b186df834ddf1ded39b907d72d015843a48887ce2916b1b90dd2023bdbf56cc1c322d60dd3be69ab65ccc186fd5b06dab6e89b91bf60df387c60c5ac3bc6da1f56c8a50fb06f9beab0b53028b983492c8696e5611292190e58c33ec758696e56174474c17377d4d0ad142704e8a2219b1b760ce58568dd6fc790d21a60ef5ace59da36e619421f231472c60cef18650a220f91d6c1ae6b08889c1173306b0b9f0cada3e20e89ba3c8c516b0ef69ca10fa6a86e5015855903087d15b285111dd3361423be704ad6fc3ac3addf60c66c7957373c2dc619111a70793e6dc95a0c31a6769432c8e885ac6d8c33562d660d1106191182cf99059f34dd7387ddd0d39835cdf5945616a515 (by decide +kernel))))
    (branch 138
    (branch 204
    (branch 172
    (replay 8 8 15 0x2fe30e2066e57f3065ccc71270fa5183e9872d4894043f21013bd33057b0e1de0aa9394728ba24168146ac6fcad9d34ee3d06e49d9d328c2aba27c4c95fca118718734e3eae7ae65fce903742a94223141a2a91230e3e86ad019f31f93e6adc1a35674c1f347e0d56c3b53b8157f74418736ead9bf3ba74dd107797382c404cd90f2e62e6e9bf2d3c7a6096107483a477ac2c396a35230e5a98a3242b666cc1a3e74c61ce996a1f4324e918a608e79f12311c14a256e0d3e2f98748fb1b73bc77ce9b4f0288f94f1de3e2d381d269a3e21e9d83e2bfb7e56c99887ba67d8945d11df8c50c9f53a67c4ef61e0b2854d (by decide +kernel))
    (replay 9 10 18 0x1f2898fb1de28c6ac6ad1307d0aa7d95b64d912842244ec5fdcb17f3262b664c82dab57c51cc39274edd13720db1cf43cc91f956cd5993105ba2e9b4ef28478896b5010628c89427c85acc386fd13276276e9a4f1e8af823cdb61c9391eb5a64a02608608949421f61de4dc7d9461d60ada4e69ca79924dca3185ad4443e61f624e3ac9f18453c4eca78998af3ee41285110c89821bf1cf30c37ec993e308a3445373a4322322b69823220d21f448afcb5262a2223e1aa7d8a79de1da3bc7d22602ac0a7d4f9102a52768f88ad82a9059dee9bea6aada3ead49420b54444cc28e5a8fc84cc898d321b4dc4ddd3915f540a56b2226620b3a6fa84cdab27702b2250827664c9f1463ea99830ee991e758c20fb2bc7589b9463e8186998c21f4a14456d1110c894f26e26e3e8b5445f907e591915f56a4e95340508b514674df50b999b19b30ddd814f92242248641a4508cd9472e67c83087d14288bbb02886ce9a3e5cc8982d5471b974c6e488b7e7586e5473a699bea7480c513774cc33e48916d1df37e73cd3a262fe44451ccd98353cd317f111326b69f635664c28ea7ad61cb37ef9afe74cc18fb1ab10dbea69dd305fdf343674c518eb2b44447d6fcc1a6e5cd273a5f90ad16a28502826e74bf2888628b5222284336ee8285f9416e5851c9ba1f7e44de0b60ce986421f416628a120b2e674c8afab5215a3720fb1d7208fa74882cdb08f3147d4e908f3ac6979561 (by decide +kernel)))
    (replay 8 11 13 0x70418aa68d50c110d16b21a4dc5fcfb2b4910d5284f9027634dd32fe5cd0d17f3554d3a5911a902d6698794dce9645111110c31de3ac7d9d25b40d33a47db7218a1a674a229383ecb999b85c2b447cc508f9f639eb99d23be39651e1722b436e7c332282b424f86c69a3e5cce917f2e634e51cb5a3e62c8b20b523066a42b434ce59d22d6778eb0c51aa7d83ec75ba660cdf8df9cf56cc36e4b986a43143e93eb5860d5b30d114dc3561541de608ed1f649c72c35476b0a75b724459174561 (by decide +kernel)))
    (branch 90
    (replay 9 9 15 0x2c20b7564565735ac584a7b06af9d303155944c56c89ad64445b416e8fab2b08b087c4e90b718a809228f92453a462ac2acae6cd83ec89ada1ad57c8358353c2dc3bd5f4ed7f1d13ca0dd30aaf82be6abe2b98b9ba61011733a5f166d5969c3a2a790cac21924041f6a6a52b6a8e0e90dd47d911c11d28887c9111010db5fc2fe405b961c9159b1f674ac22199443be86d9b2ff2283ed910e95854d4ec29e5fce90a797f3a494b230692287c8c9774d69f51158758fb87de76e45fc11263a264042270ca3d3ea6b4ef03bdb99443bc5cd472ff229d20b98fb21f0fb727d4c94ede508f8fb53c7582450d9f6949ad08ada743c2336fcfb5fc7d4ef894bce3be86d0f28e081a52f39df5fd5f44c47cbf86dab635a7d87d8f397f28eafa2623e3ecad84f94744ceb445d107c91177479ce586e8eb44619088cb2fab5211321e1c135a6d9cb1aa7da5211357cb08d69aa808b989d9f62e6252bf8769293ec72d069f535a80abe39666c5fce98fb5344053b61ce95b593 (by decide +kernel))
    (branch 135
    (replay 8 10 15 0x1116443e43ce69e2b1b92454ee1f0f910d20264a4ef2ac21f27d43247cb5a0629f2d6a9a0c513b405ad4443e48885860325186c3e49489da02e9b5a192f2b4eb682260b99ded38c197335644d7f944a13b4382306c89d347cb983e6cd889836d13945ab2e676afe46291460e1b3a616b80c40699918b061df834e8a3144c9bb563ce1df6ac75c62b98c1c3728b4e584dd0dd13b2c23564ec3b5cb5fc43e86c7691226644ce99732846b47d69e5140559 (by decide +kernel))
    (branch 153
    (replay 9 9 13 0x57d131de2be1228fb221c14341bacd8c930689903222a78d6844b22ad8f88d3111374322868d6893be68f8699f13bc57d137446460d10327629f069d2bf8898628f9202698d38bfb0666cdd1131a611f57cdc9031dd47a1b636e89c325cd3b0dc8d6c3e8f4faa1a4043aa4e64bcab0881929064abe13e252cd86a9bf74c47a51992938af8d51e535a35a44d5f32593064b72b08e89f535a6e57f4040c931d9306db36bf831cdb57d1113b252129374534938ed2842850366c22466d0324e648649b940436c44c6fcfaa762761612247b49cc908c5276fc12718d3b12736e1f2bc1b6df8d69b940428c6d8648db49d9b10134c87081927324949b920261afe74ada1613243e844c69e513b4a118a23e324629d230e2c2b98f289460d1e75cda766c584cda066e8508af9ba115b72cd8b9a03864374b9ba6938c397381479c745278f43745cc648dd49d610dd18557c375733a20b5c1a1874ee032030d587d7317374e51815a740559 (by decide +kernel))
    (replay 9 9 16 0x1f216b3063368f93b7e45fc47d91276b69d2a68bf8a317f2843a4629f226e77ab20c53e4192f2a1a3ea0d35acdf9cb2770ca02b08c89d314f11f13b222c1a6e23e222cdada222bf85691119b2fe868438c19862224dca33bd5b0ef2b20ef4456d74d4d137064bca8681b9564c356cb993b4056187c0ea88834cc53e45642765ad613243e4c53a40ea508b9866c66dab44cc188c59b5cda71cb3ce34e66ce5ae63a266c9bb56bfab2768ac9ad0df9d23564ecb986e8f39a6b5901919b962763964edbf7cd7f5660d079d9b564d69ab1596fc0a35cc32469afeacb961469dc3280ca215a19b2e6ac9ba5844a4e91d12c28690c8dc8af97386561404eb0b0a1a04dca313e62ada888868ad0d3314f914d0b6b365fd290f9314e90c897f17f26ec18c197f44c28472ccd89b99b6acbfa26b6a9a0891428986ad131134dc1d24dda75cc33672d730e5983336b99376ad7f945593b44ec31d5f11313b28cc90dd1bf3a45ac9dba637e57d7f30c34c28d733a60d50c93a64dcc372c74d3b5fc4ec6ad130d55cce9b4eac8e987c8c33a70f90fb5a21f276f286993b74e19585010f90bfab216130d6d0ac99b2765ad7f324e90ad1422da5fcdd17f0d5c62cd9d2948e8889ada1f247a8997f7945acbf8c90f290366cb9881afe6eab226e47c0dfa9e47cdb64c47d3b2d629e3ca44b36b685651310c889912d5bcabf8b593b1e766cbf82dde7066d1326ed5afeacae6749da26e8643244ecb097f19b2fe74d6b142325b95b4456768c908ad6b79cc19bf834374375732851e83257f0b5b0650c32ac82066986994274d6b0b99da2065ccdd0b99ba5086e8a11a674c286055fd59745011561d (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block3 : Impossible (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 186) ||| (1 <<< 156)) :=
  (branch 162
    (branch 96
    (block675)
    (branch 116
    (branch 201
    (block700)
    (branch 219
    (branch 117
    (replay 8 7 13 0xa386eb521e4c50b98fa1590fa0fa37e53df15ac484f8b9ec296d11f16d60c276df9471f160cdd58489051cd591f58488b0e17347c47d5f60da932407d83cae6c28b993b61c0e7c320f320a3eb0b063e9921120c9584c89a91e4dd27c5843ec6e44ecdd192b081f65cdb91e511614cc90c8b9847d870d5a3eaf9376fd9914f1bf5cdb91b92224cc192ccae69db9e3f223e5cd991612da2c2c38fb6e440a1f647e416e47960c3ecc187d97330628830a220c30e9a765ccc19f6dc830a19445cf64421f40adc8a68a68899d36e56b1734ee191ab3a6fab0e061a3eb983157323e9055f60cc8861caf973306432815cf185116a4ad (by decide +kernel))
    (branch 129
    (branch 231
    (replay 8 7 14 0x3724070c9f530a3a640674e191a97746acb5be2bf983101b7e60c6446fe1d36c6641dd86c868dfa9e7c4c97e4d4ad6b9815ed39f22e629f01b2222b6e45cdbf1b93f2ee9f16143f27c4b9b7e4ed7f21f0dc9f97746e5f16156b3067d8ee84fa8e60c614c89f61997747d6191dd21a3ba93bf2b991f66c864fa8d49bf5cc462645bf5fc37eb9b369b8f997315f2e6c2919a2b60c57cc190cae67d59113328e60c95c2dc704b090d32257c7e49d7319147d9b0f91bf4067d59120313b322dfafe1bf7cd9b4de41 (by decide +kernel))
    (replay 9 9 17 0x17f64460c8fb3207d5ac22ac8860c23d7f30c10122ab5a9e438869154ed9957c39660c3eab58e58f39f55ad5f664c30ccb4e72c3326a4ef29e3526ead643ae61f61bab98a6a3ecd98e2fe53c4a4c1a761a91ec3ec9ba762be5fc664d496147c2bedf8c89a93754f13b3529b9b64785cc27629a50abebfb326445fc9b8534fab32afb5217f3227d9371a9374911911916a47930c57c454c28af9275acfb0c7352b98d48afb0a1863ed911a95ccef1990796443ea86520b065cda94dc7d4c29a92e60c7664d4ad6a790e56845480a9e11f3257326e1da4a48f860ccda3ea687791f3245ac47d830ee9f55ad733366e869cc199b3753724415a3bc53d7361433629a5ad73615c10568ef336c2866d857e5610569f637e7d54f2763744546e986c89a91e49f0e589bbea9d98508f9423742b46e8c53ec47c4063251f3ed8566c1deaf8cda3e3f243eb68b09993e48cd20b529bb0635222a374c30664f969d4f07c986cd8768664f969c49c8fb367dae640672ca789d98330c324c194f5cc72c4ecc19869b8d3879dad16d6fd3b21f0629f2d3ae63221f2ccb967dafe30611366479c8cdbf70495d19be2466905a95fc0d5a9a3e4ed20245464841af39f16fc965dd3ea6eb326a54f14f14f252f38454808ef664f89c16fc43e72c4a5e71e7396dfb326a57f3eccd8c287754f664a383b4a118a32434ee09f53741923764160c704705290508dd4aea3880a9eccbce7c83f320b06d4ae6b595e13320366c6480ee94d2451366479d019116459b3ed850dc8c548437e4a4ad18ae08c95ac0f8a9acca26352648e58d4ad67dafe202314ac8b58d396b705290809c11e5f91011293e2774b597f3ec66c4ccf8ad66488097f3e599066de73ec18a4a4fb535915ccb7 (by decide +kernel)))
    (branch 87
    (branch 125
    (replay 8 8 14 0xc38c3b9e9d861d6172c276d58af85690122a7e5611f13f2c89a972da71e714d6fc8883745687c98ad3ada26e37ea791523eb08c39851bf7cdcf66c3727749bbe672c1f2e5ba63962b4628809b91bf7c4b0a2a49c3e46e4f8b7ee7b0ab58f88d3a1f6ac6b43cecc9916fe0d011306be6df8b0b5a3e6d4874d3b644c31f90c51bf4559903da76c89a90c53e43327e561352644c372d7f1a739666c66cc286a4ed18a584f949c6a474d910e596e6a54d4a4396664c319218a7c8e59dd6a43226193b74d1514d0c8a9ae58c29610b7192a6b5a1dd29a18ac896ecda3e3366446fd850c89d349c57ccd93b29a8fc3e35a276df89db4f01b9eb981f95846e56d1f9372c8c3ef987e5610dcc0ac89f11918645864180d83 (by decide +kernel))
    (replay 9 8 15 0x18573cc186e8c19bf35264b0e3326a45fc72d6b4dc61437432585064b0ae7a9e1bab5b361911f26a5370c89591dd585ab1992197c47d5a95ac5845860366cdd101372564d48ee9b93e273d850939cf43ea391f3e21dd614d4b56b09153258711323e66c644d48568c958480dcf11524e406e79de29a58487c5860373d1f61c374644cca2a2c21bacc9f23f29652086e8ad86519b529bb06101b7f0d88f880d474de1f0cc96135244c9bc06d5ae66d84ed870644dd5859b09395f1de47d6113b4dd831a90d58fca8e7c9155857318726e35629a9d8535ab6fd730faa9e222584c8a3e28e9b893ae6cd8664fca2630e3bc3751f644222c89b95b444c87d1f21a27693ae61ab276b0888b2301b06e781f26a5d361c39ea39275cc0e7bea89ae615f2e6775133ead49ba0d4ba6c38665151156a439e6adf53a648243ee7b0672d275ccef1cb3cea783e599074cf973d47077b32c19209471012194552091160da94dd6b08a9bf5cc74c80d871bf5cd3b1872e630e5ce1f20b19943ee98cc9111112e71fbe6fa9e710fae617387df33ead4ad616b10d4ed87115644664d488ab22b9b9623e22a192404869f2b987e5736a44545cc9d91f3759160c4ecb58664c89a947dcb1a960d375fcc3 (by decide +kernel)))
    (replay 9 8 17 0x14d664d48d48cd9838656114d2763065cce5a0d3ce8fb220b9a26615613240349129ba7623ec197308a8dd5cc9ba2618a1f42770fb527d83747d0fb0fb4ed831732766a43ec9b91f352c18f9191374c306e9f64dc0fa1bac896eb984448f9291b960d850dd645cf352898f24f8938a699b34e6e4e5983484664e08a69cf645291992c264844df53063322c264619266cd9ba1917e5bf13330e39eb9849cfb0949995ccc3a264cda719960c22660d995fc44c306dc8bf99b17f73cc1c321a739660d998c4fb0c3973306dc9b63728c43cbf22be5cc8ad0c9f960c7e59b2dd6147c2e6618704913ec3ca223821131b93ed210fb4458515f1155cc2428a8bfa9a7d8a6a6ecc85cd4d2fe17318660d7f4dc44cdd6442e6614c90df9335fcb9893b0a7d8899bab08dc8888bf98353599173306b086e4df983534455371bac8b9e9d8fca3d0ccabe72c3bd8339f0c889bea34e39e69d0fb0e21f57cd39cb5fc22b58651064ac30ca4160d1f2191ba1f543322a414553b2193ea3f2864faa2a88b52568445330c88dd4cd9b080d7f32229ae58535cb61c5b4c89611bacda6620357c73d8760d1f2e630e5cc4343066fdcf5cd3b3bc1ba4542253b6645ac80d3b086c06c1b9e0a6ae68f86657353c5cc5cd8373d9b0b993b37417f6647d5a95ac5fd3b4558744c6647c4dc843b22d3813b4558769d6d0c8a6623ecd851d1314d47d8715f07c8c361dcb11366d155841133528aac26156b0a6b7e266af8a69151e7111192b08cc9f299b4e11369d1f08fa9a614644d486fc3495a1f5994553b14d1f24ec6a474d3b4548fb96bf8a68d3843b3629a20290b72c28a68f3b4e1ba5348ab3629a3f28ab96c887c8483019e769cdd120b4e6e4905cb45429e5fce5a2aeeb32372775a95cc09dabec88664fcac21d34ed9160e1f07759b5ccc1b0a17357c5cda70dfae661d3b16113b4858380dcf3eca1 (by decide +kernel)))))
    (block733)))
    (branch 136
    (replay 9 9 17 0xb50665013546641b6808809d6b09853247d101101322d488081f5ad5848f514b5264a1a1993525a840464b0a6450d19122a6a9421220d69831834dc639b6cc86db52308c286dcdb30efa8f2322322308791d41b634df503ec77a0612269c3a1b60f63cc5273d851f5664101664b518506ab0b148f216a1d40a3ab669c4f889823d5b7cc4fb3714b0a3c9a6e09228fac7ad483ea30845273d0356c793541de1f630c77ab63c9a6c8a520fb4a46640db56cbf9737c5ad1993a235af8b0a648326050ef7d4325f96a51501f17d45cc6b48993ed39b91856d06656b199452d39cf7c5850b9b32b0834ee8a2ad499218705ab08f27595a16a534535ad057a420488ef2e610e2451543d6d6b41032bc3ea42c288187d8faa06578fa8a22b621ec18c19f630636cb50a38a20d39f6c990e698878b71833bc916b56132421e34ce88b56b44845ab82645290d6c527cc185f90c721e2be19974d0f15f6ac36c8983e82d55b6b56b61cef051d931935fc1a756cef61dad32269bea1a71f35fcfb0b51228f8e787750cb9e8fae63a2864644c19ad7e434cc386dae635ab5bea77a2ad48704b09a92d418721e4dcc32d4284909832bc1b95b4c2a266b415e31d13266d385b4b0bf2c190e47a7d47d619066cb5be660e51815a918431c753e4c5 (by decide +kernel))
    (branch 86
    (block757)
    (branch 106
    (block775)
    (branch 176
    (branch 91
    (branch 110
    (replay 8 7 14 0x17f3070ca1e4321838659b44c779420509b766cc1c32b98d2404069b26509da60c628c1a2a0ed8a5f31d1405a91010ef45444c998eb21e3bdb7564864875dd12760c774564315838647745fcac8acad660e192847d426e8797f7757366421e44d2121b60c3f27751321e8a5f31f513721eeeae6cd90d96b17356426ecd96b7ccc1b5234e77444d9b3062b2484c18e8be679c665f55adb73e461c665733063e660d9301f666d6b22650869d6b5cd992056a4611a91e4c9 (by decide +kernel))
    (branch 100
    (replay 9 11 18 0x35230680887860d0f0c1a1e9da021732fe3bc60cb993e1f3306d48e58df9837cdb91b9664664c1b5a8786b573484893ec30620343c7db0a4327d5990616b43527d84f9a645287a4244a3e05fd0f2422423727c50f60caf3ec0dcb067da1e488879851852451f6dc2fe80d851f16b47cc60d371f343c6b57f64cdb86e61d1dd8a4406d6c82864f8b9e1a773c614c1b561f566464cd5b0a60ccd90e8fa061836a4865991ad3965fc484d6b527d81ab306614af484fb05ccc3b56899d60c9985306579f62fe60cc2a7604fb32899833ad0f0fab323eac198547db71ad1a92fec990cb9e6dd031f41b960cfb1f53526ad130ef2263ea1b939f0c9f544d9964c4844ec5fd733566a51312147cd3090afe0e5afe73c5fdf5665131019cf3eacca3e30a77a06509da24e1873261e4c30fa90c9b76b4d49de0691f540a309867c87960d0f0b9a4243c56c77b0615b1dec18f27587c45087d484614c18f28198a0fa1dd87477518c0a7d4891dd3ea7c50303edb93326b50f0e89f52416b57f40c6146b42d6e7bea819de488cd9a90af27635a3a2db9a940cef1e50d (by decide +kernel))
    (replay 9 9 14 0x10ca2a64d0f1150d5c5273d036a4086869a3e3ec6b46adf343db907d9836e46e46e6193f26a5ab3321f6865cf40ced225011130cc912c9839e89873e1947c3970cafecc9a940c28e25144d9b066d019cb865995fc69094451ce5c32898d206944c51c79dcb5fc1a43ea3e8183487d455a934ca118535261c43c56460da940d210758fa206868f262861ced1874cc79cc3b063069b83b50fb962296a5f35fc1a964ced1335fd730bf8d4b0673d0351c45460c2b30c8c99836e464da94550f3bc5cd0d1472fe352c187ccfb3322fe10e5fc8f6ac6a58310c9f660dcf40c35a6e4b99a91e50d40451c898ef352434434814fca416a51514721e0876acef2513562057757344c3067d8ef19944c0f99f96ad1334d211029f96ad156a41866a57f0eea1e5fce78ef97f33273da944d033b4a11211011de99875821db93ec9b821ceb43d8309096a4dc93816a34b0687ae61471835fcfb1275cc2b2999de061ad6bf9730b996b5fd8343ca11010a39833e672cfb5fc1863e6c1afe87847a6e81879314f9 (by decide +kernel))))
    (replay 8 9 17 0xc310f1861593323e6d496a509da10f3b4c510f1f66dcd59a933232660cbf887b0e242665471a676851c51cc71d6898225ad43c44c3e676a1e3bd210c98d4afe1f56a47d59944ca10fcb5673c775991f53e6d49ba818112899cf326a39a91cb1a97cd7f07d4fca8e18544cfc8ea698eb74c4367cda960c484c1b0e9387ccac8acba6cc8fcb528a96a16a1872e660cef2063a87787798635226e3a69d9737e58307936c1a4eb43cc53e45641155646903ead4862618f262a023ba4367cdf519b28e74c404e7bea1f6f987d8ef18b0e90ea42dc9028dc8878ef86df56646e4cc8a10c190d19944c664f89ba8786e5733ec1f5664f8a1a6d92083cb267795e10f23e44d990c51e4eb6dc3525a8c50c31f360c9d9ba17f7ccc1851cad9cb7ccc1b0e1a961cb53bc314eb49cc9 (by decide +kernel)))
    (branch 80
    (replay 9 10 18 0x12120b3370e82bc66d1f36c16ea7836d9b47cd310f0b718e7d834e878628ed66d4f34c66d276ac1a7396bf94710ed599b40e291148c5053d5b64c315ab405850ed19231464cef0c5405216e466c7c50f087be2bf88a4e7ab60628ed34dab0ed7c57f1de938b9860ced2668f86ea0620677b6eac85cd9320607cdbf5cc2dcdf866cdfa8ef99cf30eadb266982294365cd9366cfa8e98c39862b64ccfaa596dd013743266d80fb226d590dbce73d2766cb51bf39651ce7844cb9a8e3967cc3ede723347e86dcf49d9b34c34cb983eacd97f6ac2e6a397f79e291f5432e7a067689986e4e59b6b985a95f44c6ac36d730ed6e50f1bf34e60ce58d398737e43db93ec57c57dab30e60c6ea4e15b087c66b99833b46eb6e45423e6ac44c7dae6768dd22a698af98315f36e73d731a68196e94820676afe1833b5b72e62e6c38698ef1ba1732fe1732fe3c96e76a0714ab2c88938c197340c775f30c895931486486cb9b0e6aced7d5a902db199936e45a823d5f1f541abfa061e728e6ace5c322263ec938faa06cd9a61d33070c9ab0b518e34d9b3ea1a66ae0d375911131de1de44d7f0e99832fe7d8cd9471473eabfa263a61b630cfab2660c79d9b47c28e5fcb598333634a066e8c50ef29e73c11f1de44d4714f43cb527d322fab263362063ce8996a40a1a4645cb34c72c72e3f7d422634be2bf9da2da56c15e14f64c779032265a8d27683160d1157cd029f32885fd1323e7d5a90154c1c1a7cd02ca218317f30631dab3ec818c197f17f20644c614bf9f6d59da455f132521081b221f56a55b0e7b22898b58c8b061832b6af9876dc7d5a93a6779228d59137cc1de8ac0a4b2fa89d847df33ec45482df525179c964456517cd1383440c40cc19f6314306878ad8fb40c3e672d5f16b30687a26769157c57f56599 (by decide +kernel))
    (replay 8 9 16 0x2e637421e18634d1f0b9be683503315911a90f91863526496a1a77c45ac37e74cf99a6cd9030dfa8e47d9370466d911131f630c2d660ccd9da33660cc30f918621b42f0c8c366d4740d9910cbf238223eccbea1f91997d6457cda9066d1f2bc2d674c81b32f88cc914be6d49926e82d4f905a8c21e4c302fe5ccc18b99837ccb56a4890d4b063c96e15b35660caf1f91f38a5a910f0ef2d45bbe26481923e8a235213b1f643c81be26a4c91849f315210db914b22ac87d5f36a423c9081037c5b72bd59352648564611030d326e3d876914b52c186e4c88c8a29482d4862618f20c36a43528fab21036a469d592dc9131501 (by decide +kernel)))))))))
    (block803))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H4_R1.H2 := by
  intro w first last support red154 red230  color1 color2 color3
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 ∨ i.val = 154 ∨ i.val = 230 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq | eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
      · simpa [show x = 154 from eq] using red154
      · simpa [show x = 230 from eq] using red230
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩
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
  have hv1 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210)) := ⟨hv.1, set_color hv.2 color1⟩
  have hv2 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 186)) := ⟨hv1.1, set_color hv1.2 color2⟩
  have hv3 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 186) ||| (1 <<< 156)) := ⟨hv2.1, set_color hv2.2 color3⟩
  exact block3 w avoid hv3

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H4_R1.H2 := OMA.Green14Packed52286.checked

import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1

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
private theorem block220 : Impossible (0x1000000000000000000000000000004000000000040000080400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6797ccf0799e4f33c9e678becf2799e0f33c1e6783ccf0799e0f33c0) :=
  branch 138
    (replay 8 10 14 0x32488a66cc9b97cc0a1664c97c44a4644b08e5a530c9991ab1df4cc4ce1f04cc9db370fbe627609db6e949998660b6e5e5094a22222ccc1a1134562723e641048a26cd91102b4509a6cd8cc91e8948f922320b22e9a76db80ad3e51347c23c5ba76c38ccb563320913e462b720c519248a76332509117cc6643bef98704c8bbee9a760bf942648c382453b13b7cddf315b90dd445337441a72d63225ae1f23e5cc87d9b49ddf20321f47aa78bf91fa0331c5fc3a4b592931e1f029ac8be65861f47d276fc18e489292229d86e5912525843bca7a223826453b73df9 (by decide +kernel))
    (branch 153
    (replay 9 8 16 0x5b973276434913e472cd389db7e6b4648f287cc34dcb61dd10efafe87c2e634b4efc9f2b08615d10f90f977c2fe6389f0a6bbe5bb7e1f25cc9db4e14d7cc73cf3adacd8478dfbe679c244f92033ce7ccb772d914a43a7019bf17f0e9252638bfa76f3841a87d7f08365143ebf98e4edbf7cc96531b9e3362be72d0119b39657ce88e8a9a638c28f3b4e16ecd9cb5cc9dbbecc85b85b98a3242840d25a85b9223250d0c896e629f21bf3ce73c53df31e577c37ea7882e5777dcb2dd010a104a4b73b46487c8cd8a79df72cb7192808dfada534b513b10129e5fcb7314e96e449cdc824e79d99229127226e887c8cca0306bbf15b4e3ce73c6e5f31d124eefb360c88ef49c8983e59153da705aa023a4628c90d2efb963e23e63963be86d9b3e673cc744dbf0c895a30e3362ddcf1069e51cb372f98e0bce29ae7912639d231418a795b93a22fe15a48b827c4c8a1a3821f2c89019df19b79c66df3744dd4ec2768ae3341687c436030d3231704325f17cc0f934c9f16e29ae0bbe1011015b44060d6ad9909d9e5664322eebe62765b5f11918345cc535131914eddf66c704f8a311c13227c6030f39731e777d99835a70b9b361012daaf828a7cb0e7786fcb71aaa7b5627624e1f289ae6101322afc0623141a405990c97c4c8a9ed388990121946280dc113b16e3ce7cb22efb960f953434e77c5fd29794c50f99cb8c4326031bf29e20266ddf0f3bbebf9cf8350d6e4a14e429e744b69aa0870d307a4f9f26289d94f37511 (by decide +kernel))
    (branch 147
    (branch 90
    (replay 9 9 16 0x7e49d99b0f39f258479db96ac66c2c2dc9291010f9585136adbf08f9737e441adf906b36dcb9e2527e479dd107798379c6fc4ede77c4e8ac2d68e99832e6356f88a28df983864515dd0f90f39f2b0836cf9515b980c86415f865ab6fc16b46701a1f6fdb979474cb9879c482c8c067c87c857de5225016add121943e2bf0183730cbceb98d39b974cc18e9b7efcb821f21a44a4a1276021cf931ca6a26df8dfbf2276f3b9607cb963cedfc321e78a603101a525345cd14bcf068774f9044e296ac77421dcb865e570466c66d731614ec2446453910d1209f2b987c8768d52243e413d4d285130509f301a5221a2729649d9bab084f8910569228f8644b9c1a448dd0f292c8d33e529285016add103224a4809dab991387518880c8233609d8489f2c887c9d24059b865e50c29209f22413e5e76446145cde739e80c1a2026443b44060d6144628088089f4a13e591129202c2c3a3562c23bd3b1291d24056b0e91da4827cb2213ec6280920a296459b79c8346461973e036e44043e437e8f97327674b2206937ed593b0f95cd617e5df1cb1450374a1516316fcd69911bf18311f7e4f935ab0837f06b22948b082c2c38af94d6443f2c8b367ca3e0c8b367c8cd8c906288906937480b569cabe72d7307e4519f2c887c9ad5853b0a129a4b23ce5fced0bfa26a691223e29a614a102dc51b228f86163f5fc896fc585ad4a5d109d844d296fce920237e73c809da10d3a2e088c4e8b561733062e661a528fa0220b08f87d875842414a5e70e89422a879ce7a521548712921a48b227c8186d599b2574a5011e53f2b099107c861cdf8cdbce8fa5276818ed598719b30e31dbf3b46485cd9b0d361cc3405d1224644644644509dae88c8a1a0519128fa0d4a54d6e5f3 (by decide +kernel))
    (branch 81
    (replay 8 9 14 0x5503b5b90d3ceb06bce489f20f92197043259921921adc8e59b9585e50c51921a4508435b95843ce74d393960a13b464b72192cca02e8bbe1610c5645e71e71cb372b0bca06982c233452cd850ab6ef97f7cc47acc97f336f388f5e715ac2ba29481bacca02645f90913f2644cc8dca02322405291ad3323327c8665bf1d16b529372f98e88c89a73e5731293a21e774d91332b598347c664665e50ad1bae89290745736dc745f30db9cf1d11dd40adcbe67e4913e441680db739e1850e7b72adb6e23e5fdbf7cd2964479c72c82da737ef28c2ba21d2375f95853b (by decide +kernel))
    (branch 99
    (replay 9 11 17 0x322192b082e6c8999079614c1a3e808b08b9983404bf841aa6a3e4ed913a4628ef8efb963be3221ba615d1336dbc067cc336dc8c2ba211253c74b23059cf0f98f29f97042d630a2d6f3c668083bd9b82c664d59da5fdd120b644913e421f3e6cc8cdb0ae88e8ac22c23e63f274cf9b321d1664dd1613a26e48c4e8a52c2a02df804a5e766db71d1185794fcbbe1e543ecdbe660db925143e74c1adf36641d116b43edcbe67e599306e09227ca3e0f9b32b69d10f96447e460ce91923747cac29d95a18574441a2722b5d13f2809019f9306b09f21d230a3a46e8f203c95a8082b479091534e90e8999404dd6fc1123320ccb56b5ba26e9227ca3e0c515a7c8c90c53a46447e5613753b27c66410eccba23a2348349833a4648744dc9923a26aa1a0c503225fdd14a49d98660cd5434382276cc835b220c61ac6453b744912b4f903146fc8a5df355296ac229794a29c120d665ab3a46fc7c8d5b8241acc8c886fde54343bec89d2dc8dc831477cd56acbfa52e8be660d4d0d3ac20d5b7e66e19644404405731733361d232480b562316fdf35b4325e5664585f90fcb223f2cd8c902d6b9be621f4064389656b3f2325a76ad01665d1374a1 (by decide +kernel))
    (replay 8 9 15 0xfcb220bf8dca0d5ac5bb227c85acc19b916e7ca02cc866501744b093e85b59974477d318ef27d8c48645b63141b22877c52c89614a466c41a80b323a2948cd9b92454a45bb22b993b10113b19166ce92c20ccab613ecda025842dd914a51f0284628fc9f330a56b728085cc80cc2b564f9189cb0dd18aee9a70c56e4a170430ae89f90dfa0210e62b72b08508e90cd96e1d2404ad18adc8224d50d52dc6282dc1549f336f995a94b222020dc8dcb36c89d2a684f98a19b2fe14d6fcdc9cb0ed66d913a4614e599b1857cd012dc1d24a48f0c89d24044047cd914a4b72b47446459b1d109f47c3e6e8a02cc9ba079cbfae680b32202dc874c404e98dfbe6b59b9665c11c11c1372665012dcf924545 (by decide +kernel)))))
    (branch 156
    (branch 99
    (replay 9 9 16 0x372745069bf44c20336d131c1322744a79f26b428b0187c9610f91bae8a26cda3e20b1d18cc5123723ba7c942d3a3380dc14ec1d1373019cb0ee9b982c3e480c1a202192315b97440f9644e8b4e336dcc06ef9bf44c72c3ce615df82c4340ad3e462a270f8568c53a4322cd9ba19231458529616030c50f9645d34ec1e76162b07ca414528ad1327679c1ba9dc3ee986a853c9d95a7c8dd13b61603077d0fa265163303e5d12460366d1f6dc3e24328c5e541a898b5c06462865068775a72196e4dfc06b98e09d31c132301a76e78cd9cb1911918c44a60d6fc145834ccb7e322584834eea8acd91499b6b51f10fc1a1f2e58df9cb41acc8c8b36382d6a7633235a1ba3e5b747c66cc88c8b0e9dba20cdb9e6fd13202080b7e37e56ca7912768b58584ad14d5b59b3a4628569f28f8534cd9912b4628c8b0e9d86460d28a10d3e4ccb7e0ad3e44a53b14d39e39e87c5ba3e4354566ca16e5f305360d2da50880da73364eca797f37421c3749131511 (by decide +kernel))
    (replay 9 9 15 0x1baf29010405bf3966648c5a72dae0820d224913e5913542e64ec4043e61f6e5e558458418ab68315e7835914a43e46e86ea7615a3743753b6dc3e46eb0ee8830c6d8665011aa4f8808db1915cc37216b06b226149f53c4044f8a14a427d3b79c374449b77444046654d0ccc328353b0a69d229e769068ed4edb904fb325846453b66c40413e61a9a4ed2914d14f3b49d84f9bae89228f830a4f9aa3149485a8c50ef1873365fddf0c50ea4f93b375d14444a443283480afe5b8778584bf9123149f4ec1121d4629f23745fd010a6a52c8880880b726459b28421972c949d114f6e5011f23363e6e89ba1a70f972cdc94277b0e3ca46301a0d1bf35a66e1907cc06315b973c1868083c84ecd51864495a30a374a68372534c3664ad1cf30e9d84ecad66c9114d34e66439e69d914a414d73cc36e473cf98f9a0379c6eb365085cde721b73c374c2c0613b61c744404c8c1abf9cf7cc73cf38508ad1d137444be61012c269de780d9b27c30b01840450ab6644bfbe62024ecdd20373cb747c1f45a90194210e27cc544545 (by decide +kernel)))
    (replay 0 2 0 0x0 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block250 : Impossible (0x1000000000000000000000000000004008000000040000000400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf0799e4f3bc9e6f8bccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 167
    (branch 257
    (replay 9 8 17 0x2426acf3b323ce3ce6a94564448424256b231989091508cd216e437290911645456fc665ad1ab3a622235489889c66df8cc8ad8f9222c8a33315d10568c548403e52128a3acad1aac9a02455d103bedf95a1852242b66acb7284ed15b315210e78d6a4140c75b560eb40dbf405990c71d645462a220b9b7e40c75a0244418a1da1126395a90848440c792b4629d60ad18a908889d6f39f2c8c1a1da40c758d6a3d2c27447441e4eb315211d337e1ab37eccc1a416e8a2a9d840dab3e215e31c484888eb4ede7064a423ac372908814c71a69c8f8a0680875a2adf875875921814242d5ba2202372909d10808eb745028909012223ae29645bf07cc5218a27d28a7ca024441f2808c5485b913b3ade78ac199405d12296441014e490ba2f8c7a0efb7e4cea253ebce18a2b5d106fcc723f965209b6cca0203b474c6302918bcecc93e876c524632c8e96e4664e895b1d10eb6e5e73152109ca023a43b41da9d992315217c41f2818eb18a0fa315154442421e4749da0a1055224744f38f2809aa0d53ce3c98a44418a05cced154adc0a56a4218a7583c82a9424441da315212bc3146a9a63ade73e591835a7022a405031d6d5b3212098e1121e4eb1227c9bf6446fe330e9b322724548887688a9923152104e4a13546281ecaf0ed28c8a99281be222a24237e818913e413935462a06445f16443e466462a424444ecc90c5644eb69dcb (by decide +kernel))
    (branch 243
    (replay 9 8 17 0xb98d58cc9915cd06a3d2bc5cceb3520dcbe6ad87483a47c89c9aa1ab14b2306849c76ba2436a28eb24247e4850dc1adcb26242405736fc44cb99a915f1dac985ccc99aa3b46fc326dfc321bf5160d3a48c45ce1941a7cb221b9352664ad1423143243a464856e336e4b99a905cc5ce3386514afe7c95a314af484644eb72c744746311913a23e6291012421422bc69890bba7c8ee9d1323149a95cc2e7188b99a91f23564ceb9c821938fc27276935bca1739ad458ce31814315dd0b98a13b4404405733271883e4c995a285dd0578f23ba5098a90b72396372b9be22e672ceb1930db5cc36c1b6b993e698519aa0af1e4c50c99aa3267c94207cae6808e99936e5450d314227262834c2862964cd51933a464cf96446a47c850b263528a4e986e6310ed8a5931933a62bcf92b41a65089f1a92bcc54841732b501322314eb835a70a11b9018b14ae6e88e888761b0768285a7354d318b1f85163f93e0d6e5930dc9cb8641ba3add16fc3160d665011931b97442e615b06869c9f2850166418a4f8a1080b320a13b44050d6e49134c744629993ac90474631062cce4164faf9c9e202314d308095a314eb6e433231513031d3908927cd518a698df89f3320af2b4913ae191a713e3b42844f98b14b827c850915a0d034e0d286311991991da0ed7441daccc1a698eb64e1910da3f8c4193406318cdb92b45cd18914876942e88b9be26e82bc744a13748c45cc57dd1050ba2e5c323a23b5b90ed1016660d0665731dae88e8b72332f98ccc1a57813e76ba21e40c6e89127595a7c863828599834285b90d38d3c1a6e4af13e7c98a90ad61e53a26381ec519068d5c622d63326e495d318c9c36c2c62e89612b4c70c70f913e3255b0793acc54853b06398a3ad11 (by decide +kernel))
    (branch 229
    (replay 9 8 16 0x20b584416d5a022c2432904904c714680a064544543526655f16e6fd013ac3b4142b09d122a6481994042023ad992dc664b0a2b0cc7e0b722accbba8c4ad057d991010893add16acc548461475889a020b748469c48469c792dceb241244f922ac88b98ed18a0a14e4404c943488880a2a1da30a454c9031dab284324893152110118a22a648df9152841994047481d24495e64c16a28768c291532462a428186284549091228cc90e9222222649227580c740c745151d66a9122766fce903a9121aa5098a37e3a28a8eb1d248b22f88808f88444768eb206e8c52b08405d11738ac28c455d10e8a2adfc620325f10c73152122215f1d720a0222a18e80b7f1f92083e276a42444905016fe3383599074631090593332809111990ed11532462be290c1a3a26fd06c531f857d010f8a8a818a31d64548883b4a115a1461e45098a909d306d99940431c75ac244422a6486388f146808b095a90b7f19b7237215f10e81a316643a61b681b326e62b1613e3148664c70638af664db1990f918a508cc8744ad3e503106b323a2121664ad18a15b069f257ad719ab619921a3ad20c1ad48746312b62023e48a9110202819aa44be2df8a28eb1016fc1da2422026a9123163f0ed031d01354898cdf123356e0d645f3 (by decide +kernel))
    (branch 249
    (replay 9 9 19 0x1a94620819736fc27266475ae61b611898e3acad3e46499940c3324e57324240cc556c6ad15063a063ac8a8c54455f0c5202118c0a90915284d486a8ed0c713e628768c54862911894d4e432462a42f88818eb22a315115ac4847587c52102b4c7485bf3b48c50ea3d4553b744466c988ce0556c48461421a18e40cd50912b61d64d0120b4542d719bcadf8e99bf105cae73c5cc6656b3531985cdbf64605257105cae8cce7c0aadc56dc8b08cc86656b6142d6e8b2619957c7456b8cd211b9105b32d58b68e89e56653b1995ad150a122958427627675ac2142314454758af8e8a764895a2060b72b4629d714b827c8372a2915b32648e885789f16ea298a436795158b5c6632658519c5256a424455b7744049d80eb28adfb26808454a107d3151106fd93404628568c5515216e41122be5083b4a115a8a81f4448a15acc54848884495f4047c40ed28456a424451515f1b964c75a02df81da5086fe3301e9127c95a3ba62a421bf31c578648f940c758dfb72808518eb4455b664d4830a908eb0ad29a3ad01222031c5b91264cad4840c7404ad3acf96fc57c9d8a294231418e809aa18a888314112df8df95e8ccad4842dceb3e55b6460d (by decide +kernel))
    (replay 9 9 16 0xb58908e99d64553b0a6ad618a664909111118c55b5cc1d6b988a91164e1b1112e669c101665730ccae6758c2a424456b8cdd10b9b7210122a2e675ba2d38815a7372ad8202d3880abe455d11156e5d30322efae64ee194626e5bf7942764443b4794f922a7443b4315450a122a56d9948488ae7059028586759048885b5c12c274434e7c9d119318a90961222adc530d8b08cc866573815148748ad95a2b662b729091106fcc91992b462a424456b8cddd0ef8455d337e3be6fe1b74469cdfb32808c99151da074d012b5b9514cc8c28e89b94043a6e8a2a0d3840476942b5c66cc9a9815df14520b22b56d990d5876ad60ed2848142856b06d9127c95aadb326e514c66ee8815df050abe4ecdcb561f2332adbba2be5ac9dba618516b56ce995e332818d39d63a216ead96b7743a43cb72a298a908909151d66a5110898c5101354888909f21f2354629d6d387c890b0a30a758b98888a28f28f92b46ac36c9a02df88addf19334f0d8a286fc7b1869090314231437e448eb354888508ad18a18a0551870281e4db1865795a908619d67cc66adb230687449dba66fc6fce984444e4a105ccf2b7e809126a8e88b99e5664dd1bf185744c90cca0217334e4ecc94842bc75a2306ab637ec8c360c356c36cc8c1a5cc18e9c8e89926656b8cdf1 (by decide +kernel))))))
    (branch 191
    (branch 157
    (replay 8 7 12 0x1292c248495d5b1a90dcc3ef2a2b77c161142948285d1454644e89295146fc4a5d119987c45462b7290bca242121455d11036460d74c1211390c519290ba26651574df10c71e5352139744d49189d1352dcc0a8350d0c74446e418f15b0a14234c5186387922b60caf18307a4f98a90848305ac2462908614355d35846145683c98a90c7e94bce22a3141da3148ac0acc8b099121f664949217943e49c92122233240c192f8a4276905902c3e8a844440cc2ac31f8c29918a52974435b14b5208aa22076c0a4486398a90b320e89929088aa22f891fb521212223e55b0c28f91229ae3f4a591835f3 (by decide +kernel))
    (branch 162
    (replay 8 7 15 0x3e494906b4e2c23a4d49f172c6a58349c69cdf8f89993523a47cb9634e1bf3963e4e957dab074b222becc9a91a70c89d26a55f6ad2903a5ab7c4d4b06509110b986b46b4f95cdab57c3ce74cdfae6948325730ad41a6d8c356c0e9231482949dd82d733e20f974e0d69c6143a6b9a31664664b085cc5b95a315212230c8769068c54a431488c32c89a911307c9d3485730b9c32c890cb5274889921222119ae70c9d243e30c30e3356df172c432d490cbe2c195e06aae69052917369c4a5dd1293ba90444cc8c32e584a520ba22bedf8664949115cddd0628ad57c644b74821bf8fe3172df31f3089abe0d51992b411227dab3155f1130768c594436e332bd5b7cdd10af9d34a40d5224614a695adf835456b7ead86fe3f46615f15f2de3f46644874cdf8af8b72263f905cb7cd918346fce9849c8c5916fdf33064ae8cc60df356c95d0f889c662271f882e571733e660e3f1391d2326332bdcb7c503 (by decide +kernel))
    (replay 9 8 17 0x3148891535257c8f5188648f9745069a920d09f4047cabe60c69cd48354cc9a94043ca3e4d4c169491557cc7080a1a202d5879c4a60b7943a286b56356d4b9623172c72db91cb1cb6e47cc40633233325f17440c36e501061a02f886fc7cc667cd9183472da956c56d832bc08ac17158868f972de50c51aa1d3404dd7443964a5e76a479c129794f982cd4b4e352c1ae6938948c915f3967ccf88afba615f7ccf8b7e93a0620631c1d172c834e8be6af9830dd1f10f922a3160d3963a233306be6af98331c3ce284745f331c3e4284ed18a325cb306b98e88afa522be23c5bb963a210695a3246462946294b7e1bf28c4788fc768c5744d496ee58d4b06f987689f16e3a264be281a4e2e61275ce2b019289ae61730648c557d138ae051d324e8cdf1033289abf15be6e883b4a115f036d1357cd6b3232266519a52466d391248a1b7198e89993227c95a3160d106c668acf9b52ad87683e9920afc7ee8849d2917379c11357dd17ccf92b46acc53521da2e6648f91f36a43b50ca310c97c4d4857e0d1e78c457e193e4ad18ab68648c51271d11f232294be6f2ab6e58834ef9f36a5832bd21 (by decide +kernel))))
    (branch 119
    (branch 157
    (replay 8 6 14 0x3a26483245695e908284569f2638eb0a29420a23e4ad086ac2648f21924449105689f514406e7ac2c18244648a149c585030c29831852c2306d49d1224c9034e6155b306648c215b7946a4c72c218586545103744891b930a60c644ef8b5b562da615bf744792b416e30879057b4e0fa6e4d49d177cc9285213b42b6568f39d3306628c911fb521aa1211ec438c32b5911110c50b69f21f33e4c2c6256a42af85cc744f2b26df844bce3ca5b55b3063ca74585584c70c51612b46a4a11a915f6443a2c2ac24881e4c50ed1a92244f95a909a63223367cd2115b3a61d357df30439aa3146fc905d357e036144067cd5b306b0a0621a242244c53ad29 (by decide +kernel))
    (replay 9 10 16 0x1454843e435475b720485b97ccf93b5d13521912b46e4a128a18e2ddd1352948f88a289118e3ad6135264860d211d60ad0c7315211d6dc91589c91ea4244481c068cc758488489d71483e682e570cdc067ce678748a8a28eb22b20861c66dcba21d6d4bbe03149f0b735260c2dd292b4af4847c4628cc942745150e895a3141d13cadf8b73a6568c54a43a274d29324d4864983183314352648c198a94a8a8187c848983314324244c54a4eb57c1f2d58404534a130ae8a52372745df0f92521b94e47c83e63d95a80d2966c2c2dc856847992d3830c1549f2b5294841ba6486e59b30cc716b0768c54e48c4e88c54a4374628ad3e5a712110e27c484a10ad3e44e4908e99293be3cec1a021149220f23a28a4913e49095acd9863be2424f86a52119b77cc3315b916b1013327c5a71011a7584585216e46e5a9324af56c0df9aa5846fdd14043a21bf744791b9284ed09f315210dd09f315a91d13226a427ca106e5e521c518439453a2509613541e44f98a9486e52108913e1f3484a1744f88c1ac243290514b5264ab68186e4f89e51cb6a4e88075b324860556dd10a115a31490b72ef8f289f0c53e4ad9d33520870f91d64fb5674dd14a56b1d11e5192485b91211211d610d6e5df74473d913e479c2244346284395a4884f8c53e45b47c942e890fbca94b363ca2192843ac9f5144323ad456a5835cd27 (by decide +kernel)))
    (branch 239
    (replay 9 9 17 0x1d10909da455bf18522ae9838228432450c82e8a2a0693522c26a4c93b4794e89a937462a42ad857c18adca421013a681b23068809d30d518a5adb9744356d48d4a76b08d389099166c1f290b722424a43755f18522a3ac3e51885089f3148a8c9485b97943e4868ed031cd557d011013ac10e2841e49f57c2be80ad66eba222a2d635a6e4354874dd7455f405d315f19934e0f957dd13728089041f261475abee8a025843e4d387c8eb66d914a5e75cc8643ac6483ad5f355b91012c2242e089086fd212b41ba3156b246291912523e6815211f3664a113ac66145101242454c88c21f248c3af9b723722524858502b462c3adc8484ed1bab583746a8c58755f7cc3748682bc4fc664530d921616055cc0d5866594820dd48475c3e69c4e4cc9852521aa3143b4a16e59b12bc629051e8e9c3e9dc06e885ad0fa2b4b21dd1dd69dc12c3149f20ed744284774dd15a7ca420cdc67188d3ac2948e8992120bcf338768489f3148508508914912b4f9233356192414667ce31122a31452906674d70f84349dac264832645485b97940f913e768c54841da31473c519aa1e53b4244794d31466a8488eb31428434cad4859b6e4cca02199199285210df9aa69c142df8c315f355b940495c24f355bf8cd29081494a42568a10809aa4342be949b94fa4ecad244f96460d0b583add34ee053e6835a956d27 (by decide +kernel))
    (replay 9 10 17 0xa28eb1457cd913ce4546a462985086506a06c28f9644142e8856a416451574c244354a12030c97956103226a92237464890599285d14541d70188a9997cc3a2406462f9b328a87d324372664f8c060793e5f306e5f3584c93b4744dd4855b1151a94a44046e431456c1a94a8a1610e91f2c896d4a48a86186189f1f294a0235218a3e46ab221ba0dd18a908374af13ea29f2809156ad5f0e586a8dd0873e59140430ae8880dd1584d48906190d53e680e290d314706b2294a0622a3a21212b475ac29487c9156453b03e4ed0f9b326ea420dd1aae883e4509da355b9332808e88809aa0f2374406794c71d6569f2b082062426983c986285b93b40ccc061e4c7206809aa40a3e6f286646abcf069f2c883ce34ef2c623ce09dc3320bca18640e0d64466479d91284ed1030e5be679ca11e7834406e8851891795610dc99931c66503404d54a412133280880cf9b32508e88ccc06795616ac484146f9b325853b3246e46647ccdc9f14860d73d5b0314f9372b0827d210c73e4628479922441da3152118e50b320d51da314f9048bba6ea8a22a219664dd7941933544e479d993750174437443463a02d485b4cca023cab08244d51d60ad3e4c2a02e88905e76a5290908f906a8eb99d290f972c8a8514908e980df11290ed3e48abe6d58809150a2915355290628dd484489f2e986e8809aa24276876b520b761475a520f22240f42a9421da1e5905292443b60d3e5e76441f15accd8948645294edd30f98eb515838fdcf5cd27 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block280 : Impossible (0x1000000000000000000000000000004000080000040000000400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6f87ccf0799e4f3bc9e678bccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 262
    (branch 239
    (branch 212
    (replay 6 9 10 0x39e39e29ec9c0a452f38c19e7088b22c9bf20adc0674d2718318380d3320339e8183e494b2215b49c8fc8f61b46660d4f4059322a07c95a2527488f903315913ae41 (by decide +kernel))
    (branch 200
    (replay 9 10 15 0x698d549c6fd39044d734e5e70b51273ce6ab320d544c4499964c40c8f8818c51e4eb4043723261451e4c54e4ed48428a0eb57cb50df96b34d2740407951475927404c515f15f1854cc81a8a4ec16e80a4e5689d81a6afa029385cc93a021272064395aa28eb35428a4ec7598a24e4ec44c93a8a3acd574c74c3a69d98a79c5cc4e51328a4ec819aabfa521d6888a78d521a33228c3a69384ed2964d210cc915a9e5ba662573330ea4127653d030c98cda0674d213acad10133224e15a90b2615a819427c88092914d3f224ef39aa1aa75911093a02c9894864d012fe142cd9da1733a69382722a9122723c9a61f953501a0620274ccdb263acd501e93e628405bf089b56cd893bce74c758e997f4a4ad514e911f06aa3e8984348f9d34a42dc57cb59d31466aa022be3a6a69d2938868ed18524e74d294ec49c9d9d615b2d65cce984faad876ae6f3b32356416b99d3904fca4e0b549c7589393ec561430196e29a7490d0c71d64fa5b95a9989c920a5274c43456a669d85cd270b9a0b0c7904fca4e79d9b3a63ac53429b029f9482cd9d33ce24e4831596e18e2dce94cd1f3e41994041da5690d1017e4f9076ae674d2949c49c4347688989396e7c8e966d330939134e457ce9a52a28939d30ad9f23a59b3ac33621a999f245274d294ec2263ad3923109f54d8fd3a9d38a52913b1d61d2cd8cd8eb1d2355f93e51f64c91 (by decide +kernel))
    (replay 8 8 15 0x3b41decc8226ee8eb266455992b43a28a99224e51424ecc8c91de509da07a5649c8790af3066498a9086290d22a888b98a28b9a4e0d31d64549995a13e5a8c557c77b3607d12262915444e91d3406406f399330a14522a482ad890b0a93874cc1c82e78899330c52be7594f48248274c9059b49de76e49f45cc5acc2b2702843689b2646664c48a4e32705bf21730af1d705c0b2c8af89ae2b2260888f3c16c9b0a19379d5b47d45145122314af9d61da3545ccc949c40c324eb2222263ac88b264554f905994041994547e50320b3f26652740440c1832bd4f455111f90c5199404463059d302a4224274c74d2779d7f (by decide +kernel))))
    (replay 9 9 16 0x18e64c514404af47c5cc226c98eb118b263ad1f24f01bce24ebf866c44d1519b22a88be22232084a53b482482c9bcf0586643bdd31d35fc80ce9a9e1390af9456e593241664d48ac99966e030948b69f3148b69a9905d347c0fa5a866ce99933065a91220266cd49d31d353c74d7f3a413b8fdd10e91b9404bfc6219911f276cd9a980ce99f23269495a4062316e60b2fe372e99a90d48eb4a5933152115b2fe6a4314d4a9e88bce3ce0e94ec4459b80c4ec445e774df16b448473c8c60b66425966dab0e9cb243aee928c0ac9ba22221013a6c98809116add1904093ab653c49ca7b0b059d36ac1d69c8cdb323365152116d10122a66d99445cf7c4944615d11b90df862a9e1aa8f911615397c466c252404eb5cc0ef28462ab60f90479a6769423a51f202938908cd8e9444226cd98308994547ca79b6808cdc62c9b323a630a9c860c9dd934059908f90166435494864cd529e808b984389f56ca78a7b0a62a7288c82f382e6f3b3610357c8f94f74c242e98226449010893152109d9de47d11482cdb26fc853c484808a79d2f89f982c57c1f305a3e0489f28fbf2e98af81dec9b360ef66d733a6938e983ad993f233318893c823559347c8c520864c9c9aadf911075b3233318a413e54f79d911f9122bf23229dc9144a6774e4644eb905e76a61b (by decide +kernel)))
    (branch 201
    (branch 212
    (replay 5 7 9 0x19b3f210dab6d6823e44520c36f38ad9150518eb8fd1f0a31d64551177dd18147e63d (by decide +kernel))
    (branch 252
    (replay 8 8 17 0x47c8a911333288b9b5a22a49cd6c821ab35a5ce058c51e8c39270b0ca29163147adf85b4b9a4e4524454f049ca7ae680c7ae9856d2284063d1111d31887592787d7309d9f24459108fa762292e63bd1311f4edd1585df056ac23b46fce9a2a19940474d211d31d31033ae41241775911212411aac892089490179e310d5c822024a5e787d7349c3a4484889ba35444421ce93144445a84f88731427c9385a90e6aa020b7080ba26aa4e48848294ba24626e4514b713e2020b713e69893d0f96e27cc744dd127643e93c871d6908a28eb1214ec3ce8993b1d6e8ac256a3e35a242372c8a4e12122a585131e748275928a3148253527744644909034ecef86d9b (by decide +kernel))
    (replay 9 10 16 0xdb584889996b477c8fb37188e9847d6166c704dd7744361bf86d2729e01559b2852147c18a4555f0508f398a7ca9e173374628d51e73e51f70453c1d4244c547d117756d22946219994466e41462dcbca080c526663d21f3bf208332cd8222585df16147d9b77453c4048ab7229e199252b699104a5275cddf87e5904054f6663d74e1d1d308988f9d649ddf66e29074d0db230e84a49cbbf1486e9dd4464180c404778509015cd0d86e8eb1de8890db720a1222cc9df1de1116651f0b99116660b8c428480c7a29e24e53cef16b5cc5cca78b98b9bbe53d21044a421225b431c448c50af1d6cdac27ca3e445dd13b0614322cdceaefae6938c89014ae93d1f0c2b3649c7593b3bd290efa5766d1ec071481ba8f8b9a026453907cb2246280c8c61b405b904052786c2e644d9177c1a60c53b527202b98eb4068f844cc291ec06cd8629d64ecef4a4276cda0b13b09166c949de1ba75a2320bce15b0e9ab65853b241091454b0a2653db912914f074e338a51f2769cbce3a6b986b488a7629e3ac95c88a768c59923f4660cc8eb47c93bcf01b3674cef0c8c823bc32320a1f74c27647c88ca2f3c36173276e9889b361613bb2ca4108f93b2c228a49c7593b2c2b9c1718a522c21ba405d31d31de9d8809611de2c264477a770d874e2909455b09147c35434a0305c62b9a7212728423e22a2a8b9a0250ca290414650816e4ce5128505ae718b320ad851a76202a79ba9c93322a0f207d3bc4ec6b244eb445df815d1 (by decide +kernel))))
    (branch 243
    (replay 9 9 17 0x354b08dc99928488931a1b3a6445d13523a244466c88b526284449484a48766ce997f3bd3b1730c713e6a4c50c709f192908639da9d831cd498a88a9e2578ac6a477d3b82c36c1aa27dab1614a53b0c75ac355dd0db2260ef6ad3b0c75add18cc6a46a8639f26b41de35431cf98a44ee41745d303544a46999b77dd18a456cd496d9041bab587c81aa314f961dd15cc31c664355851ba18e2dc314748dd27d3b34d9b8c45cc2dab9c6218e3724442243b5611d2376310dc8a122328a7669b3616d3a45ccf90dd18a88c82eec068f9358dcc568f49ae311b9077b820ef77d614ec086b726d8ef862b829dc664a2e9c0a19236c36d4f2261ba444e9a76f8ba240ad488a51eb521d353c74c21cd547c2b45ccd51736142e6c29ba4f8dc886ba21aa3a5ad1a94a46e4d6929614ef4ee034cc23e444ef11f5ac744484628e8a52444ef4ec3a28f86e961242444e88b09d14a53b5cc06a8ee1aa7789f47e0366c47c23ee88b09d14a53b74c23ecd8dc91f6443a262a521ba88b527584849496d6e4e88998e8ad6c88ef88c4514fcb72ad890a7601da44a422da74c626988c54508092134d5b2dadc9f13f28fc06cd8e89f916d3f22c2e88b69d14a53b74c4eccdb521296143a49482d4569f28f894942bf86a55b23e35294ba620315e21a519a956d9b075b726a58318320b5fc25286d83090ab701b361f2484d6856ba23a294ba69d9de1dd81421d80d9b031494a8a5b5b982e311dd3a27062923d2fe43ecdbf23ba794bf9611b94845fc9c8c91da0a327c568c90ef2fe76a4221f46302b32905d11613a294894522c365fdf94ec452904fca3d86da95cd27 (by decide +kernel))
    (branch 231
    (replay 7 7 12 0x2e7188dc9113232cbba37320c062da462ac9209916e60514505cd452dacc9922da88890849d0d992b6b7211587d05a2b1218c466482d218f417323f1f8284ed1123146ea430db36acbe22e61131d68f88fa7610dab64ecef1209f187d7349d9b047c58527905dd47ae9bf21b981440adcc828f5a9 (by decide +kernel))
    (replay 9 9 17 0x44c649de2da9394587cc38afbf23326146147590322a49db935a18747c998eb0ac8f91d68f94f276818a7a4e4b23f29d89dae68abba3327e4080afed6a662768abe31e818e3ad1f13b3ca7789da0629e2e69d88f8c93ad156661f0dc8c93a287d034367e5bf82c3bcb981f140d9186c31c18e8a82724856d1213acacbe207c8e95b46ea423aca2bba81a3e49d9b09da2a43a9051487e4f96452715f2e6514404afa063bb0fa3e21b4b2905dd1212031ea9e3229050f8f89f98f4ef74dab1730a2c167e51f19b3f2778e887e520c36eea3d74d8780c22ab98cca591c18a5dd21f093a5287ddd47b2081998c437e74dc15640ad82e316e5210404ad0c92021912e650c62cc8644c3ba616147c7785851f1de75b361010f91d6c8b363224a480ba693856a2b2cb56e8c3a3a61d14628fb364e493c521e56e514808749dab01aa808eb49dab6461d1398a418e53c81933374374eb22a88ba26a64180c2fe74dab0b990fb36406775d36ad277e41912fe66488a416ac0a144c29e44c31d3b1d72cba6d5a2a0452c8a26cd97f1154522b653cbfa416641f2568c8999284ef74dab0b713e3b4648e98eb6657349c4549c8bfc662d627693ae6c3ba23a214299915050ba2939f90e8a7224ebfab214222a4e4276998eb24e7e4f92b43a28a8fc8ccae693992908fca2211574422ae8b223a287c66d911e528a2e6e899133719a420eb745119647e431c75ba3208b98c3ba64669983f327ba68cd5b3063f2cd8704e9222bfc52ee8fc8fc8b99f949cc3b36027cdd34c564ef0ef3ad210638eb5647453b454404332ada426441d12b2638eb96408a1a42dc648dd154a14857349e031d106452116b7453911561c3a261d394cc4b21333232ca42d5a4f0189095918774461cfca2a2b2242e89f949d7382e31815df (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block299 : Impossible (0x1000000000000000000000000000004000000000040000000400000020000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f8fccf0799e4f3bc9e678bccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 243
    (branch 201
    (branch 143
    (branch 181
    (replay 9 8 15 0x6e8dc9da489f20ad6e521044a020eb06dabe2dc912da7c95a06189f467278b78a4889ba1b920256889101c9e2b4b73b4322dc98a9c84f8485d113e6e8b9a1b1bf8cc41adf86e4d69d1062a9e3ae0d482afa0305927ba6036d5b173374b6abf018b69bf0b6abf33c3682d0fb3663820218e28cdd80c0a11ba63c362430183b61b10180c9166ce9a4e4ecb766479464488bba323068e088994f645d11e512ba9ee8893d4f645b916d3a21b9834e882a876876b72113069227cb2241a7e40894e49f74487d19b320ed665b9405271b93a227c10e448c5644889d66a8405bf0618c516e90882dbf49c224629d6e88908dfa4e18a758e9093a0319905849d14ba2e9905c0618e3ac939f98ce4f6e44065cdd107692b93ee8a4e1da3a42d4619123145b4e89f92b5210c511275b3641637f228dfc66112314908224d518a3b52708918a75ba21bf1df87e451bf43e0ed1d2122144c537f059d349c3a43a4911120ee629d72086fc3b4629bf7ce3f8a60d64529 (by decide +kernel))
    (branch 205
    (replay 9 9 16 0x7442853b8fd99044b3306caf0590fa31199199223028b9c629044aeb081db1fa52c8824e3ad29646638a5d13f211346290599076b32314664f92314826a8e915f87c57c74c52c8c1a245865208b0a638a48a520c1ad4bbe111904fc8372b9c171882727e45bac22221bf49c438eb11294b221da58495d456e63f1211b944495c5b63f17f2dd61776290a69126e44aedc8909116643546281dacc8d527d27d6e5458fc89646310cc9b9404d491882da63abe3ac6a8dca8b1fb22446410dc99195c6e4d48768dca8a4446ab231fc5306874dd12c266474e410698c7284628ad4a457c2bee89a91736e491520a3166527111372a28909112c29d96f0fbe64824631499910fc828c5b92192226e45b42da638449d6b083146a8dd57d918a46e6310dca023723e5911bf4c6949114622230fc82e8928898d0fa524464107c95a355611b90894847c8e92225845ccd506e501354888888eaa2b22fc8fc8e8c5237274641048488ca218a375918fc99d31c524d69fd31c830cb522416e4404b689050156d991d1482d481543c9d20c51daaf8cc8c556c31474a8a354896460d86c1734e42192d5993529091116d0b68ef31c888638d32de195865109f5456e42842be41a914b5484896646e522a520f23145083bcc7245354890768224ed514c70ed34cb758631080ba26a4226462a2a02dc828a80b72948dc86996eb08638eb446411d13be120c361da11218a3a491142a2caedcc620d6a0231488abe1ad57cd504863f6e5451a977e0d8a603 (by decide +kernel))
    (replay 8 7 16 0x7cc6661b0bfbe627266494889b52efa334361de31c6a4db0c74527c91125220244494c82e9ba211f96a8091fac22414060d229482d4890afe0c516a948f9ac2e9b5a1b60dd18e0c20aa449aa6b4cc9b61ad8a44046a8eb3a5df0c724e22475a53018e8a030809910afb2274c8306c36372584b68b6c820dca311b98a4c311137211120327c5216d1b9404ad16d354404dd8c53916d1ba44422656899b0a3be5aa0320abee8914914bbe3e63546e46e430a56c52e8a026da9e0e95b42da904ccabe80876a3f436c883e4748d5436c89b9118ceecca9f06c1641624f1990f8744c88a2b3306c160e9514939b9332462f9c6661afedf81e52249f354cc830a44ce9514b0b720d558488888c1ad686e8c51120d518a7c8ed585d1161332332e890f90fa33355b91616b57f10da05482e8b5221f4827e4e89ad584905a94a53b (by decide +kernel))))
    (branch 167
    (replay 9 7 16 0xc184e404fc9e568f2a0d6642d427cd57453913913927cc56e56b0d543e1aa1f24f98a744b0a76101584d4b06638b59cb1a93f21d3744fcbe633227d6b1a93226660d0639da3246a857e0b30dcb20d352c1a021d2354306748a131476874df3118be686d830c91da35475905986e58e8999095cad745069d313f27ad680b720c713e354ee80c713e56ba23a6cca02dcad60d53b40f66396b19215a618d5405cb5cd271ad39635a2c2e5bf219906da023153957c09f405395ac0db1923147695e9c880b32e58585394edd1087d058638eb72d016660d1e524f28479447e86e294820bfb973ec62e89f906db7e72c2ff1fb3233274e4f835011e53a27e5616e4306dc9ad1831f972e3d41ad4a1a06650131c40462ba2af8809dd0c9744332af8c531d6b1a960c3bc332808c531dcb0534c70c7314769dd5acdf8664d49da18e6d828d99352648778c70c73526650130c31cc572d7310110132408f332618c90b598334c9f3b4a116b2fe2d705882c6db7e33246293d455acc18ee568b583c9832d630ca1315b90ed1ad14227cc503acad13e6285fcd495a76ba218a3b431476bf2b0a769080a113e6a8b515f3066ea022762bee596b17f352c198a638618b593e35227c753ad11 (by decide +kernel))
    (branch 191
    (replay 9 8 14 0x1832be1123a26643b494bf26a44a4db434462808cc9da4326a463a5250b961d166caf9330405f33ba1d135305a1f4a59b076abe0e957cd4a52e5a4eb980c54e651049c89b3280849d5f4a63f74414d49e3f6a441649dbf118922a52939228e9252a2b964aecd857d27093b7e15f49cd4b96949330f9b7e044a72f9b36093a02448e972c3e6df8638534c32bdcb4a5458fd918348cd0f860cdfc6637e66e0b0ed0fcc66cc8b99aa1e54e457cc198a4050d1d115f15f95e0b1d13523a2a6c669496172d2721f21f30719a66dc8fc8afba21da4a5cb093a571138fc94b363f2df857c94a4ee5ae630633672cc1a264ae4ae72d275cc5cc898899736646fc2e693b9660d291835163f834744664315610c51dae88e5ae693b72908cd9830af3524a55f2668890c8df9b987ce886e5e510f9dae89cb063c324ae8cdd123d432d4bbe1333a5f958412707b3bdd12196a47cce5bf2b0a5218e4cc94a221420f21f4c50568a30ef2ddd1352466fc8d4c1a4486393e0f635a5b90693e18a1f45b89f28d294853b (by decide +kernel))
    (replay 9 8 15 0x1831993726460d2bc5b5111b9352396b99113ac6a44443526b5d34a56d06ea42ada76242352948dc9a960c6a4444eb0949463ad2157c66caf8af94521c60ccd95e19b13eaf9833ad330a10648f63525b91358418e5086a4d698e3ac8913e909110e8ac218a10e5684394224244b3648a1d720b52352e9a529d9de25240453493d2907cb221da665212024a59b1dead8e89f93520e9405cb0b584061970603121199404406336f9c52c8c1a6a55b0484c50a14a4904fc8a11f97cc6aa02e88d48449291f2c8c1a2da0f95850172dd357c43eb0887d611aa80880dd13f243632305c1a1d18ccef56db90f29d17043826a55b12974c284ef0ad98a3523bd2927d210744f28adb52ef86e477ba2482d4a53058e59f90e59f98f52974d614ec1f382c87dd36e43e70590fba6e88948ed06b241121143188949018f4c76644628a59121f45294be6cd8c88c91aa21a948ed135c1a1863246a506a53058d5405cb080b96202114c62f287cbf21f306b22cd8908758d51921d690a664a43366e87595a3243ad29031c4f9bab5a723366a86a8a166501745df5cd27 (by decide +kernel)))))
    (branch 147
    (replay 9 9 17 0x17373d5f1d111f253018dc9295cd6b0568b598aad8ef30a9db561aa404b982855f099bbe72c47e0d20d0dd0d522480ba21017448690da5301ad6dfb23058dc8405d121f3f306abe4ecc1ba63723e6948b99b960c21f66494890bbedc860ce9c1ad6a7623377c1359016663f24507cabf1fb2306be6df887e631132024a63323360c1d2578a3090cc68cd836e4744d68c519935a868b08a34a53b72d7f10d25208915a0a147cdd05684493e8f98ae890f8628ed28486d0f912cc92915b10fb326ebbe9084a5d121f452614b98b9b72ef877cb9c3ecca021854824a4cc8fc9293328086e55b0dd564614cc8dd5ae0347c4044056b0cca423326e50156ddf6fc6e48f8ef9f33b45cce588f9734a487d06b321738fc8fd992312be462f295977db9404834508c50a118b1891e8dcc620b515a72d011cb0a14eced13b3143e5b98fdd10b511fa578c4ad079315291732762765cd0fb321d294922b72efa421d31857cd2bab21921da2b46e8d24ae1db1f912908486570b99858f63f1733a70fb32f8afe1da145484890b71aa2031aa44abe6e5011df17f514e90a10ed16e8088a4c716e6e8404893542d6ef9d28f8bf8b6c8a86c3be508e915a5fe2923e80d291731b917343718a411b921b47cb9c3ee88ad887e315cd6d3f22fe8c45cc8fa3157c5cc5cd1f35486a4121921b2d6cc9f94830fc1a7cb22cd83a314b2221f6450dc1a72c1f2e5ae61b937f1989d91fc1af98e89ad05cd298fe0d076ae70c8b9c7ae5afe3a664486d731f35fc199252c8c323be3a6ccc3f2285ce0b21b83456ce98f9a1b252b9c3f20877c98e1b57c37462a635fc72c74c7cd1f2e70f91fafea2c522e674d01914a4186c905298f59b1f343674c4a63310d3e647a0b572e198cd7f60da9 (by decide +kernel))
    (replay 9 9 16 0x4cdb91a94a437e4a5132226a46e4445a973d9b0835b92225cccd8808b99baac96d08691148302a3d16d835a92bc3becd8cdae62e66e43bf14b3616ee58b99cf1df3160d6a46a5113ac3366e8cc86eb366a55b0eb06a4dd1a94353366cef4ed5f1290c76fc8cda917314d0b6caedca2623f835a94cc1a935a1ad3a618adcba21ad8ad35c1a6a5df4ccc70794e898eb0906b5294a76bf8446050ad18a43488c1a2e6df8d4b961991a92574d706bbebf8e59a961d3b2d6a7861dd11d36b47588a43ae41744d6914a411d706b5243e5fc3547043549f744948e8b526b5874ec4629047cd9182c3e7058c30d50d4be60449aa9043726a8d4a5327c1701ab66d8d592921f21f905a94ed8718730a3ad731730c78cc94520a1f061abe332948664c74ee310f930a33232314caf06be6bfb7e063ba218a94b0e3ad6b0b09863bc744d495a3744a48a506b5227cc51f31b90e895a375bf44c3e2745f34ec87c7cd0fc52835a931c1b90dd15ae899944cef893e0d6a49d98e15a3742b4768dc9d22266ea8a5648a490514c1ad48375df4ecb74cc15a375131f330c4ee9045664f56e030dca0d90486cefc52d484a4c74ec3e661913106c8243677e296a477c94a7608948211327ab6374d4c064f86e456e3117f8a46ebe63e6898535f34363a26eab280c4828a4ad1da375a90bf9d22c2768e89a93753b2dcd30dd15a31473cb59126a4eb66d1f (by decide +kernel))))
    (branch 195
    (branch 212
    (replay 7 8 12 0xe78e7c3e35afc839f20c0639e8ccc18445451d62524ec88b36222c1b264663a248488ab63a29d88a92160e1f81429e88bf20eb3148a83225fcc5964fc875c829490d835df1831d147c2724448a9839446e4534819276fc6b5838a456cc1bf235a13b49cdf85cd2756c5347ca3e45494ba320c3e2524b243f288c992922a22a3ac94cb31fba20f964641835f3 (by decide +kernel))
    (branch 205
    (replay 8 7 12 0x2523f286874cad1011228f816f019f940423ef990192777c9095aada8a3f25156d20b2fe5b40ad95d012573bcb6be61212023bdf361424e0ad56d1f0c35fdf310310d202938dc91127640d7f72e1f13b13b7cc8a603133c067ccfc90d6e43baf98fcb72bf83be2941a7e58577dd10435f36fc2d5210bfbbe102a1aef840d0d1033bcb6b9701816e809038a50690689f5b956c8357f225f33f2e883bc82d8508a9016157f7cc1013555b15b3f286850919912244ef10127248431450a2a3e67e5035fdcb7c5591591df3ac39edc84cdbf1cf3be20701b72ac8dc86e488be637222af891182c4e42451580c454eb6fdd11b97e4ef08a9422b25148911524418aac8eb193244566033f216a244fc8eb3bee89de372372f99f943e0c9be67e5b9514ad47d61 (by decide +kernel))
    (branch 191
    (replay 8 7 16 0x32649c818949012066188acaf15940c814aca2a121252404b512940d2777c73c7e5df6e40c32067e47c60d87df3041b15a66d59931f940ddf6b482c82c29b05bf2ef82526dab210357d130e8905bf232306b2661829ae8918bf2c982b494a421f24a5918350fa4ef9b7e1ab1bf20d3a3199069d135a90c0a1d24a490bf2ef8e0822302a724a4acba20e96fcee9297e41da4346a8e92523e5912b306822240a90c567e5c10a69d22b5f16b5f34ec43e82c36d2149cfc847e3bc3a4648c32bdbf49c404ad92922a17351494a42445ad7cc37ef9814d405ab22ae8c0a1136460d05cd277cc6460d4a458449d01252fc86fc4a60d7cc57c94bf29091121f242242fcb72c984446b494a42645f3090847a02a7bf2818938aca0621a9c8e8a4235615a90a2a115242639f90c90913e4515212226b5f356c645294edcb (by decide +kernel))
    (replay 9 11 16 0x938808dd2c2514326b0c366b51f2333bc202ad8b5a33266406407198938b59a70f9331334ed216addf1b973c28a645df11f20212722a16a5cc56a728fad61f2314888dd1de404484484eb15f49c322404779a69c9155addf74414f1452da4796b3e5390618a115a5add145423ead94f4ec47c565150f93a24043e42dd01485271330f912156c4067c8eb405271d12b28aabe29a2526993322a28a2442b48cd2298a90ab6242455134eddf0a7a8a11e5ac8a893861abe80ba2c9b721b615f28ac9856cad28a9ca3e0e0ab69db9e2022b28f95f12722ab986e50195f7041ab7455f3727e50156c06e4a295a906037055b4eddf6b43e64ed2709d98e8a82b46293b4e418e3add14546e59353c4544a5911593bc49d01080abe202d682de7f6e53304052149c2023a2568c94851556ddf72c48456464b962b232437315a0d20332615e8a927745ab222f99f91f920d8cc112405f330a2b21ba276c2a72a28745014a415f7cd39326b0c068f90f870559614222dc86e49128ac88768dd2b20ef3748691122a6e5d17055b19137220324eaf94d0d515a455b974480c80d1f372ac85ad5b29afca02202774dc89c927372e88938638af455593f2b0bbedfc1615915b49c8ac1610115a314a6a4e4544a48abba2524049082574042b5213e52777db91df3ba24209f64d271d615931c75a2ae8a3eb58f9b062b2206a7882d0124293856493c168a893ad60fca0253d5f64dcb08746da3e3bdf303bdf37447956149c7743bc2b51f7cd450a6a02585f96fdd3 (by decide +kernel)))))
    (replay 9 10 17 0x1d32fecc8cc8ccabe41674d3b1209f974d933065fdb912138290480cb98f9b064ed612413e6cc8ccc1a2fefcb5a242664794a2b2241af8b361b980c43240490b7214d372244f96460b1cf1e50a68eb1aa628f98341f2568dd091315d107ca4207cc32f2a0d72c1ba18e244d53e43ad297450182c3547450114d22a9488146a9121122850122a1e50ad21b06c827e4913e5d357c484fc8c8c1a20b534091314122b59213748150d2c30586448150d4e494862a4221a4a56122ae9840a874fc92930dd31290d52524e4fcad705a02afba210156c4520b5c3a80ae6e8a0d74c0dd4e4614b9a02e89f91d15860b1214edad0afbca744834fc9d10354b0c32f28585031aae89f957d011ad4cc44c795011017e5d372d9306460d02d5ad404948c896136c2b5217e420d19987518ba2f99f98adab0fcb726b53b1d33f20c924232232274921535f964c22a40d3b2053f29090ca0d1297444a5f91f96b59382dcb5fc5642e6904376292fed5a022311e587e050909016ae0305fce94843a3029cb48280c1acc82bf05a317942430288cd0fc0acc87ce3d4a5d1044c816316652115f1aa8083ca90891090ad6cc882d013555f2330911ab05a1f534f914d3a60d0dd0c5122768d51d21da354568afbca80d298a59101d6e88a2b22b99cf1ab90440683591191485dd82c2030e88c482c90c1ac8bba21d202e89e50768489f2c8901836417cdb966ddf (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block344 : Impossible (0x1000000000000000000000000000004008000000040000000400000200000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf8799e4f33c9e678bcef2799e0f33c1e6783ccf0799e0f33c0) :=
  branch 162
    (replay 9 9 18 0x36d4f1f23b422430cc521a3a47c8628cc9f276c1a14f1126a84a4a3b96748c18e59d23154d101226226628cc8a698aa79f224229ae59da2260893b453472ced4a5910cca0229a948a79d31d344cf97460d7946fcc18c192974df511f18a0b9a262428fa33704ed77461436c8914d3142e65fd4d3a460d19a033b429a748449dac8be21d31d324f60e1b40687df52310e9a52e8880d291dac8c1a1da3328991f11f18a3b60d77482c6161b46687d019188224d518a3b43b57f8f480c76c66c8be2f9cb20a68794044048f8168f24487cdd11d1323069f51f580d293540faab65fcc340644c6654f404f90d4a024441ac899f21e4c50f91911e4d49db208226033a6332904898ed1b94326a4cc8ed4825688987931440720a1aad90595f1472bc2020ee628c1862bba7490d2bc60c4046290d56c9f49cf88768cca022261e4c51f50ed7946fcafc066a4f89d22be18356caf436415cc0cca023a286ab661889be2061ab693ae6bf9188c19ab03543d9423325b89f222ad9ab80e191a974c2fef9a03904f88745d30c283d8af665471d13eab58d4b070c8c2be21bf39e60c56cc31f53e2b5912534794f89f521c744b09a91e6415ccef21910d1ab31456ba23a320856ddd0ad18a3bdab1cb905f3086b0af8856c355ab15f0c9f10c590603062bba7c4372242444e98643a5dd3e20d52845688095ecc8fab530581d2314809f2cc9a99057353cc91993ea3eb208cc82846489f57d73199482416e08d59a933287520ba23a29dc063325cd20beb0c8898508c184173ea8ee0905ab66184f850ba213928415ea39d215e27cc57056b5cc7ccfa90c9f55cc2e650ba25854f1730a1744284105a7250abe5643c986e0a3eee8c18a7a036ac43a9061b406b993b2333e65cc7ccb9a9eb5be21392e68648653b7c5910744a12b6585dd0e8ae67d42270e93b80cc8c324327d6411dd20b20b80c2e70e9dd746194826451f66cdd (by decide +kernel))
    (branch 144
    (branch 110
    (replay 9 7 18 0x3328a505a3d43ef2973744704ac9a933260df51d11593326b46b5a904461d03e98b14857973332314db80c82c14f404454d582c62b2661ba221b66514beaaf856c615475cc665f55ac564b08a39157453b1a960e190ccc3a332ad8665470f9b3218ae88adbca93ae60efba2a395f0939c177c7055f56e290c53ca1997ccfa90ea2a28e62ba23ea463058f98a3c1607a144c5745730648ad61407a1457328e62c52a787cd05c621f30cca9e30e0b5cdd10693a256416d306578d25641a4ac93eaf866418b05ba2b9877e0b466ad95930dc11850c30ef986afb8314a3eee8f28619ab2e65add106a8c95cd59276f89189f521d20b6fcfa811582d5f7453b8641111d135603864865f58a40c357cb9ba210dabee8a76f8b2233224e744f2bba074477d9182d73794113276e890e93b77d4780e1915b1a7277018ada03565f115915f2b6584ac90193b74619062992276e889d862992acbe2778186ad947314584acbe22be2e6df9471bf088986efab6c8827662ba23eab08315d12b2f89df14877631105ada646191f13ba3ba7c6311730f8c3b01c32e8873e193e2ac874461b225662947d9b (by decide +kernel))
    (branch 100
    (replay 8 7 14 0xc549c584614cc8ccab25b460ce98ed5841f42bcc574437e60ced18ad4bbe8986a54718335628e2023155b77d275cc57c4fafe4623565cc1daad8a39bf396b983b4a10c12b59b80cfa8af89f15f27660c7d0f26285659b2766fcfa8e5bca6a43b462ba244c323a26a40f262ae6e98c284ed5f22466457c9dba22beb689dac260be27786aced1d133274c664355d1396d5a023a28a8405990d595b77561049dd335680ba2f987490108a94222a748584ef99956c744ccb56808ccb970cc061993b4664e97c44070c90cb5674c0fad5be27785183593b352578228f26280fad59da4320f982ddd0ed3bae895a142404454e93541f4c55cd4f (by decide +kernel))
    (branch 105
    (branch 167
    (replay 8 8 14 0x3b43b447c9f30411f1bf1ab326e8a0213e21ced57c3b4f89dd69c1013e5a70809f2e8a8e1da9d83be6655b2e67d6193ba080ba2f98808ef33319be2b59426a880ceeabe27620230a7795b5ac6a5470792b60f2a39865786acd38d4a8e35a6a55b2761de352a395b5ac228c23527745127cc521d20b8c422ae88965d13530686d9a937314ba620b2c27447d5a957c66480dd1352a383a66fce918457c7905fdab19956d5f1991d164d471a4d50ed1d11151a4d54ec6a4615b93eab5c320b6c17188664e88e88d55ce0b86482c82d6d20b744416b69d32c918a190a13a21735b4e99642845b4e95ae330e89a77046ad6116d3a62904788966418637e6db262dab593b3a60d774ad (by decide +kernel))
    (branch 143
    (replay 9 7 16 0x15f093ba2a3893b7e432d48a11730744ad8ad5b1992196a4e8a26564b7029abe644d4836d5f49c9f05cdbf352af8cc8dfba23a2c89a951c0f2332df9a92b437e6a55f28480c3a2448cc959284285916fc2bf0ca296a62b56caf0df89f564d4b0613e08f3a2568744ad2dc1a42beefb7e4fa4e0a119122644ba2142ac8ac88916d3a256b7e57849c8f1421d137e9393e113744285592dc74457d6d2be0366c5cc16118ae88768cc9d12314a4ad18a27d6d0e995a315a957c1127d5d10949b93ba7d5d1584d4a8ec98ac8efb52c1915857e0387c3726fe450b695925301c6305a3316115f744d48cc961231305b9101c66948e09617742841f49f355930a111227c4a5a931477cd4b06ad8744d4ae62e6fa8e98e8929127355bf0ed18a022af99f58fd198f2e89aaa3b261a96e466519b7e1d11f47d4793548cd2956d910c98c8a0b95c95e1f14d2c26463f744127416568c57448c4965dd1f53070c8315918a5df07461f1d12c277e2b4524a4ad18aadada22a1daad8744a12b6584c111231559076ada5840898652ca292b462ba2564744b08608c556c585596e451cb08b695b8c456e294a60366cc3 (by decide +kernel))
    (replay 9 7 16 0x28e57cd493e76813e939820cc99151c73cef97349ca1355010a39d357cb987687695e2be60c9f5b43b5a93a444c2e6b58809d33066181e4c356c6a5472bc2b6b58ad98615f2d660c9da2656c7d27cc50af8ccad66fc30adf95f745131df0ed5853b0afa26d4823d272761d330631d5f30c2266a55f30624ecd8939a95ac9d95e1731013a26fd9b1133526fce9a5260d272764fada11357c2be6fd2766c9d8e886fd7333661874513089ba2834fa9a930c9d99b77d476443223a29da8e1f33e2cc89490cb3266de53a2938df84060b865a904784796e37e4f8478808ee905c32e093e101794b75ad2727608f49c7d44eccdc06a383a680bca3a26e49499b80cb71273ea25945294918b7225249d9b80c9f1b90dfa0d8cd29644c30404dfbca9393b105c622770c87cd9b8a56d1274a24ee0304fabe37e252cd986c895e0ed8a5a977d5b2b457c226afb7e1bf49c37e8996e0ccabedf95ee58199352744ad2dc4fa26ad98308995a9dafe0fa3b41e45081f4a1354af0a10ad9f1284d521c15b3549483b43b52957c6a5476443b56128428489057da92c2508a395b306448a398312974c79314c3022479142768186ad93b3547d16b1863522b660d3b1f4c527c6fcd4856dbf4ec3a2b587447d4ecd50ad98349c5b444c93ba215e49d292196a56b2764f8e88462df9833a694ada0890d51e411314b36e88e99e54a55b0afab651cc183a27c60356d3b58457c09dc7ec9ba266d471cf10583dc52cd8e7c56efab6c884a65915f864586296a4c32b4ef (by decide +kernel))))
    (replay 8 8 15 0xa791347c808898f29913a5291130f2b227445ccadb32808e88e8b322195b45b5d166d1f19953c53ddd3e456c8c63332215b794332e8a26226ac8cca9e809aa0af0f26198a1e5382ee864c4a4e5c6658456c51dcb665e586482c73c6663d86d19be23061f39441ab5ccbfc171f90cc36cc86660b1993e71f8e79a786df11993e67c418ab6a52c8c1a19b2da8cc4ecb6b32586190dcb4e584356332b2f8c06332584df9f56a4ed9642daee99b1011dd53cf90e9322948cd95b3222b6322898f8ab22d664cd39f153d0135460c3549487930cc51912b21f2b08f2a030a6a0d4067d48f851ab63156d645293b629 (by decide +kernel)))))
    (branch 205
    (replay 8 9 16 0x22a22422ac895a434584c88c8ba26ea8e2b26fc794f89d11113a2efa8eb5a260b0c825099104a4a11df39e56986142af81e41e64139e08c48c4793b6030c10e89da3cc8269bbe47a4e80893913314263746411d12b2f887c487d31c8261c068687c59104ee038644e5f1482e88406e8c327c5591f10c3646293755b1271f144c9d83b47910e16e21ca10a12b26e8578a13240f260893843a2a508c89ba1f15650d30d5b07447912921d5b15f1151baa3860a410c11430f8dd2414355b30c57c24e8088699221a28514a52ad9596fe033bc3229389386fcaf1e5d1161182ac8c89591270f23e4acba26e85b42255b2c2568b6991129744ac9823323e2ac87d5cf20b452c9b222e63e287c82d0fc82ad915744a11590809da20256ba23e60c1744ed64479191105a72905148309f2e88e89f1452ac9ba618224c322637e3c82b43c84043cab72098660886894c82454a1127452564dd80d1f (by decide +kernel))
    (replay 9 9 18 0x1470ad18a3226a4793069386a5830dfa9a15ae89a951cc3199382744889a907455b77d270d4a8e3a2df84e4a121cef5ac062ba2664d4a023a4284629f2a381f301b4e0f9745bf36c3146fcfa95a3e2774df9f522a508628629427c8fa90cab67c4df982b5a9e0f9127744d49591f53226a4904f891136d4f69c5343e5d12b2df9831991dd37ef28e09f15647747c9bf744d4ad66e8ef877d5b3066a5270b598349c44450a8e778889f1185222e8880872e193ba7c56b222cc9a953cc95cc13e2027c46086093e1f53969c8609f2322405208f2f2ab6182df8c949c2c23e66fcfab827c55b1c13e28a583396ac9a90704375d149c704e89f1434d4ab63bd6b1c1129644325613322293eab08f988fbba7d5c13e22527d423e94b2637e2523e60d3eaad9cb6456d15b0a10a13ea47a4e434112c98c114222a7ca3e0f23042528a942324ef08f9f26eba20c11423751f20b56d590f91ba7d5a930c3240c97cd5b3a677a760f20f22d64549f3146fc36dd13326a4b08df915644ad0ada020f28683c87547c6290c9bf115115482f99f5744ad304182454644cca02e88ee88a4cca0223e7cba2f9944999436fa86093b7c4dd1910db3143747c86eba2808a69991d23226a4dd0a699936c744cc8d67ca3e07cba23a237487905152843140c51a5d13526e86e8f2888f88f8a0244482c37450be22227c6410dd745153254f056d013042b4f912090d18a60920942454888569f2a7849ce083046ec3a15a3764106eb22191285298a4c356c0a156cc30a12229d9de15b1422b5011da3221f2285d13742847789c9ba8a8744dd4454f21c5b4cc9a913b3e286830a585294ecef0666414048891553cc980d5f (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block361 : Impossible (0x1000000000000000000000000000004000000000040000000400000200000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f87ccf8799e4f33c9e678bcef2799e0f33c1e6783ccf0799e0f33c0) :=
  branch 231
    (replay 9 7 17 0x82cc18acafe4070c85fd59774432905d31f14329057f3bafc8d583e24862b3564ed7f6660d352af8e9882e193bab59835cc433289f11f544480cd69f54044043f2a796d6ae1b0866033ead6ac21d34a2ef87c528be610d18a88c831991988689d6339061f7e443ea78a2a4301880c585f90b0bf30cb270db724327d5018905f521b865e5119a1b8643be8cd0dc3322a417e5c11213ea252585b935a2517740628e9445b983641120c070c9e521914f47f2087050dc327756b7e593090901886cef1d288c82a2880e197047cce0a1b7e5bf5cc3eab6888a8a432948efa1b7745b42e71fa1b406a2b72c890fa3d24183487c87d7321f40720c32d4a8e23180c2da7955f1e55cdf506650d97382e31834416b9928c361d28890d91164457d0d8c8c7ae9bf209dabf05874e2b2038c4fab820a3abf1583ca7e55f2e6dfc6212114237e80ab65cc82cb9882ce9abf2cb0b06851d4f2265cc13b53dd3564c8c7b0dbe21df1f986c87c53e1b74c382fa8fabcb05ae63f228a49cb98fa97347c6fd1320d3f23f2834c953c705e527705879527093a023748fa8a266898648fca0d4454f276e9abf20887e4147a48306b52d384a298c51e3f905f5105905b3286e197943bb1887950db322424454586447e88c8306915922ba61df8ae6324187c74cb9840423d115ccbf90fada2dac896151c74c77e1948258428adc9f53ba8659124187d1f8fc47c9d874e512221d2445911270b0c3e8993b905a786df907cce9b320ed0ef3249091169e1b5b474c5fc3bc86ab6f98374484889deadc369d8227058938ef23e1de3755b1271de375213f30db4eacbe243e8f49060d10d8b9c7e74cb0bf24164af0d961906196a59b (by decide +kernel))
    (branch 211
    (branch 252
    (replay 8 7 14 0xdd14f32453c9d91e88fbba3bac8c064663be21ae59ad80d7f6ace9abe3be47ca79bf093c3e37f01afe20253dd3416b9844d05bbe4c62e71fb961112c31f9f187c904dfc3674d9b0834e5a4e2b641aa7877d5b49c77ce5a2641b0db7eaf88342b42dcc57452712729ee5ae610138301a1b0ee8e09a701a1b644775731010ad3e4888e91013546491f87491153c3a5dd5cdcb51cd488090d37e10d56c0c8c8274b7e4cc4cd731dd48a48301920c36ada4eef82229d8ada4eef83a5bf80c0e96fd2786cef0c8a4143646274506a1b1917752777c744eec068fb3622647c94821d1f2da19b51cafa261df1deada4e808b982c2748d538289abe2265cddf1131a94ec49d733367790699b47d3313b1157044046a8c972c2c2ee8eea0d9061b128911774446415cd4f74d93 (by decide +kernel))
    (branch 248
    (replay 8 8 16 0x664748c91151ba8886ea420a79d2e5872cd6a42acafe2bee981de9d8868ef53c3bc4355b4cc0609113bca7b971983a46ea9e2b61da32488a7677840464a9e868b5a3f01880a2686dbf6640909927797f51456d2710d1d217f1dee5a022fe3bcc95641d293982b9c164163a70d874d0120b10121aaf844e3f1ab3bcd34e4093a02449aa3b57f2223a5cb64474c82c3bc24eb98e99df1fa66e582e6644ad9bf49dab86c19924244464ada49dbf10d1ba3a477a762be2fea395b10d23edfc16416b58df91f8a6031d30768dd48505893c530185fcad886b7f05816a8091e3bc62a4214231444c7797f3a62972c74c20b5ce3f72d335659b (by decide +kernel))
    (branch 288
    (replay 8 9 17 0xaf97341a44c456dc9c119307c8873b477b967047040d621d5f72d017452715f2e68343a616a21c27cc557d29060a0207d304c51ba88821c34d13404889296450688c4e91c13e46e894ba23245fce9853c8f42b4609b6b68dd7444628f8cca9e4cc870ccc1a1997446648772d274055f795ab083477e317941de44d01011221c47a4ef2a263bced1912226eba2d580e8bbe37513795ab057ca144c44cad101416938809290ed252608c93bc6e8348609421e46498aad844d01113222628e91baa2ad62da0d58769128985b5ab21cb51130db1a6949151da508809291da1da226949a6608dd744112252509da3754547d9b105ae657c416b98c92bead876857e0b28482c8895f314584e91bacd86495f1d2375450888f2ac2645ab088b5674afe1d35843e59106498a88a9e2be66cb58dd2528fbbb018e58f2b828fdf5 (by decide +kernel))
    (replay 9 9 20 0x23d39629e49d73021acdb221730ccb5672d4f22b1f85cd3319953e3d74dd10ccba6e0a3105cdd3744e085fd296444046291e9d237418ae89591ba7783542b4f91da375d147d9b8a6032513366446460b0808ac880cb30eba235a4a629129645d383470429eb995f74df50ccc6237224e72d9b0dcb2628a564564e92dc565275cc396e88af89dafe252938ef92747c4e4e58d51d235672cf953d911cb1cb5cdc196444c12cb827c8dd18a251514665d12843151151c1ab515473a5730df8df9a6a3889abec881424441a6568dd645276ac24e5adab0769616ad453a59b0b09113223a5ab1ab1d299afe06ac89704f918a1ab3e4a105ac6d942cc8ccac26e851d732da0bfb72d5ac22dae09d21153a45ccdd4441aa57cf914717318a4f9d2147744889ba27248451c6e49f3a435451ce921cd36454f0dc8944dd664bfb561422da748cc89c959704dd5ac5b4e88748dd514b0b368fc070e8e8857ca7c1615f82ca1664888564a115f1995b4bf833290c06242b6b367ca3e0c5444bf9d220b26656905905b3657c47f05afe768cd97f2be62882c82ddf51caf97f3a416a416638629a67c86a8c52660f980e591288a3cb3019a674a9e3321d23e457c948b9ad71fcb232622649cf91d2cda3ec8c1a2424447491eac22e672dc18a5dd (by decide +kernel)))))
    (branch 163
    (branch 239
    (replay 9 8 16 0x1199199d3406bfa1f57ccd8b58b585ac3e478cd96b19b87c9f16e21d7349df919b08094d101034d4f80cfc9aa7c847ddd37e6eabe1293967c8888b70b5bba72c1f2568c52313b5b9485855cc10e95c744638354870d31da509214aeada3e37603048495d012224a4d31d2142404948e921e0309d92b90f019bac88808e90c72848680c747c2d46985527d013e46eba20553e59106989f7443e59119177430c644e9794fc8dd4843a27e5011011d2375210f9644875cd9b49e0b0dca4e1f5374808b6a3e3bc10127d484c749d5b074e1f49d73664c1849dd137ebf853e033ea04a52782cf937eb982ddbf56c49cb98154f910196a7d55f37f209018cca296fcfa9ba1292846fd289f547a74911111375dd049e0d3f2df8fca0d774fa8df95a1131f42023eab65b9a6b5822a948f930cdfafec89a906e8446413f2b996d114c06c887e6452759047765156c90518920a316e482d1495b19147ddd95c8a4836416a52766df3 (by decide +kernel))
    (branch 261
    (replay 8 7 15 0x484889c1203644226568324db404324ef7443a48fd22a41404112a2b22219915c17e44448087d5017440d54855b203436a7b8210d8cce0a3f08a8dd434e0c0623e28aa7c36c8b5623e3ea7e54f16d27615e28d4f16d7047c42b614f2269090136cb5a3f2885ae75706030649864ec2db01a3e1930af5fce921a4446e847c77901192376035ad4f2271fceeccabe222121224c8a8a1de44c6e8fa8fa9baa2a1a0f8b3211e374508ad7463f07cdd13ba7c4c89f949e1b0809296142025aa1a37466416ae8a52b687d47d599404614e9122a41664dd5160347d9b (by decide +kernel))
    (replay 9 10 18 0x2024447442847c480b0aa2a420e951519b221855143e41ba80a8ac8b8207791f4848882d6a2a42444dd202af90fb36cc82d71eb2215f2d64ed0f9ad1b94524449da41706030cc8ccca27055b1011ba53d73145452c8c36c9bf214f0ef0b54046e8638dd3ea8fb221de3741125aa025144448088fa4221a4060d6655b1292022426451f077b82229704fc9994047e5110ad1ba21b7e415a638b5835990ed1f52b46e9115159153c452e0828a7cb8240488c827e415a3326e9453e464893915a8a28afc999404101142638c915a2023b4568c92dd4506e8ef20263b32908778dd4465156d931d10f928ac8856d1eb229488883a480b960dd19290911202adbe2120a0319880872d1328428cc908691324244889a025aca306b32bfabe1211ab404888898f91ab4049091151436c64a1adc85fdd14a41393b46e8768ad1ba3550111f3e488a9e1f2b6906840488ca2202446336e494a8ac889050138228ac8bf241a41b20b52b989c91124223e434779011bacc8ccbf21913b453447a022e62227d444b221998c57f3a4404405912b4462cc9baa287685ae033748888fd134042021f2568889ba89afe24224e809113bc40411e809da142202449aa0d48ed5fd212b4644d49ba8f89c9212024442b48084848091e6e8d49d2bf850886d01b7253501101089644bf9d22fe323189dd3751f51486c28ab996d8fc2b6032fe0e92db01890477c065fcad645298a46647683f27c506b32449d2199063744744791111d4c7374111252bf9d21122fe3b45aba218e1da4a4d31292d55b03b5d122421c0ea4495e86d5b665011d13f21211a5992226e91e1127e444486cfc992202444756641d27e4d3192949df1e84054521a6a43f2905a93761f66df3 (by decide +kernel))))
    (replay 8 11 14 0x1933a612110d744242768e8a024a5f93e6bf82023e61d645d31d110d23ec88ee834c6e98ae88375d16a40d6808809a93141aae083e83e8f2628dd21aad8314f90c51bae89dd47d915ae0b6ad5f0645d3015ae89f2c8c1615a3a486bf2d581cb7043e59107cb2306843bf20af98a37591745ab0704c89d2375ab7760b5ad732314522314048c5212296455f118afeac8b98808c556c6e90d322b589485cce98dc99956cd4c1b208e993317341a8a55b1911218a51f775f3056cd499147d5f0b6ba2645730c8ae72086e4c8a662523e46eab61b948494844862a414a59147ddd82d9b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block394 : Impossible (0x1000000000000000000000000000004000000000040000000400800000000200000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ecf0799e4f33c9e678beef2799e0f33c1e6783ccf0799e0f33c0) :=
  branch 219
    (branch 72
    (replay 9 7 20 0x25289abe173535a91732291d134e6eb52ac837476ae6332584584535914a47d4c39111992226e8899dae8b2611387da951c2033ea6dae6332332586190df9f5405b908a5189f55ccdb1bf13951ced74593120ba21618a5f5432d48898768b99a93a5912dc16e1b6d3ba27d44526db7e86a9e22633230e49c57ce88405276fe2b4e4ed1391016fc49dd12dc229332e88628744ed27c6ab723223b44f9b922b43234e5686e8dc95ae89b60d5745996fd01080cdb744fa880915b82dfa1a1209992b5d1056a72202e89da5ba9e1028354a79b66fe291bf16f20abe3bdd13327744667d449de521f15f90482c93c6241a82d0f8899273cb1986a96120d6660379c86d19a9adf8cc918862ca215b20ba20b724ef394d6fe2b40487c15f44d01c8237f18ba23ca98d0da037d41e58c605080abe089a02afba3209f58ac7c444c49dbf404c8c1a86b72618dfa220769b633261a0237441a17369e314043b4ef1993ce61982ac861876b7e8c46e415f6e633119a4edfbca32306849dbf80c6fcc390da630a118b199131272dd917443cac98af9f5664b08dc8dfbca19343f0da3321a28e76ba27d5068c5644c3905290b0c528645843b4534c33146ec824a488b52ad983010cb2315b7eb99d2444374888ed7441b93ead4874ab23a25660d434315110b09a99052979d3b (by decide +kernel))
    (branch 144
    (replay 9 9 16 0x226af85ccdb61c5cc30a6fd137440768dd744db44d870b0b72226e8b26226d4a8e1012b26a8664948808c56e62b0ad1993a26a5470a11993a26a49495a5b8ac8284690f2dc9a91bf05537e1276fd5f32319a524fa267682521e4ac9da6a8cc9593747cc746030e8a52665bf1b9252c395a3a2372808e888cdd14a46fc57ca16e4ed0769aa374142b996eacc562c21ba1da62c56d495ead8202cc9611136a41dae89a951c77441b0d90686ec0b15b52d385ccc11d135207b405733742c2665011851dab995adf9b62c251c1dae89dd37211357cdcb5230a6646eb7e0568cc9badfa0240a47efa8748c5835a969cdb27c1da199404ad56c2023a5915cc15f37e0aa4fa02e886d81562927ccc8e91bf6460d034c620d22844fba2a3b266a8b9861603326128c56cc959352080c56cc9a95cca13b4332b990cb52748cc8cc8665015ccc8ba2199405591d1173865a93743527443526da02b98e890cb526e8cc918b721b98c46e4ed74448adc880b330686e502c56865a956cad2dd4f17317361c57c1d15ccd51153b4628226af8b98b996ea78fa60b721aa315296445cc5843b462b22dc929113173314744dd57da91a937e2c2664d48d48ef7455f14f13e585dd1012c21991da3155f5b43b462889644d4a520c13eae883b477ba2b08584e88fac88b0b523a237e8c50118a3a2584c122b4160a10f23a4d518b0db222025843b4628dfc1ac88202dfc62964c18cd4f6e5931d12b26643a2564d52c22b277abe41a948df9873262334a4cc9613527683e8768768f21d137f188fa8098212940487c8c4f2a02c38cc8609f5584795290551011a4259796312314a4612594629147935593352568ac8d48f262b72ad9862520f89f52dc8ac9f3b4664dd0ad9f5664c35642c277c88a3f457028fac520ad98a375df865a960c128b326a4615d12dcad01f46e862a725088930c1a96e4e895f30cad0d51ba4449f3bd3b (by decide +kernel))
    (replay 9 7 17 0x11301156454d5ccd485843b46eb22e89a964d472be6184546acd49bf53501080b321bf405593526e86acf8b4e6fc64dc13326a4e90ed1ba1f569cdf9d2c885cdbf0db036d99404664e90b9a3340427ce96460d173565a73054f199199564d4b060578afb7e6a8d485cddf6fc9f1733225b81d31d357dd153c6e4c395f6fcd495a6d8564d49b650887cefa8e57c77d4d193284c34e480c9387d4f29d3352568c894261a523a244c37e76ab21397441dae8857d016642be80b230686d8ed0ed1d1374b75654f01dee8882d015b55f6e4c1824e4355f7452903bdd157cc1ab261982ad8564d4991222b986086fd0f97f2b5d13b41ec44450857d0fba2564c130cef4ec2b249d5b027d5f49c5cd59304352948a68dd6fcaf844c404b0864e415b52957cac98216d352af8cc96107916d0f2449aadf86a9199996fca11d10a16fcaca1a1e516d284629a9905018df961406112285918cd29222093a025855f0f2961407208df96110180e334a4ac982ad986036db9405bf1730dd0375d11d18c4db4059357c462ad8ed0d53a623131c6a8564e8856c1a7d4d48f21549f5cc404df9f5284db69c5cc1126db2634e6fd5b15f0db69cc50c53b4744d39bac88808ed13e2027448696130c2025861935440440489c165cdbf0db036d393b418e768ea0ed4e49f0ed0ed1d44fb22173173664db13e13ec89d3068b9ab2d3982a7821f41a8c5bf3ea869292848883a87b03d8b09292b287cc33a4a31592dc3a43a94f27cc14ede7 (by decide +kernel))))
    (branch 243
    (branch 157
    (replay 7 7 14 0x2196643b462b721dae88768d57e5473522fe6a4b713e908d3835464c9f614639a96fd390dfbca356142315875650682dced744120c3ee8a0d30469ce95fc564836416a50d0744a39de27276ac2482d48905a961d290df9862524f864c9f0c55fc315a93a511 (by decide +kernel))
    (branch 201
    (branch 163
    (replay 9 8 18 0xf284f8ef744745912512becc9a91ad332241745a91a935aa68514d683b59186c2259956db930c5347d5069990d69c131c6a8c521b11e3ea628628d574c917454f10f9ad905a91bf06e8ad11257ba23a2d69a9128b4e6b599119a032e6664ad10dae60795ce032dc53428879315b9514db4041422e706a31664fc9a90ed07d4044046936c18a8082d4dc9a944ced27c06fc23c5089f8ae51664b08c89b97448a515b52899da5b8452e88f21e53a2808d26a880844c4f9ba229112adb5ae88ee901664b09912296a40ad2034368fc7d633744791992c2509da315b930d21061b721aa25127c09136db9405992c219919930db902893e30c6abf210136c86da78359153c80c36d990a6a02664d6c32202585f904789f18a9081f462ae608935a27cad18aa7a0218a1f95cd0111261b720768f220d3b4911123ea86c7d18a4163f22263343661b72c8a8a3e686da93a40768c533246644dd136d7340427ccc90d876c66e887446b6193f26646e4cc9f98cd452bc665270e88f9b7e6b6292198ce0324121b6b4c356c3b46b4c35842414326fc44dd13b49114d10121b1278fc44e333b5d130c23f37e1bf616191eced0768c54323c87683b9b64882a89f224d5076a023a4b70a69221e4748c50ea0f618c3a81ec553548930d456443e686e416a52919935a3a4949a915b30d11 (by decide +kernel))
    (replay 9 10 18 0x9397f352d6836d452fe2fe10156da96b4b704055b49c8984a290ab6d69a927c1391aa6da02444203405454a4d48484db44d870836313a66b5011da0484cc9b680b7237224f745c10db6b5d33547440d53b418e9c92136db92414a236ce8b321b64828a5d36b5013524fa9e2026b414512144cb0ba68097f6e474c44e2b1b9077c52e88d69d19061b6a420b3a61d318a6dba2b9a025841ab514488c54041d489644664fca416a5291f53a26b42d44f920b52664127304c71aa0ef94520935c3e4d71991990ea4180e4f514225996e436c6084496a40686cb08f2d6a020e9b5a3a240719961332dca022028a4d548420b6e5013a6044c8280b5a3327e520b5294ab6618279110374c329e809b61912dc404226778809b7158a29110445c186426b515b98c46e641406030d52223b422948301a1b57d018343be86d01a1a44486ccc92921b08980db9404c356c57c2b6618efa1b3226660d1b936d0153e0b12722647e44505a030db8cc80c44c8091133319ab661afedf86e5213325cce990186dba21da405990d51da0d5127a312bc8c60320361cdb51493a021dd354768c51018c5216e43ea834834d5644ee90d90d99980e3110da0320a521012bc1f449d0127c5ba22252e9ab6077603704e88749918347448a5b91b93230689060d6650136c664fca0d74d4f07e62b10183449e80c523a320920a524455b6a5a7 (by decide +kernel)))
    (replay 8 8 15 0x5cd912fe564b704a5593bc2bced22209f15e80857a223b5471452b2079112c89593b4b721b06e65177e1f4160ed1dea39998cc8c519880c8243621ad6b0f01901afe61ab628a564a7851d8744c8acf28779478cc226c3be628a56488920a020891da43480c622fe41ad3c521424064108890d2024a60b34e186acc9ec3c06ad8615290d50ea4a4374c2a02a38f9afeb99b632240428e8cd990865cf09f18719b328089c9291f30c38cd016455b15b5fd271131f520d905731a74821d387cd38d6c52ac8af97386451caf8b9c32889ba3f23330c843ec3bbe383278405d34c686c8360369e290e99f345621b69d0fba235a57e0d21f49d019047e4316414a44a51156da9 (by decide +kernel))))
    (branch 195
    (replay 9 9 16 0x3546e8ed1d33e6acab644c3be3bf05901b5aad9861f356c43ef98d39cf86d733a62c210cb56182dca02a28f98f9a02e89059ad566030ac9ba1291016e5452b47cdd144cdb17f13e3bc27cdb17f28e27c7443552110d584434224d512258460ab2444644e9a52778c18d69df30d0156d27030705c324326e5e558449d4d0d3ab649c18615a6db5689ba20ef2023a49f17f30c2c24f9820c1744db565151e5101514222b6886c1a34e6fc86a0d244fc86fc6187cce99b630d016e40c527c7d0c530d11515910c31b60c310d0c1226809b701877ba66b415f36e0b087514a026dba6ef836c77abe0df8c56e4db0dd18a88a8ef9a72e89069f535a77444cd698386440436d13744584e886286da021aa39e404db2b44049f515b90584e8a8e7681a54735488834a02fc8b0880a8a64457cd6ba2222fc8b08ed19110fbca7e5613a41616fde51f3744fca02dc98690880ce9a025847d43a6d3c1ac882026160b77c1deafbe60c32314823eaaf9b680c0623f7cc1bf56df32c21613b58580d471bf0225917ccef74dd14a5930fa9df3a30f8e79d38ac1df3b5d183429a6e4c1a424443bedc8efb06b0877e1f10122229adfc16e885360b39e94c3238229a60c6b4d3890b06c9bbf148a6864cc1bbf0fc822222c24a4efa42fc88a84544555b87c744406415347e4536414a5471451f55852092916148248294ab622a56d1160df36a46a480c305f35642fedc9bf1df08f6fc7cd7f35ae8a720a1122c8a521ab35af89c10fab4e6fc3266fe0b43643e6fdf3835910a7bf2455472031112b22722b5ad7cd7f10d252445a93a53b (by decide +kernel))
    (branch 163
    (replay 9 9 17 0x3a27d5ab04a6334047e5151296146ae0b6fc074cb740430d1156c2034861f5cd2713b4662766a61f43a8a84561dae893b37ec8a4f05bbe22630a375450dca024554f0939157459110f9155cdbf3522224553b08099149c744ee991372a7888a760dc93b3bc93a4220b4e493a021da24e80a5224e88b7e6a55b30623122ab995b0e90644fcba276a429d86a4c34457f7cc7944e50109dbf288886dbf1bf8ac9db223f2d484367cd5b21b5cd451f933260d0c87d50c9da185466d599130674b72a78768e91ba4547d4fcb229d902a2b41a26b5cd01c32d4a42e787d4db1f57e413e1993a2584ed186354ef484219372a2a423ba372f2ac2748dc8f9bca1f36e4ccba20dd242a783a2794faabee08e8b321214367d45cdf32b5b9514db40437474a220ed82c454768a6a0224214d14d14d5148930d0120d028448c1a4eced112a29d2dc9117cd91076ac224e1732b6f9a8a3e6f2a021013547cced645290dc9da245664a6a0222669c82db929a48a5853b3a416a44c9385aae6808808ed5852904a55b30c9da22fcb7e1013224a4889a97cc432f2894a196447e4835189f9432a2a020e97e51186c86448a432446517e61b1dd7cd2173d93 (by decide +kernel))
    (replay 8 9 16 0x82cbf9d307e521864ef880ba6c98ef9ab10174da919335273cbfa761293328c46660d111202fcb5a3330cb0603a5df2223b53b5cc352564db0a10ad3a53b45429edf89498349c1e577c111202202e8ab66d877a7701abe5cd3904ec44545089565ad80d7f1d12265644054f0745392b277a76e9b5618353c60d270b720d1ad5651574c53cc89730f2877ba7158ee90dbe21f15663180c16d96603456fa8cc9d310dc620ef35476be29085b8b993e88c1aada722e63ca3a6fab229d8fca4141ad4b9e3a20939da1d119133306bbe15e3be93bf280ab61de322584ed4edbf1613820ccc1adf87d4484cc991835bf36d011bf3ba74a9e0e89aa7788984fa4e80874474506bf21216e47d5c11217e418ae89213327e57336d0153dd320d0ed22302877dd1905a964da7 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block413 : Impossible (0x1000000000000000000000000000004000000000040000000400800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf0799e4f33c9e678beef279be0f33c1e6783ccf0799e0f33c0) :=
  branch 110
    (branch 219
    (replay 8 8 16 0x332744d49590e890dbea6a46a4acb7e63a8a6d8a28865452b26a57307c893b32564d49b689abe28a3ba7c4faab26a5830ee88a4c76fd732b2452865a93a21f2745914ec0c89992bcd4a423a20fa8faabecc9a92bd2108c4afb32e88ccbea7746fc6fcee9cf2de192196a5455ccdb0b9ba26a418e244f96453b53c644e89593525146a4c8a76352c184cf0dbca20b864fab2235a242ee9f53cacc844d99514ac8665212454b28a5f56a431cac9a9226242454ef121121644f97455f30c02229dc7f14beac890cb523eaac8d48faab2a285195f11311fa1f484af12124e51915ae66d8404484f9226af9860c73e53b745870b9a8a49c16d2bd2105bc32a2a260c7122f8ab24328a5910184af1227c9591598a5d10909115b4a29590b99f52228a56d2765159130d9b (by decide +kernel))
    (branch 205
    (replay 9 9 18 0x2da0c998ead9864ec5b53304498e89c522e6202444c31d144c2bc245462b6b2661a422262bd1508898644c57cb717318e18e48b4e99850818464cdf912404888b99f51dd3ca23177c87de7744fcab65098e6189083e6b695a2425091131cdb0db0892222da3a4691011d4c33042023e4889bf30c744889b648a4e24e4e434e939d2405456645cc2bc49cb50db744154c744c13944c9396a2261b63bd271270af18e89831d1379e195ac7489381552127231d133e4871d10ef18e3e4226638c127c5bbce69d331334ec4841930eaee9f5664c7222082cc751ddf0af1bf49df374477c8a92122264df9044d994047e43a27e455484998482b69f91543c8b9a722723a98e7c91179cc30899da24e64cd51de3a41de31c4fbce1da3bda74cc11324ecca026193b0a68b995b774fab323cefc85ccf28794c321c8647527663a72093ba2638f29f969c7e53b4ccf9244a28df8ef8efb2657836cc995ed384056d79c22630de70c3444c711134e74849dd11d2489458a59101731a527266f3c324063be7cd019bf49e31089b567cc49c76893ad6f39871f341624e5cc74e1f0dfa4eb58939ad5fde730e618f9a0b30e1275ac49c9d96ef39029e720b105ae6f3c627e5a74cdd10a1101246290638639429c89393b1272dc1a43324e4c7224c30690db0898aa27656cbfbe660cb704e5e7154c3224af48418e5086393e30e332f398620213b22450a7257849c9dbce5b85086393e35a5b8d695ed3a661b618e9c89398609393b79cc3ba269d33245f10508af7c434e99877b0ee8a2aac89c9451734848a88a93386c45448a2248afc85a99105fde74cc2e64ce054848a9117447e4404b712732274a8b0c8f9848a2218e24e619932662662b2618b77cd458a42023e5d1905a9 (by decide +kernel))
    (branch 195
    (replay 8 8 19 0x7d440714b5a0814c74067cbba7d5a7120bea0b985a89d98e898b99132450db4e7cbbaf294510d9dd7e47e6191dd3ea3f27d5a71227cb22452099abee986da264ec2760b99d34066dc528998eb5b822d62d6578a315f0af49eb5c521132b48ac3ef986a91134e19336d131f35acef1131ded682426193318e28d5f0639de0b9874e2944dc14e4147266578a382d019d315a939b6d389ca763e644cb6b5a18e2da80c77c31e1f057ab618f0fbe615e31c31e1f80c44c5ce1f1132da8ce4f79c2bdd37062909c831c69485df0c774c31e031390b68c290bcf0cad60db0b99d336da71059d340663a269c8c8a760c78a56b244f974436c4169c889a8a27687cc1bea775c10454ef57cb593b74422b4066d877d0186dba6939153bdd169c304808f8889a032fe3bdd14e48ab5aac88a860d457d4404c1c32203482ef87cbe634e7791123f7d431d15745a9 (by decide +kernel))
    (branch 212
    (replay 6 8 11 0x79c49c64c1b6b99d379c88abe2221e757c1f2af945222d3b2714a4174434e77c69df991477c28a445df69e290b9c7e332332b9c8af3bea24180d058efa8e37e64cc1a8a12728a9055f73c74c202e891164c6657379e19 (by decide +kernel))
    (replay 9 8 17 0x10d8fa9aad389dbca432775450c52220893543a6ee98e4886b4c7074e2979c515472bd011113bdd11a756456445513048480b26ad9861d13ce8084054f51c31c18edf8e89596b4744ac94f69d334e451cac886d0cb9e89a2a2fe087df32bc51a42a3a4e6d8579331d144c9389390c9f579424244d931df0db3bef9a4ee8a8e063a9f0591314f24e44c49c4e493ba261c66063863a9e9cba256431c18e80ba2202acc330187cc31e031469381426389115ea790112144c482e8a193eaf2b26a3bceb5b323ba482fa893bca1e7774fa905a1b0d59e76fe3120b7d5e569c40a4070c9b6266d3a8a28e49c122202579b612222277c160a295e18e9d9b6e9b4ee88c19bf0d69d13bc454db1f11ad8c5cf1dd0ef745e769d590c3087cc9a42455476b43a68652760c31c3a2564ef4cda71dd12751c7d460e193bae78ee85660b8c43cb05bea3a627222699c16e8b4e3be483059f53baf3ad632614587c8a8d6a313eae7840a3ea80890bf2a7880a8ae9b26d3888901028e578889470fca29053916b222ee8242e8902a413eae9b26d3bce6db32b984160c736d4786c2661e74e4ef74453d110c70891d11e52704496a19951cc753c82ce89227cb56af851ddf11112718e244f97cc3e5d34ec1dd5cdd11271f207d54f31c8ac16cc80cc98e45248a4e455ab74417331dab864ee9f577c77486cefc32e7a8e14731cb990cbca1274042bc18edf863a9eafa7212714f24e63abe7cba2775e75ac1932e66da023be3262e641689b570d8b99149dee98a78c994f5cc36d132294cc29eb986d8b744d6b79d391d13ea3ea2e64edf93a511093ba211324e82d7320556c5cc63a7617382d4f1e586ddd1132e61138c493ad62261b6b9a9ef3920bea242fc8a7a663f2276b982e663bba7d5391e529e7e533244f969d91 (by decide +kernel))))))
    (branch 90
    (branch 119
    (replay 8 9 16 0xa2bce46680dcf36da718e20336c794fa86dc06d584165fcd498621a6a4db105a2956435a86e296a59b4cc19935a6a4f94cd3b79d5f2032763e67e57314d1214edcf0af16d35257ca369c29a618d49bf28e6d844c579a936c4842036e41ad990f90f96b56d352638225011aa90ab661abe15e2da6a480d5f15f15f225210b69a957c5b4d4a9a99986cd81f96e486df53a26a4225ad31d610b71aa27d212221d13326a5210485b937efc9d158488ae69dbcec984f8c18b68b6a725656b21c2033eadf9a95ac0cdc16ef901b5a6a55b57c3a2d69a95345ac514d48ad8897443552157c485831451f33be445a95359330c28a9081d4434893525784355928d3936d8714704854777d6b1cf60c3be73c2b23e27e4e8a8e6ab4eb58fc9a960ca31df1d16a473dad4ed27 (by decide +kernel))
    (branch 109
    (branch 147
    (replay 8 8 15 0x2c22b2cd89f1c15fcc886a961028eb697f7044cc6ab22449610d38d62243ea359e51ab3e63265fde71e714d9052cba706b22949d21c12c2448e0922122c8a1a0912265b5d117f120922c5263ada4843ab823ba1ab77605028d5b774dcbe624139e44bea1836ade51a7112fc8ef874e295b477ce99f361c40a3a67cd875b4bfb56e8ac25685b89482b56160c8713e13e6185b4acb4e2523e6b0b5a5198a7c856486be23261aa1aa51462ab7018c98a2a42a3864de70acb5af9afee08326619331e78349106ab265fc1e537e3e48716e48b36898c502264390d244f907509107959b37ef9a26438b74a4a10c50531291acf927c51b227683071f9e786c77c43488c063230dc1a1292c27c911864336d5901b9e0c891335a7498382c434a374cfc822322c361d2445d3226f3c3e905a9 (by decide +kernel))
    (replay 9 9 18 0x44c3a51135229e6a43145fce935288bce18a3a418efc9452b4d486653b113276252dfae618a2e67482e728ada514ad66c66c94b52f38c881dcbf95a1d233256ae69d9a91bf1a9332f38eea1973d1351d210868d486a44359177cd6c1a21a5fe0369d330bf91166c5fc88b523a635301b4e19124443640a436eeb4ecc8b08896b42333a6f3c52e0ada41ad483eae0a9e4066fc5fcc8bea2fed6a8a122e89a943488b266383a4b6b7e77c226ef88990d80dab0515c12fe0893a51331df31331f1222905dd086be24460d2412594830fbea19386e1973c1c1352568ed0bf9aa4a4e9089434af0ad1124a48889da1a5182449d95a314768e097f43444cbf9d23ba834905f51208eec52e08c57442ff158bfc0699b4e4567c43a289c323a3018b690dc1a18a5b476ba3208744f98a59b0b68b6a41452e095a3b47c4e0991434326515132da5fcac8c9c3217f64486527b831488650db220ed3eab6b83209d2df9110bf91138314b5263bceb9a7203a256a26b09f21d3406b09d26a428c0b08ee449f25685b4bf9a93a41f4c527d211592da0b9b82d38225a735a44dd10b9ac27047442e690ac244ada452d495a10d7047944ee0d644d4869c64dd1352e095a488488c53b4704c98432834911c111257b261f26fd3364415eb68bfab253dd3062b825fe0307cc52d484ecacad673c2da564a2b570f89d9452b2df85b62b0c715e73e1b4065fda720d3ea73da95cc87c8661b16b14787dab1df4529047cd0d98edf82bd932fed39a944ce94e587 (by decide +kernel)))
    (replay 7 8 11 0xb69bf14704fad64828a59b79ce79bf4a4c1a021c13229c92722424ea39bf30e2726a5cf1273ba3324a56b1993529dbce3ba2521994848951cd48df919a1b73c73cdf9e74a4eeb363be182224d4bce1df1df436fcb22112b09116fd3b64c6a4372705e739e77c66ca3bf26a593534e9 (by decide +kernel))))
    (replay 9 10 17 0x354adb0e226db8744908ef9f31df82d5961cdb86a9b712161d134542728086a4c193940414c664d486a52949c553e4ad0dc8b69f266444da949ced36c1aa998080b325690d4e5330ad0c52521f50d07516e16d664c88dc99932269d7f21c1913327c9594cc242664ad44c9f3b52736c4a4868f9afe19177c86b361f256c8697f12926620290b26202435391930ada7264c4f3bd871330f933256c3b5912fe25286a4e2da5149483a9016642b43e875252778f28cca31483069294353979c21ac88c890d51413e3327c876b22938ef485b730cc11210ad6dc314568c89da1d15fd0d49c3145690d4e44842b2619136dc3542661f574cf9a035ad875653915936e8a9de5185fcac9a95342b65fcc88bfa664882e664491332f29592da9c8750bf8e0ada2763369396d2fe17353db766449da948424424599105b8207accada6a53914f14f3065ad270913529c8cd9a94cc4167ccdbada744d488a358999391d4ad1331331a46dc79599352c198a7c8628835df6a479d991bf1c10c1a8adc9a92594a2cc986908c187c9931935ccc184487d664c36dc4067d56d2b20fabca8354f0c3382b6b261df66cd3a661b71b77cc64c4454f79e0d0a2b7224179d9b80c79c80dcf1e739ed39b77d5731596fc18a70629482d4879d4f0a2b726fc96520bea6186fde74cc4b29060d1cf864faae6cca728086a866cd4bbe276332cdbce1aa9087cd4516d0905936fd3b06b0cca529d959352cdbce1f310d5659b352c3a72242056a427ca76db85845add161cdb856c80d6b61d59454c33bcc7 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block437 : Impossible (0x1000000000000000000000000000004000000000040000000400000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf0799e4f33e9e6f8beef2799e0f33c1e6783ccf0799e0f33c0) :=
  branch 136
    (replay 8 7 19 0xea1f457c2458709151c28c6384f8fa908325d10a1515b70b5122d48122a38c75cc0f621ce8ad61221463a87d69d8709166c245a94e4c504a4252e78dc9293a2dbad610e30c62b963261aa3246d86993f018704fcbeb0d9f169d5b077cd372c51c4fad628e2d64fa521df2d64386287d27c4a4db69dab04f84f8ea24464ab634e5ac648d38698a35add14046e47d5a73f27452974c1d46481ac7e47d5ac0fa3255b30d016fc404a78f99f95858309495b34e60cc51ba07d34c4899215b4047cd832d5a961c37456cc198a1d430ae88dd0dd18a1f94344a4c51bae8ab64883066198a24456cb52192b660cdd6a59b07b13e16b30628e4a4d492262860cdd1d4a309f09f6a4438a32d428e146ad9832843364898a3743966a55b06eb52c196a1e4c30e7ab674c32461a8e28ee58518b58ad9464fb4e4a439669cc196b314374b56a47d5cd2716b0f21d4d48d48fa3f213e66da937515 (by decide +kernel))
    (branch 185
    (branch 147
    (branch 61
    (replay 9 8 17 0x644c53e4748ef88a92115ad5b7215a3a430c3a8e78f239e4898a9483a4448998a3314f972d4708914618a3049f122c183e5a70c99ab09f1a73f20c56add164d0182ca3bbe3723070c99373c4a45643e5991593ca94a421ab31486ba2dbad6182326224ac9d21213e4618791011823a8948b5a024898a18616b745472b4186e89594359b1ab39669c744949a721acd8a28e7a52b58a7b062d64341223ba52518245291f35ac7ccf3b064f85152116186486520a52202186cd8949015add12b5a9090ba2048b827c9a95acc19ba3e23e2868f89d215a03ab72f2959133744f8a1a3156110d0c12b46647d0e90fa4fa022420a2a414a4d318e568f998308695e9052927cfcb52649029d11d21aa372664d49dae586a8cc9b93a26a4ed4a448436e86da7332436a290e2443e494b52c1873da966c28a2286a8fa1cf3becc8d4a8a1013226a4ed4a48718712928eef9b70ed21dd15ac1df34ead9291a73bea38355472196e5cf08655b1477d5c107d664f886eba2db9a95ac7d46e4acb6e664d4b0637274473da92b212128eef8ad9f16dc66494b9eb5b368987e4cc9d1354332336c89d135276a5228e43451cd4a5260d6b28c77c4a48ab560e89b96ac6e54777c664efb9e0fa2b6e5b6eb58cc8f98adbce7d5a960c02f77db90ad9476e4c18278eacc8d48ef95b645291d13525650d66cc31210ef9293b48710d1f40fa375212bc5845accd983434910450fa0fa808c19611d4c1324a1 (by decide +kernel))
    (replay 8 10 15 0x3548772c23ce78e7a52cd8fc869d87304d4b061423522bc6a47d27c39edc9d10e7b726a8809921df39ec8a526a4875ac0b53e41a73066b4b53e4949aa06ddb956c202e8a8e6a8ef9cf2026a5295ac870f918a6e434e7c9a92d4948d4b060c577c868155df2d43a28083a9f26a47e4245df51c20b744acbbe999f10488753e5d369c6a58302bddf0f974c489cf644d4a52b593e5184844049099210d73cef96a25251b723ce35ae79a960c0dc92982d5b0dcb0ee982b451b72a3bbe1994043a6c99a948440486a413226a4905d34a46658373c182ad8adb96352c18c98794c9664e8920b5294b6eb586dc142e8bbea39291b93a260c6e8dc8e59b77441924844395a3b5992843743c98a0910f262a522525644a5d13f28684a5cf6a55b66cc3 (by decide +kernel)))
    (branch 138
    (replay 8 7 13 0xe78f8b6e31c9986dd9151c73c3a69995e6dd590c307695e25261a8e07d186a398ad48568cc9aa28e2b43266a95e2426a49f0449933543067c9a93148769c644a386aa42242df9a96dd4f1ba29e6a4834d48cc9a9382382e99f90ed7c55969c3e2d384f8d4a8ed58d48949b933266cd4a8ee78948864f8ad6cc8949613326e5e52b26a5b706dca3ad6438252565bf352ad833686dcf12929adf9df56d4730c3a98e899422c2242948355a73062454f0c51ba1bf12927c704f8b4e99942ac88fdf541a2c30ca416a587 (by decide +kernel))
    (replay 9 9 15 0x18a18aac96d06dbced48b09bf1bf352a38e59b907d6fcd4b0e618b69a92841923d851db9396075814405d369c69c74db96fcd49b637e30ee58a38b59bf61db91b93ead498641a6fc73cd39bf7c46e474da737e7d5c106db4e28e72c15e6db4eccba20db79ce58e0bead4a9e86829a30e64b5a14d3a5bf1d330ee581f4c16e4c31d11e71e76e44046db4ecc90f8df8e9b4e3a24aed399979e2b704d4851ce99e7664665c1352e5a9e332284a79471b93be72cdfb0e90b2637e72cd4815a648a11d2b0a8e0e9644d4a523364a4648af8b6b366086e811286b726485b4d499274ac21df6fca39a914711fa1b79c86dcf6643a4d3bbecd9429986b47e5bf3366a4e91470ae0fa372bf869c5566c8f5a94a421c31c57314a148411213e3e8744893521d26a5292b4224f89ba0c331c332744d49ba1993a47d2bcc90f90c3b0616ed59921836ada93140c907b2b42b4d48c9114af1467686a8698f60f4644452291546447d4a435243251cd58698c7352c1ad63098a50a42db86a4435b966c73cdfb0e1918348c4dcbca372705591cf6a41aa87dc10b58fc3e857a1ae8872dbf7c5a70c930e192db9cf0d5192df8372d599250a8e34e34e66cd48c39a7336e89f143421adc9cb33638266da73e2508ea060ba26a50d074a8e21a28e514e96fcd495a075584c907d55913321f51de5584354a2b221213eaa38d39591472665659b79c69ccdb9ecc9a92852919b0f88f6d39ab1210e8ad60b58ae6a8f905727da76443e461b820ea4a5a956c1141923749115c3e4948f608a6a52151c15969ca389e36e66c21dab28e2da3e46495969cd492911453ca3869ad631c57284c54e513 (by decide +kernel))))
    (branch 80
    (branch 213
    (replay 9 8 17 0x56d0131c30d8706198e35293ce8b0ea785b4c714f183252efb0e908565291aa1a60dfb0ef89921e53ea3e3069a979c69ce5b0ea7a1a9c8564b5839f2b8ac9d1434d3077dd195c2b5291cb2525650d30d5b66c35456d293060744d521c794fc9d13521f49f21aef84f88774d6b0ac8485df352adb361821f94067d5b939609e86ab6b59831290dc9aa2b28692956dbf30c564948609a9324db61d270d38768e9ad60d5252ad98693b362b21b95656115935294b0e2da1b977c72cef9d369d5957c34e0354949f9352ef9f315ab59a6938d38a39a749dd366c2b2d3abe1f31f31aa566030f9a0b8c5df4cc397018db89095977e0b18e36e0faef84387d7ccd3352b5849ca79f20b71d5593521a934d2974d87745150769150ea1da439290e8caedb92b93369c326768d50c51da2723a9f21da2b43aa2aa391f8d39cf95d6b05acf97441d55915960cdd66c5ac4549092956c6dcbf9a92c25644793913916b2b52936c23da7094ba2a38e89593065b8628949931595fcd482796166cdb9da2723e8e08cdba2564704acb066e8b09292b2336d48e98949593528fd6b745150949821da8a8dd1ac871291393521a94e48aac2cd85fc6e9821a73e46ea722d68a8b7564750d519331c1dab09211227c84489c8d62721dad38ea608b59f96a4c961d13 (by decide +kernel))
    (replay 8 11 14 0x61830cad4a41bf30d6d3548a90d56c0e8a9a868e7a8a202fc8e7a5233606aad6809151f94a5d304f9155adf377c514d486a8fa9083050124264ab6c38484f98e7b260f90f9242ef986dbab618a3b54719357c19b30651cf90cd8309aaad9474a4304c949c1f23547c4c956c3e464a8e9c8184649da2b63ea422428ab0e89874835290b9e09f74c3549094d14d242584c96fddf61c41a80c482705d38ac2d715b52c38d48d39cb1a7514d4a1aaf8899a91131aab68d4a1acda7228e5fc3bed3abe0c716e3555b19b77c564d4b9ec3a2a1d306d87b56e030db53c89bce20345644de70a7ba6e58cd8d586d8764d33 (by decide +kernel)))
    (branch 205
    (replay 8 9 13 0x2250d1913526287c8dd0891d23756105aac2434628dd74431494b52a386286395a3751502b46eb52a38448224d32b432457c793146eb6e15a2c2744dd18a2c27442891218a4a4375156a5874841216fc12161cad29a375d35ac186808809a92b42b211261a026a4c90f93744843542449f40443e86c77ce7ad669b221cf3be8087c848a52c8986094a426484852930da93146e40c924444b72e88948c97e47e5594355b49c18a2b464ab618a15a8996174472c30493915372748404b0992c9ada3a27c474d6d080876be249c8915f1df39e454b710169cc556c3a46291558559093a0224e64866464d612d4e90938efb26749d318724ead9152594a2fa95a3265848ccef9f35fc27caf8b724e69d5b1cf34e8a98ad48c89610898f969cb0ba23e222ab0ab26a4dd1b91913e23f2b08d388c464922225b93e293ba2456835a943533 (by decide +kernel))
    (replay 9 9 18 0xf388a9d369d3305fc0db224404795613250d56de74cd93147062ab2d38325a73a641a7d57f0e89f13254f3528686e5e70db1d2bf83250174c064b32808dc8dcba27e561382f3a9e6a59314f0ad1aa374e98628dd565a7455ab57c39e9392122a1aa0d39613a5472d428eb0992c98e59150c964d330ad1069f534ebf8dca4e044ac2648e99931d369c224c9a336e48cdcb7454f1b91296fcc1b52868b686a9d374474d593523a234eac9ba8a8c181d4242db9daa78e59e712922ae9ab2d386e44546ab4e9c9a9089744649290dd1aa3726fcd49923e6e8ac21923066e87d0512252151d136ac1bf30c8990d0d52bee9ba214557c0ea435d1191834405f91d13827e5d369cf90bfac24e4569150d33228685b460c618f2b098a30422418c791e5205744751d30db80dbf32645460c60cd549d010ad18a1f5216e44041f24485b9a718349d012d41156acc33066284043a89f1e43e4910225bf49cb54341f18ada7375591069b71e4c98939b72b286835464cd3a3d80dd10ad1aa456e7b22e9a523e243430d21069cdfb56568c98d38dbb7ed59da3725650d58430619360cc349d013242b42b4c91ba34e57cc198a0ad8ad1e92740418660cc51ba8ab52ad88a9931291929383e96d0c56a4352e786a9d12521bf7cc3e5d36e44a5a977c21c1f49f07d30c905a9325271211e56444843e8ef83eb5662ba218aac8dd0c51bad4a2aad8484acbe21ba0c54e5212b2e08769ab18574c1b728e629f236e768ac9bae0ba21473547c8375390753e5d11210ad1aae9856ba294b223a2324948e88e798a375596a5135ad87 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block464 : Impossible (0x1000000000000000000000000000004000000000040000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf0799e4fb3c9e6f8beefa799e0f33c1e6783ccf0799e0f33c0) :=
  branch 137
    (branch 175
    (branch 138
    (replay 7 7 11 0xc9284df8b5ba6252585470c507459b77cbf94218a43477d013243b4434c918aa3a661d12b4314c90adbbe5fc1559128521133101101284568795b71f30a118b05a1b73c0a1372f2ab6ef93e121664f89590f99cf665e50ad7e47c50d325275cc18a285d11f90c8a5236e73d993a27e4af4853b (by decide +kernel))
    (branch 147
    (replay 9 7 18 0x6459b1cf3221f34a462ad67c8db8c8b363226a52106dda92c23e63546dcd49dac8942396186e98c8b36252dba1a352242c898a7cab60748664913e591242e5afe1cf74c3224360b1f3405bf0c89a91f3405bf0808c53e5d35ac74cd48615010f9644744d499143428462a42cd887d0592166dcb4cc09f2027ccb52841aa19b354c324414233644a025aa1a16a1e4d498a1b71b7794cca021123366dd2909f04f942434913e59110db22d49da0a113e768c54855b77c1cb4a4c8bce326191834e89f91ad0c37446b5f964d5b77c3227c84a56b04a5f53a419179ce90ed284629f2e5b4e73c73c2427e4489f21e53f26e4e8a42c2c16efa8e0f39f2e59f35fc2b476a1b4ae436e78628aca66d3818a4fa020569333a48918a18a13e76942091314744fca4128501665df079ddf3321df39e332f395a4f856bf2809d14a42848086a830db9266a29d21423a5290e91ba3141143a894875154a107686b3a408a1d4359da508dd244f96442b2f39df3f21f2c89f10f90f94cc94ba286b361823e46e90d0794914355b00d6489f2c88795914a45645642334a28addf56de5664564f29914a5213b4794115947665e5485df1590809ba13e629f2e890d1212b2794315d14a56b6dc322db89499b79c795cf0ad21a375f96a57303a86ddbf11e245d14345accd874d9b1995add1374374948648488dd745012d428a6445a8873e4c5069cb54046286e8868dd4cd9b03743ebbedfad64f86e84389113e628868dd2d5a944416d644b09123e628e74cf9a9a354a107943f32b9e774cf9a525a8f9a425683be509a92d4608584b5182448bf8d50bf91274a66868352869f237e4ccd486aafe13337e449a9099912bf96a748bf9822b65fcd4a4237e4cc0f9645b721a10e1d440720b6ecc83ea42ad85655b266485a91cb1334346a919a2b266cc8d4a42bf942768949a90e93524f8c5444db (by decide +kernel))
    (replay 7 9 15 0x332808cc9cf3f2b086fce7b3230ee5b221da664fc847e86cb7396dcb22e08e89f90f920227672ce966472da90e96457f0c54442022023a244b3207694243244a8ac88644b521b39680bf24069490d9cb6a4e78e79e74ec889a61da4a4a34843520f9794dc9990ad30e6646eba20c395ae8a5230e19934ced1d12226eb226a4af485b7 (by decide +kernel))))
    (branch 163
    (branch 239
    (replay 9 8 16 0x1b75342425347496e242db9da1da8a8318450c51a92d4fc86b21c16a4f9a915403191e7696e16e27c5b414c9f355392444549c8ea7c85b6311e5644645f90c89b73e5d11836a4dd00769423a59173d150c51d2db9a69d87c8c51990a10f216a3a89c89c93e6dcb0922e89f91f96a4dd4459b0a2914a41794dd1d1404456359d21ba4056b08090d15a7c8e89e53744ece94cc82c79e2b1e766c6e46e4b0b3664430ce090da036e4e90b693e80b7e6386e45accdbca69827701b4e63b9e15a374199374f90dd18af28568dd744909a6db8c88ad18a374404c910e905c7e0e973e416e4e09990c8ad636e82c5adcf3a5e513b7e4a145409f224e91211d25684f98a1d266cb58b596d3ca7e482dd116b445a73744043b5b9121222202444e5b32584e932434c3224a59b16b06e915664645f966c5acc769ce59d209f30c454e912116b14556c8a895cf2ab64552127ced6e4a107c92166c638d68cd876ab6dc98602a8916e4f930a2d631da70f910d4041e5322699f2508c89ba0913e4244508696e4e966c9f2d5275cc2e64ed2105ab96372cd8cdb52111404db9151612724ec66d331f36a4396808809cb19b396509f233672ce95145cccd90fb7272c9da424557f0f936e4896e6986a93b1f323ca306a4dd4841f240686cfaa1970480b7e0ad21a3963cf0d9d2404f9b7edc8629010b5a0b69cdd7443a26ea220c896a478e895a1dd704c89423141f24326eb2218ae09d29d8508ad18a3ce314e90dd445a94e43251531d87 (by decide +kernel))
    (branch 191
    (replay 9 8 19 0x17307c9f974dab41624274d8709d8704375014e49095ec389c89c9218ad7379c3266385099324e1f249c794fcb26808314664a13e4d486fcd48dc942908e90e918a1221d4a13e59110590fa3f2b450a428a8b08db105a3f79d9164ced34c101324325212bc192748f90e964c8a98e1aa24276880cfcac216ea29112763727d433719bf2c9890a2a748b09c12021b62c2748c88909453f21d561284ed16d3f2514c53e4d361dcb04628343b48c4f918ae8cae29a332768c51611911bf1dd3971ea0d225453a464458466435a8a748c541a7cc7e3a25861f118b323324848a8c89f2e88e888a5dd3e48aac250b361069f2c8a76698404584e90c8961774f9252619ad0704c8a8a3e26d8f898e9c87d4c74a458490bf21f240431d211c12029cba2dfae61c12c2644f90b09921f9322a29d20c72b4628a13827e4c89f2e5819274c6295e285d13f2948c88e8b829db0e07528433672cd331431c0c54ecc774456ccd93b7e4dd19b0a68a69861f462bf2c982d4d318ae59d2888815d1259088c3e8ae517d4944945209d24460d6a5f3 (by decide +kernel))
    (branch 231
    (replay 8 8 14 0x584c8a8acd84a6193f22da2da644f921b66c4047c82b4479f24556d36db961c252b593b1993364edf309dac241a7d50cb324a5b70646191b93362030ca72a290c9b71f52c27047d4a2a029c915203322382644cca2a1ab51539484af36c2225b4e91f51930dd18a7cc32e08416905e73e4ee894c327d5991f5644120b330690d87c8dd32293bf21e718a7c8c89bb0ca8a20d7cdf566c5147e45ae038c47c4fcc7a242202ccc1a7d419936e7c8e093a8c52032099164c3727cb0f0dc326d87d506a721dd3ea864fcac2644e08c53e4644cc9c14553b31d73 (by decide +kernel))
    (replay 9 9 18 0x4443564828c5f33ce8fd3924e055224d50ea509f23a42bcdb9da0a236e768e92b428a745393521913f26a5f336e9d8e89f9352889bacd8948416c99cb3a4192c9858480b27059b6dc9f91f31ba0f972d011210adb72809c11d1242515910e5ba2242fcac2c981917cced191375d1352db864c15a808a29ba9c83e8ad89d912568e987d3241f28f5a72766ea42579b616a3525847515a1f334c1126a8908dc993584d49926da020b71921926db0a06dc36b0b26444e90ee9f9352909111f33f29d9ba638908c907cce9ba26a52134c1b9745011d2374202dc9922b62427cdab2849d8f9b5263a2a47b0e0375910dd514514fc8c88a28a2bf2b0912748dc8e0a19372e88c8c1a7d486c3246a8b51d2e5bf28098e0a2b22478568744645f92d456912404c74840ad202191514dd31c4041dae895a2036e4e89923226e95e90b6e1cb3e6a2830e7cd45374db16108964470435591284744db9ba1d1101b56a2912908db83752136ce589661b396faa025786e4b08b6b820fac36233865cb2459179c354568dd6dc28ac88a2b826dc80ce083baa2a0d2597d48986d931a74666dc90528b26e59d2094ad615a374db79c79dcb0f3c3672df506e8db7443a60d1d17d59340430e1d4f9191114a3d28ac89d2948869c11913827443a9ba6d9117ccc74e44842d619247b0e2c2f998e7e5158fd73 (by decide +kernel)))))
    (replay 9 9 20 0x18a4346e4485bf39e37e73da907b11e9494276862836e518d521a6188f13e39f2b886905cae3ca7e61f39e5b9427c8484ed1d21da314f90ed1f21da7490d6fd6b044844a42090c06dc94276831486986834f95fc69c69e03231406a282b480ab6fc84053937e2022029c9bf5ac3e57f74456cbfab23a2d49ba29a2023c87c8ea1836a4dd4459b1cb0e98d3c36b58fc8b6a226a59b73c4cc485bf1b966c40415adfa42445853a66a41f206eb367c86e4c34344a46dc36e82cf296e864dfa02dc9dae88768c515a69c4459b6a4404b08e79f915ad49920f95ac382b5b6e66c3e5d30ed15adc8618ad6a5212bd5b77c10d6e4d48fc90d3e6acb36bf856d1112915a0913a4d48ad1ba1ba2b425256856b5276856a1a1f26e4d4a42adbbe1ba2b49986e4d48f956d215fc4345fce90e9584584868909612b5a9324af36d87037430adc84e5931bae883146eba26e5e7404ac8568dd18a22b2b222919334da7745c10ad7e50156e0b1c10f94843b47d4dd7443e494bce3ca15a436484ed1e53ba6eba22423ba7d4665d12b26e83b4a118a4827d4dd3e5c156db70564834f29f92b279cf969e0b19925243687de56dcd4b9eb58908909d20b53a424241a7d5993b4a112909f1d4c53e4266775993744346eab215a322628808284489f2c886285b89f285213b43e4644795992b27e5a73747444cc87d05986dc9f94355b0a121a3caef8f29f34cc81472c948e910f9f241687d0d2b2dc90fb52f3986bf8dc9f12413a48fc9ae1f436fc90d94523f43e86da7252f290c9e710d7c55921b6a5cf66c15b30db708759930c704fc83a46ec328350fc82d4bce3ca0c796487e4180dcf60d73 (by decide +kernel))))
    (replay 7 10 13 0x95c889ab17f6655f36e36ec3894a05482cdba20c330eb09c1564252bf9209f547ae999130e3becdbf222256456520b824824459b129645e71330e099179db91596ac1122846e4912b261b6e40a4a247a7d506a1f905e766414246248b22cd8308c11152bc4549161de5 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block3 : Impossible (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 155) ||| (1 <<< 135)) :=
  (branch 125
    (branch 163
    (branch 117
    (replay 9 8 18 0x14610110173cb50ef1150c74043e641ae798ed4bbe9c9910c5202115354e90c54a4649460c916a8083247d4a43a93e288ee914827e1f21f6fdb9794d48c8a310f3b370eba27e4514146d59b70a37cc8fba20c721c6187a32410e4a4619cf4e419957cb70ef66cc19a90c3332df8d68518b76ada730e352e7a0610e6a46a43d9833e451466c4a5ab1e7665d11f33ce73da930d1f2d50122415a3147959b3561d23566dcd38c52b6f28628748a36fd6d4a5b910d0ad1861b93966dcdf9a739e8196ea288f85ba06315296440b9b6e0eef39126441f247c8701d9f23249f69cad077a52518948568628d29c8568c522a8196ee8815b0c8f390d835910efc0a21f9046dc779cb8cde708191f8a49660d7cdd16a43bb14a1925207d4044486195a08a62b727e4252d6a3d432d48568c504395a30c0d2115df3f23bc8196e808315b9455d109d95a37e66c202dfb4ef28948c55b477c374ef04fb4e2dd032764a5d10ef27639e7cd031bad4992b08f221a19922ae09913a46e45ac80b320d3bbe9c8a78ef6ddd1322568b086eba21917450d03b93e73c5b4e79de9481a4ad1928ab7e15f39669dd12720c93bcfcac21863728349f3f26450d0629de94864a2ad48d49911d13f2645290d48a7ba27e5914553b05cda74e4745613322c23be69cb0991354e90cc9df3ce3bee78e7b6f0c920ba2d48664e90d490166430c69da9744ad191354f916135216d33239ec8986482d49d208920d6dd913543a45184066dcc3905a93152947c910e78349a94e4b509c8fa1ba16e322615291854e48a8fa4f8f2077866c7577dd1374375a907d0fcba26e8744dd6a51524511 (by decide +kernel))
    (branch 212
    (replay 8 8 15 0x1148c39b739e39f0f9cb08cc44e1f744c730630e34f0191139e699cb1cb4cddf8146fd1e8efa3d72c4668f52787c5cc5cd1524147a81a0373df911f2768f411f90528928a22e89b98141df48ae9a030a7bbe72e3f2450c8ca33bc37208efa038a4315118341cb5cc16d1df3763f66dd3744dc8d6bf23f31e8e9874cdcb565cd013062fe4062e673c31498cdd16a34d1f86d9166c29e2e64ed7f98c14680c668fdcb8644830d8b997f8fc17334f289359a79061b406c8c1a9389d9734062e6446333061733068090fa0d4e42e720a1937241a864f96448f5290e992987d1f22269b6ef384462912ca41814fcb7243e5ac6e4e584561f2fe37319c820f94ec9991522222adcc7e1453e48a9cb1cb22a88ca302ba24b29441873e48a9295b429a72d27206bfc7e4b2945912513f245511835f3 (by decide +kernel))
    (branch 129
    (branch 252
    (replay 6 7 9 0x49c7751ec0616133264482d0f99166d2777c1613231ec061910eeb4eb0a4eefa7632233247a72c7cb2293b7e05a8a340599382644704b0a034edcf (by decide +kernel))
    (branch 162
    (replay 9 8 16 0x1c12c2ee86e5850e8ba61ba585dd43eccb4e3bacd824e7c91e1c11613822c27050177ccc9f2438d597f2ddcb018540488b326460b6fc0c78ce0b0cca0207795a438b732466482d4f3a488b4e20b34e74882dbf089c166a912c88404888e923c5bafee5be22511116fc2b61dd27cf915b1f258488a76d38202445f19ddbf82d990df9a7082d136acb72243bed5876b0a94b224624450f8404142b69f2375d11016648896182c1bf82c94912c8847c4e49f11e5b46eba2444b086eb2314b3701840488b7218e44447af8a0d405990dc9994044051166c20356cb76441d3744eeb320b729a12725721e316150122230a66d6119b4fa7755b6e46e4ee840488ba26fc5addd665c10b722215a948809110b9a9a56d296fc2dc2dcad6e414d22456cad6fc0c21e58506e58529a808e92dc664dd15a43b36c8bbe37e08f16f1fb96382222ccbba1116648fd917c408091328b32101665f1074830d4d4a430c29a808a6a526a9120a6c7e9495adf92b8a68ad1012263f66ce5b2306afef98ee9b91b98350c8835bf432111615b97c41baee8dfbe237f0c8666313e28643e6416e60373c30a14274d994048656106ebba3730cb8213b744cd87699b6e4534cda5216ee5b2230a70466db91610a6bba8c44a5d128488b32252444df9b90a122290518b96c8866c30a44b32120a02cc942e88e58c54442525686a9423366fc3331fa4172d19912c8c1af985b8df8a14e45cce90ad13e2dc9c99244437eb98df8dfa3d39f0d8e7be614d10e9cc66448b9a3306aa3d8fd19912e5b22f88374374628a79427cba24a2112c8c1a0ad466c8c621b907c9854a4a107696e41a8f519a52c89111119d5d19041852dc3e46e985285d12c27048885cd19a52445910f9080ab6584c89123759b8644e48884ed85325f180db7 (by decide +kernel))
    (replay 9 8 21 0x34e4ec29a93b7e73c72cdf93b6dd296443ba7c85ad013963970583e5cb586197041910c98c4cd864c67018cd8cdac30fb6e1916dccdc161274046452943e66df36e449d991cf19b6dccc9c13721916ddcb111093b7261cdb86b61973d611bf38237e37ec899b6de2980c6fc47c834e5b6ec88d690f9cf6e5610871bf0aa4f8a694237e998a31cf2d5997cc2c234e6a9426648882d451911664b0992f8ada1911914a60309494208f0bf96e9c85b8a790e16d31c5fcd323cf972c129285912c21420b534c66cc323c1549f0b9869b22cd90e203644bf8c89e556cb7405df37e93c163364544e4454c9222f8866c628dfb3222a3246e8cc83cb2212710e584c89139459b3e45853b1424461987464477cdf99166e590c8b3714864539222f8866cefa4e21f1bacda260c9664154664ad3e54f13b2844e4455290553e59122320c06db8b68dbae636ec886dcad1152859b2fe36e9d8c88c89df66cbf82246ea02df829a3230eb560f964480b360f96444e5010a6a03645290f9202dcc82ef83e591044a720b76adcb08930edca0215a224224c2a02112bfa52df96a93853d270a7c3ec386652730e24ecdbbe13925293837ecca0244437e768c51f24459183429a9c8c2992445f15fd337cdd1 (by decide +kernel))))
    (block220))))
    (branch 219
    (branch 143
    (branch 262
    (branch 200
    (replay 8 9 14 0x13e8cc2bf1f96e5142be22653da779c4ed451f20aa13ea29123acd508925214530c514b71e407b31c3a47c87ca525189f87c1d25787951475a7613e2529083d9291f2f39450ed1f21f4790793ada73142e657d2915f27651430c5b87692093e1da5bb4e4ed29314127186ad831d14986a6a0213957c57e2924169c49c8a4c36e59327634e24eaf86fd4d462904d3276949aa0cc8d564c31c2293559349dbf534173535bf5145141df436b998edfa761455ccc98f89d34ec74ca299379da73a42be61864d3b08957cd53ac22649da71270893b55f0e910d95f43f20be674d3b15f3acf9244514514ed0553e4113514759aa448484749121452bc5b8f262828429a64c9d9a6448eb3543b48fcd51d64ec5b98a0c753431449cd564c9d8b98416afb2687de718aa28eb3a42e629a448eb35427d8fd931733b4905f32dcf92459b (by decide +kernel))
    (replay 9 8 18 0xd50ed18a22664c64d4f2223acd579c14f69de7222ef9211bf14d66c47e86d4d19b8cd931d64441199733263ada730674831da77c4ad18a90a8a0245a71a729acd88991514522434c91044a8a07931c9f1a728c49c56d13245933550106a8639b622a5ba0262a7218a8883c8a302a9aa448c50808dc9132dacd9852b462a420f21aa448c53ac24e8084faad8eb66c326638eb57cad244f974435a35ad384fa7660c0ee847bce6d89f5b4512020efa768a94d14d37e202d38df93b23169de753c612b4e90ad831cb70f93ced3a9e18631d4515f28a6aa024488884556d29e2e63ba6d8a33e4069b3660d2729e349da908808a68b694d454e922202a890ab679d7369c20249cdb0e8a0261abe0775035b55f0db15e2da6185b86a9cf27c26786cdb0908aa4fb4e24319a26adb360aa9d9f263840469ce93b46283a48091263a8a5088091114d3a429a508ad1d22be809f220229a749d648b3212124e18a819850638d53e41e4c50d518ac2cb23ad5f2570c28eb6fdd1332332c1864cc1c7e86c484b695b1d11d23146aa8a3ae033ced3c6234e444cc840c18a48a26206a2b4e28a14d30a6992228a09391364cc29a64895a0c3244c51d6afba320857d130afa263adbf46234e44428ad3827cc3063a8a5686187931475abee8c8319a52057cd39838147447598a90862a232883a30f8eb2b429b0f8a69838fc30ceb3165907685b55f2763acc58fe29076922454628eb905a9 (by decide +kernel)))
    (branch 212
    (replay 7 7 13 0x120abe6b43a320b721b99062b1614562c277dad102a410a693b3146eba70f89dbe64564cf0da630c51ba32676c7ef3879da72bf018af9a71ba2be69cc53add18a437e77c4ec5143752114d9055f74e1f4062424446b4df8afc3f2284047c91157c3e5618a4406af8a2c3f20bce12244422431c790518f26289157ceb20360e19 (by decide +kernel))
    (branch 232
    (branch 205
    (replay 8 8 15 0x31449c8985b57309f16eb08f25691504ecb73746281a5990898769a617336caf0af0af2266993f19a528a41f12c287d738fc44c23cd30b99b6578b991327c0f27c987198b08808ef31c09f5ce3f2c269c52dc95a908b98ad8638618f923c1da374629f14849f062a423ba7c96eb9be61123146e83721421e457c893e6192b4628dd3e290c06818199404a135418e80864d18a024482bc4f8b74058500f26ac170c87cd01905032b41e41e4af31420b86520850bba819baa2840418a455611e4ad03bc629f20f26195a13e6a91275817313e7c9152846146149d912698eb3544447c9ba1292229d8db0db1292229d9de22a3acc311112713944cd327cc51732760c3093c7e3dae65859314d11364c9d9a63ac8a8b989cada4545cceb3e48c44a641452c295a127226b99851155843b43b4f9644113404b09da0a6c7e615012b4d32dc91 (by decide +kernel))
    (replay 9 9 16 0x173146121466a798e41648864c793ac49c64c89c3616d28a20281b27018a2848a27058645933acd5119a4240ca28eb37430a638404c708098ef9a0628a202819aa2066e8568913ae311d33e61f2245131d63e6332314664dd06ea06191375271992bc30b209221992b4629d67cc16b98c88ad1ba31461cbf8dd2033152119115a374939220d58912b4629f275c531588992708a9223ac6e98624e22a618eb3540d564c80c80e413e281a8a44c0f2244c56446e96e0dd18a578374c8946938c8a262da22a568dd32248831cad18a759f30fabe3261f249dd304854f28b19a1b5cc44c24e7cba60af129244f95cc16d1227cba622612153cd30ed13937414f2b462a427c95e1f2355275ce058ac37487514889891904d51851ba19951448585063881514a9e30ab6a42569f228a3328c539374af089040b18a021874062914f227209f2568c51ba5149136e030d506a95a314f93ada72510d51bb01a0b21b04a5850c53ada780c8fc4a5e782e310f90eb322b984a5e7102cb212979e410948f92442b5218a475ba61216144a4eb80da70905d379c33328a571390c523f2b5218a5f35fe2b0eb1610909152dca13b41427c8b09121127591535428a0f6908eb22a3c8889152443e49091527cc504454d314122639f2454514dd0584f92b46e8c53add387d3b (by decide +kernel)))
    (replay 9 9 20 0x64480c87d3b0f917f43e9dbceb0869e2b4361d66661f4662518ad0fa420eb3e56177413b24ef38eb69c69d912030ed43e9d9dd2410d58ccd399b79d618c40cda264ee0b43eef857cf937e0f95cd9b0462c898edf8cc9a74d61dac89f2a78b0a76f387c8790c324430cc51189911913e491354eb0ed229122a76f883e5a70c364c3e6c9a7666e312b462a42dc84ee410b9c3e4ec6fccd93b865910b999b276f38489d63e680d19a421e75cc9db2318a521dd354774d68f39dd3a479c32669cad18a79ddd3e5610ed0f979cd3b22080c9f8c5a70e91213e4ad02a82a863bcecdbba5083e5dd0db1a729a74c6248b321731d66a9990a79aa1915cc5cd01b36639270b08b9a0369ce92229d8d389f0afa1f231336775a7244ad1991dd69c406d3b36508c5091644f90f91aa3a469cc53ade76e48c47cc8c466cb98b9be62223e60390434e629d6f3b720df9226a82bc618f2244c517304f98e1bf46261927244759aa34e62bcec8a52b6866c64db95344e494919a1f202dc91208ad73193405b9173105ae70ca314a54d2842e660d0196e27cc5037e60ce96663110199935a326c2abe436664d6a7666cc1c32193173326e0a9a01ec4f8c364d0fbcb18a42dc9189ad0b9b7e3a69d983865f12b4864dc860c3c90c9f11013e32ca42dc8466277159831ec4f841715a1f5cc87d9333660cb722b17387ccd90fb2661b720dfae6a681deafb72c98b998507b43ec9a76089276f3890a9acd983864e903caa68a68c1ab690b7318a525686e5210f20f229a74b3630cc52bc66431c31d99864dd115a1f6e4864585dd66c456ee9bf0b0bbacdbe643287df10df8c296e142224628dd66e191bf7c60340c314864dc8485b91e4ad3ad45 (by decide +kernel)))))
    (block250))
    (branch 211
    (branch 229
    (branch 191
    (replay 9 8 16 0x1294ecd583e47495e252253058c89f2e993b20b20b74c1291d23e464c1663b561926a46a5292311a9323069f907b16e2762dca34a4f979d7349c5cc6ae0d09c8691427682e6939011a4ad0ed3a43a64ecb9a4e64be224e24e332c29da352467188d58e997349c3cb189f935257c5674c0a050b561420d21ecad4ecc7082d7349c74d3b2dc3a679d271273ce9d946127142768e982e69396af39f2050bcf1f9273a65b89383da766a474c1b693bce7c8e986add38fcb72b424eb09a93248143cec8c1a7e4d49d257a520c9814d583c93920d199272324d4c0aad83ce749d3145292bcc548461c33218a908ac9d218e49cc97c4744325f18746646482853b7444a4e887694231464a430289dbf2d5a2a1a631c6a85b8355ab21cc50d598e8aa222261912c294a761c13a28996e0648e8c823d95e1aa478314808f9744e096e938404b08b76ac32258527774e9bf20404b5074a76569aa1426d91e1274eca30df90110122a749b64441ecc92bc03b4895648aa2611e3152782cb77c503 (by decide +kernel))
    (branch 167
    (replay 9 9 17 0x1ded58314b73ac6646446290174470414318b32868ee883450901815990ed202e88c54843b461486992314284d50508c54846150d3225bbe21d6354244c54453303e4e92bc478644ac8eb3a4b707e4f9644c28809913a5330f93a218a908c95cd270356e89f9199834ee9f2568d58cca0d3f2df9d22663acc517312728c758fc9994ccd51bf3a21012bd993244cd114541277e4cc9bf4043a2e089dac21f2c89f91d11918342263ae0d405991f9191834e94cc664202ccba237efc8405993251503bdd1191333068eb79c3ac639f96fd211dd44593080831d0121cf9192043a4e80ba24444cc14218e628cc95a7c8939aa4455b0224509f306911645dd0c8a66f883b48ab221b622218e509aaf88f88665f11937e4519aa0a17c4db4046640db2bc51b32f89f9325bf40c70435464be224e3a27c475a72628704759f28087446b4e89932ca2a08091574488c0ac9824f0fa2b81418a9091120215e8ac16cc864e054523a2446411337c475a3d16d1d6904f8c1af3847a80b2641a8f4834e8a3d48264a2afcba619381464df911e91fc1a99993222276444eb79da9 (by decide +kernel))
    (replay 9 8 17 0x3ac818439150ef40d9b01f2c8a528191574c22a40d5b0ad18a1153f240d5b66c1f94a50322ae99dec384ee3f1f90f2a729d8eb77c5cc332818a28b08a14ecf8a72ad84ec75a523e59180c7e4ac8c8a76e98ac8f29f14ec5cc3e5913ac18a27250ab28a8df84e4ac9aa3f264be28185b9131d64ec81b36206455d30f8ab20af142aca2a4067e50361cef4cc4044ed610f90f918a908eb077ba2808794f957d7309dac23563f27cb221f27e5734cc4ec818ef07cb220871032dc8aba2808508c53a23a2808c9484fcbbead80ad21a3b4af56c835911593a2324904b0abe80bbe2b27c42026a89c8eb1f256ba2324ef3f2df8142404c888087c501564b76ad73101102a4240599077a0b129416eec0612177440641105bba417209f3068949e58a5912337e4284744cc8c940416e809f95642d41a4ad08f325217c55b66c2dc3227c9593a46483e5910ad192ad9b63821c13e4454d55b40b74a4d5056c1a7cb2222a10e7ca02af8948c9191056ba2e09f277856c80ba2101746050eb0e8c3f029decc9f974d270b99114cc5b42e65844a4a1336999d33bd3b0324949deb9880a2275835475b225cc2da3bd7366c3f2ad8e8a522424a4ef74d2779c222af8eb0ef4ec58457cb09013223bd7349c2e6e98c8bba3a320820314b226663d7948c43bc3ac57d2740420319a1b61449c89889a76b084ec759153bd1174605079d5f222222227058af8ef79d730afae680b320f9253209dd1011013e420235475c7e8a449c75c8294abe24e3ad1890d91190457c95d2922314bcec8c1a2be6fc6fd271e72021de4057310113b3e488b220d51da4a53b5859b15f322203068c88af927404b0c7ae9bf208aabef289048a90157c25305bcf06857e0b127093a024555f74df913b19b1f974cef087446055b593205205094abefcb2640a90493877cc9c0a4a4fca761294eceb1f98f4094c7e93ae612774d0dab70691179da9 (by decide +kernel))))
    (block280))
    (block299))))
    (branch 117
    (branch 110
    (replay 9 9 21 0xaf9b705cd6b705a73361b71df23e57dbf1033ead3ae6f28cdbf22060ad6fc2b59b47cfcb3236e11320247d456fc10147d4557c44cc199b1bf336fcac23ca58440c2b44fa3e7e4f299b14724e47d73485998640c114681abe2be35aa7a025cc30e8985b4c3a2634e60d275cc8193b584c90101b828f88a85a8d547c81c36c9b4e22964c3148aad6db840462a0624ea78568b593e69c404b5a0379c40c13e2bcfaa022446ab26a3851b6e8f8819153bdab57c51c53de7047d0179c40481a4eaf829a2d65ba02a3b7e122202314dfabe4ec49c89ad6db85ad0dbce069814818fac363bdab3be11f5ac18a118a3e439da21a404b75ac9dbbf058818a7a02e98f88df9da5adb769d7313b20340cb98dfa263bc1018a4405a76b432314b6e8fb360c557c40c89849dbf36e1da5ada747d9b15f34eb982d68f82b44f8c357d5b29e5cc694846dc66cafb7e80b3230e57c66cc3a061471da315212c233280ae64ecc97446fc24e37e80b56af86fdab60c6fce99ad61c40c99899901276b98818dfa021aa24e64a2a19238274515206c3ba6d381dd5acd398327693ae610d1d4ef06add13bab587c5032e6df87c5019012033a2dfae6d38c39154ed4f145231452d38d3ba24ed1f6dc49c4547c5033bcb985cd011992445ccc147c4348f8869de9db36ac8fa87d5611222c2cdc521011272064556115b23e22ab98c1a9e908d30c91486dd5f08a8d290c0a08a9991a52186423ed388f8efb5640cdbabf20ba21da3143b5613a20e8a9e3f293ae6808629d10d39b730efaac2818e8a2a64b521822c2664910a3ac23c85cd991d43243a864a2afc83c86919219b3f248a2a2be035b2663ae666c5cd9914f324757442d47e50c9d11d1454916a511 (by decide +kernel))
    (branch 100
    (replay 8 8 14 0x16d10358547051ca314727cd48c1ac28185a9a94455f1270d4abe2da6a490a8e1e51f4d4a5215a6a5153a42bcc50b512757c37e6a4b527d015cc30e57d211872bee8851cc1b0e57c76ac26a449c4549391e8086a480abe62ab62be74451cc18b72be3b56135230666427c5b9a90b77458708a91161c8f40430e3326a5212b413e899731211f1584d4b0e818448d495a8a8206b090c87d66440da96ac2d5110a38e9a0660cfc95a3722dc7d2416a5871a9332b9a027485848995e2422e6808ee0b9a023b96e62a9e30e12930693835251c7b2b41dca396a1936647d3a57318a18a0f639669ccd96b30628a60cccba6438664d48fa4fa4e80869cc19a958451cdf96a1e41d49484a4d3b263a2d49994047d16131418a27da757c564405d109f4a42d43c85b98ab08948fa8c5585a961d031010ea1734047d444ef (by decide +kernel))
    (branch 90
    (branch 128
    (replay 9 10 19 0x888a3a3e37e60c41ac99cb3063ceef8745f318e21b23f77e1f1a98cde7041af3c7ea2889a1b21f8143be333ea2221ec8984887d112f99f58fdd13f2c98d59112061132227d5d13f2c9b962da7e4514d4bce94b7e111834d49018d4c7e41a8661b1f343719b2660c64cdf88fb5294b9ea388f8e78ef1cf10339e7ca3e438cd9d11de53cb703e41ddd13523a95a1f49f07d445a704fad6186e598301ec4f8b76e42dc43b96a389485b8b58b5c52f3b727e59b77c5acc18a31de0876ac2417443e494c1a6a4c779ca78f62dc0f91d4d495a1f49f69c352b09291935ac7d5a71f92b26a47e52966cc1b9e93ae60f25cca7823c7908929e1124a4d3bbee8b2647a29e77e0d6a451d1303a8791cf0d488979ce7b26a39861f251c51cc306fd733266a4c74e48747c1d10fac982d70194f31c5bb56df827c1593e51f21dab69ce7a06009177d93744904c1b526191e0ed6e4224efba26fc8fda921c0ad39f0cb524f83be6acdf9cf47c73da921c60c58408956cc316ee89208618618f2adb360873e45b8adb36d3b5673c8f1a735206b6acd39cf23c3e93e81a4e272664206df87d7441838a4916a51157c28adc8a397323e949a904888f8ef14f1de5b84cca38ee61912dc8a397323e94ba20fa888744d4a22938e98d48fc9f30c313f01b3674dd140d87 (by decide +kernel))
    (replay 9 10 17 0x1df39e0b753cd4b4e09151cd4b7e60c2dc744d49613069391e2061cf30e81927584d4abe7c85cc5859b69c37e51ce88a3b321dd794e8920bead395f704226af98715f69c57d990e792719b306af9872256d3f228e0e9c3ad39475cc43a7e431c57e038a5e7081b56d3b36336c3ba2b0860d616a4f947c0ad2c2d3869d3957c2458747cef0b099166c4a4d4a2618729e57d131910790ad1a56147cf9314744938315611e514d7d5c10df9a728ee0928b32e883e2d39e737ee0847de718ad58488c51993bee88cdbe21bf18a7d5e50a313ee8b82adabe9c8e0ab20c3245290f907727647d296444528f5208ef24415f44c77862a4e4828f922c8b528685cc6a58712757c37e6a4c9ac228a7c840d5f3554744c159355a72be1035859b09dac25b5470b6abe5646fc5b55f28e2dacd987584f90cd9873e5a90d51a716166cf96451f017379c61ccd98335277ac228e6a5913e51f057cc190e7c8cd98328e28eaf96e6a51331440c3ca7e547048a8e27d5f44c44da9024eb998724473da913e12227c79c4fb52afa261e50d59a757e0d244865a947d914a4e90c89a93a511 (by decide +kernel)))
    (branch 86
    (replay 9 9 17 0x9f15e6a4ed1a94541bf2766389f3b50d089abe1dea38dc95f19336edf85b836c4fb72c99d369c6456b19960d4f0e98a2a8e0eedf8f60a24f8b70c10f23a827cafa7207727d2704fa2657c93ba204f8b734e43274dbf4e5451b91ab36eaf96b09c9b627c5b9d369c2dc639853a6272dbb7ee8a9e34ae614f0c313e66d278a47d4b099196449c8aa2b41b2091f838269d4f2be898d399b2be93c522265cc49ca795f836417441e4488a39730c3b726fc49d5f2d660d4f1a6196a501028adfa8e15eaf9a904489999b64457ca3983336266c88f2a29a92dc4044055f3224fa262be2bec19330d551c6182893e6a49d9de066501514fca8e2e6df8af82254551d6b0c9a024544057369c64c6651560c6fc6188c5b730e30d1530619913e8096124230d476e451c5cdbf128c36355a71150d551d6b644064ce7b7ea29995cd013225b8466faa8e45445583432d488aa76a79d208f18627ced08948457c745a71d166c0773059b02444553c336f39cf28e18e3d9da1da4f81e4c706399b08951de709111209e3cb7e2be51cdfb6ead857ca3893b7ee8ac21120ee3ca8a61b26dc99940418328e80a9e4ec4541456e5731b760cc3a02df99b09d8b0b2648921354276c3824480b72202a3b261613a6c98c9a8e2dadbb0611228a372b08f221a5849166cc30808d22c2202202c1a9e2893e748cd85354714d66caf9148454db905a77446e5211214320d230c76ba23c8b08b0a4230d0c9d214d434586191472be1b6d38a6b3629a57c3266dcdb69e41744916a51f (by decide +kernel))
    (replay 7 7 11 0x27c3a48691f244890e90b98b9abe898af8ed09f4cd912b68683e8753bc4047486fc9d8b98ed69d390e8a024edb74354f15f37e1dad381f5a718760d010ea1da1d49f47cc115b35210d30cef0619831dd4f27630e53c22ab9b5257c9d8c3b0651c2521e5472be0794058330d1f0a795f0af90e08a61a021d4790a7886abe21a3b5a74e4910618d508a1d47907d4cdb5244d39245472bcc5 (by decide +kernel))))))
    (branch 129
    (branch 195
    (branch 252
    (replay 7 8 11 0x4855f29a809a7644868c88ef9c186432464469cc53e43151115f39680ba6e889d9a94a46ace98e7a8e3bec1877e1b66c1daa7b9628e4a30d90fa1b2fee5877c77e03436898efa3ecdbbab089d874df316b80c1dd41ae9b4f0db2234e4a5a91a9129183405d31d372c3be898ef20347d9b58641 (by decide +kernel))
    (branch 249
    (replay 9 9 21 0x8090d2423ba6e4aca297048a506883514ba6dc8dcbbac8815a74e2964529077ab6452e98faa8e60c17f5661f72c7c4acb36b0839666dd308990d2b2e58bf94f4edf18a41422428fbba07d32462a1f7c494474e296460d0d6a9e202372a78584f947dab0909015cc6e55b08921a4047791f645bf3be1bf0f91ba77d4714757d131912023742b4628dd57c938e090d1ba775df56ca781bab989c959202434e09111ba3255b0568c91baada4edf9de2527741baa395f0e095e374afab70fa3edb8948afab20dd2267c55f15924edfab61276fc4a4d6a8e3826b55b72c434e0a76bf83e27760347c10d1de47df13bb01ab65fc51c7791f5859b1bf14729e3bdcb0c98ef72d5f33614d1f20f944c77b9666e3f1012263be3d46694ba70eba23221d3337018cdc3edc88a4dbb22948c19cb22943ecdac23222d666cfaa1f6e43a66dcf921f66c66cfa893c3e64ac2f283a4324c54444447c8dba52c8c1a14f0f9202325136e488901c7a1116442d62fe5ad5f17f72d010af9cb404888809df1bab5b2301c521922be324404629f2e58835913be6dd6b10d3829dc6628e4ec939731df09391ead89dafe898d68628dd6ad4f1ab35a5ac6acdbabe406cda3f0f8c8889a3374c4057f1472d657cc8a3e4522d63263f46677a52e8c8233660c4a60d20d905a9 (by decide +kernel))
    (replay 9 9 19 0x2dac89a986c74c4ee339042da53cacb4e11186dcf7c46a4069865c115b1cb15b396dbc66dc86ad0fb72372ee887e192196ddcb336b08dba520c744c86888ada2d628eb69de2763563e2db890a4f74da721aa782da49ea78ef43ed5b7221f6addd1ab2b61276ad7f29e3bdcb1471decdac2648e59df0751472b4322a38618db53cc50d518a04389f77cd349c2d436c6189f3155f0d33a636d4f40419b77d6147c5acd69ba7c8ef9d31d353c77d613243be8f9d34a41b70f840449d20b7223e49c899f224e3bcc956c3a67ca9ed39209474a4323069f10dd3830f864836d0123e7c893a5221a1f28fc3ed5abe19108f405471270ad18a89abe43457c56cc93bca7b9624e4340dd77d5b2c257d131de2262da9092921f5851f66c43ea39c115b434a7a76dbba24622c2ee8e996170411e27ced0d53bc23c4f8b74048692c9ba1bf3b46eb6ee88584584dd484374c97c55987429e809d10dfa028644460d3a2c8851e190f972c77c3e5cb744cdac23a666d2906eba2432b08df9ad7c5590375012dadf87c8dd192af8e0c3e1f253dcb0899f156c3751f66c3227055b3e29d887d4734e11f3555f0c535a3a2df82023161f77db934e43319ab628e2c2372efab608914208934cad1bae896147d9b15b14729ee8a761017445656115f186202c8c66e5887d5b11f66c744ad94f72c1bae8a76192375597c43a45b4ac9de1a61da3156d3365651f3a6062ab64ed6d64529485b78a603 (by decide +kernel))))
    (branch 219
    (block344)
    (block361)))
    (branch 143
    (branch 105
    (branch 205
    (branch 219
    (replay 9 8 17 0x1ba2248a8304cca020f2c8860860ae6e8a4e3225853b0b691528416d5cc226e8918bca3eb01ab6809611011e42e61137455b404b0a2a56877889a026447943a244a1a089089252f3a1b01ab65843bc80844dd156cb095a2022024449f093a02454ad5b4c1088ada5843748a88a912305913a4c30890e927c5b880d5b22a374a103bc76ba22023a4b0bce61982ac82b2ad8acae620207927d593b4a11122da7482243c9866287741a6193cacc9d12b26e87cc6e494c0615e23c6e49493e30e331b9252b98614112c29612bc112c29612dc4a49f3b51374424e3d88993e231664af094c6261ada252252744ef4ecad484222b699916d0e98344045cce921a2417945cce94a4c364406b1868087765121f13f2083065115adf8b77ccb9a4e1bf43ead8b995a2b677a26e888c50d1da5cc6eab222264443476ba29d85844622dd3928d4eb20ab6568b093eab62b720a1a118a4123130c60ab69c8df94730a949592c22b25b93b3b6030dc8578ad6fccc90d13e22995d2907b13eb9a4e0478579731ed9111fa8e6fdd14a46fccc8df9e53a29493e898b98e8a265b90596d0b9b3274849db943429ab9a221739043b4b6c5294862822680b266a8b996d30482d0fa1a2e65b45cd0d3a42e720895cd518a3a6294a5912c2080920a525847950d2230db26ad98621f5cd5910d2c221a584b710d222778dd1112b274a760ed0adb266ab722dc2da9cb4e09c928986adb72868609d24443b5612194623a258424e27dd12c230d5b8a5290e896116e768dd1d29d824e4fb4e30a58411e30d5b434b75660379c91 (by decide +kernel))
    (branch 72
    (replay 9 10 19 0x4046fce78f88df86fe51305d10e92025bbe6ac8949110a68dd444e915b25280b3207956c4047493b4a5912294823a429b20a5245288b5230e3cae78fac1679c56cc38a68e8a26bf85fc2b55b43441a8a518a1f8fcc71293bc1de4055b27d270ef1ba88be6101416cc8939877cc20b9f62b3ba2b30c911056ddf69c3e728cfb18905c821da6146ec52f3c0635644451c88be63a23741ba61853445e70b0bce80ce90f3c0676a7617f406f38a295a11353474c434b097f79c79cb08f8afef9ab280ce91cf0809918ade717f13b64449d5b7cc3ce86c067696e06ec06444534744dd0dd445f38a45346ec82d4a720c37447687cde50b722637e61d5b74414d7cc89ba21da02dc6aab6dfa4ef987686fd271732dc37e8fce79da1126189061b47e5ba8ef9a8adcb223a230614551cc3a9b20920a1977da921906e4c35143583b413e76c82d385a8d557d13745994040c331c44d873bc814fc8d3c524ec899dab08f28534ef8b98afb525bbce29a6a5a71991a76a5471a94ec2417cdbf39e37e21a95ce9920c36619470d6f38e790dbcf0ca8ac89613a43cef28f99e7030f19be686c86c43ec3be7018c356c3e6df92b93ac06f3ae7209a9744b086a54720b3be25751df38c4744939059f539e127534e79a97cd479043ca28f0cc8a1da51493895d0d9daa3c8220b3be33318c8a29a1121732266a5471eced21a2da6a4a29d27d64130de76444361277965779c15af39270ed15a49c95d01bce406c3ab61bf3ce76b0ae89610ed14524ef983b52777c22b12714744dd195c28e89c7e7688c6573be61bcec8c52948182e89613bc664dd16d3f274830cc51d2375a944593 (by decide +kernel))
    (branch 243
    (branch 257
    (replay 9 8 17 0x3264ecdc9f90ef94516d24e51599404112808c29da9083b5a7276226127436d3ada515b93043051110108918a908768d513e4ec5b8c33055983422448561776510112e8816aaf912cca0200d289912ccb261129d9a948456c33289875089b723a49f5149d8ccafe19919927ced2dcc10e935288840488a420893545b8ed4e43265fcc32761421acb73056113b16e20286c60a4eacca30c877e1d0618ed56c3a476a769160b03b5b91b969c0ed515b90ed1d2445990ed13b37261ac33bca2c983b4628dd4e4224768ac9d2cc8768b7416b08cc9612b28692913b19964c28527436d3d1215b16d77c90818660ca2a2b721935b4434888c11393b474a760c14e474a8ab0922a520e914228a5b488986c9b321860e91ba4fa760dd1823a5bf49c40434f0d9421424050d199374b75667d8c4304888efa1b1a764c88844a26e88509612229d906b521a710d744c11b91df82c3b46662b462d3a021d2888889e506189f5cdd135294a4e04a2b9b26dc86660d4368c5a7404949610e944408914276961864889299d5459043a29c8b695f07696d4e44e4d56e408964c224b76e5454044846eb52121352d38909a9514e90ed0a137559044890b266a8619d208908927d210c34e4ed09c9da5bac21a9375110c2ba248a2da69ca2861a4f2bc6256427276ac24ae749114a629 (by decide +kernel))
    (branch 201
    (replay 9 8 17 0xa38db1da1d24047693e20220286c1a44490cb52745213b4b701a54723c5085ce3f105a29352ad8e8ae6ef96e0809a9484692524f8a392115f06951c8f13e11e50c3620b21f56ddf1213223bc7484cead96e80c36dfa4e0ef27c5ba7604487951415b35451da91e44496a80851cb681ac3b5471e451c89515912c274886cc892bbca6a641118ada432d49f99141472b65aa02226b083b56d646290e994710dc62ad8448224ed27c6dae680822451ca13b495c1e444a8e74b22a2a521de1acd4a225781737cc452ad97377c3eaad83747927e1b02d5733a6f9857d6d2b70d8afbbe44ba21b9225994041ba3b477cd50509daa28f20af96a0b56e54507cd0d879515b9355012240f20aa44a8a74b22089405610ad8a2c62809610938f61d4914284fac823c835320a453b416a1556d3542d4d49d2448769208f2245482768809470f26a9120f24828c4893a545644127089515731df25786d5b404b081dae89124ae18f1fbbe2571e47cc8907911274a8ac8c52948ad876afe3321135cc6646661b56c86c6650dae6a2b72808e90748f22da0ed6e5452245b4405451d5910ed0ef1d5610fca02462b69189f956cb0a526084f8665012c2e899110123156cb092288c5458fd0db22dc9a90ef9d310118b0dca23bf22bf21df4627e6454a4744949a92c2101744b08e8cae74c645297cc1ba3c89f0dd2861b16132247e86da9095d1f8f6c8a52efc52047b32744d489f1a9404691189f99140c627d918a529225210fca526a437479444c3 (by decide +kernel))
    (replay 8 9 13 0xad9111015cc5cd590bf9117cc43eb991186cc305b85bc3e43ebf8808a11ba88be643a34e7462948220237450a230da2605ce3f49e619130dd4462912922943644dd141b20b520778ee618484c32bc5fc4a46acd492930cef2844349485ccbf9867493e0c13b4b72229d88091332211e27c4e428591044b727e4cca02564b756c8fd0fafe24587c745279118a4836416a45647492922221f7cc9151490fc830db52b989d8446518ac432d4c8222240494c522224a4434809116a61f74d27 (by decide +kernel))))
    (branch 195
    (replay 8 8 14 0xb682b661a02a2874a760f2a02a2a421028c99d31b9453018dca2928e89a02ef8304889de14d0224af36d5b23c1123726fd2756c9f405f34e43267d46fd8544c6140b549c9f56df315b1bf61603022444cad7cd01c52e9a52e8873e1b3a60ef202ad8e893b5fdf30e911530e030ad97f0bfbe6e898660ab216a0ed23cad1451f3744768808ef0893b603076ba23e6aca2a1dac995e12145415a90b2661ac23a211f9da445d183439e64ddf86423f405d10c51ba8887d488b263ea445f3586291d34060b587c94be65864110d9df48427d117e5a9 (by decide +kernel))
    (replay 9 8 17 0xf2c627c559219482d48745f31cf1132058c520c6706822690c1a3a2b9c3e027ced664dca4301890844e0d644e8c161d140474422676c1ac8c5241645301b52ef9058808e8911374202e89df019019da2b228489a2a1da4553b090c064ec1212221132425b89f4055b43701b7e242644e881b94855b80c27f80d5b86dbf82d270b710127c1d13523491e1392028a520973744b7121352508202e89213523493e0908ef9f933280ab6644b71211d24047793edfa4e1a93b4127744cc9f96fc44c22718889bf25b96a808514d48e9c1a7e5913a48895ec98c890102b5270ac9a949c9f27677a424444827e59109dbf26e521352ef8eea0d4627e61b73c74c3e2ac9a973c416dc8484c8a4efc86652711310149d21093a0218ac883544049f1732ddab44d39115585d1222222d4bbe99b4e1aa44480cf98374b713e8983a26ea26c9a021aa444744744dc9a97ccef9294052706650124214d1ba3724a4897cd3904ecd4a42568a145482c3520ad3523c93e18574489484332afa0232294be693b7e0d491e3524f8dc9a90dcba2664d4a02644b749ddf1a9436284272a2a022754a2a2877e196a52173ced1f541620232290841687d914a4644d4a4218e80a9a3a27d428a49d01644d49ba1012c2448a11913521a93f256ac290a2a22a3526ea22f9828adc92914535288be63523524a264488a8ac9c36e781f94055b1f364411540488880a42dc822a508dd12924244caec8c169383a511111372c88b08b0929222ad991372909a973ddf30d47 (by decide +kernel))))))
    (block394))
    (block413))
    (branch 119
    (branch 157
    (branch 147
    (replay 6 7 11 0x1226298609113ee89590acab661a1acd8585330f3ba2564ed1330db9d3744d4922948f39d32c27c4fc9922664f84e4a11223741476e561352648ef9f91a935ae796a25260cc130c3143e8374910fa618b544573 (by decide +kernel))
    (replay 9 9 19 0x1470b6bce998c75843a66fc51ce99a973c5fde70c71e52036e4e88bfbf26a5e757c23f7d4ef9e7744263436f3ac2fc8e79df6a59b4cd0d035286ac264874de7050ac2bf9821473a673d9134d290d398a88851dbf056a52e9886ce9ae61f351d9b73c16e18e1e4c52844f8698c722414263821ced13e2b4d34a5e74843a6cd843522bbe4a24a2e8bca2e6e98b98c51d119286be2d38131ab6f89f53cb0589491110d53cbfc066987686ea634cd9b19b1d13e2868c503e59134d2974c0c5444d323f1d13748887695b484e9b36a3b560af3ea1a9222f9a1b6fc382e9918b7e266266e0bea445a75cc1f53be0f2bea56a523146a51134d4766dcf00ad5157f182355a719951ce90a3875664a11473520bf90e27d3369c284573141b627d330112578578a11ec4f8768fa99b4e6fcc1434888795612226a5291991d13ea8350fafe25269894a22af82d46081d4c11e54a4a1053352628d49ba2fe86a6628e0c32b5291470dd15c794d4a5250814c872521222b98a1d34cd0d0c5444d366de7015ddf3e22e6e9b4e10d80c3e886c1a7c457ca16fc382ef890822662869a52d3ba21d17d5c174c285bf64c21a284c982c2c997f285296fdf307d5a71f36fd730f29a951d9b73c64cd489986293321c3db4e06a9d2285c119321a7043db0a6a5bf1ad3823a26e57f352af86083543aa6628e1d599352508c51a9094520afee89a92450d66c6a41d1244d4a1a315610434c3584d494294bce0a392262a2263a72094843529222a386eb361a92855f30cc70a399b05731cc5101886922615611bf10d56ce9b229483365ac91315110147795993a23e8ad1ab15a509da0c30c753c3826a5df5ad5b1610e9986ad8d39d153cb5a8e60c3225fca38cdb56e88f2628448769423140afc322bf06b231f8e89e58c47446ac51cd5c7e74d918a4ad4a52134db7 (by decide +kernel)))
    (block437))
    (branch 167
    (branch 105
    (branch 134
    (replay 9 8 17 0x3a6fc9f573c5849cbcedcb26ad8508bf9dad58093a02f3ab6c99ab2e6df85fce99396ac36d7322a0404f8c1a9c97336d3304e5d1814664a2bea4621df4e629406f38b0bf21e736d7308a94233236d018344e4b9be209c92786c664745392e6efc0a2e6f88e89f145256506849d0122afcba65bab6d385cd991f53ca10149c8aba65fdb941a0f99f55fdab22aacb063be744382272e89f15cc2e693ba6d38938b9ab224e24ee88938df9f12860d4e5e71390ef8e8b5660d7349c49dd322a5bad622a37e9c89cb0e9d84ccd38d3ad64edd13723be18361df3093ae660c9993b79e293f23e68cdf51f53f31ea0d6a4226d581b6d39bf5cde71f50cc8664913e55f093ae67c5a774437e49cdb0db0db244f91bf24e37e49c769158acb710122a075284f920b3ca3ca0afc8294446720a512259379e2b304794fa893893a02df86fcf2a021d4359f248986dc86fcdb1272dc6fc6fc509e7122dc986ac81b62058c514a412dc61b72665010afb3212736c24e8093edc8509f2101664b70af905bcedc98660905850b4e33224ed398222719be306ab60f8ab66fd131bf093a72e884f8a10ed0b9a02cc982226664e9101199284f98348cd5979c027d015cd2774421d3e67955b8c4faa41062ba314b8237e7d5a91277c4202d59f1082d393cb18a3d1e53eb208795c18a4ac8b9be2ad96e48ad61c1352745154edb7 (by decide +kernel))
    (branch 138
    (replay 8 8 14 0x276644b70a38d4ad6d5886d6b3062d660e4173c39e6a56b7cce9a4e20d80c6fc8c56b8cc834fa89d9b98646fc7cbba41a27701c6305b6e34e1b71f377de54842847950166428ee789db6e13e332508c169df10dc890b4e432ccbca34eacb823825acc185cc9db9e6fd47074901372908df918a5120d3ea80a8f0d9208bfbeae089dba6d3bf23720f951df9644d51f32d664c69d3b3563565ac6453b6dc3a6ef8a3b5615a31450a76c3ba23f215a9090f9a76ad610dc98630ec18fc9bf0cc94227cf93523f26a4df85087513e6fcf96456b05b4fcb82744c89423061a4c54ecc7 (by decide +kernel))
    (branch 219
    (replay 9 9 17 0x5cc60856c45680cfa8c536d730e89aad5b4e0e898eb9b7e37241ad399935204f98e62ba2b58d38dc9a957c6adbf1993a26a415f74506b323a241a744c16e4dfbceb5a4e808191534a11121a9322509ba2765ac2765aca151c4ecb58c127cc544c322322509da28e2036fce8ae61aa34ed5857c1d26ab4ef3ae60744d55cde75ad274040a144c2e650ad64edd11733a21ab44da7276c89ba489f201d12dcad3b5a76ac0ed44da70e8b4e3b5bf5cc33274461519a02b98748508b99f53a462b72c8889b52199372744d4b560ed18a1b6cc86d9aab9a022193a4144c50e93559164c076b56899aa314f91990d5a26113284629f2e890c9f56a4dd51c2840e899957c19333289abedc90d9d32313a62e674e058ada7285013543cacc8a3ba26a4284d493e3726a4af1990b9b7e1df8ac6461b22b80da7744d496e1bf744664d4abe3a241acc9a969c4526a4e7c568cc796316e5012b43330c8cc8ed74440461ab26a42e611340aafba24622e702b4e774a13e4dd0db0d52021dc9f04f9f21f2dc9863523526195e62ab61b90b7745c135228428444c5ccc2c663727d482c745e73ea6e61925146706b32568508ad07d01851357ca16643ea2e70cba23a26660d64cd54043eaf29a90f8c326e501199193332809aa748809028fac32d498a432794404f8ab20c55cc03d0c21a59944ced74440ae8844dd1865a93743a41133b4a11d26a84f8af94713e5798a1738640aa50ba26a47447450cb52629ba7cad60d599208a5083527446a4e8be63727460356c3726b4e8be680dab2dcad3b427cc54ed21 (by decide +kernel))
    (replay 9 8 17 0xd39d31d109c942cc8c19ab276b08a69059995cc416a6b56e089052cada7e4508c38c9b33068534e94ed9151c51c28ee0942142c89aa1d41e57757309dbf2b08b98a39874ec50ba22be60cd3b521334ec332d3b565ad910a11d4dd051cb993b0a3b826a58321cc70c118334e304750c1a42242d49391849f3140648e91993e650b56b0a8e4321cf51c69c9db5660d8748427c628ad1f1284bf8745ab56428adc8508dc9227cb221ab37e73d212fe14777c34e60cb58d59833a49f79c60dcf5cc79cf99cf1df39eb9810e6a83491e9086d91e8911ace96ac1b660dab5fca166527073d470d5ad66fd2713b61df36a4ed07e5473a660d8701f34eb01a1b51dbf39e5b886cf9a8e74d876e435241ad5b4e1a75ade71a705bba23e6fab723ce73d9951c7d469ce96fd7306e5a71a960d871df02b44fb72b584fb4ef386e4c76fd734841df1cf3bedca8e45635664ce78664f90639f236c4fc36f3c1a41ad4809f3e56b0c536de77444c70dbead3874547159326d3873e1b3e63e634f019cf2dcd4a8a3ea4064830dbce74441b15a1b69cd498edfae60c536c1d32b43547d4a118a35a7d474dd12b5ab0569f53a301a1b5ccdb69d874e418777d5b1df1cf6b4d49d357c3bea39d369c7cc7cddf356df8d5b063be3e651cf39bf64409cba30594707d44fb73068359f5744fc8615b906b7460b6addf1f133219387df935260dcf0fcb260ed15a27dab7446e44fb321b935431cf90c9c364fb4e60de75cd6b49d01 (by decide +kernel)))))
    (replay 9 9 17 0x1b9585d31c13326e57f352306628509da1baf8860cc54442bcdb84484483a9423250d0a39833266a4e921a1a9564664c19a9484a13b43151149d130e79e736e51c6e4c8b7e1221e4ad1e760d011010cc96a60d0d322448404c31592031ab82c905e73ea775990f964473da95ac79cd4b063526453b374644908db8e5bbe3eae78a39a739e3727d506b6e39ed4b563221f941a7d5471f50b56e49f64de70ef9f964c6e477e193ea835396fc73d83404628d489086acc1c16432e7b32904f88c99bf7e4d49928a835264de70d569d3318a1a718373cdb9a9325154ece90a386e9df3ce73da73266dcaf0396cca020ee9f36fcf39cf51479ce78c50dc9cb285016652151c73da90f99ba3326a4664d49ba808c56dc40651db706e9dd3bea3be60c52021ba70493c405f56e42446e8c5202e8a8ec99018c5062ba280915a0d40699b4e6a5e71f573c6e4266f39f345273dc10e89332459135228a3523ce73da74cce90c99b780cf89f543680b7e9c98e6dae60c337464cd4b061c1322448d69ba35a69c32490a8e60c62864a2a74a7605690106b4e89dd2b4dd0f9101352648f88e9ba26a4dd51db7484af1a7090875284628315933a54707515a34e51ce93523720f2b727e59369cd4a026484e4a39d374482df90f89f97d61b0f88f8c36fa8e98904f8a8f01ba2db9a91d1352d69ba3f273c404e9a426a58331c1a73066e8ad1591b9306909d13527695e0c956c56444ce9352d5874ba63ea564d4b067c50d060891146629834452736d87 (by decide +kernel)))
    (block464)))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1.H2 := by
  intro w first last support red154 red230  color1 color2 color3 color4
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
  have hv2 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210)) := ⟨set_color hv1.1 color2, hv1.2⟩
  have hv3 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 155)) := ⟨hv2.1, set_color hv2.2 color3⟩
  have hv4 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 155) ||| (1 <<< 135)) := ⟨hv3.1, set_color hv3.2 color4⟩
  exact block3 w avoid hv4

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1.H2 := OMA.Green14Packed52286.checked

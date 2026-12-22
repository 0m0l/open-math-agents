import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H1_R1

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
private theorem block5 : Impossible (0x1000000000000000000000000000004000040000000010000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 116
    (branch 96
    (replay 9 6 19 0x4ecef06e8e59e75ac79c76b4e2191e766dcf60d730649dec38938a357d1318710157c20293ae62310c38b9bce73cb5865c14a4202938b999b1cb336c3ba624e30e94bce17333661de73bd6140c2e62e694889b06449d63ce18744c2d4f39835cd270cc9f90a11bacd9876ac61dd30c398ec193b45437e37e4edd31bf27658418e809732c2b5bce1bf6dcc3820319ad630eb0bcee5c320b0c16e58fcb7e2c261dd345430e79e1960d0305cdbf12766cd393b3066e82e666cc19126ea5275a9e04ed872e6df89d9029e713b74d05ae63ada70f39a730e3ae030dfa4e3acc3ba6b58a2b0617312761cc18eb815cb8c4416b99871872e6c8bba0b516b375c10b996a17369cc196b3743b47d28ac8c1a12736e61ced1bf08aae660c61d3b1d6d39753742e6d68c91f5f9076945646290515b716128adfae6252112af9d60db8c8b9e75ae64068cc82cf38eb73d874ec1291dd586030dd1d6e9b0e18774d0d85858780dcf03e8939871d63ba81929376033a624e1ba759031bf7763379d6b05cd611d62e687c5ce331d6a2876b22db840c644534f916f05ae6f38a693b0404db5847d61c1922266d8eb0d22c23b474d011923eb0e3a62e61f2c8a6b1d62e62dd0330f19bceb5b9620b61cdb9cf14d2ea73d291cf515838641131dec39e711349cb50899da24e30eb0986a288350c9f9406e090ca033f2b0a063ac24e2e6e7887df90db80c818eb69c49c759035adc13759b47c66c3ac81b4e462865830df8b9b3660d030fa5a88188927d37 (by decide +kernel))
    (replay 9 8 18 0x25225224e5cd1537447c288b0a2a1291bab08b0a2ad488aa0218730a375613247d06e89c8dd865610a30c903bc93c168f406eabef3c8a49e19584c8a722a9aa06e8ef30f18a1917330e4b26a461c5cde78651f6453917326e0bac1a1758350366c79cdfae617530e8188185d50310c9f940d731ecaf0d4a0635a74cba8fcae69398730dab1d6af8ba85cc8f94f79d6b16b2ea9b87e56b61dcb0665c1079d03266b59733a6c8c1a2666fc2bc6385794f4cc79d0366ce99737e475b4e34e4dce9840c75882ce9bf2578ef69c2bc77a4ec28fcae661d3b0ba9cf835188ba9cf86583404b522420633241ad3a024a4864133945a7834fca2a04565183479cc39cf8657307e60d69d1f51433641ad3a9e57c462864f3a0622a5a90c894bce63ae610313b31d730dfae64621275cd0fb361bf44da74cc8c45cc9db4e173406d39871031559b1a71031556b47c8a8b98df9b75ad29834252b9849d7366e19375397043b41bf5cc9f4542d48a816ad5a2a769de2767e5189a71da4a457c6fd731a95ac266778d4a9e7e59b454dd5843963bd870899bad391882e637e9d9cb61e0b39f0c9f945444cb08e7ae672c4527e57369d450e995f1455ccb51a71e757c356898c38c7455733542d617331d3b4545ac40d731542d620631d738c45ccaf8d59e753c8f82aa524ce0d69c455dd37539644a1 (by decide +kernel)))
    (branch 80
    (branch 118
    (branch 176
    (replay 8 7 12 0x8986a4af4cc05b9de1aad39a92bd334541466a55f11f352c38c39cf18779c15ef3a3ecda0627630e79d4f0f3a033bac3a3e3ce5ac9d89d901abe33230479c819029f91f940b15a6657905a1b4068ad1e946d3b56778818454a30a7b4e41686d872bd33187266b58f38a7b0f0c8f3922a1b45216e305f969c4558744c7e514901c3211f2d70c982c8b96878324af1821923cecd8c38d39cb336f39de3ce3368f982818578c14547740c1645cb8646fd1e9dd036f01c2edf9cb8651543d73 (by decide +kernel))
    (replay 9 8 16 0xc186a5832bc8a861cb9c326a46a460d918a545082cfb1de3250cb0a28d9906ea9e3a2b983326ea9e306898e09d1432b9a1e187665a92d41ba404af16a4a42d42d58522a375d15d42315cd1f1de192a78c28d5ae660d0f077b0a64515079ce78b5b970c99143c5d472cba877b4e61d9923d452c19148f39757448ccbac32b9a025a857c44c325031874cc87b961ab3748a829ad59157cce586ebce87ad62d6cd8e09cb3cec1a9e3823830c86e8c97448350c9d11d114f2eb0cb32808a285350c9151850f64573079ca7a061de93ae647acc879e0d23d7e583060cc307b4cc610f219b1156fc40a93915332d3ae622a1e55f1c13f279d8344c9f23117330a455d132457c266a7b364ae45473d995cc5ccc3861c44d75484332f3a664546dcc3a06a78cc9159445159172e1956caf3541bf13e819de1275ad1f0c944c4ecc1a9e3221de1c13f28a5a72d68f94f3228181276fc2d70cb9680b326451314f1b747c36e79d0344d8357c17530681a2630a778c28f98d3c06406f3ad6382744fca1919979c69cf38d3aeb01a068f88996b53d9b077a023ba79d05853db73cf0c87451f66d031e71dd2be41679dcb86423c79d1f66c1cb1f3356e8b6eb5869d6b66c9d9de93ae62d607e603436d3c628a583089889b96ba90c9d12317048cde75ac462e0b06a7879506b82356276f3853c66d1f79ceead63ba462946051016ada77451483965adab11f29e4049f57579c775cf666195cc60c5157317333233273c35514853c61d1f8cc332d5c070bb9679e195ad9143cc1 (by decide +kernel)))
    (branch 106
    (replay 9 8 14 0xb0a524545cd130a78d395e9987961918383485d4f40c41ac1a26106b06a7a1e0f9ca306ae60c351430673d4540c898b5906b0687b2219130e8aba28085ccb5863b3618e69d914e4093b36e0a720aad3a6616a5ac2d53343c332c88ccab613353c4cda724e6657340461c19b44cc71cf49d730c714677846279c80c7ce338351f322b58cd8b58db69d7343c5cc28cef4cd29040d5b70440591173080a263f22eb01a3e20240d5b70421b82d016461960c5d461d6b2b637e5ac5acc71a7276519f95cc43238306901ba2c38b5b4e81874d5f30618782cd3ab62c21a743d913a2b585182bc2aab6e0861d5b266b0b3677a2a6e8c384a4808a366c2d4c29016fd271730b9a4e53d9b4cc2d42d5330b54a412966d734059913919930e2728c5df4cc8790172c1734e49650131c4624a4665014e4a30baba64a503173252139154949016641734a59927d33118a264569982d5734a43f31ea0287b4e3228f4382c39cb19179c645cf865830e58f2b4e30e41674da71733062722aca306b821738c4e5b222ea4a305ba221f61d058cc9cb85c665cf8645d419243d7569df9454fb (by decide +kernel))
    (replay 8 8 15 0x6a47791322a4041f65cc704d495e61d2921930e60c4062951419b1a960d4f20b1037cd5b31c47c8190f2d59918725240c61d011d1093ab65cd45173664332332cda3e3228a9de1de22a4044548fb36cca06b59823ba57cb99019332e7189a90948878ef4ed73044d18b7ecc91525306857d5b115252b98c3a0311f24eb9b370cb8210f18e462a2ae60819b6b9b4e0c39de8a830f018dfc2e43640de7864113206f9b7e252f3c1accad62be23169d6b3e5914e47747e43bde72e70c843ccda3e53c22a608d398eb9c623362be5ac8c489b3643ca7bce61c66c87b4e1e75ac8c5a7352206db918b363051f0b9b3280861cdbab63bd15745751d11e730ecd8e8b4e43c37eb993b09dbcecd8e88665738ada73ec0ccb4e93ae648ac390f7742e661c4cd9b3bd290779731cf37e74d6b0fb1de53d9b30d15584dd (by decide +kernel))))
    (branch 110
    (branch 96
    (replay 9 7 17 0x1152022062c273d0f36c3228f8879016aceb0e0b9e2ea2be4dceb4045d4b0a2adfae622622630edfae64dc5d4c38bab7e8f861d1f1615cceb1d12c261c416a69756fd030e9a4e5d437ee9b0e3a66dc51475b7e30e3ad7547c584df9751cf2c2c3a061996fd3730d5b047cdfa022ea8aae620222a39e8fb222eae0b0e9d88993708091536d7311326e3a6c3831c1f4a340474c519f94557347c3bc3f2b99d34553b09b93b74c3b46fc9b93b40573105ae620d70514c062e64edd347ceb1730cc99147ddd20b1c1462e99dd1d1383069f94544dcc39154ed0313b0eb1ab128a4547b0dbce74cdb0db2761b64edf94557343da71c10e9ba2c38ed1131d624eb99371371d31d6b9b3280844c30d8756cb09911275cca78c39de8a8778405d353c9b8405d30d3a9e4dc41ad3a0238294bceb98e88e9ae62e63a2e9a9e584c8a2a8781dec3a2a30e4559115f1cf8642e687bcecc8666190b9a03865e770503080ce9b0e8a8e883baf9a1f068df8af9bf34f06a02cc905a3311574ccc861e0d3baf9849df320643ce9bcec89189d31991993ac8790380c73c74c37e644c330e2e674c5ccc393e7590f8cc5cd0379c31cc3861c9f3ac878f3a0701c321f36660d7051f5ac24eb9961049d5b30c9da020ccab680a062264dc26e759275cc61d3b0d39d35cd0f087ae6585150cc9d339f0ca06e08a68df9e75ac21e49c75c0a1da3ac818df9e75ae0d8c48cd229757e482c82d0fb0e2eadb9cf0ccaea73c86d01ad6f386646644a47779d6b39e758406f3ad673d0386514836d731019d369ce79873ac6187e5d340639f0ca0620b5cc8c461d3ec1af989383b9d7018f98d3c0681ad6e0a3ecd880847ce996b43d91021eb5ca306b82202332c88808b9a1e2ea5ad1f2521ab30e809e716b2ea79d0f17530e79d034ddc186583 (by decide +kernel))
    (replay 8 9 13 0xaf3248348356b35615ec1a1ea68df8dfc329c87cd8729a5d460c2e653c5ab324dd75865a919b0ef9f6d398529a0d22e63c8332b98aa0aa2e660d1528c34ecc9832d4893545cc6aaea8090c92920d252c2842e22a87b4e34e6fd0183457e195cc432af879ce7c32c189ca1935243d7353407d5ccc1a0208aae62a81557322a518b9843c43a06b59832d4893542e66a460d0f05cde730e8f90f26e60e192d5757040c7206cc8cca52f383ad7308190f5acb9b32d388a90330619916ad39830cca4e34e79d0319943d6b224d56446dc405ab1dd1dd69c6dcef9dd1b78655b252405731871375cdd30fb30e356202e99d630e79c3bca7bf299879ce9a6e3bd0366c2247683b4af324808d385abbab9b3212956c5accda9e30e778865bf3ba7e57345561 (by decide +kernel)))
    (replay 9 10 19 0xef19126e2d6432c38b582bcdb69cafb564ecef08a9379450cae6879da1f415e47cb9875a51664c1aea079d1f5acaf815e665a7224afab661ced07b5cd3940457ca788197369cc188f0cc9832bc60cc3a063e94d01998c45cc2d451b0f0ca3e30a5ac665a72e6356c39f6449da0fb072d8730a7d95e768fab09920819830c39733065850305aa065ccc1a767783bc9399289830cc39730ba98730c758cc97340d9b2d4c188088193b5cc61c7590366c5cc865873256147c2e67782ea5acc3a765cdbf0cda9e61c1b6a7b4e1deb58b59874edab44c5d487d0ca3148ab08775615ac30e9d96b20d5cc73e196451f30687879c24ef3ba20eb206e599b8641edab2bcc189f18343d373b48913721e60c4dc3258721e6d843c9b828d871d36451f19120361d035ac6fd8316b3061ec518db5cc2193a6ccae660d3b3bc7d304080ac26482d5010c189db0e8099220245447afca19452c1a1e608fa19218228c61cc18c19275cc49cc38ef4ecb5404306a285d5033065aa6e1152d428c1f4454c307d4ecb540445480861d3b173276779371f4203189188dfbf32281f5732ea5ae0d1731d30dfae674e1f1873cf19a763ac61cb999173c79ce7b364163a6c39cf3ceb589156118718720b5ce173cec88db9873cf19893851b0e79d6b72e1947cc1074df98350cb068786657530614d3066fce78fcb4e2aae6049d5b2d674cb9b4e8a98328c27221e29e81b3273cc3ad61854e4999871d326644c3bca3665a70d3b32ba89398734e21e61c73d274ed733065a85a8cc8dfbf21736fc61c2be43e3379dcb86645584fb224d5 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block43 : Impossible (0x1000000000000000000000000000014000040000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6793ccf0799e5f37c1e6783ccf1799e0f33c1e6783ccf0799e0f33c0) :=
  branch 117
    (branch 136
    (replay 5 6 8 0x2ea25216a2b50d202b9816aba9293742b50d202c285a8568dd45561 (by decide +kernel))
    (replay 9 8 17 0x29e29e648a3929064a26af8768f921e29e29e87992d396acc853c81b3216a568f96442d43be1ba1e5a73ec18e6e87957c336d38949ab57cb556c3a663831da70c757c9496a186ccae634e43c3e43e4790d59f140c224d5a3e5aabe10f4346e83e55f29e56ad639679c375a70dd57c434ad1f2b9b229c813b11ead89da9e2b65cc23c5182ab4ea793b7c4dd5d46a84043246ea9e332064abeccc1aad9375d40fb324892021858508786dd5f3ed7564453411f11357c9d8cc8ccc62d3aea6eab66149b8c2992f895a9085a8dd0b50404a39f644c77914a3e4dcc38f2569f22022022b46a8a39da7d8dd0d51da2025a8dd5cd3911f30e15f26ed5987794fca2a16a2766e99121e0b5405737c453c77877a7623ec3876be264ac212949c2761f573093a1a585293bc202afa26127356af99b11321ab98c90c966424e332d5a1e5cc5cccc9ba2e614d5ccdd4345cc05bb965356b33610596ed3ae6ccb56899da2763bc5cd131732c26e89c8a6a1e86a52a78cc89d9730a6ae62023e56b6acb09da2ea3a6b0a529b89485aa722723742d5010dd202cc88089d8fac284487d6455f0ccb0a644226af86ea7619964cb993b23113b8cd0f3a6d3aeaa78405731b722653d9b0ed15a9b8568c961c66c64be2b084484dc9c8f220243c9b912868af93730e6642524e50d3bc7d1a717379cc29910e9a9a2e61d328d271d369d4f664dd1e734e3cecc81bad3aea49d85086abe0dd202cca4e20243c6e8c9034b324f86499b1dda753c30ef8ac22023e4b0a6e56ad68f8df89c9b757c40c8991f29e4359b1011853242250d14f1dedbad614f57c6dd73185325a726e2be1921d5a703a91ecd8448f2b361d56b094b362e69ca2626e2be66c6b4cdb4e336b5a3e1a737e76a2623e4dcf92b42be3e857cdd224224ad4345d42242765a91eaf8b9823d2757c9bad609d96aaf9372e6d387d4059956cc1 (by decide +kernel)))
    (branch 96
    (branch 135
    (replay 9 8 16 0x4061f187d14be6cdafe644b083e5911d34dc0dd14d2b5f347c04e519c1a8a51f7cc8943480c1dd8ce0d06e8ad535f17cd035fc3bc36c7786d95a8fac2b5847cdd5cc4041465ac7d6443e5370ef0ef1f447c47cf9252618e9931901a0d9643748350d10d3be5113926f14be6b5afe0f3a9a618751391f47c9291da29a80ae621a4044e4ed5853b066c9d9ba0552250d0779733a69d8f99e75ac7d4e4cc88687d3322e62e6d393b336199206d38cc8cc8cc9ad864c8a06f3ad66ea3e1f31a77e45d4e9a76416324f88374bfbe6dbad681a2a2721374ed751012ea3e6f88c989bbe69d97306eaea1750fa9ca1ad58664664bac66645a747c32429a6e91997f4353919932230a5d4c8c668fbceb58b593b192b09da2e6276bf885de510121a3749f49660d452bfbe6202f3ad65852953c0f89993f2d39ba1f940a79da739676aea1ba4a55f0a10b990f9e72297cd7f4e4949ba1ba8081dec2ad61f35ad7f2e676a9a21a139375011da1ba86c285cb1ab2eafca2ab0822a5cc3b43b5e76654d2c29d89c8c93f21de29a6dae6332332b9882d730ed25277a76bf8f89f9585a70a685b9bf0c969d99404375292313e230e1badb8db9cb85e191f1904fca2a1ba5343cb0c9754a45fcc93b4356768a68905914e51514d4a4ef5ac66494841a8f4db665010dd1932fe6d90121b18774d294555f1f513 (by decide +kernel))
    (branch 155
    (replay 6 8 10 0x8a8768d28089088a8ed44c94889915584dd1011011754544052110140cdd1151292c28184ed0109da06bfa4216a899da1295d50d2242ea665011f4226769012223224328a5613e4ad (by decide +kernel))
    (replay 9 9 17 0x2025fd211611752c29483e8ed0ba8fa94afe819de2c21da2be2c2619993744544a476a0608085ab0e206cdaeaef81a60d452bf820216ac3881b36efaea2315d44a2bac1a8a57f224c34342c2c39dead82fe664c32d66e8949da3964a49d88092930c2d64ed01584ef5cd2710115a080afe61830d7f66cdd06e8c295a6d84343bd6136d871850dd5d59b02b46eaea0ad3e57f0dd4055f0376034161ba5aaeacd986ad82021993e650afe224c3434768ef0774893ce6190130a1861e78cd0315f7cd7f0c39b6b095a2ea644bf8a31f30c2abf018c8bce5fc6659b40cdd5ac10ecd8e59e75ac252cd86eabe6183e6b59deb0ae6024e61d5b2fe5a8f3973375751730dd6dc61c7d64436e9087785aa0293ac26184343e90161c5fc37539202b99469da3e0ccb2666c5d57330e808404ad0b9aea6ea7249c61cb98404585294853b3bc0bfbce6dcf985fd5b1f35adbf17574cc71753a6186bf89f2d5393320d59f14e4d50d55fc648b09751dee985d4b08c32763e6b59badba2a2725d4cc882d750bac067cc645e75acdd47c6fcdb89cb4e5ac0dbad66e8f39b721a6da72665011e737e199404c89b772c664665e706da72f8b4e76ae622a1e73e6bf8f9b6ead9d31f115b79ce9b4e3a6e586ea76c3a06a7815e868a111e09c96a6da3e13969c949de1f91f94ed7553c53c77a2908fb4e5ac7e4ef7c56161c2d61f1405a76643368f90e905c329057f4a437ea790599b47cc3bf21920fa375290a7b321e753c5ad878646644eca6c3233227666c535bf864af5fced0325f914d27672e191a76651f405210b09ba0434893bcb50a6a066e84ec664c3ad6778fa8f840d1f16b19b6fcc716a80a721f13b466c6656b3743366eb0a0f89de1aa3757f5ad6149d7302d4f947c6dcc3a5207d187375291bf3a616ebf90bc327c4cc8f89d30693a6c395e80a420dd664375290dd405270af0c91badb8f8b0e49c3746dcef28d1557d13 (by decide +kernel))))
    (branch 156
    (replay 9 10 17 0x4447c87cc1f609f6514330dbce81ad6a78cd817f705f38356b44d990ed7c48891897f4321da325f1222ba9ba1f14450d0c721e0fb40c8793b10f1f6938aa0a7a1a9989d94635429e57c938d224e3c98e029ea3aea4786d8f26a829ea39aa9089d92728c3ecef97f24e1df57cc3a9e3a649c89ae6639ba11243418e29a57c57ccd97351cc3224454690ed0c222a3495e034ad6b98a6a2653cdd5d50f2b40f9a066aabe2063ec88879cc39864455f53c375132d5011a712161c9389d98e0f26a844c80c93a192fe226c3a3e1f677c7757f11361d0d3e480829e77c7ccefafe7da767696a089b0e8f87d13b4342fe9d9da1da43444d873bcc90f995e3bc31c77cb549c0d251cc707ccdbbba2fee998e79d032193bc40c3be7d96a93a766e831ced10d32431c31c93893a265a9aa0ef4344043563a67cd7f4ed2105aa7630e1e74ed7f33635ad395e999f615e1e70fb69caf4cc5cc9da0215e40477b0e8990f1b7187191242bfc2e79d03375f10f2a261f63bc3ed1328c5aa1b0b510f5ac30f0f9a71b75ad031a744df145561 (by decide +kernel))
    (branch 144
    (branch 248
    (replay 7 7 13 0x1aa1427682b6818fb1e71b70af2312fe354b569d5b0f390f2d55f44c40c36e6dae60ed43c81ad6a78d26e83bc899aa17f43c899da0bfa1e3ec899da44a9a1135ccbf88a86dcf3ae620b69cdb9e75acdd53c2e63ed7f0f39b72bd5f034e579de1332bcfb36e5ba9e49d5b0ef1b71de76a76584c9 (by decide +kernel))
    (branch 268
    (replay 9 9 19 0x44c3bc8fab65cc9d8ad97353444ca6880a76bf9371dd276b08b0c7a7c95a36e16b33686d13081a1b82c40d6b3a6a78a7866c638d2899035fd990fc901b6e81856d2706947af39870fcba680cf3afe28e3a686d018b9c668f861ab640ccd880ad6db93b3e5751c11016dc1debf877a761426dd731c12e6c3a52b09ba1736dcc887794721e53c9bb960f92b450a76142948cd8ba8a7b56808cd8cd87db270db0a2ea0b5142f3b2687847c80a7653d8703ec66d033744ed010dd16a89b5619b276f38638b585d935fc66ce584ecc782c31d015cd4d085cc3a2637447d3b2d443c7791f21b44cb9880db74eca1584ed14f2fe3bc24ead88983ea06bf881881abea787687d5cd010afae6080b6eb9a9e6e88089d9da2fe53cdd10318772cef584c91010e09011a44043c8648c28f95a3323247d01e75add3276ba9198f3c363ce61d3b42ec99613228f8c88c89da29a80ae61f93cec986d9cb29a808a69d31612e6c39de1e73250353c2eaaf98708097330e81a9e41624e85c5d5e71756de331994041b75d5990c953d0347c206665731151b740c53ca69b74cc51abe115206a7b0e7783f319a032571038cde747c5d4c399940449c29acc8ccc66f3893b0e778a789393b3be3d1018df8db27719a3e29a3329d9de1153bc3250353d1ec2e33249c9651ebcf0db26ad89384ecdb5cc6643bd3b64c276e9874cef53c17330ee99de3f328c5680c2becc836c9d9f28fbce13b3bc4ed1f6dd3315f1da1de9d8b5a9e81afe05346e9b73cea7aea5850f03bc81b6eba86dcf394d82c2eb05ab6ccabe3825858719b1756dc51c93b961756dce5c1623e3bd870cd834b6e6eb32b98ba87e4f3aeae587e4535e753cad8c8893ab64055f14f5cd991c11cb585871612be664584b9b970bb263a679c5acafb6e1e757c66cafa9accafe899426a8568949c137511 (by decide +kernel))
    (replay 9 8 16 0x87ad68fb3217316a348cc9f2ba880915584dd0a7a02252332a6961284ed0a11011f457c44c80ae66e96132417f11374e3d5843a64ee3d1928a83249b8349bb0f83486dd6b0fb202e99132767cc3a03b57326e13322653cdd47e059f63107d9130c99f69b8c93b43e5910ed15b29e5ccc92511130fb1b672d4f14f26eb5c7f2ca030681f6a78d5a263ba8c429eb597f8351f37453c3751f14f1df1b63bcc8a767d88791f2053ed7f034a1e66c36d7f44ced535992b440422a404690404616651f2b4664584c91f40db97f30ead96b2766ea2a199173336ba828e3254f40c3365cd9919257ab66444ed7f47ced081861d5b2e6cc9da3a624e36e74ccd8afb2661cc356d153bc27629a579275cc8a84a451ab62065cd4f665010948af12929a80ae625232587043dab20d16b43cbf99b23d74d757e51505acaf8fa8a81a5a705ac36af9ba128927bce74d6b43c6448cc5a8af40aadabe4a279d0ea055fd4d66513284d50948b0a2a6e8585152b511 (by decide +kernel))))
    (replay 8 9 16 0x1f65fc15aaf9a747c77d01584374ef888afe40c5fd271a71f387cbfa3e6453b0ee9f943293a267c834e79c64a7649d611272841f35fc8648f40c66cf9a3e1dab99134052905351f076aea94894840c5d50f10357d29535132841aa325030d519287821eaf9ba89a0217526e44d0d040d472be28e40d4f5d4dd4459909494240418e6187ccc32266a82fe7d96b03c98628d5b2264ec76942322569f210f1031cb28cfb53cc90d54a5752220790f92851323d1114a57558515 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block3 : Impossible (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 210), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 172
    (block5)
    (branch 212
    (branch 116
    (replay 8 7 18 0x61cbf88a8eb87e415844825fcf96449451e8585152b5111330cdb0e4dc7cd7f47e291e72d64dc79c31c5a9e760c70488be6bf8904f90b54a591024e3ace5c827cb2244575834644b0814f0c718636d7f79d331e740c39ef3ae6af81de74c51a4eb0a763f2206f383ce99abe5ccc726e61d4d40429a4ed870f3a9e44d5f0af88fad656a6e14d276c3856a6eb99d617358424eb094f23e2229bad65fc2fe5acad645dd0a28eb20626623e759d361c5cd0db9eb089baea1375d43bc3b53721b47d61103252bfbcecd8db9e708fb6e61cf3a9a30e1badb8a685a9035fca7bce948a68444690c256a6e3228a54560c79c2d48091f24eb08db894bce15ab08db9e753d750ed16a0f91d6af95ac88242c98dfa8a28ac1905905a423ac445455ac585752b53772e19 (by decide +kernel))
    (replay 9 9 18 0x1d14322c28f43ec5fd13175815d10c19f96641a5611835d6193744828a5dd13b1b651c85cf3b963bc75c328f4534b097517560cdd229434f9072e1958460c6eaea8088a50d0f90f91134a429f0d9133370cb323229c8818f920243e20210da26f3b370c915745750ee877973206cdc322528aac26e87c9150af3228659912c991432cc96a1018645a90d2520dd2bc5a915745750375210dd28c79cc396b0c894a2ab09da5090288fa05175284ed17540466ce5844d2126e9d8bac1a8a8b088ab2229a24e2063ad3736e79dcb5d4c1817f9f561081b363323cee89373ad753745d447c898b99de3ba6eac22ea9b8b08f3aea0b518e9da3d5fc6dd377445346456b32636e79c9baeae589b8f276a430c829a3ad910ee90fa0b2d6e5b22b0c322ea534c1844d911730dfae661cafa2622a9b8b9c3e2e672c9db22b0bba3ae4145203acbfc3290b322e63ce37e2e616a7793772d21865618f4f92b45fcb5853c568b521a40a6e8af97329e374eb07ccef9ba9055b29e8aba2ba83ca3ad132ea2ea6ec32b09921dd1d686834810144cb557ccd90683a91f7756b2192eac18b0a2a509ba1ba4dc161454fb17330623eb59d63087c8e8a19455912b511 (by decide +kernel)))
    (branch 116
    (branch 162
    (branch 200
    (replay 8 7 12 0x5348a9420f23ac35afca2a56918849c9c97374c6b57f8a429a154a10a6c825a8508b59642036fcc1c822e72c9ba0bfc06df8b9b061870639f64cc75b4e6eba714c1a94857cad0e9c2e73c5fce78eb6fc2063ace7ae617380c6fd0f8dd8357f79d290d511380c40682d7f614b08fca1b15e4cc86dcf1cf3ad731872e63a6c98e98b998726f01afe73dad4ec3ce4459320b35679d7f11491180dcf60c58479d390b9bce2026a9120b718eb982e663abe61d010c3bce76942304184ad72e19 (by decide +kernel))
    (branch 176
    (replay 8 6 12 0x456313f218521f406bf844d7f2e660b5af88bf9372660ed3ce61d9b26e0ed66d7f47c5cc9b87d901a6634e6b5035fdf1452173454112cda3efcbba3f24dc7e476a763f2b98a6880a7623e226998eb14d3f24dd155cde517307c8448b54eced0ed23e5ccc180c57cb98e9a031d32e660afef8b5a2262069b8bf89393713774cdfae68a8af98715f374a78fc88a90315ef8a035fd330dbae61f9406f3b3661c22537036c9dc06305ad2573ce80d9b5fd1f7745cc5cc80a4e10179cdf9de36e85cfc8808ed79d4f0fb0b76dc1d38cdf979d1f0ed1274043f289880a22a78df9e71f9406999de40615afca3ec38448b50fcc1616a44a2913b23e36cc12b53772e19 (by decide +kernel))
    (replay 9 10 21 0x6fdf917f8341dab982845a8b99832bcfb1d62262e636eb5a2a60d0353c406cd8ed1132d443679cdb0c72dc76ae68f9377746fc6fd5f0af60c79c8f93b2be60d7326e15f19b3b5130a11bf2765a815c4fb565ccaf3ec5349d8f3ad666d03306bfc321bf0ad60e194041152025a9421f94550c95a8888a4fcb5a4a28a4b982026fd7330e4dc0508dd69ddf39e61d9b36e999f24445cc80db74a64101822d55f8a52974c333209d31013a6445331bf0dd74c6fcdb9d353d295ac9452ba3315a1ad37eef8226d5857c9bb564ed030efc5699b4e5ac44cdf9152223be9991f66e339047e5d35fe0d0b9882de722974d5f61474cb9901a0b6b43a6fca0366c61c5cde772d1f0db2e62bed68c390591179dcb18736e444e7b361d36dc404888b9a031d34363ac48a578eb3ec88b9694bceb5a9e4dc19b2d6e9bf23565ccd6bcebfc32e08142404608c9222d395f2311bf2023b60d1d337eee8ee880b7e8a61910ca02888af9cf1012dc1276fd1311373caf080b7e32482cdbc32779114cd6b61483480ce98b9c1615a759378c440456a2217326f059cf865830a686ad132222e61e75cce99118acfb199089b5679c1b6b995e2e65b9378ac9d8cc8f39d38acfb40c6647062b20b0f3b33159f64453369c8c4888fb60c18e2d51302bc63b56d39f6076b32dfa060cc9ba2d5a74ccc188aa22b5c1a0c920d43e43ef99f69ca296b4ee8e989d8db15f82d14b0a13b452e9a036b4ee8b993739ec1c322e62e6d6831d1335a9d906864b5a1011da898e9a036b6193bab586db0630cc15fdf1 (by decide +kernel))))
    (replay 9 9 15 0x2eaa78dfae615f6fc3ce85dab69d7f8c50c837eb99cb3369c8af94f04ee3379d7f865291750e9ad61bf1ba2d469ceb53d730e98b526640c6fceb8a55f4e429e47de70b9a9edb8f388f97329edbb964dc272af96b15f72e178659104ee0d7c46dcd69cb3061293759b17f1ad30626ecdbce87d0b866c75a263370db9e09dbce89a170b54ddcb57e196648a424e4ce293e224e4ccbf9f62529b8999275cc8a61f6b51e84e429e4dd2923e74ceb0dfa524052719b2fe645338a4f8c6226e27673cb51876fc4a4909330df8b53bc9b9d635a93ae61de16a899010c8a1f6dd1f03a6608eb4ee0b2d622613b82d331d62d620223e4e4ed64cfb0c8ad681bcea78808c90c95cd270af8ef2023254f61c0d256a6ee5c32b08bf8c91372fe704a6a76016b0c8db30e818df9933ec60afe0f896b40d7f081afe306c398264b3264436c7d89b9e7864063b7e819731bf3ec9dafe41a5cd0132488aeaa783b45cd1506ea9e2769b89b94f40c2fe2d69b99b222a7a2a276276bf89d8dd2fe444cda9e998b989dafe66d1f2b5dd0374ed17f3368a929222a7857cb997f4cc80a771e8bf8a793b6dc36c759372e6df866c8193353c8a8b998747c47c8aa6e2ea4dcc3a0213747c6fc61c8192757c1f6c99bf4dc8f9734047d72e19585f9 (by decide +kernel)))
    (branch 162
    (branch 200
    (replay 9 9 22 0x3b46087d90f17327657d1318221e74d933542d45ccdd11f20643c7d8154fb5ccd5086de737e819da0eb30447c818fb2e6e9c521da3a66dcc38619b715f7cd7f3742e640c898819f32e661d3b2d4d506ea3e1b6b985cc186bf9dee9a7610f2e6d38879874ed131d660be29c81032d53b3266a822a47c8986d8779134ed0f10f2e6818534f8afe27672d933ec8935421b57c6dd3b0af93b5fd03224dd4e61905a9d357c5cdf144457cb991110c8b53b4a10c18c18c19f644c40c898fb5cd4d1010cca2917332630a80d7f864af3b431cfb219079332b98e89019f31f33ee3d07983437e8cde74070cafe432c1a06ad915284199744a108096a14215f2e660d012d6598341ab43672cfb079ce7abe819cb56cb99423ac2fe73d012d480ce78b560e190b5142206c1c52449aa35674ca69390d5abe4ecb99830b9a7301c322be2e657d9914212cbe65aa9a2e61bf5cc49c77987186ad9d317351c44d3b0c733248319a3e2023e679d473a6578eb1730b51d644a1e37e8646fc86e1979ce99f6c9836d733a62265cc36ce9c661d344c3ca332bc74cc356c44d3b0b99d379c13b8fe591d330df31f38cd1f17343c31c28444c8f96acc9f6bf85cc8f836d7330f0dbce18e0b9cb2ad8b9b26579873cf019d306dae6878638508b996acc9f63ada720b1d6c19ab068af9731f330adfa190eb74e2937529 (by decide +kernel))
    (branch 176
    (replay 9 8 14 0x22447ca11baeeb320dd2e6304638eb74c47c9b91307c8c11da3757f11f226c3be6eec52173374888452e996a304f97e422647cc11ab1de43666d153320c91011331d677abe47d8772c3e4cc8e5a2ab9bca1991da908df88a9995cde5077973665ad1b70c16b40892d460b5acca761736dc23f0f9059331d687c5cc99a1eb5b0ee581731cb47d8726e4480d5a1ee5a26c390ea3e509da4366ebbb0186a8bf9ba5cc8883bc9b97f2262423bd4d1aa448bf8af887a76778f39b730e899421b71b766c57d14ba70e9ba7cbf30c817311521eb58b590f44cc116b61d14a72e882846a85cd39375212221994341f6768dd484c911f0b5a264dcbfa1e3acc17740dd57c87982080ba66db0e43a648b9840475abe30a64bcadf82846aa4244430a7699216b43cc110db0e37eb990ead66ebbb0c85a99910d0809b61b681887d14911206f99f640687afe5ccc90768ef5fc10180c3bc56be6bfa1e0eb0eb49cc95ccc16b5f1 (by decide +kernel))
    (branch 248
    (replay 8 8 15 0x15a1da3e85cced077ad6819424322d6e8a0216b37460c759871831927dab61de3add31131830b5a26f99d343c1ba4488994273c2d436ca1192f98c181ec324af1b62dc897cce9a1e81874cc188c5d17ccdd3ed7f5343bc44c8f95a15f2e68a815a1f58514d35a15adfbe6899dabf82e66d844ced4ecc1afe0778fa7689b94f20d5fc3ba89c32454dd5ad0f16b15a758224db404c1022664b0a304ad1011d63050d444226bf85cd13074cfb2e7188818889213ec354608c93ac1f680864a8e20d79d3336c2026d85ccdb0c940c758b989395a324fb4841b6b98eb3055b8ac1113ecd5111192758404508c90eb30488c1a774db86da7087973202087a06509aa1ba434758b9a1e6087d90d4460d20b42e7941d660c3a1bb14c32051d0f3ac6fca3a066e90d7756b0449aa305ad61539 (by decide +kernel))
    (replay 9 9 19 0x44c0fb2e69c8818a69f65acc9774535d115f106a1e29e818c15aca6860b070c8b582bd73432534fb1de508e88c1c3241a2d657cdf983864c92b43bcd507da9a2b4536190b58a6ab65fcaf1b61927d83046dae70c94276a421de435110c18444445d32b61d3cb0c864d1304ccaf4365cc8cd01a1b2e62a9b65082a9122e60ea898eb30488ba280b321e56648c5291ad222fca2923314d944915f90f2b33209019730a395e2d6758c774c28474cdd4a6298342d47946646140ef40d85484d53b4a1050a0233230a509da20206da26af880ad64ed7f26e17336c1b6b9b961733bc7957f4ec4056b43c7d0b53acc1080b321133b47590f22a0ed6145ccad9d62be30ccdafe8f9820ed61430a76844ced1b730e778eb21e60ad62026a84e4ed0899da6086654d3557f4841d460879444ad0e997353430a9c8af8b9a9a9086dce7ae633261cdb9cf24226e6dce7a06ad9f21b739eb9839eb9bca80d1f4a59b057de54e4226af8f2ab64ecc10afa2615f44c226af9f63caad95e15f44c61844d5f0db2b66a95e9990f0afa720db2d44f8c32b62021b6a395b2bc3c9aa8193b3e42e6a68f2ab61bf534fb27607b1b6a686d95b3549da069086fc485d316aa6844d5f1bf186ad93b30514a521390ccbca1e4f920b1d385ce7a4281b36bf82fe4dcb98b98b9afe81b32f3857c8793779e035acdd865c1 (by decide +kernel)))))
    (branch 232
    (block43)
    (replay 9 9 16 0x10114d0c74ec77d0bb96868cd9733ac3e4759cb20320828460a1a4edf122ac2c628642d46e8c10db89c89cb96f3c6641629b19919a29336bfc2f0ca520b514f29a6e82e657c40c75ba69cc5214272c1cf36e7d9031ab206779cb285153070c9aa94b223ba45430a0fb7cd7f6b5f107c86dd1f05a9f6a3987056a429b9da405cb1c120543e21f61e0b061c93abf05c2ee59734542029d85fc86c77ae69d9da416d6be30cac2185584d6928a4110121abac1a8f49442fe9d8f89bacd8b5b963223e479cdb8f393736e908f937479d9b12132215b2264dd5f405cb5d41d640d150c111f1b739e30513324454818b9a7622a30513284ed1f21f23246087c8c91273050fae6d6824e182898eb8cde725185c51c61d1f22a4de0b12709151f3047c9014ee1f72d61865990375216641de1a753cdd2193b4a110cbcef8906874dbf17372e194043747cb82ba9912220d51ba4a48888c4ad3e5dd02be3ec7790f4ccad2027c83e8dd14274c8aa524463d11106a911336f3c360ed1f23752113b23e60b6e12953c87d1341680c5acc38bac16332c9c361994047c83e4ad3add32224ecb9b7e1f23040b557c7d8c39733bc4ae85e4547c9b95a9090f1bf454304ba9154043ec2d46d87d9aa808908484fb20625216b44cc143ca13b47d72e19585f9 (by decide +kernel)))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1.H1 := by
  intro w first last support red154 red230  color1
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
  have hv1 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 210), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := ⟨set_color hv.1 color1, hv.2⟩
  exact block3 w avoid hv1

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1.H1 := OMA.Green14Packed52286.checked

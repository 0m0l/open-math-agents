import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma zd {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma ze {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma y6 {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma zl {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma zx (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma xf (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma zq (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma y7 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma yp (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma z7 (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma yd {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def yz (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma xn {k a b i} (hi : i < k) : Bit (yz k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [zd, ze, yd, zl]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma xm {k a b i} (hi : k ≤ i) : Bit (yz k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [zd, ze, yd, zl]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def za : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := za n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma zh (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma zj (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : za n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [za] using hm
  | succ n ih =>
    rw [za, zh]
    change (za n m ||| (za n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma yl (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (za n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [za, this]
  | succ n ih =>
    rw [za, zh]
    rw [zd, zl]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (za n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (zj n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def zi (j m x : Nat) : Prop := Bit m (560 * j + x)
def zs (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → zi j m x → c x = b
lemma xo {N c b j a d} (fa : zs N c b j a) (fd : zs N c b j d) :
    zs N c b j (Nat.lor a d) :=
  fun x hx h => (zd.mp h).elim (fa x hx) (fd x hx)
lemma z5 {N c b j a d} (fa : zs N c b j a) : zs N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (ze.mp h).1
def zf (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ zi j m x
lemma z0 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma y5 (N g : Nat) (hN : N ≤ 279) : zf N g (za g (low N)) := by
  intro j x hj hlo hhi h
  have := yd.mp ((yl g (z0 hN) hj hhi).mp h)
  omega
lemma zw {N g m : Nat} (hN : N ≤ 279) :
    zf N g (Nat.land m (za g (low N))) :=
  fun j x hj hlo hhi h => y5 N g hN j x hj hlo hhi (ze.mp h).2
lemma zg {N g a b : Nat} (ha : zf N g a) : zf N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (ze.mp h).1
lemma yj {N g a b : Nat} (ha : zf N g a) (hb : zf N g b) :
    zf N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (zd.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def zk (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def ym (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma xi {N g k m : Nat} (hN : N ≤ 279) :
    zf N g (zk (za g (low N)) k m) := zw hN
lemma yq {N g k m : Nat} (hN : N ≤ 279) :
    zf N g (ym (za g (low N)) k m) := zw hN
lemma yb {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : zf N g m) (h : zi j (zk (za g (low N)) k m) x) :
    x + k < N ∧ zi j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using y6.mp (ze.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma y2 {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : zf N g m) (h : zi j (ym (za g (low N)) k m) x) :
    k ≤ x ∧ zi j m (x - k) := by
  obtain ⟨hle, hb⟩ := zl.mp (ze.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [zi, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def xc (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (zk M d r) (zk M d2 r))
                   (ym M d (Nat.land r (zk M d2 r))))
          (ym M d2 (Nat.land r (zk M d r)))
lemma xe {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : zf N g r) (fr : zs N c true j r) :
    zs N c false j (xc (za g (low N)) d r) := by
  intro x hx h
  unfold xc at h
  dsimp only at h
  rcases zd.mp h with h12 | h3
  · rcases zd.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := ze.mp h1
      obtain ⟨hx1, hr1⟩ := yb hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := yb hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := y2 hN hj hx (by omega) (zg hmr) h2
      obtain ⟨hr0, hb2⟩ := ze.mp h'
      obtain ⟨hx2, hr2⟩ := yb hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := y2 hN hj hx hd' (zg hmr) h3
    obtain ⟨hr0, hb1⟩ := ze.mp h'
    obtain ⟨hx1, hr1⟩ := yb hN hj (by omega) (by omega) hmr hb1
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
  ∀ x, x < N → zi j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma xw {N c j d b} (fb : zs N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma y0 {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : zf N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (zk (za g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := ze.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := yb hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def yv (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → zi j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma xs {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    yv N c j d 17 (zk (za g (low N)) (16 * d) (za g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := yb hN hj hx (by omega) (y5 N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma yu {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : zf N g r)
    (hs : yv N c j d (p + q) st) (hr : Run N c j d q r) :
    yv N c j d p (Nat.land st (zk (za g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := ze.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := yb hN hj hx hpd hmr hsr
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
lemma yn {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : zf N g st)
    (hs : yv N c j d (p + q) st) (hr : Run N c j d p r) :
    yv N c j d q (ym (za g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := y2 hN hj hx hpd (zg hmst) h
  obtain ⟨hst, hrr⟩ := ze.mp hsr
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
lemma xb {N c j d p a b} (ha : yv N c j d p a) (hb : yv N c j d p b) :
    yv N c j d p (Nat.lor a b) :=
  fun x hx h => (zd.mp h).elim (ha x hx) (hb x hx)
lemma xp {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : zf N g st) (hmb : zf N g b)
    (hs : yv N c j d 2 st) (fb : zs N c false j b) :
    zs N c true j
      (Nat.lor (Nat.land st (zk (za g (low N)) d b)) (ym (za g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases zd.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := ze.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := yb hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := y2 hN hj hx hd (zg hmst) h2
    obtain ⟨bst, bb⟩ := ze.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma xt {N c j d s} (hs : yv N c j d 1 s) : zs N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def xh (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (zk M d b)
  let b4 := Nat.land b2 (zk M d2 b2)
  let b8 := Nat.land b4 (zk M d4 b4)
  let b16 := Nat.land b8 (zk M d8 b8)
  let st17 := zk M d16 M
  let f1 := ym M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (zk M d16 b)
  let st8 := Nat.lor (Nat.land st16 (zk M d8 b8)) (ym M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (zk M d4 b4)) (ym M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (zk M d2 b2)) (ym M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (zk M d b)) (ym M d (Nat.land st2 b)))
lemma y8 {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : zf N g b) (fb : zs N c false j b) :
    zs N c true j (xh (za g (low N)) d b) := by
  let M := za g (low N)
  let b2 := Nat.land b (zk M d b)
  let b4 := Nat.land b2 (zk M (2 * d) b2)
  let b8 := Nat.land b4 (zk M (4 * d) b4)
  let b16 := Nat.land b8 (zk M (8 * d) b8)
  let st17 := zk M (16 * d) M
  let st16 := Nat.land st17 (zk M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (zk M (8 * d) b8)) (ym M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (zk M (4 * d) b4)) (ym M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (zk M (2 * d) b2)) (ym M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := xw fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using y0 hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : zf N g b2 := zg hmb
  have hr4 : Run N c j d 4 b4 :=
    y0 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : zf N g b4 := zg hmb2
  have hr8 : Run N c j d 8 b8 :=
    y0 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : zf N g b8 := zg hmb4
  have hr16 : Run N c j d 16 b16 :=
    y0 hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : yv N c j d 17 st17 := xs hN hj hn hd hd'
  have hm17 : zf N g st17 := xi hN
  have h1 : yv N c j d 1 (ym M (16 * d) (Nat.land st17 b16)) :=
    yn hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : yv N c j d 16 st16 :=
    yu hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : zf N g st16 := zg hm17
  have h8 : yv N c j d 8 st8 := xb
    (yu hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (yn hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : zf N g st8 := yj (zg hm16) (yq hN)
  have h4 : yv N c j d 4 st4 := xb
    (yu hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (yn hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : zf N g st4 := yj (zg hm8) (yq hN)
  have h2 : yv N c j d 2 st2 := xb
    (yu hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (yn hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : zf N g st2 := yj (zg hm4) (yq hN)
  exact xo (xt h1) (xp hN hj (by omega) hm2 hmb h2 fb)
def y1 (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (zk M d b)
  let u2 := Nat.lor (Nat.land u (zk M d b)) (Nat.land b (zk M d u))
  let t2 := Nat.land u (zk M d u)
  let b4 := Nat.land b2 (zk M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (zk M d2 b2)) (Nat.land b2 (zk M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (zk M d2 b2)) (Nat.land b2 (zk M d2 t2))) (Nat.land u2 (zk M d2 u2))
  let b8 := Nat.land b4 (zk M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (zk M d4 b4)) (Nat.land b4 (zk M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (zk M d4 b4)) (Nat.land b4 (zk M d4 t4))) (Nat.land u4 (zk M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (zk M d8 b8)) (Nat.land b8 (zk M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (zk M d8 b8)) (Nat.land b8 (zk M d8 t8))) (Nat.land u8 (zk M d8 u8))
  let r := Nat.lor (Nat.land t16 (zk M d16 b)) (Nat.land u16 (zk M d16 u))
  let m1 := Nat.lor r (ym M d r)
  let m2 := Nat.lor m1 (ym M d2 m1)
  let m4 := Nat.lor m2 (ym M d4 m2)
  let m8 := Nat.lor m4 (ym M d8 m4)
  Nat.land u (Nat.lor m8 (ym M d16 r))
def zr (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => zr f n (Nat.lor acc (f (Nat.add n 1)))
lemma z9 {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → zs N c b j (f d)) → zs N c b j acc →
      zs N c b j (zr f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    z9 n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (xo ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma xj {M u b d i} (h : Bit (y1 M u b d) i) : Bit u i :=
  (ze.mp h).1
lemma z6 {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (zr (fun d => y1 M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (zd.mp h').elim hacc xj) h
def xy (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (zr (fun d => xc M d s.1) 139 s.2) M
  let r := Nat.land (zr (fun d => xh M d b) 17 s.1) M
  (r, b)
def z4 (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => z4 M n (xy M s)
def z1 (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  zs N c true j s.1 ∧ zs N c false j s.2 ∧ zf N g s.1 ∧ zf N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma z3 {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma xk {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : z1 N g j c s) :
    z1 N g j c (xy (za g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := za g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := zj g (z0 hN)
  let b := Nat.land (zr (fun d => xc M d s.1) 139 s.2) M
  have fb' : zs N c false j b := z5 <| z9 139 s.2
    (fun d hd1 hd108 => xe hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : zf N g b := zw hN
  let r := Nat.land (zr (fun d => xh M d b) 17 s.1) M
  have fr' : zs N c true j r := z5 <| z9 17 s.1
    (fun d hd1 hd15 => y8 hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', zw hN, hmb', z3 hMlt, z3 hMlt⟩
lemma zy {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, z1 N g j c s → z1 N g j c (z4 (za g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => zy hN hj hn k (xy (za g (low N)) s) (xk hN hj hn hs)
def z8 : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := z8 n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma yc : ∀ n m i, Bit (z8 n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [z8] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [z8]
    rw [zd, y6, zx, one_mul, yc n m i, yc n m (i + 2 ^ n)]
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
lemma ye : ∀ (y n z : Nat), y < z →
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
        exact ye y (n / 2) z' (by omega) hy
lemma yk {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (ze.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (ze.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := ye y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma zp (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma yg (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma zb {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [zq, z7]
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [zp (a + b * 2 ^ S), zp a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, yg]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [zp (a + b * 2 ^ S), zp b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma xr {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [zb ha1, zb hb1, zb hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [zq, z7]
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma xl {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [zb ha1, zb hb1, zb hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [y7, zq, z7]
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xq {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [zb ha1, zb hb1, zb hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [yp, zq, z7]
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xa {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma yo (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, zq, zq, Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [zq, h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma yx (n : Nat) : za n 1 ≤ za n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [za, za, zh]
    have h1 : za n 1 < 2 ^ (560 * 2 ^ n) := zj n (Nat.one_lt_two_pow (by decide))
    have h2 : za n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      zj n (by rw [zx, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (za n 1) (Nat.shiftLeft (za n 1) (560 * 2 ^ n)) =
      za n 1 + za n 1 * 2 ^ (560 * 2 ^ n) from (zb h1).symm]
    rw [show Nat.lor (za n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (za n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      za n (Nat.shiftLeft 1 279) + za n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (zb h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def zc (g _M x : Nat) : Nat :=
  let guard := za g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (za g 1)))
lemma yi {g M x i} (h : Bit (zc g M x) i) : Bit x i :=
  (ze.mp h).1
lemma yy {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    zc (n + 1) M1 x =
      zc n M2 (x % 2 ^ (560 * 2 ^ n)) +
      zc n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : za n (Nat.shiftLeft 1 279) < 2 ^ S :=
    zj n (by rw [zx, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : za n 1 < 2 ^ S := zj n (Nat.one_lt_two_pow (by decide))
  have hle : za n 1 ≤ za n (Nat.shiftLeft 1 279) := yx n
  have hle1 : za n 1 ≤ Nat.lor x1 (za n (Nat.shiftLeft 1 279)) := le_trans hle (yo x1 _)
  have hle2 : za n 1 ≤ Nat.lor x2 (za n (Nat.shiftLeft 1 279)) := le_trans hle (yo x2 _)
  have hxg1 : Nat.lor x1 (za n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (za n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← xf]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (za n (Nat.shiftLeft 1 279))) (za n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (za n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (za n (Nat.shiftLeft 1 279))) (za n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold zc
  dsimp only
  rw [za, za, zh]
  conv_lhs =>
    rw [← zb hgd, ← zb ht1, hxeq]
    rw [xr hx1 hgd, xa hle1 hle2, xq hxg1 hsub_lt, xl hx1 hxor_lt]
lemma zn {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma yf {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : zi j (zc g M x) y) (hbz : zi j (zc g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [zi, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold zc za at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [zx, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (yo x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => zd.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact yk hge hsub hyz hby hbz
    · exact hne rfl
    · exact yk hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [yy hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : zc n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : zc n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← xf]
      exact hx
    rw [zb hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (zc n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases zd.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := zl.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (zc n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases zd.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := zl.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : zi (j - 2 ^ n) (zc n 0 (x / 2 ^ S)) y := by
        rcases zd.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (zn hlt1 h1))
        · obtain ⟨_, hb⟩ := zl.mp h2
          simpa [zi, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : zi (j - 2 ^ n) (zc n 0 (x / 2 ^ S)) z := by
        rcases zd.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (zn hlt1 h1))
        · obtain ⟨_, hb⟩ := zl.mp h2
          simpa [zi, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma yw (n : Nat) :
    Nat.shiftLeft (za n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [za, zx, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : za n 1 < 2 ^ S := zj n (Nat.one_lt_two_pow (by decide))
    rw [za, zh]
    rw [show Nat.lor (za n 1) (Nat.shiftLeft (za n 1) S) = za n 1 + za n 1 * 2 ^ S from
      (zb h1).symm]
    rw [zx, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← zx (za n 1) 279, xf]
    have hprod : (za n 1).shiftLeft 279 + (za n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (za n 1).shiftLeft 279 + (za n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma zu {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma zv : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (za g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := zu hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, yd]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : za n 1 < 2 ^ S := zj n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ za (n + 1) 1 := zu hh
    have ht1_lt2 : za (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := zj (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (za n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [za, zh] at htile
      rcases zd.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (zl.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (za n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := y6.mp hi
      have htile := hh (i + S) hbi
      rw [za, zh] at htile
      rcases zd.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (zn ht1lt hL))
      · obtain ⟨_, hb⟩ := zl.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [zx]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [zx]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ za n 1 := zu hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ za n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← zx, ← zx] at hmul
      exact lt_of_le_of_lt hmul (yw n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, zx, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← zx h1 279, ← zx h2 279]
      rw [hsh_eq, hheq]
      exact xa h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, zb h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [zd, zl]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, zb h1lt, zd, zl]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact zv n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [zd, zl]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (zn h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, zb h1lt, zd, zl]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (zn h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact zv n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def ya (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zr (fun d => y1 M u s.2 d) 17 0
  let m2 := zc g M pool2
  let mu := zc g M u
  let has2 := Nat.land (z8 9 m2) (za g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma yr {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (ya g (za g (low N)) s) i) : Bit (za g (low N)) i := by
  let M := za g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zr (fun d => y1 M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (ze.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (z6 (fun h0 => by simp [Bit] at h0) hk)
  rcases zd.mp h with hm2 | hmu
  · exact hp_sub i (yi hm2)
  · exact hu_sub i (yi (ze.mp hmu).1)
lemma y4 {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := za g (low N)
    let mask := ya g M s
    zf N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → zi j mask y → zi j mask z → y = z := by
  dsimp only
  let M := za g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zr (fun d => y1 M u s.2 d) 17 0
  let m2 := zc g M pool2
  let mu := zc g M u
  let has2 := Nat.land (z8 9 m2) (za g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := zj g (z0 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := zu (fun _ h => z6 (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : ya g M s ≤ M := zu (fun _ h => yr s h)
  have hmask_lt : ya g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : zf N g (ya g M s) :=
    fun j x hj hxlo hxhi h => y5 N g hN j x hj hxlo hxhi (yr s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (za g 1) i := fun _ hi => (ze.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (zv g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (zv g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : zi j M y := (yl g (z0 hN) hj (by omega)).mpr (yd.mpr hy)
    have hmz : zi j M z := (yl g (z0 hN) hj (by omega)).mpr (yd.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, yp]
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, yp]
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : zi j m2 y := (zd.mp hby).elim id (fun h => False.elim (hxory (ze.mp h).2))
    have hm2z : zi j m2 z := (zd.mp hbz).elim id (fun h => False.elim (hxorz (ze.mp h).2))
    exact yf (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply ze.mpr
      refine ⟨(yc 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (yl g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : zi j mu y :=
      (zd.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (ze.mp h).1)
    have hmuz : zi j mu z :=
      (zd.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (ze.mp h).1)
    exact yf (by omega) hu_lt hj hy hz hmuy hmuz
def zt (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := ya g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma z2 {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : z1 N g j c s) (hms1 : zf N g s.1) (hms2 : zf N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := zt g (za g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ z1 N (g + 1) j' c sp := by
  dsimp only [zt]
  set M := za g (low N)
  set mask := ya g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := zh g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := y4 hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, zx]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, zx]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, zf N g a → zf N g b → a < 2 ^ off → b < 2 ^ off →
      zf N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases zd.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (zn halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := zl.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : zf N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (yj hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : zf N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (yj hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, zi j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      zi j s.1 x ∨ zi j mask x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, zi]
    exact zd
  have h_lo_2 : ∀ x < N, zi j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      zi j s.2 x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, zi]
  have h_hi_1 : ∀ x < N, zi (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      zi j s.1 x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (zn hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, zi (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      zi j s.2 x ∨ zi j mask x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (zn h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact zd
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, zi j mask p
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
structure xx where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def xv (s : Nat × Nat) (next : Nat) : xx := ⟨1, s.1, s.2, next⟩
def zz : Nat → Nat → (Nat × Nat) → xx
  | 0, code, s => xv s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => xv s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := zz h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := zz h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, yz off l.red r.red,
        yz off l.blue r.blue, r.tailCode⟩
lemma yh {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), zs N c true 0 s.1 → zs N c false 0 s.2 →
      0 < (zz h code s).size ∧
      ∃ j < (zz h code s).size, zs N c true j (zz h code s).red ∧ zs N c false j (zz h code s).blue
  | 0, code, s, fr, fb => by
    simp only [zz, xv]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [zz]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := zl.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := zz h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := zz h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : zs N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (zd.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases yh hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((xn hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((xn hlt).mp hbx)
      | false =>
        have fb' : zs N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (zd.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases yh hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (xm hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (xm hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [xv]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def xd (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := zz (Nat.add height 1) code s
  let M0 := za g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := z4 M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := za (Nat.add g 1) (low N)
    let s1 := z4 M1 r1 (zt g M0 s0)
    let M2 := za (Nat.add g 2) (low N)
    let s2 := z4 M2 r2 (zt (Nat.add g 1) M1 s1)
    let M3 := za (Nat.add g 3) (low N)
    let s3 := z4 M3 r3 (zt (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (za g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (z8 9 clashes) active3) active3
def zo (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → zs N c true 0 s.1 → zs N c false 0 s.2 → False
lemma ys {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [zd, zl]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma y9 {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : xd N g r0 r1 r2 r3 height code s = true) :
    zo N s := by
  intro c hn fr fb
  unfold xd at hchk
  dsimp only at hchk
  let z := zz (height + 1) code s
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
  rcases yh hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := za g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := zj g (z0 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : z1 N g j0 c init0 :=
    ⟨z5 hfr0, z5 hfb0, zw hN, zw hN,
      z3 hM0lt, z3 hM0lt⟩
  let s0 := z4 M0 r0 init0
  have hs0 : z1 N g j0 c s0 := zy hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    z2 hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := z4 (za (g + 1) (low N)) r1 (zt g M0 s0)
  have hs1 : z1 N (g + 1) j1 c s1 := zy hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    z2 hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := z4 (za (g + 2) (low N)) r2 (zt (g + 1) (za (g + 1) (low N)) s1)
  have hs2 : z1 N (g + 2) j2 c s2 := zy hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    z2 hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := z4 (za (g + 3) (low N)) r3 (zt (g + 2) (za (g + 2) (low N)) s2)
  have hs3 : z1 N (g + 3) j3 c s3 := zy hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (za (g + 3) (low N))
  let active0 := Nat.land (za g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply ze.mpr
    refine ⟨(yl g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), yd.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [zh]; exact ys hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [zh]; exact ys hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [zh]; exact ys hj3_eq ha2
  have heq : Nat.land (z8 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (z8 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (ze.mp this).1
  rcases (yc 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := ze.mp hcx
  obtain ⟨hxr, hxb⟩ := ze.mp hx12
  have hxN : x < N := yd.mp ((yl (g + 3) (z0 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma xz {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : zo N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : zo N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    zo N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := zl.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (zd.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (zd.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : xd 279 g 3 2 2 5 h c s = true := by decide +kernel) : zo 279 s :=
  y9 (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : zo 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : zo 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    zo 279 s :=
  xz p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    zs 279 c true 0 s.1 → zs 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : zo 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [zi, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [zi, Bit] using hb)
  simp [h1] at h2
lemma xu {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := zl.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma zm {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : zs 279 c v 0 a) (hp : c p = v) :
    zs 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases zd.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := xu (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (zm fr hl) (zm fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (zm fr hr) (zm fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (zm fr hl) fb
  | false => exact h2 c hn hq hne fr (zm fb hl)
lemma yt {c : Nat → Bool} {v : Bool} : zs 279 c v 0 0 := by
  intro x _ h
  simp [zi, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma y3 {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : zs 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact zm (zm (zm yt h0) hl) (hs ▸ hl)
  have f2 : zs 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact zm yt (y3 hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : zs 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact zm yt h0
  have f2 : zs 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact zm (zm (zm yt (y3 hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedP 2 [(4, true), (0, false), (1, false), (2, false), (3, false), (120, false)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 4
(brp 0
(vacF 0)
(brp 1
(vacF 1)
(brp 2
(vacF 2)
(brp 3
(vacF 3)
(brp 120
(vacF 120)
(up (br 144
(br 182
(br 176
(br 161
(k 9 16 0x24434a9d9ee29e41ceb0778e75d47b8eb0c1060a9e68b1a0c30cb3145e8b934c9f91b0d128c3cc718628bd1827395e17a15e53cd114a7b85e85e99217aa4826cc539c4bccb3ada51cc4ec5c87782dcab8f66d8c91ba33c30ccb0658f65c98202dd3b374f706e9827983dc5b9826d95e0771662dcc90c104f96e6497a0f6324db0628bd1826e8d29925785799e16e659d6b783bc678e7474654695871953444fcfb2bc18a738839ba618b90694e753c618739ba1ce694634ba986186186d2b0ee6833c77b1e30e5ecb19ce2c69d9f6598f315730c39ccb1a61ce678234e741c39cdb1a537434aa79f611a4ecef344c10a795e1ce5c8d38b7a5e2d264d4f2ee9d9ee1752be14e33c2bd6f6946958731463c9d9721870e73ec63d4f1f4634745a5184bd06d07ba9e5bda52ea65452587324eb25c2364fcdb19e18747ced16907699eab85dced1a29f8b595e798b594f055a7e978d28ed55ce30a485ea7e25ea796e14e53ca499e7589f8c7a9e30e30e9f8ee12e57856832aa4b4e9f8c113f2bc27e568af09fa3e186a48af28c60b0e5386986998630e3ac524a329c53c67ca72bc29c975dc2de5a4bb95e15e2eea4a7e1967596e32a38ab4861c30d775a4e8b6a29e3b468dd130ed28c58d2b1e61c5dcc3b3a16961d7d725573bc0294d128cb595e1872bcc30c315e69869829cd330c2944495ea49de37430c2f66195e292689e60bd30ceb41ccd)
(br 157
(k 9 14 0x972dc39cd11ba36c6581de9f94e1f63b43996e1daab83b5a52ae7387794f2de15e18a77aae58d5d0d2a9e13f39cfb0c31f62ded29b61b612230ce73b416339c878ef634d11632aeae92e60827e6e8cb0579ba798ab9b6574c11c65185b8a78c68e74fcbb8538b71e632da5076b4a62d571cc374648bd1da39d811a514f654688c31a53ec3bc47ce71a52dc39c9b1867692e2ee32639c64d7753c3bcd2aae43d5d34c0cb3046993f29c17ac68d186dd8f53c5bd9569460cb7aba2be32ad28b78d2b02a78b99a5575a72dc27e314608a7af6d299303ecc98f3325a55bcaeaee27e18a698d29821722f58112e15e5dd5d39ceb0c0ad62f46d8d314a3926ead60fa5c8c16944341b68f97a1b6434c153c0dd2de608698db2b58d19217ad28694bd19217a6096e7d81b625cc5a7e0c13ed4f2dec69a20af0eb324b719621a1826485f94f06095eb79626e83444496e5e85b8bd1825caba7b89f8ef15e31e64cd30f315d1da608c31161de699630e31a62ba5bc3bc7599d31a9f98253b4e1c61da2bcf31d618612e688ed30435a799b532a69aee1773ac3acd31b63cc4fc3b4d31ba14f4bc4f8c311a5dc409d6d28314eb1b627e7997748c4fc4fc45a3e2bc5acc53bcb709f9c636c1a29f9e60c11a676a1e1161c634c34d9323c6542059d314ef55ccd)
(br 159
(k 9 13 0x2d63ec31a5795f0b90b93041825c9a23b42e46097a1a23745e94ad2ab22360bd3dc6996e1b623e34a768bd294694e730418a6e8569c616e7395ea782344689739c799a23243cc7699e2ca39cdb3042b4604ed029549344f31b612e7398e15a3245c85197a1b6609ee7f81f65e8c9184324ed0e73147d0911a6468a50a316e648b11821f634aa797a1ce3041666097a768e630e0c52dc60a9e17a2c6678c73ec2f4538d296e76ade7582bcb28d30db654f9048c8f62c6545798a2ee8f9de0ce96ec38770b7166172518c12f4eb06558b4bc8d9c62ae55da556455d8f1d13c2ca863ce303e9c6ca8bb9de5786d87795eb28ac9872be18e38d6555c7f8d31b638d950c52ca779262f4d11a918a5198b05198a57845a3e778779a6374165694a30d346c15ec395a7182cacea9216e2cc931a530e0fa5995e43422d1f3cd6b0778eb085b0e498759875243bcaf3148fa9e35a33a604b7061c772dc7982cc5b8ab47da50b72f577036cb72245dcf30f32949f0910b9b3a62c890b32945ea5e1122343143cd1f5dcc13b4cd)
(k 8 15 0x6398163430c61cc70619828d87395e3dc3dce36947b4c68594c5694eb0ab9c63b455cef1d647ccd0e30b13ac724b78c537434c2b4dd6042bc3ecdd0d123431c57ca799307d5bceb1a66281f4eb1ba1d61e6374c7294c91070b715f18f5bc971d1392309d6246184c71ee0eb53d932f5a506d17a3741a6738dd0b7b4a7598a345ed0c39d61d67d81b4c530c36c324745953aca50658b798a3e9620af324ad0699862de5dc5bcfb3ac1b6b7b0e5e82bd0716f5dcd10c316f3aced5d423434cc50c52bc1a6629623b4314c90919621a2618c918a6e8718dd0ff3dc5dcaf14f34cbd0b70b132432c244b731466c53d832f437430e5798abb9d6ae85bd2f1955dc5dd0f0ed0a51de488778eb69416e408a56546886e962628d6862b2a14a225a579416b3bd931a915e34d771b6112112529da8f8c38a72ae2aec997732ac585bc2dcef34a1d6b2ade55cda9dd3527a58719316e8d91220e5dcf08dd2bd9d33549))))
(br 186
(br 161
(k 8 14 0x5a8d308e9ce27e2ee779a61c639c2e4d33dc3dccf92f3ac55c23ecf8e70c11d634d3f071aae47cceaeeac83b4c11d61d6658838e72ee30e8f9a6afb4a398c59a28f8e730c7d98734c1ce688db1f6608689de0ac9ce5c8f53dc61c9795f3ac1f45c87590d0fa628d10f941cd31f61a61f65b9ce1d66d97a2b23445c9ee1593dcb51a10bd564c169434c778e70c3a9239cce9ee11d39cc1099afe5dcc79873ac39d1f64c971451f2699cd3a2714c315f31ed58af9d62c66ad9516307cabe3b5db18f0ef57d331675ac3d4abb2ad08694e2986186d086ad5f3ac785955a432a67475bc232ae68f095f0afb22655577141d6af9571573dda15e41ee684f511f1ea698c10ca9ea304af0c147430430c7a8e334c7bb6e2c6142af98f3ac1eac791f1773ad93624a904bcb70c93bc839d634425e759961773accf0fb0d13cc312619de30e758d098939a769821b62ee688f507d99e324eb3dd6f)
(k 9 16 0x1d61ea838838eb64c1ee3ad9167c41d7f2de0eb32d5f0bd2ee2b45dc569a2314b7839c33ced2d4bb85b90f20e6982b4cf0ef41c9198e6184bced1de43c3ccaf294192344f70f728c33c8392331cff0973265bc2dc6286298e5987bb1620e698919933babc9ea16f15d43cbb98725e6286590f17941cbb98725e5e87b89995d32cc38aea0e4bcc90cb25e769d6a481a6a996a3242ae56883b1e68868b420a92b634ec98eb54cd09da0ed1a632468b7a342d1aee1790a9af2698e72d46390f54cbb8e70cb59c31c698c155ced11f2b62deb38769993026855730c342ce96710f20e59d79316688638f72ce5dcb79f6cd8638fb3063b4c7ae61dd33618ec9b327142cec0b52302d08685812e654ad635247c0d363d8159cab9492f22eec8b0ea28665490f55645ad9131205acc72e451ab658c60c7aa922b660959063ae60c75cc2dcf557cce91f19132a6855729217a39c39d4918234662ccaaae0fb7459d565a51cc30e648e7142518b59923ec5acb936c17ab599e312768769d60b91fe33c48cc738c7396a1da23a6485ad872c43ec3097a2165c8abb1e69831c7597233c5a8ed1f6afb020e33446488d8f31a220e738e32d434436c688c539c23e569de3b4c108e8e7182ac9ee2461ce11d25ead9ea524ab8abaee2aeafb4a30630eafb02638c094523a2bc39cbd1da30e4cc2b4ed1722f4244d13d4d325c1de638f70f53cc3b4799921d646c3b4f333c1e6998c11da3ecca9b6b786243d4d11da38a18ed0991312b5ab63420db3d4645a15ac774d09d130e322d2b1e18e34d9518f1ce3d43d5775a436c1f2b58ed34c5ada160430468b12ab82dc609ce1f26d8ef1da1ce7d8868fb3ad5f2a53f))
(br 196
(br 174
(k 7 12 0x31c29e5e9ee3cc738a799641c3dc7185787398641cd10db3145dced55c2fee181e66186595eab8878e355c7599e3fd1b0579a283b3620e18e6591b0ed34c46ceb16aaf86191b0dd3cc3cd230f318a758488bc9a283b0ea48a78e706d8c32d2a7aae6083dcc10f761c39c69836ce730471869828cdd0ef3049b0dd246579eeab839cc10a91827b8eb1570af1820b72bd6f3dc3dcc3a3e6e8b53cd3b)
(br 90
(k 7 10 0x6190f1fe0839ea4eca934c2a4d10cf27e23a0ff3053b1ea6889d8a913b6042a4f534cf31490e629e7f87a87a9620ed7d47256924453cf960430c7a8d118e4b85a499a9e186a193f0d327e9d8a79fe549c61fe19e76834cf91da8ea1ebe8f529e3b47fb2639850d7d11d18660a8662a7e5e957524284c12dc3d460b1e2ae3d4ed14f1827f92e1ea2ae9d8475574fc2dcc78ed11d18e97a9e17d3dd432a4e7)
(br 198
(k 8 12 0x8383052f4ec1ce1f66d8d30b5a762de604eb37446cd111b3b53f57c336c98594c111e284db1a638cbd1a23751b13b2b45a47185e8eb1826e8c396931c33c5a4c71a13b5810bd0bd5a5934bd4f05cc612f4608528c30c10a5284dd0c133c30cf50c134436cc98758da1825097a4b86e9930ad3d45e9a609f9932f4db02e9d66e82f4eb33c2bc558998a79566d86d9da17a284cf3042767b9a21872f4824f51da64cd32a42bc1ee578839866e89d89984b95e6087b97a6d87b99e1da1426e8f50a12f4eb5bd43)
(br 222
(k 9 15 0x488c70bd1a65881b4bd2842f4ad0a129e6e812f244839d65e861ceb0f70c331cdd2843dc6e95a3089f8678eb53c509da1fe0d32dc5187795a19158c61d9f0c355ccd858c7597ab4a5e30e4bce699b6054f16954c3ece18bf374878cb9a6ab8b48698e755d4f2f221e58c9f8725572464fcf70f32ae3d56934439c7b92f1573cd871573053b077b0e1a6067b56a7ad27b861d4f36e758d5a7e29e61c9fb3e1b639c30c7b97a0d13dd3b0f72842bc61cf73d441c5b8f719e75ac639219b3dc738e69a6a787a8a78f53927b8c3982688344f75e41ea699daaba86548b49871a711f61d43143276ab8ab9432769f855d3b1870d11d63d56350c4cd530ab8cfb2e0bd1da8f94358d910bd2ae5dc67d7f0bd276d9834d5763c50cf55a46b4cb9a712f67c2762f5cd14260b0ea7b921430a161c76ac619f50c23ec8850b1e142c3ac630ecda9e0611a24cd6954c30c9986984ecd33bc6090f53d576dc0e71ea638509ee32c53ccf14f1f6184d3133133184c39d65e8618cda9e3ecdd0a795a28453ca93b58125c1ba61cf71f625e3dcef0f743c32c55c799a61b614a2dc53ccb3742941844b97a689ee9d8a485e8ad34c768a78ef09131cd10c72a453d330a7054aae6884594f1a2c3868a66152bc9ee7a877855ca714f3ec39cd14ec2aecd9873b4c11871634ec31d3f3fc54c25eb1a862a69986e99b16561d4f3ad93)
(k 8 13 0x2f45787b85e9ba3146795227617a2a4f534c50c5bd490aba865acd330c5bce69820f71b638c7597aa186998a519ee38c5f87598614247c6e99e1b6628c099315269a361de19e7b8579b6167374e325e19e34d432b41cee6982a7823650cdb1ce5e8b38b134c34cc50e730533033ca192f3ac3ace70b11526998a1ee34c3dd1f36c718e71873ad430619d69786984fc7ba66302a79873ac3dc47d4311f4fcdb46cbd1870c3724b7861b022a41ee54ad62ce1ee1ee51a8617a3ad2f0f70f72a459cd32b54f3741b6c38e696919f2de5a4a71872d2619524ccc18146d)))))
(br 206
(br 96
(k 8 13 0x3acf71ce1571ce6197d1f60ea1ce469a21ce3755d0b38c361c7d843ccd5ac0ef5ac8d16b3355d6a41872ae669a5594bb8142778db3356b1f6cca8a0ad594c791b0fb3cc334d15a4d18e7236688d19e6d28799daac819a3cc6e8ed695595ac3bc36d331a53b41b65e9a2ad8b58ac9a23b415e5b8b58499a2798999ba36c664ed33437468a8aaba7e1de779eeb58e73442aeb595329c39c43cab9de618fb073aaec39363ec6d857aae3fc314669de17e738eb5744fc3bd571ce768b58a99593b57f04b8b75bc25d5702355d374ac8ef2bc0cd2fcd10db3ec76a7e1d61226883a88d574f70d11ba7384684f88d684c58af07b95a6d9fe79a761d63dc73866567342a286885793f39c34668857a6630c970ef1774cc7599aac8ac88f8ef334b39da28a4743bccd0f72bc3366d8e73b466436ccd61c0b7334cd9e639d330d2876b36c59730ed5ec3353319961cc355d43)
(br 86
(k 8 13 0x1ba2a66d9529d9490d11baa28344dd06e8549a29d8ff0cb19e54cf5187515bd31a0c69b66886d97a1a2679227b82d64ccad8ed3d4ac98d4fc0c330eb5b0264d490af1861861427d9ba1865e4f50a93454531c66d573bc7f9072362ae6390f0839775146654317752413f3bd4915e778e31654fc9d8bb86e9c6a4aae53b0e28a50c2ae458e32c41435a4ef2045082864b952284db5e41de1f23750f18731d9915730e564224d0a8a524af07d0b29b638c7d66436c7d4b152587079aae595734fc29c30d452928d88d877aae21637e48cef4fc2bca48ff044a9256c838f93bd870f310b4fc20430a0e6e916b587190712e61cef22c8d8bc8971575a4af04d96e30e0d25589316271a7e15e4fcdb10710755c4fcb713f31cc38c392e46cf30418932b22bc69374d1032c8b0c33bd070f30b741ca495e1695dcb9a7e292564ff4cccd)
(br 56
(k 8 11 0xed2a4d10a113b2a4dd04eca9154ae97a27e2ba5798a0b7a928d81ccc517a1e654a7e27ea1839d5313f56d2f3ac0e71546d84cceb574bd05e9622a44897a659522c41ecaf0af2cc2a4514b725c7d09b13b0b351491234d10ae8a295d32ca115d05789e1a24b8aa588ae97a37a694a98a9aba50ca9374f702bc4bceb314488a10eb2f4186489a2a480aa7f87331418aab8759ba548549a20e7314b1075a5e2a42a51b2f53f1791a12441e4174a93741f4b1514c7)
(br 36
(k 9 15 0x15d0e71c65e8578ff0cb30c3446ea8a5481f4a918a15e6e9420bd18a738579c63b4910579c615e6e94619607fa7e7699e0b4a7e8789f9694bd7705dd494bd8728c28d5706e95e65834261a1e3366786197e8d9c618683843cc31da09752430d0761c5aca49430c31075dc7caae578838a49692bd330cf0ed2fc0fa26651ad6162688ed2dc16e51a0e9f9de668718334e31de9787f9da564266668ed1ea3742bc7a9a138c32a579ceab87f8cd1ba8387381de619a21de669223741ce4897a0ba2f46287799a5084cc3bcc333473962a488391b54cc709728a16e548234679627a832dbd1a21a2c697a28a648588a10f52a450ca493612e13654a76136a285e8b108d2845495e6e8659451fe0b1514688bd1574ecaf574f713f0cd524a28cc9691eea983dc7794639d43062a7e1775a5432ba5b8524a99951533b52f2ba4ccbf99605ea7e525a50bd28458887850da51da6798a514524a9aba1424bc619ba1863fc2dcaca7e5744fd333351b0a9854a8a6185e95357432c54ccd1533143c8669222a6574a91532c53341ceb)
(k 9 16 0x2a9ce9f98a7f83153f3d42f4dd204688c914205ea7e7a9221fe54826cdd5141a226c7f9532a43754543c2d2658ff0244b726c7f9a21bd2f4f50a10605574ecac93647426d45374224508a9324f715d0cb19250809b25cae912308309022ba5086792f0cf46cae907244bd041d3354c3b5432ba1baa29520f211b5742a4a18f22a98a7582ae1128796e2ad6b16b284292b58a128653979037475a9255d2f059a7655ca29e61562cca2a0e2aea182dd5d2b61e641d572661d60b77448911a375491558712f0ff25e3bca1875a0eb78a289114263833cef065b4241cf31c618a2f4c70a193b2927796eab82927995341c7fa66458b48bb8234f348c878ab34456c36c68aaeb986386d8e49e6ab87995748d6b036d575cc979da1771e6ab9734cc1e6ab86e87991a1e6858f95ac302b5b8a3d2c18abba208596e3cd575dc3cc525c93c2ca83cde10db6656561d3f09728627e4bc2dd070db1d641c9f17725e638ff5cc5ccab038d6b514a4a1e2ee2eeab8a2871a92978f9179292b2b0e0c5524ab854a8a50c18aa494333d9b46ccd)))))
(br 96
(br 226
(k 8 14 0x7b8fb3743dd571573bc334eb166ad90756d1f2ba20e2bd6706ea3e25e64d8f284b58ae98f3365ada10c5b1e66d570a112f47c3bc34ac3a3e0ed47d9355cb58c9aceb8a8a28a6ac2858f2de55cc696954c3fc64d5316929ec7877aae998839832b211d5ac3fc75ab61d6579451872d6a796963c724d087686eb821da6290d316d283cd8f5a5570a7b0619ab48c394f5c42d5591a55ad1f4fc21e618f90ff0d32a68f8aca7e5ac574b59533dd930af27e43c5acef1d6bf82dceb08915225cdd03bc976a47b9a21a26685a4d115f3b5a14bc25e5a4f30dd0bd684f70c98c323c62ca118a7797d55d3b)
(br 266
(k 9 16 0x2de2de9d85dc4ed6f574b387f84eced47d5b0fb565932660cd5646955b16e9d8d29421f6738d0a8a59cb2b269f8bf99954c27e63cc98a784187395e36d455c486b4a2e251466993392da96905a89d986c3830ca99b67693366439cbe85dda52e657d1f17ad0aae27e0a2b0e6895d59c0b8abad2a8a0db5146e8e761d1f1674cd07050a9e55c5747d99303ed65664bbb0e2ca6a5a50ed1f6be8be95d14f1ba2ee76b4ab8847c7db4ad0a8a1e647c6e86896659c2eed288f99a768798ff1592ca6795f3ed3f46c1d6b19572d266461ccc8769a91996f57d2e22ae1daccb4a2ae6945f4ed685450b51a534268886b4634219ecc9da2ca57cfb4fc5ccb4aa617b17731ec99576942a43dc768ef0c339c75b4a64c66b0e07daf647da52aed0864da11a13d2d2ad2a7a5e0af9de32c6d8b50db3b5a935a1b63743eceb66437455d1d0cb33da10d28e7344196758e760c3ac69b3215f17155c68b4a39d870998b720e688f70f732c698d19773bc3b4eb64c7318706934415e2454f14a29e68b4a1a5344b91830e761cc317d39a61c1f64681bce71e68e8348912f4224dd6945517d35268468815ea791ad2a8a2760af91a5c8b8899b528e85e95e30ce72d4971a11a16f41b411d53c8d0d23b571694695c92d254877829cef1d6a783cd8730c3cc77a660af342779a20678509dec7877ae647da93b45dc63cbbaf618f684beaae1773bd9356468468ad20c361d9933543)
(k 8 18 0x16a126b19ce64c778c99ee326758c7ad21deb586e8eb46d4f07fb1e2d69fa661d631e23e594b9ad69f8c316a2ca688c79932d699ab626629ec986956523e53d6b56439c63d3354c1ce2d275a9e2d4798738f334419a778ff1b63cc2a4f75ad3b15f0d0ade799532fe2bea7aba12f284c796b0a12cebe95d14f16b2cc3456714f47caeb422d634aa795d0d2a9e5751f2ceb8a8a0b39e63ac7b95e0ef29c5b8c68a71a22d4f74ec29c6945a9ee14f3dcef32c30c3dd4f16a8f8628b534634468c5a8a7a66c98a78999cd2346e8694753445c427ea7b4a5a92e2a4e70ef0cd29c6e8f30a796e758a79ee34a2a44b8c339c2a44b8cd4cc25c9996a5086e86884cc9125c1343995e12e6186185395e549ce1ce13b3dc5b8549cea782a4e730ceb2f543)))
(br 86
(br 246
(k 9 15 0x15215e668a1b1a28a28a5484bc87a76116a499a066a8aab9a628a8d8d10af8d11a66689d9eea1b461e628620e47c47ca49e64fca19a61423829f891a9271b465a823e2446116a7b85a8a343c4fc3098d1a1514c70b307aa7eb39a61ee0614fcc70b32ce6982aec894938cb50d354c1ba7b8b50b315f59cd34ec34c36d730f766c59cdd515811815159b6043e59155c5156514558caf88d8d356c28ad098d0d3604142ab897ace19e7cb221b634d5f4fc1a6c0aa61a658d432a47042caacb1a1234fc16767d3f57ca98b3a8a5258108b23658c4bd3f18634c2244d13b1734fd810c3525a1069973524ac8e09730f34eccdaae23658c5255757ca98b1a862be4bc858f91b75953f664cd5ac1eecd87199b63cb88718698f766d811570af39ac095f18166cc6ad61ee3366d86e9c68d85fcc0a7666c8d9935a41b6ab8e31421c6171342ab87a95269cdd326302b5acec886287b9ba0f770431d671675a4e34bc11f1ea3356963417a33d9b0e31573bc7b9a61ea66b420d9a762a666dab3dc5ab22a1a9e1ea3bc564a7b1a0c790750da131a2d20ef50da13d42be9fb021bd5f42cda152427e77942668344f32d42a68389f9e618a7783d5071073bd4334c4fca78a793f2845985b8f350c3cd670549ea295533dd33)
(k 9 17 0x37454837469236a795e4746185a5433d46047aad60ef6047aaae1674fc605573ccd31b72de192b48a4b927b85e4688ed17a5487692e0d325c36ca91b417a524971ea0cf136c98c334c50c6995e1fe3d42f27a9a6548c98bd31c610979571e42764fced2a43b4698c2c0b7a1ea18e0c73dc6ea5e34d4f04bd4f31c69abe04cd813d469abe9f87a93f5643dd3b0184f534c34c34cbd172344970cf1a219b13e7a83495e698b918654a86c68136768db18d38ca913f152688678af1866e8524d11424fc1eaa997d0a166c3d53f186548ab836cf51861b68f9521920ee54b02c384b93f18764c839160e221e1bac38c2578374cb0dd52466cf5071b363b4bcaae1423d457b0e3c98e1f61166e87d88b5bc3746103d54353cbc866ca99ba3092e2de689ee1533d456c839861923d466c7a83d59154ca90e61f65cb260619523d5917241266e83a9ea2bc6186d1922e41daab91b0af2ae6e861a0e3cb0269a8a08d99e61827c2a5073d42ae156839eac09a604f8891527a8b915e699e60e26886586985b98e7a8ff0810cf1e44484b89a5c83d51b30c3e4af38cb50685bd55c9f9871875a418f5a5ad1695e45e468b423c2a29c931a26847dc90f32ae4fc3cd43344ac834569634157724615c415e34d6922140ac686985a58f2bc3bd1f1934ede10faad2abaf2348c68adaf25082fa2aec3b92b89bd1d115f5c58d0c98f96357908139a5e5a10f48ea2b661c548c22f2348b15a4f5077b0e050936ab834cc3aae22cf34eca98698458b50c341c6eb0e326374c39a153c61cc9907342bca8a069a0ea9a6616a12f324508b5162c38c3b9a5a53f604cd))
(k 9 14 0xdd0a78db3e4af0bd38c33c5b9da1493b47a8659070af4bcdd0f24fcab94a3d45798a0831cc3097a2c425e28aabb0e162162ab84d8ff4bd3f18730c53c3755728a579526382a42bc9f99ea183b5bd053cdd2bcb718e18e9f82bcaf9ba315874bc18a65854cc528630cdd0bd2c5073ac2f4578f31ea19e25e638cb3b4b51a10c71747a86d8a186d99633ca910715d32c1fc9798750ceb055344bd09b14a1f64b8890970da508bd0973443d4508474a994ac08891a20a55a4bd1844bc8e87aaa61a254d3b15331e6845a45a58d34a97971302a795203cd3b2a4af0eb2c45eaba6e832c9b14a15e5e8cf0c73d4b53dc43c1365e83e4f50a94746196e3141ee7a89b2d430c71962ab87a855cb391f3743d4b52a41529f9a223e1d62d53f2c4f30bd0732d429247c972c43dc1f22c46196ea795f0f547c3accf07a96e2f48f95e54a861ea3e43751d18615e1cc4d8c32d42d4548eb3144743ccc31d6588448998b497950ca90eb574bd41cd3)))))))
(br 162
(br 84
(br 206
(k 8 15 0x15e798509d66e8c90db10f3741fe8d838d8743c46cc70dd2bc1dec0a7e668718c09ba3747189d2361e65799a21666ccb1ced083ada11ba64aba3e81a85d8eb0dd0ba648738eb1a1374c157417355c356abaf21e65e54b27e2bac39de30e5e4e315d28e61ceb33410727e7783a9826686699e20e27ec090f3756b22c4fc1652b4ef1ce1b64e98211a75832e50caf59cb595d374fb02bad08fa6488d17506586a2848d30438c6d95a1071dc20c69122106468778eb0db3e47d11b2846848395a1651f4309120a12ca77982669861790579765d5a11123e8bc87182bc609de618930c13cc6d88a3241c63bcaf1d4ad08db226e82f2568ea2241d42362bc7d5e4aeb421126099a0ef2ec0721fe2ab42594c1234d1)
(br 200
(k 8 12 0x23453c2dcb519630c6d8798ef324ad07d9cd5d43ecad1793d57d0348beae60d29d85d46932c634af18d594ad3441b63e8638d310f1634bcb3097966d087f8f32aead86991211b0d24d88912269aae236c099e56868855d7b08f9865a99e18612e7a9571773bcd3030d1b65c56cef31c3d4eb0eb0eb4bce75d443c1f4569861662947598e2ae3bcd30ad056c930d58133c1ea478638fa73a727683cc5f4b73b459cfb06d8f326c2bd4f0c73ec3b4f52b4dd)
(br 188
(k 8 15 0x6d6f46d9cd0c69e631a126679c619e634ef0cf1866d877a3a668b29a20d32cc32e32669aae678de9ea634ed01b4458c331a668b5069344ad03508798615707946c2d33cad0d32b67a9da1da11b33c13e769a6568bae287d8b50fa06538c1a87d1b61167799a0a1b6a5989b0b31f4ed0799a213e7687a8af2dc47c798ff21e5983b4690ef1e615726ced47c3cd650f324c658af33c344778669ea0be8d2689b68395a37a16e1a659877a0e2ae8d9da2bc26cd333cad0da1944e839cc70ed10731cd11f43b45696a38b621bd0b2b7a6895a1a28e87187798e0cf4bcbb0ab93630cd312f3ac2dce73b5751071071b656822c7f9c636c342ad845a0e33cef10732e3423e9d61c60e36348b08b734f50ad11a1d477441cad1a43fc758b71f4c33343d4b50c32a61661a86683a98e3bc5b9ea18e1d62cc7746d3347d0599a6568da8ad30267859c23d632cc0fa479d633ce73b539)
(br 224
(k 8 12 0x711f60ad5aded167182768e2862cb39ba175d5574ca98d0f50f31d6ae86e8f525e76813e30c3cc931b46d99a1f66e8be84d9ba7695ac085747d16a1673d4e687d3b45f46d43bdcd3343021b6b299a5747d1b50fa5a81a87d3b45d1820ef594768bb9a25cc3458b55c7d8498cf5ac3447a8679c6b3833d673b57d2b5b103e8c59972ce6eaba1673745682b4c33d58d0ae8fa3b595059c7a86a1942dc7d07d734cd0cd2b421eb59ba1671ea1a81b4cd1f45683b9ba39ced60539)
(k 9 19 0x55c50c56dd50ed3d4ad5f41da0fb594b5b1a684cab720fb2b43e8ed1433741daab95d1ced0afa9c85a1a41a4450ca04d9da568ba2d43687d09f9da4e8b1b1a3e415ac68d79975fd6534a68423a39c85ac6083b6615a67b161af34543073a86bfaae2feb2afa18b33c3eabad886687d16a3b41f4b90a78fb1ea0f529e6e9a6e28b50d319e768e213a1ce76aea0c98ef334768f56c414f4fcf56343345aa0e107634dd18b1ea55c3743369f9eaa7b425681ce6e9161ba31ab28e73ec3754f0ef2ae1e6838db30c2b418656aae284739da60ae20659ba295c516a0dd714ed0ed10b07d65db11741f66999706d38c7a84fcad992778ed0a7b2e5bcb58b5ab6d083b47db2e42cdd2b455cad8ed32e0ad3b4d35d41660b338c7d33456c599da0f51ce768d2ad66e86e9f69cb0207691d0b39daee9656c455c3b57f2ced0aea6942ee475b16543d459db963416e46ced1ba2943d46d0fa1ea5a82ae50ccd6c4c68ed1ba2e83eccf0db3d450c5a8b314f33c5dcc33340e33d57714b33c3d5573b43d447ced15e3ecdd0619ea375072b41120d4cd0ef2b450c8e9f61ce1ce3ed4f3740db55c9302e93629461a3e286739da60847c59ca99ea39c3cc77830d1f1fe7684fced3d4ad1574743b58d76d755c441c59cad0ed55c3741dab996711b53cad7b42eeab83b5575cc5fd6518d0cf23676aced88334698bd8d09a6768c7b1ab386e8ed55cb2a721da2a6b9865ced59d75605b5)))))
(br 105
(br 86
(k 8 13 0x3b430d971ea186bd8af16715364c38cb328639427cfb0b320ebc8e60679da4d8b38499f648855d8153c244d10378f326d790d12bc9703b462cc33cc7d99e47c64ca18bb98677a9631e56453c3b4c6acec096514329e2cc7db9a1862bd794e41932d56535a17618f6b565644645810ed3160b35ac4e4dd6041f6c8aca1de0f25d83cb0207947d9319341c354490b9083b264d8c3305717342445c45acc99395943dccbb02e6b1a026ccf734619da3264e5070e506a8ef52cf51e45a99e32652cb302d4f564d070e51ea2bc30d074e5bd23abc91a0379721c49d0b509d1722bd7d2242fa6e84d962368578db0c0a0e618839162ca326bc861b1a6a8594f50bb5e4b50ac98d2d6618579f66e84f88b5f452433c5dcc347c6589f8cf23e2ee779ea768f22d63b452cc323a1362e4a58a5aaebe8be8db594186b2b1a60823e41cb116e288588498d2618c697d2245a812e24d7906d8933bd7d1a4d1335c1)
(k 9 18 0x2243ecb90468bb15622c5b907335391922c4325751a213a388ca1a2116344cd05ca3a2e2112be8b53045f45a9da1863048d0be9824e8c688fae2ae85c8af1a957455c5a8b3aba5e4a799a16a334ed4e5e502751d14b30cd50d513e1562c47d9363b461824c6198f1dab89730732bab591a608594c13445f408f3e45893a30413e3c8713b49b0c15743b4c32d42d42742757123641cabae2126b996b2342757d304ba8608b291a9c81cd6b0f26a97216217d274c110266b9a2682253909c99a244ed1392e4588ba9710c31d45c4cd304272668c106a5a866b1a2ea0b71cc711752ca1d4c1475b50b5b021a2578c098618613c20e6192e12e574af2964e8b3859c2351f684d4aba2d6cc85757307718e43c47d0730c6595719ab8855c8393643c66afa608bb90f29e302304c310f2741eeab94f21e18683936167574a799a15d2c4a795e9c823e4e9862c4d537433c9c881122224be852c16ae2b02388a7a724e85f4890619de16e30c67a0e2f2a7a726680cf30c2354f6345a85e45a94f33ccd4e4b90c097d1813b43b4bb1074e4b55d41de2b224c5b8cd0ea459721361c49d16b244d508d344f5))
(br 133
(k 9 15 0x2e89d1622b4dd19217939cd50c9030c9d19d1f433d5d2bc2727195a6a8dd43c2fa7184e95d39cb512f1e60b5a3a4585789b0af2855d07d07d5749d1222758707d5cc678f330cd51752e414261850936294dd0e72ba33c1f4e32d430c7d8b51c62e63cc30cdd16a2e5c12b4c705c8c709712e5748d39c5299e1ce30c6349d0e7474d507d97d0c35749d14a6d89a15939db503bcac91a36c5649d30c234fb06a8839572eeb99873bc55ce75759d14f0c31f66d95a0bb12e6195d374c1031c39a32d752944e4b91f460afa1860c355c6a9de32c30c6596e1860c25799e1160f24d98e19e2945b8931962bc972b42e425c136ab93931c30c5aca532c674c69aa3893a0cb604ce8c095a2fa609ba31a2f26b42bcc331a16a30cc89ad0c3634cf2b4594c106a95e32c608678b70b755c4b8ac98261b3a0bb63430d9d1826e91a728568d50579de3ccbb15e1b6839ca449de32cb718eb5850af216e1de3cd7716641db11591cd5c415ee699d5e456c83aba6a87285d8e530e0f35dcaf3bc2ee579c631d390c099d2fab59792b47d10f2c62ee5793f04d07995e31c7d354224ad2d40b7394608d533c0ad41caf19e31c33cdd3cc14258ccf18e2d630e56a7e2bc55d4f38c142cf89b15e50c2bc2e8ad82ea0e674a10b2a0e172ada7216256af220e30ead85cca13055d1431575e54f3bc8b07d11a16e588839420891872ae33abb942778e509f16e6e98208b15919e778931b65082693a20e3e8469821651f49135450c43cb30910b7107564891f4bca7207d284274578d22ca60867599224ad30ccd)
(br 161
(br 186
(k 7 12 0x186186608b51a216a0b9394b719612e608679d6c98182ceaee1932a697ae61da3445ab1e1de3dd6b1cd5f4bb0af182182778d519e9c8528f33443acc91ce33d7d0a50b72d4738509d676819655db51ce769820af32439cb51aa36a60a3a1c8e68b50f73d43b4eb0b1192ce87d84eb3a2d4688ed304550c31aa32c688718d51965686a86a4d139439cc111f32c75b261de3dc3ec7b99e1de658609d6b783dccb0ad2f23b4cf4e471)
(br 190
(k 7 12 0x36215a7b9072720712d4588d12727389784bdcd39c8398215e0dd33a608658c12ece702bcdd19e7d8b50ad344f705d9ba83ace3361ee8f8ce8c139c2ec2bcf759c674739a31da344bcaee1a21ce60a0eac87387286699e2ee3e4e31ce36d790c12ee182d899a3bc3bcaf1ee2d41a4c12b4738728d8982389a2177336678609de176739daab859cbb0b91920fa374b7b3a2ee5bcad0bb304d286ea727b8bb9de1de3dc2dc5586e99e36cbb41d6b)
(k 9 15 0x2e42d4710768619ce13a6db9a1962d4294ed0dada982182648658971d639a1b6a78fb10716e458619da609ba1ea30453da53343044746696a1822d58702dd6f3dc5a87799aa78734cd31e3dcb9ad66a8a583dc7916f1c45a8679071ee18677982335cd32256ae2064ccf18d344d08728e2568394ad1d676b8a0cb2742d4ed15764cbb99b077976a599e1ee599072b41722e907335b106d8ab9e939433ced2b41ee4687b95a2c58d0ab99e31e8399a9c84e8e509d2ec2ee3dc3dccf6f42ed072b42ed1d0679de2d6bb82ed6b41c41cdb0b12dccd3542dc5d8e51070759026848b16f5accd0c31ca334b596204d9ee2ee7291a334d10c99776f42ed0734256b3abc8bb59c39d8d18d18d304ed0f72e2e68688688cf5dda31992d42fe688b565455cb384baee20e2ae7791f0c139cbb30c19d5fcbb056976bb839d7f4e459d933ec33a33abb9ee1ee9f8578778c32ec7ba0eb582727db325e4375953260dd20e3055715720e5d9931773ac1af37483868aee5d9eeceae623e4e455c9f9ce33a2d4bc8578678b93ed393dc27e7390764c19630c6da3e2364fcab99e66b3618d3b42bcfb0d55e42f2678bc9e619d5e4e755c1ce6da3ea58bc869c6a9ce2ae41c374f71cecd87ba76bd84757b62c32abdb1e17b3045c476a7e5e5831070f31ceab8688dd3dd730674c11aa1823546dcaf2dd3f5ac3440c11ce468af07d3dcd119ace93904687d674618b53546343459d5e57769559)))
(br 119
(br 86
(k 8 14 0x2dc618284cf1f60a325c25cfb344c10970af344344cb18233cf703c8d55e447cd1067a3e6186a8910a327412e6a8c23e86a8c3182508b29f6638519651da0cf26c52af20cf5ac56d6511f5dcc30b7186196528fa2ca7d9ca04b9da65830cbb12228ccf0c8a7e136244f7344344459aa18632caf0c30acb3a33abc9650678c35e5bd55c30d3908b12230cd50c32bce519919d1cd6655931a5c4c123435422c31a68a7e12f32c3b4cf10730c790da5d85d93a16f53c7d871ad62f2689ee0b9979564d10af07d3556b1da2945fc30eb5b025cc5647a8bb9dabc98d2fa3c86a8c98cb5ac7993a6385acc30fb5f4d08768b29395ad990c33321f6be8cc9daac8a796b634c118d071b0ebc83e818e588fa24cc3942b582c579107063962b59422d6a791611220e8796f2f663467ad61995ad5b18d33abb8ad97761ca1165304c30c12b233a635650975e4d1335c1)
(br 206
(k 8 15 0x4e88d3543946a9622ca174764a116266826c26ce523409b1f41f5572dc911762bc2ed1d09133424446982688b99872b21d633c7c8c10ff1820c15cd5941d6f0eb15933c60a961463045dd3916f066acac3a0e30e5bd7556c31c274bb11a11233ce508d30461c5957932a5dc41d5918266aae618648ac9827d8488468fa0fa3445d962112648b79aa08d3446a9ca176608618b79aa1aa7293a1572f6508911f2cc8ad9ca1f2c38890b294261cc130c2c418c6594216e2e8594a13048b16513f6842dcf91123e99ab58ad90711a0558fa1071f4c316b2bcc70cf3dcd50619b61866a8751071075cc1a24d85650730c75b16316d086a95e4698213a12e3ac7d3241f4488d494215e30445822d59244186269121f5a5057977224508b104796b22450982e08758509a122c4e8af03ea724488f8a13048d3355d)
(k 9 16 0x768369821da2e83b4c11575d4a51596348e81ca3894a17555c3b5593041d6d43447289d1391626685644e94f63431d1d0b59160cf5acc31622e430c9d334d507112f3946694a1362e44e8a515e4e96b0c333419ab8a9e19a1cced12e20e5ad5d2842ae768c39861da0cd55cc30cd5758b23c0a53b57508d59455d5d47c2747695d0f32725ac8d3ecc10c31aa3942e25e4a117211e1da508c6971142349826682ac5c4ae9e62de20eae986608759462bc7291a2ba2ba3554b0fb5f49d03ecc11ca4e8d516b1023b4cd4e5e513439416e668e51722e822ccd07699a478b91f69c872aea328638c91771f2668688644a49a914a688509922fa5c8721922bc734b91622aaea1712b28e82ba6393aad8bc8b8a7e6686d0668c756c970cd12e18e18e51a3a0e0af24baba2ea61aee15e2d60c32855d31c32c578c33350705c99a1cd2bd793e4d50f70a515e728ba9861422dc32c9d1866a8d48a10ae8c3284d512f294c709d18e574b11c40af27c6184896e1125e48d0b712612e13aad9e65c8e696266856d79097574d54e47d06189d2ea5c868afa3b45083442754f18ec69aa0b71861762dc8b13a11abca72272272c397235422c5189718e50853d39030ca13556b2bccd06886393a388bc84eb1a6a88d2c4f5)))
(br 189
(br 77
(k 8 12 0x39416e7299e1ca60846ce53447a86788f9821826e8619ca7d86183e84b9862d66e8b53d5070d516e0ba9a28f98216e3051f55c3546097e41c304cf0d133a2d53f3342d43e8dd0b52f25743547d334af3cc33a6a9390cb55c2ba55cb715d1da2d4cb0b50dd574d52ece717117f56415a394b50c11ba11a569a23ec3746aad65d81f4d516b674234d11bad286e83eccf7141baabb3ac083e8b98ce8b11c4162ce84f9426a9ba33a374d10a11a2354c1574f715d1da41cda8fb17337433c304cb1c43b45e476b26ba87f9070b939d390bfa8e5e45747f8aea0ead8fb674eb)
(k 9 16 0x3b5b56e4508728e52944e87d9d6304668979866e83026e8b11821da5a8e2dab8a0b50b3b262eced6d42843ad930c92ec688faba8598fb0b51820fa668609ba1827db720a53742d4e50dd2c4668b9605390e703e8a12bc488b93dc1baae9c66a86889d06596a7684e9ba16b274d50d52f2669ea3823ec6786892e4e438c6e8d13dc3443ec718d51e4bb0f33341fe498e31f630c658af394ad0b11860a1374c3827466986ca85889d5e5670dd072afa5e47d19a688bb8be8dd3442c468af2335570cd09f8fa718e513a1761ee7a85d95e30c274cd3756b0dd1ee1ce41cbb8550ea274af0579ba608cd07d0c1274669d6ae82bcdd1c6394334489a25e46186e8e53ecad6746345c55d16b050b1aae8aeae26e841d8d35a568728c10ad3b4c68cd2ba18d352ae8ad375d90ad10730c57830cbb1a27a82b42f2569767b8e70ad3cdbd1716b40cb186839ea31a7999a2e21a2c69ba11630c2bc6e86e8bb1863cd071f55d354302d48635c15743346e9ad1c15747d057b1aec8aeaf235a16b2cd8d1813740b93358d5e4f517935a569914e432a0bb374374cd1cab58729f6c087287f9821993956b0eb16b38ccd1071ee2d6619aa1ca7daca3441861866a95a2842ec578e52c41c65099a15725c838a30612ec669a21ca20e56ccd3ad790a11d60a3b3616ebb98332a18b2d660b42578d49a13acdd0ff047cc1374f33343dc669c61821e6668679866a851c3ec3fce7684c13455d6748d))
(k 9 16 0x39c8398e1ba18e7184d99d3951b0738dd32c6da1e28c674eb0913543741c5b10678e2ab8488e2638af16a394ad0fb05a94276861aae0eb3251d5d40569867294a3e430c5c4b3b8a6e8c918439464855cc33759d6040dd41d711715ac36cb88eb5d40dd3dcad1da0c27594225e5dc1d6619425ad9d0dd30429e6d865a1e2e6146b18b19967b9aa19621e6d86dae61467baaeb7809b3dcdd0469ba758d16743b42742bc7589d674dd1c43ac738758b595e20e3dc9b374c10ce9ee41c6d807bae6ca8fa184af1866e8e33555d08eaf25d46755b056af2b38baab223e67483aba16a3b4ce8c105d19d1c4609ba1da3ec6395a50811a8d95a30e3d5b125e2ce1dab1aea1ce60ae21635e45dd6f1632de56d7514f2ceb885e5af326ac826cdd1871f4ceaba6a86187c8ed1ba878cf0dd182738739c6ab92e1aa1b68d8ff0ff07d3b46e8db0893041f44e9aaee8ce8b998275836c758c11722e8ad07d355c109b1821fe3ad9d0619d6838d5234cd0f721e1d63dc879961ca1f66e95e0cb3943accd0af374674c10e4244f51792ba56431c60ace73832c6515a6e41ca56b3a1827385a9593d4574dd7645ac3ed731d658c374e30c11672c6619ce16a172bc8c33d5bf07bab2634ba9793542ce6e8c718633c30ce71812ba71873afa10f30d9d2f2aba720fa09726c4891a2ba1842488d3742446899a32408f92e528a137466b8a1ea0e311a1f471344648b919ad885c5b51da2b2ce82359d3341592d63459d31a53c2ad7123425c25c55224dd30424422c3357908b57425c3089119d304d1186468b509f9ce1ce838db0aea0e4fcf71772b6718b31f21460c71e4a11766e8fa6a80fa184dd2fa5e4a507916a768d50f52e42e62243ed5d374c14e5a5)))))))
(br 174
(br 156
(br 102
(k 8 15 0x9d85eccb674ff3b48390b1aa34c23cdb0cb1ba182ceb824ecb297b13b29cb2b2e1fe65af223626e60b3a54833d7b26c65cb999d10f4ecb71730cb20ed582c41f4a9136bc9a10bd6a563065a1a6a4c157c594d33ac5dc2ce1f55941c32c32d973fc594aba6e79833d570cf53c0f32bc8d8bcac61bac3b2e54858cff21e2ae678878a911257af62ae08f5dd0f34ce310f19e30457c24c5bae619d30c679795949d9d66282689d826af22ae123234b1122ce8b22e6172136448b4962578798d52b61862dd9d16224c9d0af0c32ee3cc468a91a58b0ad962274274a91690b75dcaf5e42ae579732cac38fa33a34e65c65d5f09d1a60fa30caf5dd3b1591cd5f4ca8ad9795dc56430d776755719d1cd1820af5bcabb3ac597f30e56c62d795948f177152244d48b10d0aeebc86daca2ee30eb2b2a3045649d977123276588bb8b13059d314ef)
(br 117
(k 8 15 0x62c698cb1540659ba34876b3ade8ce8b71f4ca95233a1526746746b1a4061224dd016ece90257c5532c684d28c5b7a35e31d7913b15b3fd9d2a47d2b20c71f4912f40aa2347d179179794a90d362cb9039c971f4518af0b294e0cb22c39d3b14e594cb25c2e48f16511633a53839ccb0f65e9362a822ce72dc276ce95e40832db30cb48c39c6e96e58832db307d56cca8ed0d08face95221e19d4dc878c716e0f68397a19d564c4aca4ec5649d8b72bc564b28b19b32dc16e2995e2c62bd7f07f3663d85b97f674724cea0e739226284dc2a477afece8bf8b2b825dce483fc8d6258505b8658af0ecdd15f2e64ec374af18517f434cb23411a2a9620dd14e3497ad488698524427639cb28af244c5039c5b9ba23c8917a15e2fc4d8cb19d3748d0913155904ec2dce7614584cb18a468752e4c1)
(k 9 17 0x1b32e433d7939c7b8af0d307d38c41c48a0e25cb71a633cc508f17a3cc6d8d3274314b510d1a51a92447d063922629aa0e719d2249d17a6e86d8d50e70e7234c5073abe2dc3dc22ce7234629ba60834c4b8c287d3bcd509b1a67985e98538c2f4db0e09850b72be34d6725c839ce0698b3916c29aa2d4cf1851f641c39ccf048aca7798a0ef31460cb286a4c511a269ce11a2fe62b9a07bb82b28cb1770d359c5a8fb0379772344898a73b0a6097206998a1aa3e92218a12e244e72343149d0e71c65a8679da0e73147197a09d224dd1651963cc718699ce2f4b90350fb08d16757ce73740d4ef073a0e3bc9bb0a60986ac82f45799e3bc1ba33caf3dc38c678bb9a60cf1b35dcd3614684d496731a2b236c628bb9a62ee59da1614c107d1593665a438cacaee6a8c515933c38c62563374624bd9770c558cc10d51ba305832bc374374c70c534c61437567304659867386183046eb7a30c48b1216e5c848862972375a118b1772f6d0ab22ee17725cc56555753c34c0fa314af0c52ec2ae6d8d50c52bcc10d51773045dc970c50c53055734cef04e98a30c2f40f23d98a2e425cd52c65d8314244d51972f49714f1125c9a60b39773541a6bb98a4b86a83d98ab495e15e2be55cb39766e8b399d1852e434cb191e2ae1a12e42e58534c1b41bcb92ecc50fb2ce6187d8c506b1725b88f2ae3ccaf304e703e9623041f4564d4b2e126704d48ce8fac49ba1ba2a4bd0c1086982614bb9a60f208b234971821f4d52e42ee13a6d9821621f45e891972304d5053d891a47d8c48fa0d23ec2f47d65cac9ba4d9ee9d8738cb044996152718cf19d3b4244af9b65e832c9d9da11e31ce7077a7639c5e85eabe1d4db304ff)))
(br 157
(br 121
(k 8 16 0x5b8bf09f17e12e77aae0ef6742465a4d55ec51cbbac21deab95e17e2dd870bf045b16316624a13bc2d2b388faee3fc73873aae14255d470ff19d47d872bc18955cbf0dd47c7f94615e25c538c48d2a3e2845796e12e2bc5b85ba8e5f8ff0a10a12bcc29deb79823162ee28ec595b15b25c609de61cb3861459d8930e608a38b714ec98d29773665eca39822dc5c9970ed5dd930c12ee355891891aac392e0b1186c49ba8f8bc8735793bcb3aae1aa11f614c139cd30a117b06eb129b97e1822de5b865af633ac384eb127f8e73ac6c43026e8c9674608588b596a3740d25f87d2a41ba5483e96a6880d162c5dda926c6923a60b120a92bc648469a235411a7591d05091a5798208d304b08609aa5c848c4b89f3542d47397e14e344c10d532c51c6089f17e6e936bd86484b84b96a172609a22de142624af13615e609ba5b82342c4d51732ee134c29824d8c908f98223c4b97217e6e8eb34cf7)
(br 171
(k 8 12 0x933bc859772ed5b3bcc30bb986738d30db3dc17a578d305e95e7b9c61c61ce43cc30af3dc698cd37438c778c39c63dc3bccd6742bc6998ab4833a4db3ebb95e565791727ba4618934d5b0c30e32bc26cd3195564dd3543dc18748cf70f7674d509b1611c634caf19a6e8ed28c19ac999a6193ab08c52f2699de36c334e30bb0c534ce710f3741de7195e2f21aa8e8dd0e32bcf732c1a31868e891048b12b08cf8bf674578629727382f65a4bbb3a624c30c3284628e68588b9314d33bc18b4349b2b22b2ce886a3a2fa584b93dcc1)
(k 9 16 0x579470bb3b46d8d31c637421e1621525595e6e9ee0bba46578c282fc3bd7726c5c855b5e579872ce2e4b748cf717734c6d89b82ecbda467b9630af61c699c61dead811a22c1e4588a126cf71a6579ba6a82fc2dc6d95e7d8d30cd1a60d36157b1770c3246c599730a5ecaf3bc32e1bac593616e2343746d8349aa4db520d126e4d84d9aaac829cd54740ef614d516e36cb93dc3bc7b8ed3fcc11370879772bc5dc48ca70a751cd33bc1b6699ce0919366543e84ba3a5883c9727b87686a86199a2ecef0af36c0ff2ed7b39c2f6a79671b347ca38c934c34c274ef09d3145387788f2bceb19d0a71d66985e83791d2749b3dc1de2344d30a39a59cd30e71d636cc52e4c1075b1242c3fd7b11f34c3546d82e4c134cf728c36c668778668fb1ba0c35ece7304af0ff3fcb190b1bab38628af1fe5dce723e5bc3143456f1772b6668c13bcbb19309f2c47f86757b0550ba22446982f089b8c998953cc18a78a795e15e77aee2f66256f6ac624d796f58ceb0af04e9de6a85799a3b42bcdb1ba58c58c4e9d6878624bda9e21ebb873ace51cd305c87d3ac1955a4b11726a81f45534430a2e49d30416b2bd9d057b3a3e83e94f26c625950c9604dd0dd06e8aa6247d2f4f72dc3043bd6f051cef5bcaf02bcb73bc73a1e1fe1767390f58c5bc31477a8e58ceb0be9852f2a38c994721a314e70ed1ce8f85cace6983e86e86e8eb1f4b10d510d2ce6e8649de4e87597a1d65c86e89d304f732d61)))
(br 163
(br 117
(k 8 15 0x3047685659d2f4152284af9ce15227466c5c4e72a6408a11824d8ca9626285ede52ee2ea1495d47d05dcb71523eb3a6485dcbd88b674cd0af073b0a1775659d284c10c117f274bdb3a33a306739535d4698ce95e3049b0bd17f15e73aee628738cd8bbb4a1832bc314c165d9d1a657c2f4608e26ea0e3ca0c9604a48a4aea3e876b0a3741623897517f0c7162162bab6656cc3a92628614a118a608d797f07d3fc3366699e3660af196bfb2a28466d593165dcc505baee2ee62b4a1ad5a4bb8c1b0e66d7b6751b0e71491ce5b82a49d1825d4cb0ba992304af0bb96e39da50674dd2bc37466a92302162ce9961ba73af62922fc579a67986082245e85e9225b8c90b73046acb969420e3cc60b166986585b8cb0af674a48458d318273b4a628608739e632c2ee3e97933a5b85fcb71ce2365e8bf8669fe658659821163065b95e6285b8c50c532cef6cd61)
(k 9 17 0x11b1da146146ab8c710707d3546095e182354304c534cef11f0ef354a48d69a558447cc105bb2e19e30e8faf61827787795ece9e60ef22c22c2d2779aa41d9d0d53cc8d8d30c51e62ae779822ea2ea1babd9ee1962ee839de30a19a36d9d17b374c10b70b75d42acc139c2d4609e6524d4923655b3182356b89795fc5fcc58cbaf2ab83dd7f0e7305851a509b5ecaf8ef18534c628c15d4614cb84e8799232d23e88391a304ef0ef3159d354af5643cc3cd1f06aafe73865dbd17d3055704d8d33cc718ab9de18a62c5ecf71a631ce70c10d339d1f5d447cab8abaee0d52ee585571772c23051f3cc5dce333439aba9852c2c09721493bc2f6579ee057af67b9ce1c639c0b9314c73bc16e738659de698778c29727bac223e0b9584e730438c60861cc09c66686cd7b0d32e27195e8da9e0c5354658d886a86aaf2ab86aac211e5e57534c2dc16e678739aa699c61610c534c839ce6d85b8ab9aa0cf20ea48648d50c923c62aae698998d332c34caf0a3169354314cf31cef03bc3e96212e509aa04b8fa6a89b2d411e648b116a6982d4d52e441c34dcd2f4f70d317f2ea55c326c59a618ab09ce60a3a0cf3b45ac3bd6111b56c6799616a19a5dca90ceaf6468668cf3bcf30658af3346d8e741c33c5f82bca33bc146769963dc2f4db0c28c55d43156139c26c5782bc8d32cf3304ff))
(br 155
(k 9 16 0x1772f43acc095e05e9fe2bc2f44e9d6c48bd6cc9d3ac7685e9c617b3ac619babb8be8c5335491ab18e2c65d9ce0cf3bc738718ef1ceacaae1776a4c09952aeba8ab8db19e19e7687d9ba15e71ad61932a6628b715305e9f6315896ac315730509deb583bd595946a4668eb0dd0ff36c3bccd5ad9d0b286db3aac8ed1d639d7511d0db29e23a619ce15f186738db33aac85c99329e1b6668ac98677aae608af8679592464d86098a1765b8628f72466d82feac9ce6e90f05b9775ece30aba3a0cf182aba9e19e55c674b995730a608c299d64c304578674c331d75564ef3542ec3045e8b71362be5c9b61572ecc519a1ce688176ac9ce2b24d9aa0c32bcc38558ab98619230cb997618a51a3a055aea6881863e98e6a85dcce9766286a857916274cd061aae186b98b7aca2ae4d8ab96533439cbb95e60ab226613a2e4688c52ec609fe778608af19a6e85cda70dd18a7382f49d18a2a45c8b9982292669fe2b219d314609ce1522bcc90a9193314669fe32658cba8284dd0a10c3674c9524b75dc6245ccc12eaaf85e8c517e5fc1b6314931cecb8c90db16324d5f54ceb41c39c674c12de17731c284eb52447466aae1812ca1a28e86099d334274ba8b2982bb8ff65ca90b5026c6d8b755d1d3043acc30c13fd8906aa3a5dc09d30c4dab22b25c9820ab9166a96117715922d9d083aae4e8564316e08d22359d304cd3bcf3)
(br 153
(k 7 13 0x5e97f41cb795f0cb8f30f331cbb87596e7f8eb324668758d33bc1e6ce9a21e66a8dd41c3061e6bb9d63fcf752429215eac8ff41caf96739c17a315751de838dd0dd3543bc18a6e95e3dc3bccd67460ab247557018a8e9822bce70ff1895fcab8305573bcf315f23a2ae779aaa587b8b72921ba1ba6d8ef0c142c5c4c486a8d35dc5dcb898273aae1530eb57c3ad776c438c2f4db18a3b5891ba1ee374d51571ee614c146d4f)
(br 165
(k 8 14 0x15ebd87f8eb31453cd30c559c39cef036c579cea7819d314bdab273afe0c2ab229e919772bc123564bb8cf5fccd3bcd50538cd29e77861c7788d1ce6a48e9875c46a58919a629fe2e20ef18ac18d339c23ad5861c73b56d4b12a7834ce759d6130453c2d4ac9862e2564cd12315f3bcaf0d347439a37459c6d869a9e6285f5c1342ac99d39c334618629cd177675593bcc11590db1a533aac91d39c39caf8bc99d5dc564db3bcd555c30c19a33655cd333ce30c515915f33c33d4f0b199e0e2bba1e619da03b58953ca911f34c629b606098e18a618af89b15919a6299e2be659da7fa361a53542bd9d0ceb1660867a3a31219e698354cd0cd2e433a6698930c13a3359d304ef5dc475670a4b0e2bc344c119619615268b121773342c266b0e304ef3fcf3)
(k 9 17 0x9182f4e333abb87b87799e39d1d0c519d18abb98606796b674ef3345fcbb8cd3126e8648ed0c48ca5e86487b8e73447d077a3e66876b0a2de1de19ac3aee6545dcb79d6ce8654c49a508916f274eb3ec61835e7b8c753c694eb1f4669ba1b62bc2c4cd1da39c18ea78cd37419ac198732a69415e6cc91624eb3156118123e30c6cc39c878e7314eb5fc8fac63521d6acade1d658c6bd4f2deb095f08e9a223a3acbd1ba274628b56243fc918cf1ba19e7bad60dd2bc374cd0d31b63dd1d55ccb07f8af1867383e8b7b3a758579a609d3bc23c2dc2bc4eb3a3e95f3acc90e705eabe2dceb2840ce9de4895e3dc5e88e873986469a216e19e0af5acb717730cef0ef36cd88bd8ce9deb099a05e89d3ad8919a1a51f561374474b541c34c87957063a9e7d8f70dd36c7f8324b719a16ec18dd16f2e616e3358721e312a798a0b7b2e29ec398acd831db11623ca315890b71626eabe75a3616a11f11ab099d3340353347b91a2845aa3a1922c22de468b7b3a669fe192334509d67981f4628dd067a3e5bcbbb5209129c57cc316a3dd8506e91f2bc2bd576541ee5dc16e6eaae5786eadeceab20db17f39cac86e97f61432a5baee48c3dccf2bd4f05e4ef56c12e778c39eec28328bc845942c28ca8fa8385b8acb0a678678ad8d33bcc547434c674699e606a2ee3e8b5977674ef334d5)))))))
(br 178
(br 156
(k 9 16 0x33c4794e10734cc3077b1629c2bc499ea362c294e5c85c9866a8a91626743ec2b2618fb6141ca61b3a60834a759ea2446098a4683046f4b13945cafa18636c7186f4c69de1b631a5c887986b582bcdb0ef30cfb56415234ce321e0a73546d86989b624f70d50da1f6608618deaf23ece5159634ef4ec2b26189316b2f23eccf19638c2a477860abe6d9fe1de03c9ee31c778779226a9161ee33c638ef0f45483c98ade86d059d8720e69b1a538628ef0deace6987f8c72a4c30679a65a9ea5687f8f51c11f41b69d9811721ee39a5a9eac3815e9d84bd633ac56cff6f415a7f8b9604204102679a61d63fca93d43947a9770a96043dcb90cf2ee7f8518c09967594e1ea5aaf20db1a67b87b9721b633c634699c67a8ad9feb5841cdb0ce9b61f4eb15f1b62e436ca93d41a68390f48c3d56b1bd39a2f2e096106f4e55e4758e356cb38bb9bd2b6ce9fe6181ee698e6b1ab58b598aac97a09a1cd134568368892a4e318a08f17933cd33d45e4498d50ef3941fc549c61c12f2779e610b38c2167198e5a8fa16338c7f863cd319e7a87189b9d63cc3ad07067b164ecef2fa075abead8ad9de7faf21c642c5649d87055762c55caf1575e4ef08d1527f82c53b1ea62ad64587186da0e14b62cef0e514b3bcff0c5aa6758878b0a7e1c62f27792355d3b0eb1793bc3ac0fabc9debe8cea4630e1debc9fe5ad770489aa2c49187292636c674ab84898ab08628d354d950664895ac2ccc5b2a244608c50916755929c3ac31c6796643c56cef31659c1127795f122166549b60cb3ac7d0cf1b61b67798a2a62ce1f2654e6b161f233cc51691692c57955d6b0bb9c636c7a8af9d630e5dcef48c1d65383e95230e5dcef17b1dead8b38adaf262cc6abe7f8ce8b399537a18b3bd9d31a448ca98a3055930ccd)
(br 165
(k 9 15 0x19d09b986c68718ef18e694694ac9ca1de38cacb1aa781dea7b1a5c8a78a798b3bccd0e534a619de7d8779ca17a73ab21a562cb90ef2b266830e6694e17a2b2469f67589b8a718d1a6314e71b68e864d8d0d319ad28668eb69c2b4b919ac6866b4aaf811a7db1a3141dccd3bc7348eb12a798211f2deac8ac9861ce8e8314a70b115a2f4c71ce59c8ea9e6582c233579161604c4a9e06299eb0ab21a68e8698c70a734ccf3d43e4af47cdb0669c68786795915930c2b6699b633ccd53c6c430c67af2675773bc34c668ef08d564e52b463c2f2674cf2d2ac82b230d793bc5e4e75dc34c61ce70cd06799ac79dea79aa0d35642b2698ac97aa78618e736c37aa79593940c3564cd0cd53cef3055708e8f518653ce70c3aee53cef0e53ec1873bd7738c2b6619d60e51822ece71c62ee19a32c60a9e778fb0cd19675b1e18616130c30cc13ac678d10bd1de7d8669aa14f1d6779c664837ad28cd2c27582ace7304146648cd1963457b0688c508d08d314c139c7ab121863447a9c61a2728be8ad0d1394394c70e56342b4c10bb94e2f25d8cb18714e518bb9610eb61c60986669de7fa5e0f53121ea2f266abe0c3044a3ea79ea6982b4a718717a61863a3a0fa29ccd314db0ff056b0a5dc3fc3fcad604668b957c31c679a6728336a7aee362674a917d1b6c49c68d84b8c3979334334cf0a139c5a86695e186758758678af1d6bd86385e4af334ad0569fe334c12a431c2347f98218275b1205696a638fb16739c18662ccf15eab9a629230cbc86386199a30e1a66257915ec59ea15a31cc38bc860860aee6199a7f8668bc95a305593bcf3)
(br 157
(br 121
(k 7 13 0x1aa13f2ae469a231a27e55cdb2b442c2fc30c8b55c5643bcb5aae578bd8d117e32a4b868b0e22d3f334304344ad04689fa16669aa624b50c913f3446082e44d9aa2b2524d1192bd8608b50b51820fa489a2048aae68952c49ee15275855c568b1172235575e4478fb3bc2fcf72ce2a656464d5b47c59c59d6b0ad21a634548cd3442e4fb4fcd3)
(k 9 14 0x7b95226e629820f726ce50a938c29e609a61f229e0c3234314cd564046b7264d9d31aacade609de16734c5ece508f9a6c986d8eb5bc6047c8eb3265bcf70bfb4a6243443bda521657cc4ade1de39c5bc3bcc495a6d87784489115a11a5ca7e6882245511a66b1a1ca09739cd1186bd982b081a29f9763dc0ad4fccd13f2a42a4bb38c13f3bcab0ef3345e87785c97a658c339412e3bce51fe3ec7b9821ee2d2658c139c29e668a78cd14f2f4cb14f32453cc119d30ceb4bc34a9f865468a7ec687b8718ef0ef3dc934bc1823947bac2b788589f92f38c43c9f861ade778db3344fc36d4f068a7e53cef0f75bc3bd7713f39c97b262bc558a739460829cef17e858334af13f5ec29cbd9de718558cb43c64c5a8c139c38c73976136182779b6bf859ca497632c2fc7b9c621e13f2b45f84898723c634b93dc11e8795e6984fcc385253f2ecc99ee1766993631414e7289b830d375bccb8bdaee578b79ee1863345398208f334c69a677ad66a82bce30d13dc728e70734bd23a7c90d0e70c50ef335990bd3943bcaf1eece87282bd0f1b616277ad617a2c57d246c48918728ef56d6132c19a6d8af8db10d34c859ca07c9526d8d11a67b87545a95242c3dcd319a7186986286999212e68b7a1622d656c24c61ad245853d814fc30caf18b18a19956d7934ccd07d394ef2b42b2d28b495915a2c4e50e71761767b8858f71de0973bc5e4f764cad6f4189744c89223e4ce95906989b3dc858e71b6de97a1ca1912446d43442c8785385098631645858af2778878ef2f261cd3053922284db334d505d9aa34c34c284c30a9344db0c3036d936f4ad0d31862846299a1a6be9de33a1a22f4db1875f4e730557))
(br 159
(br 167
(k 8 14 0x31442c65c56dc138c65ce09b63bd810859971dec08858db61c65d936c4c88778e31cac488685c8858d3584584d2ab2c691d0eb16b3bccd10b1de19a62afe1b639c77b260f74758911d1a53355730415e718db0bf142142678db334434e71a50e32c2c68db29ccd0ad19e36d930b597a7a8858af1ee39c6d97269855c55d0b25cb7b121b639cc98cd26c182c686098731a5c4cd3bc694154972de629aa32662472864cdb314758669c60a933c55864cad17a314db0ab0a736ccd34d1b)
(k 9 18 0xcd0919de39c2b47a9c6bb8609d619a41c605610eb46c609fe1d618a738669b638d1d0578f51d63fc8d0db1611613fd071614bc38c698919593bc7a83e9b66a99a1ca39c6692f43455c648cd475950719ea0f534c39cc547438cff06995a0e71e669a3a3fd871592c61423d470434da33ccad3343140fa799aa5d4c4b2a5a86554932214906aa92ce8435a51e16756116119d524f3335770cd332b38b3b1a1aa8686697a6987197e639c629c678db33431ce542c628728679e636c9b18d08b0a10c71763e93629c6743cc7d5dccd3bc0d542ce30569c6698db06099d42c699e60ad3247983359d354609de57ab219d3cc7187989b33c6282ee669aa15a0f32c4cd31c678bb3bc334334af1952c6629b616731a604ad0cf091354cd0c52ce5e9a67a826c2bce35ec394704c098d0bb1b63cc3cca3116ce8d2ac2668c13bc33c31c538c136cc53fc42c0a12b4cd18a778799a60a91a65e8c90c7314668c136d1d5ac3143942c27f99ace879b1a4340c3a92ce8718ef1e13cd6133434ab0a1a0cd525bd19d19a292978675493ccff31abb85c86a8c14346f4ad1753d4c68cd58c1aa468578f3434674c10779fe2ea5795a17f734394608af15a3fcd2ac215aceb1a02e5a53cd610f33043bc2acf32b4cd56428c558578f50c536d071ce1de12e698a93cc3ccad0ce9ce33aac98238c3bc7999a8e9a22363045842b4af04698d2bc5e98218275ab22362c2acb0258c0bb3452f18a2f456872a3617b175315592be58cc13fcfb))
(br 155
(k 9 16 0x758624eb1825483d47dac639c30461ccd3ac3ad753143ac58cbb0eb6055f0f51d65dcbb19e39c718e5064946758d55ec62c3ada5062b4a8eb0e1d620e20ebd8c39d6ce8bd8eb5845dcf30838c55ecad0bbaf66a99a0f33161e675a3a1ca3545d4f35dd6f0f50bb41c38cad06aa0e66ac6a485d4eb56c6946256b1870bd19a304eb15f312b1a5e19a58cd50779821deb08314db1d6355895bd4f0cd03359d5bc6285bcad18aba96341c0cd634ef3540ad5d4234314cd69430d990d51610fb6748d0a13358d3bc33563305590ef1590e72f42de2b4ef674c31631632f45645495a0e758d0d1825c86a8ad0bb0d515ace87798ede8c08c49ee39c718c5b3a5e85a86798e1e668afa7a80f72a4db1ca38c628619de568c48bd30486a9e1761f2304f70d10bb33cef0c1186738638d10db304f3474163314db1ca0ad2a4e3053d5b1b65686647c8e52b4c315b354176b58db41c62c394c308b53ccf14f304ef0284cf3322b6c38c13bcf333557)
(k 9 16 0x2a56339cc11630ef55c55da53267286a8e519e38c1827f9ce6386785e8c11a233d890c1169302569de7b83158918f634649d62c23047f90b033d5730e859c60b599e859ca16955c72875b0e18a609de6686486997a1a67a87599311b1aa62cf532a0d33450717a32462b4a18a75a3a398ad95f0ad23aa78719ea29e31241c799611aaadb4a1d64742f48ea9ec992e1de2c28d8b0a0e3cc3bc3bc5ddb1704ad0918895ad9d0ad9de0919a630cef2bebb9aa1fe28c6751b15a6299a15e12f62c629ea3fc146564bd3acca816b2b46a9de42c62b6e64d775d42b2568f50bd56c2b43d58b0d15657d075aee6559d1bd0ee8798ef41d992b4be8cabda2eeb08665773541de8386a8f35dcc58eb674cd05e8c5192758f7107326698c395f16a4b82d4cb2d61a234c34cad1422c4648b541cbb02b5b13bcb08c3877ad6ce99a8eaf619e39c838f51d607fb0e57d1b0d1162324618b541c2f4d525c5fc6a95f2361935d42f58919217a688d541c3d43d4d51ca38cad2ec17b46c628bbad6d886aa0e20e3147195a66ac602bc5d559344bba0e32cef0569922f4629b61ee6b4ce9aa2fa2b2ce9ca35a17a3151d2fa758ce95f0ac97741c6a8bb8519860c35dcaf3ccef06d314cd5bd49))))))
(br 164
(br 142
(k 9 15 0x3320c9162d8b020bb2ee374b7193193176d98ff58cc08de9e53da2e62d4d79766056b6240c52ae5d83754f64dd509b98a55c58cd52745dc50d63334224754224cd6dc2ac588b7362c9b0e192335815841d639c46dbd0b12366998a0b31f6b08c51422b4284284ad6f4dd0ad0ad584c903d1226a8584e70eb36c314b09a61161ce5d8bc8a73dc619aa1a60b7146b08c33acc92758538ce32f46d96b0e316b2b66796a7a9220da508a507398e34c56ceb0e72d42b6758e2628d08db16e31452850ad66e85b9792e61a6af85e4b70f556caf96a1c634c3ccb50c2b58488b55bc224468b52ecd10c085ab127a83ac712f4284dd032ceb16a3898ae282d43acbd0b534466af2654c0840b0ad8806a1f4b55e42d46694216ac482dc4fc838f75ad89244c29aad28344d30750fa0353448907d15f2b65acf52444e8a10d12940bb1b4a137589036987704324b50b56246895a0aa3444e8112ea86394a2a9ed3126eac20599bab099abe8244c51aa3440c73447daee0db2ec7b8309bab582b4d15e5bd0ac86e9855bcbc98a2de1ee38d6b2f25e8c90c48c72fa489a20ac98e3dcc29226ab4a0e7314658dd161324588694810c52446883c9aa3245898e2d61c43ad6f08d5846a95e122112648b13dc5517b044b0e778dd05d3ac5843149117a2c4568ac86eac2469a213f3cc679070b59e66a8bc9590a356c5bc3cd7b10764cc38aca7eb59613bc2d62dcf3374584eb22c61cbc877b020ef5ad570c51a530e779435bc284bc9615ecc33359d)
(br 190
(k 9 15 0x1a23b47296110734c71829cca8e49a2b087d3bc5684ccbd1a22ea2ea688e214a3443ece509d6556109d17ace87d8d13742243b4688cdb4ab099a0d10e25785dd3333a33476b8256ab205eb6aac85885d5592f47105e8dd5642f4648e55dc325751592ee3bca1ade16e1baac99ace8bd9870ed56c2bebb97a5bc3b58162409d374604bd61c65461cb133416e5e8b10c927472861d372be4bcdd3ec32c648cd1431965e8a194a19a274b73b5613ac3ac3dc97ad60ef5ac374ca9ee0c92dc699f63b5610c90dd34c668eb3cc57c394345a35842ec43ccb04d981374f717738c50cd31893cd6b05dce5675955ec3b47d8394579963dd6b0b51776a5431e616e50c5699ab785dd6b0f33344bc374f3624302c495ac3a761ce3445d4b09da39419636cbd15b344728c08e5176b5b120d16247295a1c6302768589ca1da38c1f4e5344122718ed16f294d116233ce55ac2d6c08e52b42eabb8e75645ec624bb0ed6041923e856cca8fa68868b0ed2ac209114ab08584eb224588ad334b70295752ec5886498e18e568488bb344728b582b489674cd04494e192528448a5344224ed0b7394774c495ab09de3120ed6ac176bd8cd34a5b866b0eb08638c39d6838728729876251b57cff12f13e2c41da1a6224b5162e083b4c709f34c5adbd1c5c50b10b596e5e8778ed31c6782dce72d4c585e98b15a698778779a56a45d8d31b962cd104e96b2dc5dcd30c3b4ab79663721ce55da50d12ae5d867ad65bd435d417a4e819e39c8934434c688e25a84e8dd07593a638d10389ce5a96206998e56855d3313334c3dc678d35acbd1ed0f70fa56da53aa1122f57503ebda7543d05daea7545d34491624f5)
(br 194
(k 8 13 0x17b0604a58aa46a5e6182a8eb3241ca48853848848c9129d3b0e530c9d3540d51ce4e9220bb2964eab262839c236629a61ee53c7a8c3354104c9275ad0910729812442bc5d8469ca315596742ec69857cd32d43bcc53d41864ecbb9ca1dd6045dad60cb3956318a1772b662441d6334cf50469ca2d462ab2de95a1ca1423ecf70a72ec5655932a315611952d64ccd50b1181584284d553c564c095a5784ba5e46c83976354624b09a62b41812dcb10692b4e530c3942e83095a5286999d0fb57c5b8c50a56243aa7b561654eb059b127a9ba1862deba8bb17534c314eb0a5142c48568ff0a530c324294c53ac1d630c6594a7285296a978568a52ea3956107a9a63243d4b53cced)
(k 9 15 0xff0e70bb3241ce399227598a18a0b158c3ad5b1de658ad8e72d4f505d9630b75bc2ed5b3d4d50618ff3141f630c29c5195964c655612dc6587da5e5d96f314589d63942ecd56743127281de5db7a0489a25d96f624ff0b585acbb9866256333a72b021bd1aa38ab231250c718bc9de6f46cc5595b18161cd33d43fc7a8779a61ea6d98a568728c497743c718e70839ce3947186a8e510739c7195e08939c34a57861976a186198ace8a5564659662ec618244970912ecd50b731c2867399e07b92e33c57a861aa39cb736c50c4888938c919533dc739070c336656c7199e346344b59872dc2ecc0aee13f13e6884f96a5e59334c31c6998a7a8b58cb0b19ce62433ce52dc196738e55ec39cc53fc3627a8628fa18a1f4910c49534cc7d9b115314625d876f40a1b16a98a9ac619354d59142deaf22a66a456da50975642ee3eb2634a314bb1435bcc0b3a7597a0b7aee4b85b85b8f334cc4b021772dcbb05648932c508a18b7324528528a30409ce33c5092f32c2b23c96e352b798a758b78b78b7b2e19228452b025b97b16f624146b798a0c94bc658508ad3bc294c50a1624bb3fc0b332cc50c52b45289b31217a0c51e4ad13a6982f45299628c50c9d3ac19e39cd32d4344659761a6344b73d4ed))))
(br 172
(br 186
(br 156
(k 8 13 0x1ce3fd7d13718d57c32d6f30c26e5bc6a55f1c66197a0cb35286832d0d61465ce32f41a65e97217a568c5182e68734bd31ec6ad614a31a5f4b9036cad0dae69821fe5a8c69aa0c315e3ad9d3142de50d9d1a657c734c52f53305cafa67460857836caf1c4ad07596e1de5698a7d87387659d2745c85c9ca2d42e4618b531a6ab2a33a3042f46585a8bd39cff09fb9a0d32d48909f112569ea1363d46594a1ea13f0f25b8c139cc513719e1fe3ec2d4e70e7314e6abe2ee778664629cd57c77ade2e639d0f30ced)
(br 161
(k 8 15 0x19d2f4f73d43b4d306bcf727c6e47a9de1367383ec304e73dc29ceb5fc3366ccc19ce1eacea7e1ce3bd770cb1a2304ce867475a7e36e2d6bb873b467b87ba3e5e81e6ab88faee618739d6768ab875abe1ce9f875b3a3bd1d694730e70a99a2d18d196a28e304bb85dce72d475a6613f28e8699d19d3d59519b19b6757908f8e76a41b5b51ea6741ce698355333dc23e7baf22f2728bb9f633a7597a1d63045a8fb475a510d10d0bd3d45691d0b72bcd10f732a5a8798e72be41cc30d11ca1ee578d30c33ac5aaf2db92e0eb205331a230c911ea102728738f52d42d430c7d2842d47294a21a1ca3e97218639ced0bd3046a85e855c739775f430dcd1aa3e8f50e713f20e1a2778fa16a2eeb59ea5e51d0618fa3d4688c11ca0fa6a855cbb93f1f51d67476b4a23e33a778998c341c768758869ce3b4a11071da4587387398636c768f504347939c7d8c33acb7314bb)
(k 9 16 0xe767439d0d086b525a813a738d3314971ce32ceb33c6d8e31931726997a1ce7287288b35466c1ea69a3a23a6a96abc8d48c9a1a23a0e3474b50d32f42b59d5e45bc488b534ae69a219e39c638639fe09732c6086086598a739d618e1463cceb0b738c3d4d35dced1850bd30abc88eb163166a57d0ff0cb3aced0b70ed3159d07f9362dc3dc3dccb1823acef17331d93077ae61a6c58dab2e30ae697933ac087595f0c11d662cef5bd330c52162be314b50d31de65caf9a22ee39ced1231de1e6738b76cdaf04fb5ecb8648b51728585c88397a2b4858ef66c614b0abec08c08bd9972f42e42e50d18a16a8e9ce32e1422f51d674674638d118b34c768cb8ed2d4629eac985a4e70c10c15dc2dd1d34c39cd5062a0e18a608d55ec314bb91d3bc15e62a1623a634314ed1f6af97617723a7782bcef35465cb70af42c3d55f5bc16e7459d05e8ff5dc66cf50b72ae739da1ea1b63b46a9d118b39cbd7344ccc28c2ad62d62666a8d1674354b5867b4667460b168eb4a9f819ebc8bf87699e47c9705caf2c0a8e42d530798e31d68e8c08578728ed2f5a50d11da7aaee1422bc7a95730c38cd505d872a7e27e2f45a98ed28eb1827386a85d9ce176304ed076b4a7598a1760ed2dcfb0c136c18518a5d982738768b73ac39c7597941c39cd557c30c4742ec9f1ce30cb715728c2e45685e47d0af2b4d119d0ad2ecc541c2e4569e633a18a5dc4f95a30c39cab9da6083dd1d172304246b795e30cd53bd37)))
(br 190
(k 9 16 0x1433ac42cc716a3442bc3d4b50a1b365e9a61a23b4c287b9b30798fe20ed995e20e7f83fc5796a37e669a22867690b70418e18ecd84f84f95e698e20dd27450c5e59b3340f750c69b365ab821434cc704b52f23451d15713350d0b714ad0f311b18b68c38247aae7349d9a21423165ccb3aae0eb1de4f8e741c57d1b4cc27cbb84cd773cc739573b439c9b93b3ec15e1ce3753370439ced15f7347a45a85ab4a19a769693da695e90bd0cd3741a4ad34439cb50ef1ce76b8266431ebd9990ef52da9066b3258c33c77a96e6c2aa19821ee3344cceb1574dc69464d5739c19a838798688af19a17a998c151da55dc51c3353347439455ccd0f3274334ad0ed1332744cccd30466499a0e778394bcaae858655690344f53dc8e8eb64c2742f44e8e555cbb0bd0fb1da60b4a0ef344bc8609da6683acbd1ca12e60872b4a13a41c779760609e6779773353311f23a3ac33caf0ed5dc2bce70729995dcef52d43674604af81ce6e5bf344c09791dad28e48688cd5e46e59569476aae0d10c79a2d28ed55dab0ab99a69469455dc95dd9f1076341de33c76aae1de3ad0705e8e513a5c8eb39d93055d231a51f6bb87d99e1a273b7e68c76af6a18ab876af60bd13a608579ba2be758bdb0a73873873a1e59c3055742d3b068aae0e72dda52be9b8778ed2f650c345a31a5286bc82e4cd0cd0cd694758d33b45ec50cbd8d30af3bdbf3449f0609da344e71370c139cfb15f2ae39d1d52d610890ef42c7289b8609fe1c6395952d42946e8e703bc712b46e9827d832c7d13a0da6082bcdb2b46a4609852e419d274af15a294dd0bbb3a1e68583e8839ba1bae68aa668718ce8ff1d62e4e719d66c50cd2aee5ea660e30893ac6cccf1a65e8ab1e616a1fe5e857cff304352244bd3ace705e99e2ac3349f1fe0a197a759cedf84d8ab9a6182334ef0d32aebb87f8eb39d9b3b539)
(br 194
(k 9 18 0xdb0f77341869d9da1de58d3709f9dad285ab260c34ec4ecf70f73043dcbb32c1cabd84b84bb465a8bd8c50c564d4f09d96a5d87a8394d28f523e9f8e623e2cebd9a523e9d9ee11f4fd0f2664dcbb5ac18aa7a961335ac17623ad2ad69f94b674d5075b022d416a9f87b9671ce51d9334c6085acc16943b434cd50f76745a8e68ed30427e7d8ed5fc970bc8609da77a96798c08bd8ca9a6538ce8dd0629ba758d31829984689d06ab1a3741ce628c10af3559d4cc354778604d33cc6d87a9bab5a7e0f71766a8af9ba1336741ba9997658cc516326660a6e838304ff3262f63321a6c9a3a694326bd9a53b43b4e2b0232613331460b4acea8e0e567456847ced3042dc7a9aa23e192c08634ad3d43d4ed34c38c768e51823557b07aad63ecc08609daafa7e2be0e557da70c551cbb86d8cf2ee1c6579a6a5a361c91769d87387691a1dace87d8ed085a9e3ecd1b1a1ba3b5a525c31ab58244e73b4694fb2ed3f027e7394f14e3bc53cb76cc355a54ec65b2614f39c16e739da3a269437439ced7240c127e76b4adca76bd8154c911a1a5374a508d2b4324ed06594a2b4e5172c08734c10619ced188f86e9ce31439c39d8d23e6a8cb53c47c6584686193a314e73b42e57952d610274d33741ba3ecc12b46a8c6972314061a1a694913543ec6a8912b41a64089d0ce89d39c913142745686aa1a5c83bd6b16b3745acad0c30dd2b56307d9ba2b57316b2e64e982e68434910911ca3d4ad0ad294610cb18614e30cd510b1aa5c8758dcb7a122ce8ce93a62b2a19e32c6286793f21e698d52d539)
(br 142
(k 9 20 0x1c1050ae26a85c4d57341e41a2c987db826e81cea1b525acc51ab07da8660cb5b1e5ccc5b9a608388b51aaec85e8b914207598a38b8abc815e6e95a0c326615a5785daae3c98a3240ad234912f46885dd572d264c1cea1a9660862af202dcd1234c11923541cede8738d13043aa7392262832660baa5e87a1d6a185da0e46c46cfb0db5ac46c71196628758838b997750c492f4648d109f8b72f43ecc50e71f62ae6196b234c105d9ce2bc5e8a10f71f4d507591a2f468af2d281662dce714b374c11920af244d507398e24439dd53140e2de83acc528648850c8d304bd0b711a12e52ce718e354648408d51826285b8d50469f66097a18a0e25e8b7af21433ecc13ac2dc609eed28aa1166943bd810ef3445e4c3077aae304a394b15750c9fb460f30af3bc5ea7e0f34fd570ef50d6b08d9d636c858a18b73cc7f89f8b4aae27e579de9999ace81ce55d4f3040f30d29cea1aee5c4b9a66060aee5ccd10f72e25cd330f333557060aae46c39c9fa86a5b3a2aeb0818a2b5bd0b998ad28229823359d6642d419ac9b3abc8d28c916ac0b6a02e91b334a11a214234471039d9d20ea197a13f674a186d84cca79b65084b9a2286284dd63c266758f30ce96e27ea19b61ba6895e29627e8385fdcd0bd6d42ee9f97f13359d9d50ce730419d2847904d1ee388bd0689ce17f39c650f70d139d0d24439c7a93a6a8d794f0fb336b395f0af9ce2bd370af17b3fc29ec98d539d4b5858d)
(br 198
(br 210
(k 8 13 0x1ce60841ce714668939584b591b20e18250dcd2725e83bcc13344d0c10b08890d4cd08d9430d158453ca1ad25dcc12f5b503bca1102224cd16f0cd1b6b58e69f611a7298214b0ef50cc10e7234d11612d25e46fc50c83a665e57705b9c618272ad65e82dcc10c13345e84694276b3a2c23342341a2469220f7244bd6741722bc1ce68982468ce8693344d35450c2d639a6991a1b452a72112ce85e9a217234c308a109f2f23c86d354674ed10701a9426a99a7a82763356b3045acd519d3cc18f2ee6097a2945adcd11f0bb0fb304304eb0893353f0d51827bb3aa181da2f4c12243ec5dd9d1aa7348d1431da52a720c31d66087d95e2f64ec578ab0c3344890d11125bc4097a112204cd0bd29473581584dd)
(br 56
(k 9 15 0xc705b9669d8618ce8a59425782dca71a629e5ac9995e31c3bc699864885b8ce95e26c2b4c3274d514a36a7642bcd50ef1aa2943b26a877b3a4e98e7a83dcdb15f1771eea18b09431334e4b720e758569ea53c998c30e73b53909c91219e4fc4495a30830a0e52cd3067a9641c21aafa722ee39cb732e638488af354bd1431e61e658581075af642cafade15e31c31ca51a62f431c39cc31da4ea720c71427d82dd432c2a785298620e584a18d565434cb09da4b9ba0af18e5283554b0ad34c468a50f531c6104684b95a9d8bd0972bc15e6a89f91f2b4c70bdac269922688e68cbb3a15a6742bcdd0f33553b06908a5688d2bc2bd1f04ea862bce716113a1b65694314f1f6bfa760f330ced11f0db4eca525c33a16e4d92e294759b564c1d5344699cd2b47385eb6a1a23267790b2dece8e60bd6743b49d95a07d95a30c2865688a294369b65784683ecf74ec5e9ba0891866e86e91a274e74e417b286738a1b1e47cdd0e2a3e568618dd0af2b43ac31cfb2f41125e9ceda8778779861a247c234ef2bd9d52cc1)
(br 70
(k 9 13 0x8397f7d412ea18cd20ee69ba0779a27344d794182395a905caf234465050b52764689ea0d2304689ba17f58c334334ab5aca58f733c83af21bab785c8668f7285710e71ba5fcc1734d50d50739821da349ba1ba5e8d99330dd19a558778d36541fe3bccd3b43dcd53d42bd6b09a6a86985c99a7a87a97a3b460821eb596f304dd7353916f2d6346a18ec8b7a72c59970d50fb1826e8e31a2bf82bc308e5355792b42f26a875a0e16f4dc7bad61a227e26e4ecc15ac3549f8cd41c1da66a727787d8b599a4cc9d93942c3dc5ac5e4b59ee41dc316b13f59c4cd7766c64c7bb720c31ee186b3a661d63dc57afe5c5af0b3860aee998d10bba666186899ab48b88778af5dc8fa96a1b3a1aa3ac2de6a4d130429447ccd1723ca5e8688e53546515f19a3ba34873ba26545e981374304728919a2374ad0c791f302778569da2163ecdd0d50af304182579ba7389c8dd0e73bd0773450c304e720e27650cb70cf1a21ca568cd1aa41cef67561)
(k 9 15 0x3ca13a6e8bb85ac107334895dd432f420e46ccd1ba508911330d20ef52cb48a1ad6448913043049d67420e2dccd089274204448352f45c8ce9821075ecc09bab080d49113319d224528913344e82698209d304dd10d2e5391813b21430d141c85b8abc87782dcaf186a18b5a16ce844866b8a42c60ac203356b6e59d0c9982b09790c11b45e4810ed225f52b401bc9d1a43c89ae685b89d1a2066902a197a244134668c3296a189d09d9de39ced0cd1da5b9121ba3c86892260b3a13a21a16e688a197ace86e9821e4d51cd081334354435d92e40699532056b2dee68e69225e839a4897a2941ce5e93a17a668ed05793a6e85c89d09b8ef13a449da7ab5209d8e72245e9ba16b7344d3040c1224dd05dced224cd0912f59d4e42944e91b394718e71a61cee690716e5e829c688e52244e86685b9ca528488812f50d09113a6a81de2bccd13a44b3a03793a2682d6a199a2759d3043042dc2cc30ce73049d034469304ce89d0f25782bc690c7604a50812f4dd58455))))
(k 7 12 0xa50dd1864e89f8e31a65a8508c90c93b450cd10bb13a2bc7598a2ae50ce513f0b73446199ace88594312319a176334dd55c9f96f0a56056116f0e31e6918628a7a86b48dd17eb795e2ec6292217b3449b0728fa5c84899a0d324471825cb939c2449b0e71ca578cd29c62c4ec64ce72ac2acaf2de5aa7e6a84fced13f16a6a82a8d516a5c87293a1b632ca507297229c448c30e32d4cd02dd3f39c2d273aae4dc1c42bcab973244c731539))))))
(br 156
(br 186
(k 9 13 0x16e3bc1f67387d9a31da5cd9f0f55dc2f47a87a9dac0abe086abe7d8548b098a1a9584bd3b4eb0ff0f53b439cfb32a5ad6303ad73196c48998839862e5770e50549d67684bcc307d2f234ace9d65eb0218632c19619e54b02674ed0b732d79266388a91962dced0c30ad604ce9ca196718c48c336cbd3fc39a314625792b418e6d831cb738c30c998b73ac41cbb9a65e8bc9776743fc1fe65abe166224b70db0891b65b95234c3ac6798a1960f2bc8639522ee629de769eaad86d8cf2ee3b45dc9f8cf1c62be4fc679ea1ea838b59ee1075f439d5f1335dc39d8f2d657ac60869ce2f476abe05d9ce3bd5f3d4c315f15f5dc3159505e96e2f2738c358c2dc2eeaf9ce769d6a18738bcabe3140c54bcaf9ce41cc31070c739c7b8314b38718a52a4c718f19e6985e4c597a7bb12067a0e698459eea1809314ec39a683834d870d4aee7686a97673abe7a832c314e74344dc29d0f25e3229989994318a3e86b58b12f18958dbd302bc97a31231273839c5eb526055f0d4abe9b85e8c143ced3ad53)
(br 190
(k 8 13 0x2be1e65ec6995f1de66834d612de316af8bcaee0ed6243b55f58ceb0739da1ca4d838d632ce5e8b3996196196738cd0e714e6d87699e2f2bbabe0c5b3a668cb5ec04b99abc8fb2bc32d9d302196739de7f8538ed2c62162663b43b4caac2bb8aa2ee2eec59522160e342c15e34ca9162778d99e6bbaf20e31f48686385e8c139c7b8db1c6b18c885dccd5e4a934a5c8588458d33bca73341793dce529429c918a52e41c66696a1b639cbd16b304294644b3ad6334dd0bba1e1a6738ef3b53b55c20eaf8b08bd2be10755c16e27c6794e16e769de66867899abe73aee0d31b68385e85e9721d6609ce2d615e739eeb18bf85cace2ae578ab8b1b5261d5f19f2de15f29c76aee0cd29c5c8c11daab9de1572de658c10af374f74ed43)
(br 198
(k 9 17 0x29439cc152c57ccd17a758304ef0cd17aaf9fe30e3ed3b16707fa66a59ea0cd4ecbb8af9332d67aa860638dd1aa7b8d318f39c67873abe7a8cf8c595f4cc7d9d60e718b366538f561c7da76a98488286759ba9d8e70eb07a4913dc2b4ef35415217a4ecb7286529ba1aa73b7a1a52ac2a41c65487195ae097ac082866d8eb2f461828cbd16e0e72f4a90379525e9ee5ac778b72b4d30e71ee0a73dcb735459c23ca931cf50bd2761ba738a53040a97044507a4a9115b53354f054ccd6d59503fcef3342a4f506790718e7a8e70b734c274d5029cf51431a6bb9de2ee7699a4ec19a7a8ed17a75abe1ce17a33439c354d33d54b276b382e666813669a0e3dcbd1ce7587b87b9a657c9785c85e9a6335071071a662441d5f31c334638eb1ee679ea1ee1ce69869a1e33436c7b876abe75a76a98c78354e70cd63c1467786a9ce3dc719eabb8738e31c53d45887a95a1ea2ee4ec7a98f3bccd0ad1626aad22966ac8d87686a8ad3d45e8e734c2f42e4f53dccf0639ea3b46694a2761b663c5b92f2f425e668a516e7a834ca93b4eb53d79069aa60a516e6e8c13ec2a62f4cd5e476866b2a0ef2c4768b90e318f16e7582dd8f3dc38c4dceb0d316e7bb565e8af83bc3e46e96734d6b0d31baaf9836040dd34cfb1d660c3ad431eec795e05796e5e8dd0c195e2446198211a2f4b9195172244d539d4f0bcabe15e674ef1823b47383ac2cce757c53caf96e5e9fe0bb1c69f828d4f1863ecc114f27e698798ff59c0eb1dea78ed30453c3ad5f6ac1dea790f2bc698b58978cd3b53f2dc21e6dd4f2ce0dd1aa122698b90b5abe66b4e0d53bcaf8b58b734db715f59d3f10f16716734c6aa7e5783ac7799a16e34cdd304a70bd1821da3065b9ba2e42ec609aa27e326a796734ce70ad2861a636cbd1ba14e14e698b93540bca9ed98d9ad66993608b3545e96e0912f45c8a51bad285c8d53bcf74ed61)
(k 8 13 0x1ee1eea78af5bc29e7387ba765cd630f70ed14a0f35dcb919a4baae19a58c334314e753c53c334e555c53cd55a45a44dccd0b90e3335570d30a52d25182c4e519a5ba9ec0816e2fce518e1da6594a05505ba9ed292230cd50698aa50ccd0244e730c17f2eed29d6538739f63b4c55843ecb7294c08699ea1d637231ec0a9e16e7a9523541de488c09ba29434cf52b429e15a7dbba1eace848a1a1ead688a0d33d452834dad604b506aa1a315950d26a8cb3022e4394394c09621d639c354d32e50d1811bd2946f4b92b417258ce71d6628bb85c8b56b4f503fc659ca3549d0778d5274f50778779ea625bd2b4694de8d0b0286ab60e51d6c78d489d39c39d7317760416272b3a3121d6ce85686993ad69eaa5af204e9ba1862342a8dd2c58109108d2c414f39c75a1a62b2a32a528b958585))))
(br 176
(br 198
(br 167
(k 9 15 0x4e85685a4c318e588b9394768529ba1f206a5c99a3744e8b92dc23a5b9a221a374469820f72165295a0ef36c59ccf0ef34469a9625e0b71e4589ba2e5810e31ee52cd5085b0211250c469c62867799a578728eb16e61d432ce434cd0a70fb4dcb38609fea5833cfb1430af2dceb50c5b8d534a6d89fa1613f2dcd325c28c6986a96e7b85b8b904896e31cad0aface8d8c49a53dd811891fe42c7b8718eb1ee8685ba86e386687d866a162f67face3121fe3ed5f31c19a6d8e30a33ad3718919a1b61841858f69434c91abe302335832dc1b6d29433ddab2f43dc3bc3446d9ee3354316f1892863bc5ac4b9a67b87da6e21a668758ff1de34ca70d359cc109f9c615e14e699de0c136d0f05ed8f25e4b85eb4a286b79ee6a8758728dd604604d311d3027b82e5811aa344af11d304374c090b34a3bccd14334a6246256f2be6cc43c75b061ee6cc7db26ea89f86d8dd0b9354f713f2bc3ec7b9821ee698cd12f12f57cc49d65e96e9d8698af1720b718e608b79933027b8cd36d2f16e334cd1862dc8d1b631c5b94a4e85b85b99a6886149113a6a80e26894a0cf1fe4b8b7234c10a508d7446695a2e416e3f8638cf4bc5cb020810e2224a51222e4bd3944fc4fccd07f8db2f4349820c764c4b93f0ad604cf30a76a3e3122f6608bdb1e65423425c1a97a4882dcbd0c1614b905884897a3043049d25dc90c10c12442f460a3a2f650cb905e9224746382453b34c758399822e4b764c08d31e5c8c293a1a25e88e9ba6081c64895e36c36cc29726aa9616e25e5c8dd604e7)
(k 9 13 0x1d639d890e742c42d0f1893dd3b0eb302af88e87f830537475890ff475890ff4bc6251f61c738978c13ad7b23e23a7382b58f0cf1a2c49fe468608304e71aa8e9810c11d63b4739feaf83051d23e59cd308f8c706095e24666b0e11a739fe1cec09dea5836c769ce31e859f63b4b598958c294344698eb2e5950b5ac63b4cd0eb1dac08688689ca1a2568689da32a3b46899a18f5ecaf8678d11c6468d4981624bd0a515a0db26c5b97a19e468af8ef334af0d10d12f4838244bd3042e48d39cff05e8dd3dc19a778b796b69c2d65bace09b2dce72c50d244528d9b2a2b45c9ee688698699823543055f2dc8d2445c8ad34434a1b73bddd0557a56b3344345cdb334a4bc5186e8c0a1a334625672dd9529c3cc26c36c4b922122b78469721b6529827d84696715f1de978a70778e34bcb709d122739da9da7e0eb4bcd38619ce23e39d1f25e41d7d34e5c96b12f23e0fb2e4e720ec78c3883ac612e29c2e4f72f48f8619630eb3b4e762c2c461cb196f23e6184e972ca85385e90758c31e7195e47ccd0af0b715e7586e82bcce94e75a0e089334294d11d6674ef075b6e1ba5d857cb39766082f4eb52c3459339d1d031ece96e182395a75bc7385edb70fb5bc539a71631af5ece74bc1da39cc11b71ce34d6947c1ceb1879ade34d671670d165448c6e8eb5bc3545e8869a22b4910dd16f344a50ad2e4f74ed43))
(br 186
(k 8 12 0x23a18677aae2dc304ab860873aae5d96f57c629a515f1d6af8609da1da77b520ed1de758769a6c58768ef0694bd3b4eb5dc0a7314869d612f1ce2dc28c659fe629daca83acbd0729d615f3acbd29c294ed6040d53bd790ef1ce688738d11d61a6c3abe8ea8e0d1071a1a5786d97a1f63bd8132a3022f4ed0344bd1da5b85d8c7314609ce7f86042dcbd0609ce604ed1cc16e57cbd1deb7857c779f62dc3b4c50b7654bb3ad3f0c30ed5c4be8618e75dc6b58f07d07d33a17b39cc5061b3a29ccb2742de352ce9f6316bc8c32f418aca85e8e73ec61a1a25e0c12ece7196654ed3ac30c688fb0ef34c2f42f56f3ac38c2f4eb1de5d8354354bb182db9ce1de39d9347543)
(br 190
(k 9 16 0x1b32c667c6959519a60455c738b49810e555d890ca8ed08f2f266aae2b6c09de03bccd326688c987799abcaae8583bc739da1da91876b26bd834d571576ac34ccd33e5ec3b58157c1a6b58ed1790d33b45eaae2ae648ab9720db55cc16953b07ba3e1deab8c98caaaed288f8e7172b1869a3a17b32661c733ac654bd860aae192c387dac61828e855c8fa7620e3bd1d1873ad9325c654bd82b4b958c5dd2f33e7b8eb23e2ee5ecb49de193274e716b6245ecab8ed6953b06d13a8e97633a4bc33d63079aee58d1f1772c68388fb2632a5dd690ef0ef6541f2d8af23b55707697955c5dc8386895e1dac5af614e75b4a1c615e5dcef0ef47c7583bc758e35dda561ccd50c13ac084e9d639a674cd0bb84f982244cd0769d61829d97a17a604b905e5574ecc08bc9873027596e1da60461c75957334ef6941950d35dd572363accd0cd04899514a19a578b95dd5769441c1da698f74ec8e8eb64c64c23a7799a15e75b0ea18475870eb69461ccf99a23aab88d9871d63b58157d470f30d3182768609f661c31e39cc10e732c61c728d10c13b4304db1ce4d83b4a515a23e61c5e4af3345ece53bcff0699961a2578e70579431a6ea89d3ed1d1430cb182738d358d4b)
(br 142
(k 8 15 0x15764cc52de0f9314bb1620f9314b919307d1a4d527413a6a825cd51623450d02a9a246873a5e9d93758cbb0f955cc387d863a9ec9850ceb5bcc5064cb12de2a88d375d510b192c082bcef0ef4ec3bd4f06589794630cef1e6ab828e629de0c53bd4f2dc28e779a616e85855d070af17330eab9dea199a1871a2354648bd0489d639cc5073aae8584886091ac4868846cc4922304c521617661c60a861ebaa0c50ef1d43486e881154b10d10c2204ad0ef2445ac5a4abb2a1572962a9a2143744f49e161c890e311b1ba5385b8a73ac61c579de1fe3bcc30c11ba6891a66b3a0eb1a661cc50e752c858738739a632d5f3121812dea381ee578cb30473839d9334d4f0cb1cea58aa0ef1d630e73a8e1d62ecbd83bc7ba9e3ed930eb1eeb79634ec2bc182628cb0c12e46a9cea598127585)
(k 9 15 0x910b73ac34c39c5795730ed29932de6054f14705ba9ed299a14a34a758a79a625e355633260e51eed2ade0d32bc42d770c519ad286990f1ee2dd932461ee42ca555d3b0af0a73545ac14e9d96e08d3fcd11922942245299ad28698689ca10629ccd0cd62c4d86a8e71e619a5b95e1e652a1614a0a55bc4d8af3446a8698b1275890e70ed3fc5bceb0eb33429cd53153f0a50b796e2cc589aa32c2eeb798615e14f2bc9709730cc99a61ce5d855cf31a636c7199a14a1aa5b8b119209d5bc64ca50a516f2bd774ecf70f715e18727e5b8af13a16ec98b139c669d6a18e6811a624ad182e69ca0eaa1aa79aa21a2b43ac9d1cd1cd275d131439c7281d54f0609ce62b4a768758c119213b08d32cf6982768dc8e8a1a734e50cb374a507588d14a354154528eb375d50db1d633a6a842cc4a762de579ba4e84ecb7169354e50e53b41b33742dc314699bac9baa0b7326529ca3123bc36269865b121da77b264e86e4c51de1ca85adea78c383b4d307f98a196778ed3ac3bce564c2bd6f51d9506d8eb27456855154c30d32bc369623ac468a50f729e296618af9d64e8184a5694dd03c8912b42768683747932ca505796e1d66e8434d6a9e52cc32c4e50e513a76b0229e27e5bd9507d98219639cc56c41a5c91dd604569a52e585)))))
(br 186
(k 8 16 0x16b1a236ec38d095b31a5e8adb5a2b6ce9ea3ac0ef56d9d05eb221cec285e856da535460b3a9986a8cead6538739912d430a54b0e8e83551d65413e7a95f54c57c5f42d43553319333ac396b0bd34430cb58b51a2ecaee153674be9872d6cf97906859d275953d45f47650d059cbb9ce55c34273a3e61b7a17957c176999796ccb59ea64d6350c3bc2740d15eccb43439cc56540c92f2c98ca9524e862a1a0b74ccbd3ac0ecb5ac98c8b4a99835463a66ce99f1912eeb58ceaf202a5d91aace93a645953d42f42f5b916a1d634c32ce71b63acbd14a0e731cd516a304614d36945dc649de3989986a8bfb265b8ca96a34cc384d8b518e34c6a87a962bc92e0e71b634c648c14ccc2832c32ca73ac678569a61ea588c75e436d6b16a654a947547)
(br 198
(k 9 14 0xff2b51b182354838c08c29ea6456b3121825dc2dc838f71071d63dcbd23e18673ac61b36242dcc396719a4cc3557957c689eaa18978b59aa6240c13bc7aabe1de186b1a5e2c6304e71eea1a7616b41c1d683b1e57c64ce72760a54cd8915f0e76cd2f0e732a23e66859c459ee3265bc34ccd1d6838e73d41ee9791f0f736c73a76a1aa623e4ecc286e8dd2dc6885297ac487b9892f44e9892dc624d13d4394724f71c63bcbc9a67b89719e2dcdb3d4ad11f3341893951f27639cc150c3ac2dc14a5e9ee6e86245b8ad2f47798e15a302654ecb12728738c99ca23a6e8eb3043fc638a19d666a5e15a30431e3d4ad1824b87aade0bd305a5058b8ac08f28c9858b02da87b8c73d58946c10d245a51ee36cc98ca877a3a1ee2b4910ad3353b04891d2dc5fcdb39c24426d930ef3345fc6695ec787b850c9169419e36c5b9ee15a2dcef64c5acc72de162669ea6aa9e18e3340ad5e4cd3bc3bcc11a618f5fc3359d0c329ec49aa33a1ba26ca7b1214f39d5f0fb3bc33477af297833c718619a632e6da9e09b3946d9fe19d2f51d031cdb53c7f9ea8d83ad9d2e647c2c6312a7b7a7385dd4f23e2465f4ef0d539cf550d4b)
(br 190
(k 8 14 0x3123bd6f5ac5a9672f221ec386056719a6541eec487798b5adc111d216bc87b87bad63943bc2dd9930e344cd0799deca8728658cd42c2f5a55e59d1c118b33ab5982ab81a6bcaae16e3056b57c1e67f8799ea08ea5e6083ac8ea5ec48c08e73ccfb0f51f60f33ec758f519a5483ccfb3bd9d0c49ce1ce62d571b72ee7fa6632ed183bd9d0bb9de56af2a582d6c0b822d69d83fc9d85ad5b3468eb821ca32a5ab0a59c474caaf2e28e39e537a5dcda88eb0a608d288d9ca33419a4747aaee604ca8bda765b831c669524743ac7289199aca84ccbcb4a48d77133605970cd15e3d48e8b59794ecc08688cd654ef675470c919a62c55c8f90d1e6668abb2a39c57b3a625770e719ab18d184bcad7141ca1f44eb2a1de55ccd6746f452b123ca1de669829d81a6c48cf2d43464ccad18b1bf344d196b62462c5a98961dc10cd16abc8654669774cc38c3dcdd0f732c679160f769461ccd3459d3d543)
(k 9 14 0x32c97ac63fc9f84ccf30cd0e73152f0eb4fc3ad4367439c38c73a5ea7852854b6a335570ab8e753c15753caf2441f4cd35411f2d4bc96e59c29c7d83d4dd13b1ba5683d491354610ff0ad6046b4f521a5a9954fc39c68cbcac63ac236bc9ea15ac0a9606e88398a99862af2ce8c119509d1bace84e98a1a65682b5ad2d42c4699aa7a8654c916a2b47287598a304ff0ce8dd5ac608538778579eeb59aa0d56b4b54ed47189077b7a2367a8c49ca56872a1a0e52d4c10af077b7a4ec739221a66b4f532a6a811b47c7d95a1ea6a852a5e0cb23652b123082bc7b8c59d6978c4a363266ab2a6ea9ec287b87382dc912d5d906d18a5483094a388b571453c53d6b2ae3ec4ec5acc329e5dd4b2d657cfb70429e6296a6082dd3f2b655d8907396a10d2442d62d67b922122a78fa6ab2214729e1223e9aa1aa5a86a8b518a334354f57659505497a2b416a275953557908d9072b4d312f3acc48e73141960a9755891890c31b4ad1842364bd4f654dd0698c264853c52cd31766949119229e3266994b0f72ec6493a0f751c27434d4f5e4b135432c738eebaa6b4c1614054b127b82b4bb3bc3cc619ce30557030c30c4baf2ab8a73bccd0838548bd0ad38cc71823356b0f70cd1b634a7b8e75cc798579ba5b90b0b71e67785b8c139c628ad31c1ccbb182334db4cd574fc42ccbaa603055763c2bcff4cc4bcfb52c2a4d28d50d533461c75875b2a32e3bcc7182538d283d9de1ce1aa2dcf755c19632e5e9d616e718cb9b61ee6aa361d639c6d8d53042bc0d52bcef1d6bf99a998354f70a93bc31c31cbd0bd32413631c719226ab4a1b6608116658af3bc6d8e30db3fccd5ad476751d))))))))))))
(br 135
(br 162
(br 154
(br 131
(k 8 13 0x4e9b6272255674cc5c48d061b3a4e899ada7382b4db5acc10910e2352ba8ac9713043bc30430c8b12e2bc489ce569a213a7598155cb996f0c12b2bb8619774cc30430d812daa982e2548af39c304ca98633654cc7b0eb38609a21760fa604a909d2b460ad606da7233a4e4c32746746749d2841a1674e72a55d3742725d4ab8c1068ace1a2ab95a09715268ada574e72d41822ec638638a996b18e274c130cdd17f2ae2eab58b598218e30c31cad1a73059b0548b91b32ed670b393a2cd730bb55ce70b90912b45e4274ad2a4274c10ad1672e66096f2cd5336c5c4b68304c32a41ccad122182ba9a20bb2e41725996a2ee31c9b19908b2e454c9b2a45dcab97517918e15a5aaa62eab598615747c172c7ace284c133ced)
(br 156
(k 8 12 0x73aa65dcb7b0231659d4f16f2ce618b38b3afab58b99671662944e8c0ad6ac8b38c59ce2346184e962ce96e18b274a31a119d2dca9574dd0a985ccdd5641f26d8be98f17231e579ceb3a6613a59c3ac4eb3a2ce568599672b26e9861b62d6da8dd18b5f54f30432c67859cad34c7196a0cf2e46186e8b318636d3b02cd814ecc10bcad618eb98b72ae0cf2b42b4c31fe2ae47ace4985d464d731a7304634acafe5985996e16616615a619821b5304b959c59c2cc61aee3ac6091e15a11e5c8569522dd7939ced)
(k 9 16 0x608b50bbafe59c3249d1f42d42ce858899ce5cc618b3a962b2bb9ca266608b99492625e5632b463c16abcaceb684c4ef06796a2a4e31f23021b133ab79815f419ebe95233a33c33a6c56f152605772b459d5d39419d604a90a92b41362bd9d2ce5d9ba0e514235e5dced6049d85dcb6b026587b93b2e60ef64c6e8f76743b4778da99d3942dcdd0db14626cf76046116d0ed36c2b4e5181374a906e8ed1dc2bcf72ecc15ac1f4ae8b502bd5d1866e8758619ba4e8574579ba54826c619522fc578a5394394d1674cf14a39c2a4c09ca324588738e5344394c30dd05d0fa548ae8a53947915d2fa5a86e93a388b585dd6b1a2be85a96b5b5750cb0f92d47683e47d1ca16212a1f4a33743948d1860f930c6493a12227426cdd1759d0bf1a21362bccf09b0a92bccb1d61ca39c2e6bb9d66181d6ae8ceafa728678f93443aced6c47107d0cf1d67699d05bce56747693aba96e1ca34438c089674c3394738489a21a676aee2ee2ee2dc6d9a24b8634c30c596733a728ce986b583dc910af2d439473952688b18c88e726c136c8aee30ced33c15e6054f0a13b4322549a2136348b68674e56044e9861862fa604e5294dd0dd1751ba618634b68ceaea6188a58cc78549929895a1cd1816d4181394c31b65689d0693458d05c8c360436d713b413a3ac4dae22cec09ba3726043b5a1326b684e86d10b052caf2b5b162cb3afa2625f44e8dc9da30e6e4cc861b4225d6d5d419e234529a21a26e84685696d2ea4485d4ad2d6234cb30c196ba96b2759d30557)))
(br 133
(br 116
(k 8 17 0x1ceae8ae93d13a698db19e304568188d6a722723e93d13d60427ac09ca2fa4f49117127a254c115a5c82747d0e322c32c5f4c153c55ca483e93d32cb52942ee12e294c91ce1966e93a2442ae6786796e14a2e4cb39453c53cb70b75acc1058cf92ba658bb1822fcb526c272122c9aee2eeb298705aaca2ee99ae6067b261a65a9335dc225735742e6bb9492ba65c5742d54907d674c687c8a52745696eb586945bad64bc4b8a0867aba09134c7396a1221965a94125d9358c1a5302b5aeea78718cb11227c254f934c3e4b714a39c648cb2d40e325cb55e438c8b09c9a55f4c08ad53c0b54fcd32e618b4fc48b2625d5d048aba2ba38c518fa0ae9223e89c8da2b56b33c53cc155caf)
(k 9 17 0x1f20ad18615a5a89d1c4e50ad3042246088133438c77ada33a19a1f4ce93a3323bc664e71f2b686e4665ad5b4ad35459c638c10cb3bc15e5d4cb0bc99d32c5784e9421825c9b65b86685e4b71770bb9525bb3a18eb39967286086586598e2dd9d37432c5dcb70c738c6e8578ce867af259ccb394ad05098e1425b97705d873674af0dd2ce1debb8c7046b72728274c30f92bd9d32c19a578669422ec2ee3e4cd1772bcb3996c782b45f8bb59c19ca115e19a15ebb8ee07d3946198eb29aab587281745b57529e7799a1ca678d31ce19a26cdd0a793e29e2dcef18618653cdb0cf0c35bc4b8cd0db16b33c33cc32a4e50db18638cc90729866e95a0f915d1c6668dd0b3b6260428c54b3a574e50e52c62bcbaaf23e8678e713d2947c8e32d466ce1871b6658d4f0f91b638c6745d4971f2728d78f933c15a6689d374c332c33c778302ce93d2de25c59ccd394c31a617116718d3e56b30cdb0973742d4e73041762c46c55d2f26681f45bad65c81cc668bb5ac64c67aba578b28c6ae25b4335790af6454f0ef0c112a2b272aee19a32c5c8a112e7c8568e333c304dd30c1c65785693d2ba728f92d4d555c33c2e424cc986a8c71ccb51222d6578294c92a431630d671675dc59cc71992ceb585684998eb182949f186ab99a718594b398e33c15aca94132c2ce6588f0cb38c2946599e31657ad61ba32ab4832d672aed082d2ce86395aca94a0ce2ce63ad60dd32cb48b32dcc33952f02c8ad97515e102e095d1525b851962b48fa30c6082c8ae8fa2a4e30af2cccd0af2ee35e1822bd8b0b12b6bc8ae96b0c130d773bc599aa179166668c136c15a29e608b32bc304b91367385b82dccd3bc36cc30b71b6658cf1a62d2594d53e539))
(br 119
(br 116
(k 7 15 0x638648931392e424c20ea99771ce4d98e1465ccc927ec18935747d0f91761f230ad62d63e4738c912627e6da66578558e70b92ba8384d8da2242e4579f2698574db19616e5885dc9d953574c93ac2a69996b2949d0b918e2ba14a578c769428c28c498c7574d505cb4a162ae9a618e34c712440e75c49d16b22c568b884e94a768738b715a999821262766a84e8d51821812e4cb2dc31c4b956294e5)
(br 156
(k 8 13 0x658c709f0cb27427d8f0931061f25cc9d2dccd0a90c33544ecb91820c31f46095e2760a32dc61861a763e99ac5830cdb02749f15d2ee5b85649d30c7d33456b3a15a3345883c8cd2e41b624ccd2a4334568c31da608c89865ad571262ae5787057f0b49b634d8b3229d8b49750ed5dce70a985b986668304c32ba6db3a4e84cc769820950fa4f4af1726a8c58bf9263164f8e096e6685045b9333359d16c254768e24786184b95a15e6a82a4db12e354b906d1021531b6999522dc24c2bd3b1692dc7d09d8b71f55d1070b75dced19507d2a4c333579)
(br 181
(k 8 14 0x16e3b4648d12ec6985949b1762bc5b9b61772dc688569b65183e43e4bb2dc176448b75dcc307295e574712bc688e5674395751f43948d0e50892a4ad07918f394a50ceaee2949d04e96e4489d0a93e42bcdb14a2c59d089142162bc95a1412dcbbaea2ee6199a6582b4b909d9520ad2a4af3442a4c70579a2658569a61992e6196999531860fa4eb3a2a62c42c4b709d2f25b4c32b42da6d82757930d75335070e512231cbb863863a0e6185dd3f17741caf032c6129e57b261ca1ca618ae9221ca704ad5bc186ae81f55d2bcc68574c304a861574af6749d0569b64ec31a6d9772bc4cc23424c9d32c5196e15a28c324af04ea0e50986669aa0c36740ce2dcc34ec578618665752e24e8ad0ad1aab686d8c33341366d9da5087b8af276186ab86199606f11455ced69430c768e215a1525c56d12a6484ed9d0ba986ab93a478be99d192192b68618c916e6698f4c4c1)
(k 9 14 0xd14ec2da488c797939428cc12e45cc3dc574b7039a96262a79cec198f0acb3ebb8b2a765784b84b8a78af2dc53c5b926c1857b1e29ebb9530b74eccd1592ee24c5dcae96e618be8ad09d15a30ce50ad30463cbb99a1533343342d24e986ce8618bb8c33347d0c32b4d515b063aa6344619773556d5d41f25489d0648529ca33577175274c30d198656c30cf90931a2c98ceaee9d830ce50e52e4508b113a7382e628d771f20b13946489f8f9344716c45dc38922186549a21a2588c913b0d1186bb98f3359d0d1186274768bb99aba96e0699ced993b153294618618cd0c33241ca4b84894a688618bb1a676aee16536c3453b4fcad09315939cd3869c7d1a24ecdb09d276618519b91b93242ddb32b2bb8ac8618933e5530af1a2c79aa1a75d432565171344a986d8b71971b35fcc30d162cb9b620ba986a997131e0b70b75d4c35dc9db461592e2619160b8986d3861a7663c16d142ba986bb8ac9b1302136b896d54ced06daca2eeb897d53cc155c29232cd1282326196b98c995634d7702b4bb13a15a548c12e434caf0ed26c5cc56cd35dce70498568c12ea2bc528e72ed570b28baaee508cb5bcc3070cd1b2ebc96d30cc7aae186bf85b8ed5dc3347685d8c7b3a5e4d10cd35469c6644eb2e2ecc3182b98668d10609a21a25dae616e36c559da24d934ec15a7685c98634c13a6d8ed3042a41ce549862942a460922688c70489b60f2244ab0c70a15bcc33540c336c23cd3146dd8768b79864e826c569b62de618ba99d2857909f63ccd54d07))))
(br 105
(br 182
(k 8 11 0xc96045246899a1ce5aca909127c7196b0930935acf93341b67cade1221ce5a87cad6c98448b51722455d3542ce668cb3022d65bc548cd41c6051b0ed64cab98219e36c59cc30cb07935432ca90c31f260ad61da1961528f9822ba6aa3616a3543246a8e61a26683c8cd2b45e454ce30db2a6342cd9da0de2d4f918654aaee28a98b7b1e5ac7685bced2b41ce5a96f35461c768d12d66098f1922a64987cad62dcb504f9c69984d8b33b43e4c31673165e4d133575)
(br 203
(k 9 14 0x302748ad0d509d27a748ad6c4ba84885c8c90cf354b59076c45e4224b50af664b720e4f42c5991ce4e8cc9a5244245813a432c1c51b20e1724f46e8c33542044485b8dd254368224b51722c4913a42b5745ac5acb90db41c7586098613a3b4758c35d43541728d91e2dc6585a8eb332748618b941d5d1b106d2b420e26cb564c156bb8bb9868d876aeac089e1ba02eaba4f5b146c1868d8cf16e39c5ad932b42d67698209d27a1a25695b2ba738dd1d68386793b09f19e1625bb622ca19e7695a2ba2b4769ce29e26cb58d13041652b53118247cc355ca908f0b58ee6086096e16e65907036cd119e608b7186ab816a4183c91e2744489a6a83dcbcad61a283827cd11c6ab85b8c32a4ad0b504f9121964083a13a268618caba99a2ce2bc3a55706589b2ac3a4574cf2bc1d2578cb27d7706685a9d62ba578ed5dcab96e2ae618498cb156316b285b86e9f25782b4bcace26c578569d2678ab986b58bb8ed0ed1d2608f908f3ac30cae9ba2ca599794ec0b31f27493a3042d53d09e966468ae9aa166304ed0811672a4ad39d39)
(br 217
(k 9 16 0x15723c5ba362ce5e4e68b3a7a15e6e9aa1ba3accb08919e2d455c5a8b73ac16a4d89d06f16a57b3233233cbe85ab262faad8d2aee4884a83696a375813a41962d4710a98e28d85b8768e2b59071810b74f4769ce3e4cc93d2742d44e85b9d6ae8d289d15b574913a42740dae6aba4f4d52ea1da394ad08f95a2ac24c126748748ba5d46a9ce1962245696e5a8488ad34439c5b9dac98e636c498cf09330c55caf1ce6a8cb0d52dc254126162739362bc5c93a6041b44e85b8bbaba9e8ed244e908913a2045a46904093a3b4598f2234ad0555d432c2e4e704dad6458c31571ce768618b7344c12ec46c091344b70eb41d750b5aea658688599da1866e9820750f22744489a6a8bc845166274ad33432c5686596e13139c4c43891f2dc2dc59ce71315e44c4cf0671da2dd1f2b41bc7387c96e47823c498cf5f4c68a79675c427ab3b0260aae0cb15e24d791570c32dd1f0bb96e06736c5dcb755c8f076aa663c2dd7717733c770dd31d1b04eafa15a688304e73e46e8bc9d6839521070cd3ad790e71812a69e9913161b61ee38d8b18156cc8aae0cd5a54f0549d6bc91e0eb18e3e44a96a304304ed0953742d4ad17515b5acbc86e95d2b6b985b87c9cebb93a7485dc5dd7956cb998713b0ad27a2ea769cea996617732c274ae8ed1874f42e4ad39c374598ad15d2e4db06f31e39c9305aaf25747699e0f939c27a55aee2d6678b58de374af0549da374c359d39)
(k 9 14 0x15d0b75aca91da1ba688738ed2d40839ce1a4a934455c7b871ad6668c09da568548c0ace69ca92d683861861ad65d823c4ead630c7699a1ce0933b56b64c59c2eec0a3e32c3ac61aca8d86e86899a274c9866ade2d65daae608669712f26699304999ab5b9a2de64c9d066b320dab495a1869e871aba15e30cdd3543ac5c8349762bcc9858816e58aba398bb6642744481c53d0ed16236b0207160462c895741d454c6d11216eb5b325a81b5811332ec27426cbb5ac1365a8bb64cc13a43742243749d3a41ce5a9da0f92d48d0b518604d1e4af354234b904d96a16a4085a96631e2d2594b32242bc7197227430cdd3342046681a4769024e95a11a27462cbb859cc591ac08b5acacc9821c60cac695d15a4f44e824d332ba6e89d8b39ce768768739663ad792a53906198215d39c6e9aa0db354354e71653046eb4e1960dd13a5496e0a927a374c311f17762ced0da9da6698212a3745a9aaab85dced0c5a9e2ee5ccad9da6086e9aa8d836d8b0cf38cbc83044d3b4354609bab581cc1924586f2545c93d2741125ac275072ac5dcb707596e0eb27c7caae9d89e9220731c44a89139cb509f16e6e8274b509b3b4a79827485a58f0c78e7276b997956c63c468ed1873756b09eaca5acbe84f8b912a3555d0d55e42d4549da2ba254274c31526eaae1ba5f54f06193a5f41d25e4b55742d4ed0b50e73b461a7a13a166548c3375774e5a5))))
(br 182
(br 186
(k 7 12 0xcb2d4c918239c2445a9a216a332524cf1a21a2609da17933c304db1ee32c2ce4f8cb1a22eeab9c61867599a1a20ad16a689ce3ac7683accd1aa39c76b322ee5ad490bb99a0eb284738d12d4f92dc0f2568b50ed0cb2d46d9920e7244d10eb157326769821532ee758cc8ba304ed2f25aca099e32c55c659b61b65acf73349b)
(k 9 19 0x29e759931ce1426e86e99a5ac3346e826cdb16b3746d1070dd25ce770453cc38619b616a739f214f3ac5aca79ba1864cce72a4594739a23321ee16a738504cf1967c95d24c1ee4487c95d19a30c3dcb91e4334558579ce19a7c96a19a166689820d13dc7c9225b85a9921462bc15e5b8558cb334f71ba1a271ad66a87042d66d9ee0cd3dd490f73446a86e8638dd14224c27eab992548c99a152432ca49a271853c6e9521671664b9a273bda568524e30b534452430ccd37431c6e8344dd15e649521790618d2598a108b324a906e8cf27e324a9604308638c91e4ed04d9ba16a75855ca98c09732ae619da09b55ca99d61426eae21d613e3362ce978cd92f1a58119b3d2a99713b42ccc32a43b4224dd34430c5a8cf19a14a689f260814ac0ae23e4ae80af5accb3e4a90978b512f4fc2a455ca11e4cf083952639da13b3b4d10c90c32d4688af0cf16927e978cb0cb1a2579527185487f8284a933c618d13b47c9822a619b0ed4bca99921966e8978cb2d43b4c10b7196374c355c839d6388156578b499a3e4f7079374d57141572dce711a3245286895a1d61c661852ad65742b4db03e95e0cf1f42ee33c7d41cab9ce294469a254829446ca931c39ccb0c711b07d2dcc98a3266cc8cc95722ccb0679165f83898e15e22c5b99254ad630c19e32c648648e2332e8846b4254aba03eb221c4d088d44cd109988a5246895a6e816e7b9222ba2342dc912bcd50548d51ce998568dd30c37439c8d344c105485b9f2b594109f4cc2b4374c130c1f2b59412ba7b8608469ba6889f95b0c35dc152618569a29786888d8cb2a42a4c911ab58324c30a53455738c2dc304549860a946c56ccb142a09d608d3e4d53359d))
(br 203
(br 84
(k 9 16 0xb5b1a5f4604ed098b4a5f453cbeb4263418468ad220ec09ba2d259cc08769672cae0a7a32a1876456531a15766c2ceab9ce0af59d2f1915957d1732de53c31e7392f19530d6706d98f39565604ad0dd16b22c5c4c313d12a2d66e8c20db5c4be86e9ce9984f4e716908d5c4dd34455c23cb3afa634ed0768b5aaee68bb96b32ade8b98dcad60e355cccacebe8dc833d5720ebcb1a2fa36c6550717d32a978dcad6b484f8d116b16b30ce5179186344db1922d6344dd0b32c65e4e7594ad7640ed33d071862ba3949e8ab9ba658b38ab99e2ce688c30e51ba65a5e067a5e32c6190759cad86d8679da2fa71897af230d572b41b96f57931a0af37a6e8e30e361c31abc9ca38ad60dd29e3b4b5876aaeb88b38998979dabeb32068ae2b38ccad66e58d030d573b455d4f604c17142ce344c31ce27a27a2dce51f40c724c5aa3619e0fa68a0e1a238d573b432c6393a0cf55c47c5accb0cb2dc4fc63ccf55ce51692ae7384996316341cab96b3b4ad032c4b9b616b2b4cf1ceab855ccb0b939cb715d594bb96b33c336679773b43fc668a09726d8f918b166758b289338d1b0eb0cd2ca718e70ed32465a5e2e8469cd08d0e72542eb1a2741b639d713025953d0c31ce31e6d95a2ae5ac2eec0ace76982d88664508f932c32c5b9ca38c504505671652ce2ce739a22ca39cb398616732c594e35ad2f0619c61966884b91f0972ba658b739456ceb46c39c1f4739961b61a273873986b386eaba0cd574eb41c3741966d8b7394574b599e1962ca6d986165574342648db186335793ac5e461cbcaca63c3457d39c2f24f98f2d671aaece859416eb59672ba658639666e8598498c31667684d88b3e4cf07d15715e634450cf0528fa4f9ba1265c8b2966126769c607133a23ccb0ed2cc608cf0b330c33a46ccd5e4eb07d09f1969982b533304478609662d456c33cb32ba59ced0cf181304b939d39)
(br 102
(k 7 15 0xcb0d50d134e7c86aad66d8a312623e488fa304588a513a204e503e9aa089354f96942443e8a49752249c9a53b40fa1264db5e23cc584eaf21865999d34a7583e9a52726e85c87d02d5793ac7c8b34e42743e9b63b416b3549d6742cc7c83a9a26086089d3743746895ae088f835033c9b16653c659ca16675b620998c326c30cb339468b3a0fa30c688c10c32ccdd0dd1663b5390cb3548d)
(br 156
(k 6 12 0xe732c638cf0dd3ac5c8ed11e1f20e71ba3eb5e6a86a85789d3758b0ae9aabc8574cf27a2b42ba6593a0d569456cb98972746e98e20e2ba658f91aa5a8c13a43b41222e4e71da30ccaab25a4b3)
(k 9 15 0x31ca513b2e41dcff19d0a33a4eb11f30c31c3a4b519d11a728619d66583259d1793943acb51071b639c678dd35431c6d8b514f16a374e50b53ac659d21ca3741cace84a9ba6a83e88112a2d4448910c91aa2d42d4b10b51aa488e5664325813a43d5742d4758c118e528db0e93fc758c352436c7f8c325eb983baae1b62cc61a7616a3ac5993318614a729961ba0a11e4c70c3354758468b11727283888393a7486a84daae13a1c4449d213632d070d5284b50d51d21ce638cf0c72843959d2455d0a49220c73a427a759925a8639ba16a7c86e8ab9da53cc10a312630c56cb30790e2659ca0e55e42eebc9d21d2374c95758113c13a304a123e16a394cb1071570e9525a328c5ac5e4e918f29232d070c35d5630c30eb63c9d92f5cc2eea48619969983a4508e731c658ce82249d3a4c91a21a216a6799d3942745085119e19624461b3a196b4889354332748715993546559d3755d0ed1ca22615e5589b3a469c608ed1ca6445a99e0af1ca6a8579f215aa09b609b2bc6a8b505131c274dd1827386d82bc9b142648609ba7587487c95e1f25a84d8dd14a7285dc4faba5e4eb32d930ba9ca33a528529da1421429e98211f3041c4a137418e5a9d20529ca374712b4304c96046119d0d111a738ed071374c319636c5d4c90dd3b49d0ed13a568998ae8c1a9e758db09b1722c68981bcb35dcc705698e489d21720db58c49848a66578c335418667499838aba266569ba36c2bc374f92ba2e45dcc33543746d9da3c88f8e910655c12f1c4ab9a22e4a30519066a8568a51751d2b199608f972659262362c6ba838aae19647cd530c32cb48a0ab6354b33941367687c9960e2728d8975344186658a135428444ce71463ac2ee6388b1f2658d53a41cea48e50e507d15e739a20e51c4912b4b515711a27ad189e97d2d44e8bea6613a55d4f073a6615ea78c337458ca795715717558cad94f39ced30497))))
(k 8 15 0x5786e95d0af1a2b595227415d2344e9ba1ba7599a0c33ac68826ceb574c90c325e3e45a59d12233a6889e8679da133674b58b5a5e6e8579a21da7395210739c7696a388a78619b62d453ce70af19d27a739a211f344c395715753c30d6b3741d44f4375812b653ca92b21af58c46d4f2ae5fd713b4c109d05093a12632ccd07d2e4564913dc19d5ac9d3742d42d4af1820b557491172739aa15219e5c8c115d11e6a857b161522740cb2a4c0b5e3e9ba054a666e8c1abace8375770c1564b305c8b53b5794e42c6638ce9a93549e8639da04db324e42046137432c9787b0a3196bb84f88b14953ceb3240712bc44cc71f4674ac92215e3e45e42bd9d122ae8c26a86594a4e85289d0dd254c1026c7107144c57b0e4fcb189d15e3084e94207d1449131c5243b8af2ba758bf18207d574d501f48b5f458d3d2ba3e4cb2d4e9)))))))
(br 114
(br 154
(br 136
(k 7 14 0xdd53c13153da133a2c54b030c7952d8d36226254d992b4604bd5e4605570c3aae52d7d048afa6541626c45e5315bca5b3a0972445f5996f422448b4aa4873461b465e416b1863e9225f5490a497a2759d025d772f5530c31914c4ca8c1131735575d46c430cb392e17e32ceb03eb3a55c55c9133c18b604b117a6e837581122b082c5815e55d)
(k 9 15 0xc696f5645659d3125f4276ce9756040fa3b49113d1dac08be86eb4aa78a7b621861661d6c08a51ba172375a54ed6f0c3172162c099d061aee4b8cf07d3026eaba33a564524ed2baba8ac86b415eda8dd35aa7b0215aba86eb4ab196f305610ad0ceace56458da30ad5e4604ceabaa582e452b922de53cc10ce8a7b2a568c16c418627a3e8a529e3c8a798215a4f4b96046757503c9722eec085599d2755d5842c6be8a78ad1821bd5243d0c308d14a275130a55659d5bc23c8f8524ad3e4b389db3a2ea3025ea6208d17aa49595dc7316157454ad66586345e97d6d41864d8d117ece8a70ed23c14ab08b387591ec0823ced56414e61a629e830d3d0ed36cb9057ac215eac9ba195584ce9313321da30ccaab25f40cf64c64cc11915bc64d9d14f52d596341869881c4ac986b7aea0db2e45ddaf5ec525233226186d8dab169d88594906d98230d61322a789d84597b30d9d19d13d2ea63433c5f8e2dd98f2c698b02568578618c11a4605870c13b467875842d5913a61b3a186182a7a3e19556415a678b1986baa62518418ed0831da618574c309b36cbab0e091182578375a30db64c91a7624630c51aee0bd1f41523e9862fceb674d318661c48c61ac618734d77093186758759da2b260830ceb6748f0a52b22e668ceb326276518585812ea2a4664c0abac3875875986312679da0bd23c578b93058b0db0c12e453d7716b2c661a3e302186c4861b3a2b2624c10a51812b4604bd5242b425cbd5d5312dc4c42d45bcad17a274c315e2a431234ab0975079604c307cb025c8989523022d6ba8605756c46909db5e59cb0abaef8d881e4975d425cbab320f22ea5cb022ce54853cbbb9a59d5d6cc564b097d2ea6085793b1890c10e2585812d613aba95930c30230cad1b127454b2a3446545dd3b0eb11ac09595759d32d57))
(br 196
(br 152
(k 8 14 0x694868b18dc8bd33ab7a9234a21a655694fc5254b2f21992cc868869522d2244549bd2f541614266112ab9872d6182a79950a9505692f2c682f2f9aae22263c2f4b50b5604326b1ad69f82c65bcbd6c5491bd1790e697a64cf695a2d65e9525bd636c4c0854b4aa781b6749821522c663cad058cad1a335e60a9ee699d55d8d59452456cabb026b4196349495041369997952c39a5aca4b262923da5256b60457c245c90b59225a59350416e39a77a92b78b196f12eab83bd330bba66734ab9361363bd412f2a597a15a2c6a0b1a2d6354aba1aba8d28152d28e2ab8b4a962be52c2945b8c0b1eab96a0b7ad2af85b8c0b1eabb0e1a52de63d5f5053d)
(br 192
(k 9 15 0x1612be538ed2ca067952ce85b9d258cb0aba758b09652ce2d424ced02c45eb3ae8aba7f8912fca9172e68dd18d1a658d610b92baca9a50c121a575691671feb2a9e9f85885a5532ae5ac21a60a9ec68a798b14f2aeb0afa19d2dc2c44899d444674cb0b76a430c5c8dd5855d12f2c2b2a7616530c0a91debeb766942f42a4dd17d1bada8ad5954f1bb2c6376d7867b160e26e86e9d21d2375a957422232c3adbb5759d19d09b0c1234304dd09b5f54f09b57439cef5841572fa15a73982b09753b54b1131fe15a23c598b5b1616a7497a3b40fa3758705aa262c42f4ff5ac294244bd0e92c46ea9e30e1756ed6b29e568ed5f43a41f439a389d25e8135e533a588749baaea920d323c6745a92616a4d8ad95722c43452c34a2dceb55cb568c55c2e43fcb116e6ed1b167152658759d21d285aba1222d4568608b73ac17a8d8ad95d3ac182d2aae548388b72942dcb90a916e7f9da2ae16f7442b43048f17b346c599d55c2d55d2ce388a59532cedd854ca916e5990b30d3d)
(br 202
(k 8 13 0x169276276a9ad2724595931655bcd282b454acac6a9e0a953c6aa9e3ac588c3594868ad1d2b28b2b166753b55cbc8b4aea1ad2de27e86ad206d83895e52ad2c6ac22c639c53c488b92dc30c659d61612dc6cd694ec2b4489b6163169584e73fc54a821da3742449734aa482a8898eb32c5b8ba1966e9522d42d47d1650fa15630a548d23e27459d29246830c888d513b32c691d24e846c7c4b29aa0ba88b0a30aa48c29117943559d1853a431c39c579a20e71b6ce9aa3e922074a76c29572e55d)
(br 212
(k 8 13 0x2ca154ba95d2c42dc8d09b1f44f4b087499d0bd0b76751b1233555d0888fab282ba16ea49fe3e8655d49108d0bd1c42257b34a64cb7aca0e91aa44aba13d6f4ae85e9f2388fa11a5744496215d17a275bd30a2247342f58527a588d211f276ae9720de8fa0d447c6a8e96155d09d9655753d17527a37a4f5652fa3b4224354594e961476aba398b297d0d51d2ae8b795d2769e8ae9da1d24692e48b6227e4f44f56f29627e5bc694b7a9e1d631a3754f1fea5aca5d4c1)
(br 222
(k 9 14 0x53c53caf276444d15a4a48665652ba322675690574bd13ad89d2097234448858ad0b7156b295ad881ecb526c49392112b48b494a6888889f93b0ff2262ae4454f73417a9daf2ae85ad3b0e6abaa58658c31baa78b39d16d446d79594a08ab836cad196b2a7a548fa6a89d17a2d2568a598222458aba362b28b298261857830d1125c6e8c12a45f4a51c915d6c4608a915d16952c32d4114b2a4a49862d252ac61624bc25e28d572a4186588a94454f58ccf2ae5498629653c8d0a92f45299617a7487694f304eb055aba5799634c5244455d30c574549ee0b1574b48aea7a15d67432d792a5570c12fa738618b4a9e2222a55d0a95e458d4125d3b04cd694441668889795a222519522ba5945485953f2965e8d8a928d8e916516552cc13fc691b10b397a5ad410f69416c4ad09da824cca7856a96b48979da29e12e0fa2b4c2adea48b4a96be830d4917a2b4b394958d411492b626cff13309b5054b05e8ad524a5a26ba8525630b58d164cb7a2630e5ac97a7616f42cd2a9e0ad53d4b59455c33aaba762dea483fcd116f0e94ed875953d0eb17a11f276c296527a6a89d836d3b3559d1491652927f84984d97a898dd89d3ac47d6346c0bac287b5852f436c7f8eb1dace89d0618db19ee699d1f51105b9a62c416e698db27416e9d913354e95749109f94f1ce296ababa63429ed895d614362695630bd574ab848a963057515d4f4b9)
(k 9 15 0x1411da13ab0817a3054f14b34499ad2be82ae5e87d332bea922922ee53c1f45eac66944ea222ce0b6292348bd62c8f84eb3a8d829e5dcb769485aae22213a589d2ae8898ff15d2c259caf11363c46c748b71995dd490db1a51da75aae9e8be93f15f4f4a7853d6155c296d1b320578c22ae4ec2354f305616345ac276c68aba7a688634d153c22268a661a22a47d5a430a4f491524a5076aae15f34a634a9504122768488fa274c6ac21614ec8d8d8aae3a55d2e430e33a3749f855d874ec3754f21ad29b15943ac9d96533a8d93b17416a2247ccea7653cd5614328cb16e4446e95233a1aa2f5cd244674891f4246659111853546908d97a122ab972ae86746094ac6830aae8aeac69f809b62dcd574bca96ba8ba844aba15a295993620c31a246888888b0a674bd1e539a1623285eb0a6755d1852b4915241a6618b70b2aae9d8d2aee31616e9d8b9574296d185dd1b0c1332ab9362bed884daba2de55cd344c584ae89f96e5bcff4f5d1))))))
(br 210
(br 91
(k 9 16 0x18d55cb591115714f444ce8d51853045aca7ab69d8998c2a9e3440913550d6553f12f1810fa65453ccd21a34c5dd930b96354f5bc32d630b90a74347699d19319a34d7d55d3b03eb2a32a3fcd1052b1a2e4ed1812761aa5dd0d53c3b452852b022e5854fd6111b2ae1867697d2f2bba2235429ebe8dd3a43b453d7d584184234489da5e468874a66ce8b08e76540699d2468c214f16b4ec7691a608b909511a5289d0e71d2584816355905e8dd15930233452afa308be8a513a25ec08e207d5f4468c297a2c266922a4886857ca7a1a6a8e90b4b2a335611612d232a2a8b926211a66b1aa082d4528bd068a5e3e4cd524988b58da979091524cd1335f414a998d12d6ce8889daac8868ca99a19a21633abbab2b585e84d8913345ca662625a88f8ff2c65643e9a22b23fc978739d6266585773b53f01f4eb2f4768262e69492c23e99aa0aea17a1c42d4d49b13a4389690c25e8fa1862922ae5254f0e73fc7d3442222c24a8c31113fc469a22220fa4e9ba07d2d41f4dd3a59513b0e2654a90469ba0bf134ba8baa1a37488902344cd1850bd0af42cbb9d2185205111aa2226899d5640a23545d4d884bac23e80fab09b14fc9189720412a2893a188a92e46148889506ab0a5e8ba8d49aa0cf62d610eb1572c29d8abab2ce8fa18533a88888a921d648c69aae4785846a8fa07d5843504a9aac28b597767467a3e09319e6a86a88d274e919d16b1d29d89313b39c4ed571d686922ae85e8a9048b523a2ab860d9d60455c2a5694c47105a4ff1866047146c2d24c52f05a8c355d812b21868d9821a22c612252ba26a4c089d181276608398b3316304b90738af6fd595840ea4c46047d2ae564b50b91592f55d14a0d32d4913a53d)
(br 84
(k 7 12 0x9ea36c08c0a5e6540fa435574c45f455d5d302282bcb8a2d6296b2852ccd23c52cb595d2f29d9131774f4c0861a62ab9962264fc9e86586797a2ba668ab986bb85dd3d6051b6742aeb28b2a7e1a35a4c0a9625e1721dac0aae9e85953b5ac604b490d53c1574f4c329e98982048b3a3355d30219d19ab4afa27653d8526259511)
(br 133
(k 7 11 0xdb1ce5a54f27a1a25ad592ea27a4eca789e91eab9231b65ad4f0af0af575590a794e2b25999a15e2ae584a71669d8ac9726a84ecd50669a219a4489e972295611595d460996282282618abaee33a2cd3b4bc5dc4b8a519630425c9e9720d52d455ca519e29e6089e972ac8ae8ef4ece9)
(br 119
(k 8 14 0x6389d85ad590af4f4bba7a5a4ac96555c52d7530c2c25789dad627ab29560c323cbd0ab1727398205ca7abb89e94a27448c8d0a54ec294930b9025d3b5747d26650409325ce92ae3054f2f41122e44f4c155c4e9861612e46085657513a559ce658768614c3169182244892f46886092a17531a6194a14a14ace93a8885754b16553c57c2e53124c2e4578a74ec5646589339c4dc2ae9d9595a4918469822ea2353130c4fc564d1182112304c307d1862b22c214eb5aba9d8b5a9e488276ae8fa5c9312acd5)
(br 175
(k 9 19 0x578b308f34c44c698c333c0c329e9191e29e4cca519e6585a94f2825757f0db19ed899d3a432cc10cf1812b26593f14b46c60aea24636cac9753542cc53d651aa888898eb18132c59a5e17a182618ce96111108d304ba97a354584a532c0cb584c31aa7183d88322638c52ca099667aee1b608999e5a99635424c9d84e88d32cc314f29430ca79820a09d24d8b30e936c574a797932cbd0c10c11963f972d392e16615e69b0e1aa33c1a64784d8b199e4b97a1112ea5a94a0b532c679821362945e468c9b2921829e91e16a11e6087194a0e24e8d525cc315d19a2943a5590c34c43ac618748d538c6d86e2d619a3555d1a22886d8c3179186574cb4ec17a888cb1aa6995e11e3a4604cb1aa304b955c3542bc33457902244bd0af30415e4d8c327417a4d8c32d40e26184889b33c12238926598748c12e446c30cbbac22ee658348714444c52f294354a78b91864c4d331c3442ea5e83896a65865ac20b526c5785a93a888ba97213b2cc574b93542bc52c468469da598b9304e7063a6214a2246a4989811c44c4c09595d4cb11f11f126b08ba996161294c08e20f65ca3629e1221a6244244714c434d3b1724984698d564d507594b23e32c73957584b293b04358130cb2a9e2ae5d5311315643ac488a517221a9d8b4a625653d3043fc32d3b29e6043555904ecbd1ba3d94a13a66931444a7)
(k 9 14 0x26230ccf55c2ae604711820a513130c71177262a08c15d4cb09d0c3294558b90cf0933fc6193b0cd5ac24ced3056104b9961965f8c70bd0c7374608bf3fc5044b95d2ae679d228219e2f453ccb5dc2ad6b1412927f85c871196304c346c26e6183fd772fc5dccb03fd652ac5acc324614abb98e18e0ed65d4b27e1da30d572ee1863353733c3444889d39d110cd1a22ae5a46c55d302388388d114ace8584811245744894b59433cb5aba498aba4631e39c918bbad6b4849ac22c2ac9aa1a2302388a4b3a159334d546c56cab8b2a963425dd4f26229eb4855d8b166ac98212f32c718758e3196338ae95733c3ac7185795d33d37097996354604ae99e6644885a9824b9d24685e8c314f0af4ecd50e92ea15eb09561aa444cf11f18f3546589fa2221a0ab35430da7584355114eca7033ce95644fca7ad644c434274e9222489311722226198e1da36c5d48897a0af14eae9aa04aab22455d33c4446a98613b24c1965e93612623c9d04ec932d46786aa9e344af0d529c444574d530c610cb0a74446a8354891226199aab85c97513a17229e49959354354aeaae13a4fd1139cd3))))))
(br 84
(br 136
(k 8 12 0x32e3fc302cba9e664ce830ccf36a3eb0267437a3eb32668669812cacbb7a6c41d69daee3ad7765ceb6654b0eb3029fb3a23e4fc5dd4b0cd29653dcd05b85d122ce92ad0aba2c619abb8a5aca64406a669656758d0eb2a61a62dc58cc31969d832c61aba3b54f6140aeb02b2a961815754f048a3e9dafa1816346685ddbb2ae0fa344998b352d7d3225746f430d9514f2f43ac17ac08e2aeb0a2ba2ee5ed3b13b266af87f9810cd2665757752c4ed53675690c6aca31a29e2cac695ac0853cad654ce85a54f61531)
(k 9 16 0xb283bd654c54f0c2b625a54133a15b11f181674bbb0a9daba16963427eb4b3a37ac28c686c54f332c2a621b161460d6513f675812fa608be8eb0f92161cec0a7a1794ec6053d18627a988e210b4ec4ecaf186186bb86053d2f275aba15d3ac05f9d65dd5d30d3b0c34f498b3a1993425dd5d5e4435654eca58869313029e8bb8c0a7a1812ee47a2617b4f5310d890b59456d5d09b5e53b674cb0b70cea765a4b2b2e2ba6749da165184ec4c5b3634635972be1ce334a7afa0db17a24d4f0bd1b69d91317926e48cc30738c30c336db31a6d8b626f57933a0e72f461b2233d9719d57d3111316953d4b5943445a457d3119d5dc2626daca6185a4c30c36058711318676a7a568c089db3a2be869310be9da34434254cbbb0261a7a19a31e988ce8b399a16b65cbd9674c49eb6266459d81594c155c634a994b16b186c287593f1574ec55c55d9d5ec6054b0cd42c6c4c698133aafaca2965a455cafa76be86f5650beaaebd8ab8c30ed17730d7b17b6758113b42c30e30ecead20b15a5b131a5955f4f416f614658afac632ab4b622d2634ad5052f08f96e2cc478b594e27aab82b4b2a82181166758d098644c63d8b0aeb3abba7abd85a53f0b3a9e55d651650bbabace96952c186c097d2ee302ae844d9d316b2a7a2d2654ae965505970595b1614cc9793022965e4c0b3a5f42ee3ad9d1ba5a4675a130223e674c0b0a181614ce8e25e55d57d1b))
(br 56
(br 75
(k 8 15 0x13f5d56317d1751da4f563524a784c5415a43b4ba96929e5055b1b10b11546a4bc8675bd6c4b48fa162c0868922ae80a65795d4ec13a6590d30c7f8528c34c42d46e89511118632cbf3ac1543fc7d2764c4162a49861a24896618d604b48609b13022b6a48c0ac2c286a8cf16a344354c30af30465aca1aa2828d8679d216e65aba469616c432d572ea52c64d690a4a362ea5a51113d32dc9052d772ca888cb30c4c47f8c730439c638bc99e23644465986c089187497e31c2c4cf0cf30c33ccb5749b5ec19d30a9e97531ad88d0848b62ae82c460a9e5e44ed5d02b459982b095d3b581030c639493b5812d252860860ac2b2a36c297d13d6345f56327ed88beb9219d46c30c9d9aaae8b297918b584aeb022961aaae8ed5d5a906145aa7ad88ceaf22cac08e88bca1abaa62af83042dd4f126578a50b714a30414a659369d8eb3bc32c3544f4cb2ea4bcc305296e35455ce712f30c30cc14ed0b)
(br 165
(k 8 13 0x222604c312353c2ea444c30c332d771692465dd310c339c5d42226755d2442b45e8b096217a898c32b4599da2d4675790b51daaeb0234e5f453cc0b1a524ba96929467419d7255d5d45f4c10c10c1584ba99d2224bd8d0b0a9e1d2aeb02d48724999a128215abcaea6053157c30c67838ccf0cf26c5985d4aeaee618a793131d110b34bc19e29e638b5604e909316944c6145e5754c4d50a508b16a678b498139c978ba88893114ab498114e619963525a4be9650bea9e0c3584ed6044c5753057b)
(br 57
(k 8 13 0xad2dc4c44798e18e47cb30bd29c6a4988a518e6585289d94f30d0b08594a2be619de1a63bc59830cef1d634cb70b717a4bca70c6a6227ab48b714a6382dca70c327452996bd8ce83558509316e2362dcbd6c416e5eb424885186193a2165882f48d13a2d47d09d9aa1aace85aa222f63bc4d97a48b7a29d5f0eb32c17a3eb9218e748919aa1aa3c87587933a5b8538b504da365e8e9245a90d509b2dc31cff0b51aa5789198627e588888b13ad9557416e39d3b0a73ac2b45a8b72d229d310c71a615e3ac6396e16e354e709893b14a5b89313b39ccb5ec344638bb9962626a8659ce778574cb1aa15e29cd342d930638d30eb32cb70444911266183d893131144b72b43a430c5b8cb2b48d06709329c6386196e2bc5a8619b616e5f85f4538ad5249e99652857c57d1111115a6989796e4889da1630a0c73a5492ca30aae8aea7abd97a21622246cd315f1a62dca715f2362925b85ba7a42cc32c581)
(k 9 15 0xd530c6582450d0fa122468cf0cf1226895e07d1aa3a4af07495ed480fa7495ec097a07d07f3a41f4912f42765e95e4d87790b28c33c5e8889220cf4345e95e17a3e96a36235419e4d86395e30c5189da22c085786791630c222c09a6226638a31a45ec4690b21aca9620d51672f58519d584bc97516319d5947257519d5e53114a18e126234af08d2d4584a51612dd9516106997a305310bd90b584a56342cace93d19d5d4c68ce832c4f4bd29c5942beb5b0a5d4ad6c429e504c3635311c90b2a62d89756541d1635611d1524a55bc244655c909513a32a6745d48919d16a2ce5eb0a48b621f55d09b0e92346784587d15f06f18669a6218e17557d9d4c4c313133c912b4ce93d0f2618498b0a22638b50ef2fc53ccb2940db4ec2b4d3244444978e92542b48d111294af04ecad674be8ed16a122ae832ca54f4294dd2dc1fc6386596a2bc2ba888c296e14f2ea9895a488a70bf294bd02dcdd16723e5689db3a14a2b4ed0c2abe868568ed5d56114f5f40ff22c4a88f126618a715e26d6505b9861de76a7a60b023084d8b715d30c758c0a620cb6049e96929426c2aec0865aba6189d94a14e574488ae93630252a9e8583485d5a91f42eace9a9244528b28ce9b1614baa6211a2765b83b4cf0912dc0915258531a5d4c32b4524b50c30c723c4d96211e1da718c72ea52b0209b2d44e8c309b1225b8c08692c55d57c1461aa30c9d1a90cf3623e9112d43522a84d8c31a4b10b516e48aba16a2b53109103d96e4d8444c311e5885b8b129c30c3a4b523455c678cb18e1867788d9a60fa2624d8912dcad13b047aae9e94f3058117513d0e311e31d49604b494a1de34c22c124b333c524c70ef1a631d110b33024444c4a791e5b8698eb29c30c22cad13a2925291332d6f65c4f))))
(br 42
(br 133
(k 7 13 0xb086aaba1d213d244d516b305590be8abb023a4635612b29e9721851572c2c6b023026e97d0a518d182618cb5bc584748cb0af3555d53c354ab82bcd534c604374d32de0d32455d2dc136ae8d31665b9815842dc69aae304e70c130c66455c9eb022f258497193302b486749714ab784b88916aae9969d8b08b30b48beb02b08b0aba162ce96e17d1615753b0a5674cb08d089594b482c59d574d50b2b3a2cab097d304cd)
(br 175
(k 9 13 0xb78445990e9172d0823cb10d52459d5742c42445a8b1444d8961182be82dd6907cb32be898999594c286597d13d595b10ac9aa1b62964d9822dc564e963414e2d5852fa63476b02c78584b70b532c14e5889516a8885e84a89b2c4e918521a594c699d354354b0972bc8584b916255cbc93f6c4cc8bcad21da53d8125c31ab490d18114f63486ac231ae686d95318152499b3a21a1a2ceaca668c099927a3023044cd9961431c6a8b098244419e4da364bd8d0af1da15e2c4d1058af2538b4a66cea961d66742e42f4a70d8aee5b8b146c734bc8564a76142dd9d3542dc5e86a972658c299d12a30a674914443ac6789112e74aba2d8564c13324f4be86aad214927ab797d6c45f43a4588c10956c565604304b79b11111d217ad8b0216953cbc89798d2fa4f5b125d851990c2a3630a6ab6230a5e4d0a220b5b02d482e42d45cb0a4b81d6df8b9614615f52ddb10b9684e95756316f16f2dc33abb93b5a439ca493f29623d811b113b5a4a599617a33417a52d9d614be8998b0a8252d8d14b3051b1992d233a12ed8b0a2de5a5610b09592358d3545e4999413a431c6c4cb2960c32825b97d1da4b824c5b8ed674be99a1863b5814bcb3)
(br 119
(k 7 12 0x2ae3042c45c87d1126a85758533a1f51104ed5d5e45e58d058af2b48c15842dc5e9d20912bc244bd0d52e41aa9e962304451464b95d19a26c5756b1d60c754c669260c7444658c116e3a4b5a46262738698af1d23043acb74ec5b05195d2dc1815649e9821d6ab8ae8bbaf65e56130d37)
(k 9 15 0xa716eab8308a71690a7594cd0e6aae29cbcaba6a8bc8639aa2dc59a3605a8c233c634b764c5dc3ad791772d633d63574e90ae96a2f429cb11850c248a221725746044ed5d2c439ccb0db1d28d8244b5048906578ae972172588b30e716b4ecc794e6a81636155d2d45e84d95d14e5882f5852451104bb0a5f42820f21855964c55cb199ac686c45e55725c888acb3ab484f4ce97d524222618ce9aaac859ad2b7876949074a7ab194f061a7a5f5570c15a4634c299538a32aceab22b25f511604276d78a0835ebb936888889965ac2d6df84f5af5dca09d230a6aac612a3345e8b907935426cb10eb19e19e25d632445b06d9d230c33cd54dd5d2dd9709708318158d632ba53c355791864b9960c116f30c18675aba3588325420c910cb29c3ac4c48f8ae9d2b185b040895634aeaf24982663c9261862823a92e1721724b8fa116528638c1254344912cc3a46e8b4b3a1816756107495e29c5999d354584ac982598d118632c6e8cd33a3a5950af19d15e6a8cea3633ab08658bd3a4344c15942f48d8678af1661262cc973041d2ac8668732cc30d572f21d2a096e0b330c579aac685b88db3a1a22c42dc6594e2bd610b13a41864b8ce94e1d2579aaae91a2ee32c2dd6b15d0b70cb12461aaece865859b1a18632c674cd6c42dd690c30b932d8158433c59824d613023345dd9d2dc124c309eaee65a3626631e4b9371661375ac618ed16353d8110d33a594cd0cf0ed58461a966082dccb0ff31c52cb599e2c631c5baba7484dcc315e1ba638679d6186658c298d163574998669622f26196e18673a224d8b589e89e96eab8244b70956042dcb919ab08578c394e244d50c7181122574b719e7486589b1122451134d7b))))
(br 70
(br 174
(k 7 12 0x2c42fc5d2c219a0fa244654cd0b1605610b11223862eead8a4a36584cd0b0a760b6669593459d2dc16e698b517a162679d219a1d65a82dcca99ab0866bb217a3021f4b53a416e668bd0b73459d32c39c538bf19e5a4c299d19eac855d4b48c498ce96e6182acef1ce2466188999e1864b84b88999e539221566742f45ecab1f45b99a06156419eb5867577564910e92dc52d232bcd5)
(k 9 17 0x355593021aa16eabad25841866a864cb7a7637aac8679fe568869823741f4cd057b7a73457c791574c430ca78b3ad66086e8d6af63bcafac217a15ade8c11ba74b0204bc972ccad0caa1a5e46d5bd12f2fed69aab48c982262bdbd64cb78deb02292326d6a62568305a914f37ac08bc8abb0298b9a1aa25e29e8d8d50d555cb08c16d4cd0262abaf6c9865ade2d230581435b159418b55cac82d69db2610b4ec7f83fcd125d3f1372a6524cd6c45244ec5acc7a92d8ade52c42ca986695f4fcac94b5a565302ce834c85ac61fe9983b56325c33aa4ade0ad245410ff19d4c43fd652b2a58bd95f14f17b50434c58ccb5242d6bdac2c98658a495f2829885acad24442caf9372822d63b5491a56f6c425e52d9d0a532c2cca595a3626086546915e17e2b49116f09352cc314b32aac9aa1224346559d585690cb0a4859abe42d2f1490692cd1b2b430c2dcb2ad629e8d8b5ab26085b82dc7915e0f26195a0b72c4674cb294674910c30ff2d65657b0c357c779820a50ad2455f0c15eced58459c524b70c11a61562945b996a785b8d32d4e96058507481fec296b39a61982c08608e91932ded8861b02348d494b6745ac2d6608ff53c47c739da05a305e93b2604d094af28c0852986345d10619823b427e53ca598252b52302caac233a14616647cb70dd305611aa668162c0882335790af8a794a60425e85b2ab0816e6899a4ccc08858ab96e302afa760a557c66a96ce8669aab48c794f2d2988b08ad0693a42ca74a623346aa823024c4bc91b0c095a0f257c6896eb082dcbc8d155c8db3a0ceade18633d4b1a44b825cc31cc668af35455c4dc6693b262b58768c35842de9896a0971ac348e734416c9b90b1313bcafa9e1ce999822965ac2dd4f0af4cc34cb516b304e95658d))
(br 14
(k 9 15 0x56861a16308bab322be564c10c1196b48ba89887d1842c5692dc354ba8b499655cef05bad22ea2e4cb1822d26a8b484d8d22d26086146dc90ce860aaeac91103e9125042c41ec9d1242245693118460aea0da2ea5289d0fa2ea44ad20a504b962b48d20a49865893a2ea3eb2a03459d5a4ba86a96b6640c2538ad6c48911115a224b1594cd10624cad11b1aa4a89d0ba931184664e72245d4a70891a2b484c45dd5914a0c23e868ad2cb96e1fe3a565564a79571ce2ae2ae4e9962b65a422273ab255cb70610894c43b4a093b1a45c86784994e2dccd34d7b098ad213b29d5717d1655e54f0ba9962b434511182332304e9564ef06594a1572d4c69d2266baab25a42ae9daca16a345632bc5c85d5592ca504cd42d930cf1822ea658608589ce31d110ed2f2ab8608678ac9ce29e4c4c744411260996bd8638cb33233c609d20d14444c4c11d235448c7399609d32c59511159304c33bd4b0ca9aa32a888b50d519a46cba9112242d43e85a9127484e8d519a092748b72c45caba2ba07d2957505e46d444b10b107f15724d5f12a42c7789b30c768d21f43095a0c2ad66755912a5a41724a8a54f4c11372f20ad17a348b914aa7858aba2d41a43049517a2d46102d4858c2294cb0cb12e5c84989b31c7d3a581)
(k 9 15 0x664611122c66c4b49752442b45d4914c46c4b90b50869222c6989792b45cb021722242dc58cd52455d024cd5224224ad10205d0b24896e6684445c8d5574488664434912b40b192256b02988c21111fc224a709b204cd0b1a62262bc87d14a0c22b258c674612458109eb02564292b19595d45d4be840af2ab830ca0922b492e0b91f42b43d826d8f1692c6564b31f4911772824099a0e91a23e8d897209b1f48f90d2443a46545c9aa0fa8892aae96ecb80c3304cf1ceab85d4810cd2245c8c132c63c8f861af22cc6589e9828d8658cf17931cae9d21862f2186b198e18e30d652ae14b302569ce19e9ba223023e8bd204204ad0ac8c24a82b49b3345283e89514a688605b12e4294c105d49eb1ec98ac93d186c085383e936668a08b1a922eeac96621aae9225b8ae8892622ba5c81ce5c92ac083025691b0b195a888d518458d5d2440b7204ad0ad23635488922669a6bd82ccad0b312e29c9799a0cd25c5c9962f22cce90b499a4c4ac98239c678e32b45388896632c4ece91592e5811111d2ae8c68cead20c355d651415d42ae44474a763b45c97560433c5d4c09d21da8d8ba9960b539cb2a221da60a961d22e430d1b5749b088922574604b909b12629ccd34c2b2ba853db52f26756931a07d0970e6489661f2c78988b95e5b709b12a23e5c90d1d25e55d0ac83eaea5c8be8ad2ea13b2cd9d2224885c895305812dd5f0acaea17ab482bc61ab22ea48a960fa2b5810890d52443eaba1822dc5699a30225c668a9aea2a699873a96c7815e3e95630c604749722b260a6e07d19a408334812b4688ae972bc89b8e9294ef)))))))))
(br 102
(br 119
(br 146
(k 9 15 0xae9652dd9d302ab96b1ec5b9535e4b085b97557c16eababa9c82ecc90509926186749f29462d2352c15e26c5196e2853f15f2a62ea5acc35042beb4823cd318e1aa1265e86989b57cb096548c2bcb29b62ee5ba7e20e505535b436c5b82f5532ba2dcbba721652f26d85bb1e4fc2dc61aeeab84982a451aca11e24d5336c5ba6e0bd54d4112315728c53855cdb27c29d5316515355c539862a630d7752ceb0ae85917ace8c70618b713e2f59d2eabb816d9d23c574ce8bd62c30c3b49f044ad248d9d19d302574ba9a528413a30c64afe27c8f0f723c4d8bb1461864faae18632648ca129c14eba8f708f1866097a18627c539772bd8b1755e54b0cead223c508a994b62cbca6618637aa9861811a47986142142a993e186579822ddaf09f146173284c09751752f45798615e5ba0e2162164fb260af4e462cceaea2ead2885857986cc82bcc36042bc2bd5d3025baee9bab22e22caae82fe91aba5942956d6045a4ab9710db16eae9653142d23bad296531a575571692f45086189195e28c4f8a716e2958162d4f)
(br 156
(k 9 14 0x17d06916e9d84e98619d30c2244694e5e8618b73b417511ac0854acada8468b10750cb1e44686ace87689a3822a430d772b57916b2fa5644ec24ccb5741735dccaab65b82f5cd0ad9537357736aba824d3b2ca3ac5ac5b9ad1dabb8b48eb29ebe8b48eb2a653cadb2a17abaaf20d52bc354618d20d2568575c1152518b70c31461752f4b761c76b162fa1265f53b2ee56432ccc84497aba82dd3b1462eaac85e8c31592dc2dc911524d8c713b2c42e65b85b98632e518658bd15e16e588e094691aeeaeb3a3e829d2315d4ec504db0afafe5d4c395b24c574b70588b71f5770abb166049d8ac9232ee36c9d8936742ba46846b162a4684ca8aeb1a605c10790b123454b3a22b760af67433aaeaae30c5e87697d17f2c2618c5aba9d827d2316e2462dcc30b0a7676aee4e86055f0b7186bb83e89355d930a754c3ad411da20e6195b1a69daf20bb13336cbd186186ab8bb95e1d6604934dc8f0aeaae08f30c63ca718f2dceb0b5a9ec58a7885aca584595790b091e1b630d07162ae8216ae8b2204b74ec246618be98f0c348c9f06093e7683ac418a31573e47d1da30cb75dcc5)
(br 186
(k 9 17 0x5e831c578b5996918528ed1922465682bcd32f6b58a330c2d66586488f93a618b5b2632648cb59465ba920b757442cd11da9f83555d1daa5828cb70c332d4110b0ab9062926196e2ae30ca320e30430c25d4132cc50ceae234429d4926e0a13045b9da14a41c1429bb2a618a4816e9fa3e18654cb8b5ee698b02dc3c844992e8b32199745a56755d09b1232ddd73362f66186199b65451a9227e10b4fcb70b75dd8b0c9a0ea98ce86d8af62c5b9771072ee61a6eb58574a1061a0e304af15b09f41c354b70a1304bd19615330d494cc20e604bd19d5740c354c26c569b6838b75257956428c658508cb17752c5b85ba6e6186186196e628c08508cb30d7918f18230c498b729ca09d62de0918b741cbb8c317728d495ac4ccc096557c52499ab62f20c35256b14eab82be999aa2ee2ee5e55730d4b16b0c31b62ee6585eaf2af8a49460ceabe6596b2dd414c43dc8383e4b09532d2574d50bd1d60f27c844ad25ac30d772ba65a822ee1865b8ab9461b654c26c98ad633a618408ad5e507091aee344bc9330b75044cc9f17730ccb52436c3050b2ee0af94e9184b9b609347cab8bd42c114a1354564ae9612ae5b8d68aba165dcc94fd6d)
(br 171
(k 9 15 0x26d6d1c11f22caac842d1f5b4a495a14e2166ecbc8c314961d6d13f3b59d0b698618f524bc94e3b5610a70db0934ec16f41c60a6e61830d3b5e46743557929d65064a3e30e36d652ee42ca9ad6ce8c111f27615e28c7d3546746097930d6d0a9ada2dabb9dacc89d89f8498a74ed6b13f61c564d113b0bca7668ada179346182b6a7652cc30d0af262c2b46098a171355a553c594186b68b698f344345794ec3154f6542cab58609a62f2a5862a9ebead21aa304508ad0608d54ec4fd0b0ad1824f8bca9e1934ec5196e52c5ad3129c27c4ec9f96e12e26e4791f2b423c529826886acccb3a4c45e54b182274354594ad159305370c120e2762a69b9f22f2b8ac261854cc10c15b42a647ac227e518b73b58d05b92e28cb48eb0db2e61b62fd531863865b84ecb59772dd5b0a9a0e47856d6b2a669cbb9463362c470c49a7630ca5996ce8bb8bb93f2dc196c98c31a69d89fa1654d61051856d3b2c4a58adaee3e842d6d29e1a69d94e33a27629d072ee52cc33555d)
(k 9 18 0x32d415a55f2a653c52caf96917953cacb1a2821a33266954f18f5042b58b13b5e569594246ac825cdb0af42c5ba7e53c28c61aeeae85a4a496e28c67450468a762762769f94b2ca4dd8d0a714b30ca4b024781829d89d96ec68c0ada282282b6ad28f8c6af20c3182b682bcd12dcc513b05b85bb4e9d865856cb71da4d8b109b27c61aee8f84ecb733abc85b856cb747ca30c319324660cb713b5b48f1cd09f9772b68fada5e450430c4fca74ecbbb3a6a84dc4e93f2dcc5575610af0bb106b984e90b48c3e44ed5d24c61c5a4af30c5a42755d0bb95b57416eae8499ee9d856d5d5059d05baba15d2dc61aee6056132c31c4fc246224bb96e4dd5d584a316d196196595692b453c618c514f0a117113733227e4cc9b97a50b3a27e8fab223eb08a7a62c68a7afa09b0b742cbba7eb6982085ada9f84ecb2a7e57ca98c31792e2a789fa821f299b1a14e11f2e623e57ada16ec5869a769f89dab627e13a9d941186bbaba2b253c3dd3b057ababb89f87ca76ca8c58538f74ec4ed7713b53d8d5a4d55ac5b458436c618af8196ada46bb8af8b0ad661aba15f574a9b022ba99b3a2de56a920b2b022a6186b7b1aac8618564c35dca98ac95336d5d4dc23c2d6ad9531f4bcb8654cc19772b63441362dd9913a2e8d52c2ae8aeb1a33a11acc9da1362ba5d94e2b20af58429ce19976755d0af91e609860a715930caead2c08b582e8619aa5842dcf70d52c257ababda762e65742ba9d8eb1465b8688ed2ba17ac689b2c2284db4fd07)))))
(br 117
(br 182
(k 9 16 0x49aae27c0feba9861362a6654c7aea8d82a65a8c35d52f0574db67429cba87f27c61a0e30229cbcb1e61cac8488a5192205955d4244baaba5b8ba8dc96a3a66759515718f5d5877b4302768659865756106184f94e488ca94a15d14e3f9420b724429cb310214e50b3288a921fe0c116eabaee0a338cb18b34bc494ceb06136136ce8ce9da1461b64d9770c92c65ba4a2ea2d4929661125d49294e12526cc12f461cae8ae97a5845dcae86796a29d7552449424a7b86daae478a317524a538628b9166b085858708f0b35852530429c24a4d8dd324b184bd612ccb724c28c55cb18f624a2cd1b0b50a34952f03da4a27ca7048d572ee9298714e609429f814e7fa4a3042f57709f36c5b949222a7855cc30c553c768c38ed0b34bc3045b8ed55cbc8978548c955cc3064a0e1ee65abace86188694e3143b4b30f921a60ac20bd2fc598c30b929e3b4618b32dc6982dd871822cc698bd29c54a229d8c78c389b5249785249b2dc17a8d9690a114909b284915d59d0afaba09b58c2855f5d4cb04496e2ea488c6a76594b48449750895a4cb58423c28c538bb96e5e81225bac6ba85e98d0f72ea4d9422d25dccb49541)
(br 175
(k 9 13 0xac85aa9229e524b0b02187445690bb9da2cc12662af253d390bd09c936196a58dd1a55849f1393e437e8896114f4e4b129d0d55d3133a2dc2d4a70565570ac996cba96bc8a59a33b42626297933ad8898b0e0891422f59d0cb5e5415d432c5843fd7750483832d4119d5d4888c129c23c8888d907222584a7282c38658bbb3a16a9c90714e2ea16253ac24457912f08f46c3fc9199614e55cc10db41cc30b4a22a7aca09b44427ec385659d046b6a9c9da2c2a096605b93616683a721722dc3b4b34440bd2dd390b1444a75e44ec53ca09794e42dc5aaae8689c9611c11615e43669c8c14353b18b1395e55706089a435650651da2d51106716e2764689b1792a59d23c53c30cac941674564bca225d4a16343528d8186a48b9a7e8385e89b1528d852467a365bb3a16e18152ccb2f2ba85d57f0bd62c62c2f59d6ec23c14e699961268d9755e42f24985cd7932c2a59d1792f4b74e426c5b8a703e9622441363e952ce847829c3e93e5885a9920fa408a913ae085498b38250841d7b14e2dd794455d)
(br 189
(k 8 14 0x5c8a1136149276698c319c29c4ec61b0e2fa27653a9e2b2166b09da6085a8b09820a1304c34bc0ee598670f614a3fc3d83da465f85f9861fe0a91ecc329c26c26cbc8f62c256cac95729e62cc127d25067a5e2f24684bc9b284234b31a62ba504a918a8d85284b91a14e549570771ee11a2965494e7f8b2862aea49452cab98612658c3b84992ea0a5e1661524b87f94e55c9f1492b25846cc6659d182b287b84f9a658d5d4eccb07b0a930c30c548648c318aaea7615d2f29d95b2924fa0e1376b4ca8c7b1abca7258ca784454f0c52722eea7a4ab4853d8d2f24344353924aac8c6865a4aa08ab84353b53ca08434ce911635a113b41c53d8b18ab08bc8495392eead88895b26e50465ac22eeac8978c3a6230cbbaaeba83b45dcc528216a6584f9861da598ab94ebaa922824ec4dd0717d33aa48a493b16226d791410bd5258b1411614ed0d0a49025fcc5574b7)
(br 203
(k 9 14 0xbeaf22f2c7aae56c296538ad8c7a965dd250c39774454f5a456c6354f5c42f226e635251864ed570b1a2246c6092553c6c4ce8a79824bc62c4f8a718b30c1ee509b692a960b524a30d5712556d3959414229d3f2763ea222766584f8c341c30c9ba722964e57921a0db306a58678c35dc62c594db26d2557414f1fe538928a733cc103499e0a72847f12e06d1525387f24c36c7728c24ca793b0fe12330c4086194a4b87f8ee6585a4b28d1aae498a7a462729d8ff0ba9651fe4ec9329c24aa59b629e25ea48b28db55c36d5d30c8f31404fa4a6d829c62d5733d8f0b8aae91a7e1652ba5e4ad99e9c8c30c35dc31e88888a4630c41d7752414e23cbca722b2608be9590bb91eaea229d9a6092aee5e95717719d56c26e92aea31eab8c7ad231ebc89baba9c8ac892ad21623065e8c1a225dd5d098ae21daac95d55d3f05dd9d1794445dc62a72ae861ab29d86357111118149430e88a76ae8ab9255a49ca9e0bbabace82b64d83e9baaea221231574bc9b346040aae9798a30c5c4c78619231666296236265432d5d5dd75524b7)
(k 9 16 0xab8abafa6340b14ed7911eae816ead98d5e4ac969054b32ae8adaca9c8b496502758d55c9ca9e08f2b65cd3b5f4c118115b282b88adaca28255d794942ae186bb85b8a762d391732ee19eada7e2e69d8ada821775746d57552423c1b647aae46c838cb1392ae5b8ab8b731eba826d5728292af22d22ae282b4b3a0c332c2c4b7574196b484bd9555c5a579026ca59b647aca11e32d5d49429c52c55c6788d59525304152bb85e55b058af25cd576542f2ab9735f42dc65aba0bf9269b9070ee1264b84994e33c60aca9c81dcd38b2b0e478478a992f24c618cf55c5ccae8a4ac62e69f82c53f55cb705bab655d070a598633c5b94eba98ad9829eb48bc87bac22c2ceaba9d8a7ab22f2584a78db31618298aae24a574ab9614dc3162fc598a75a45dd4f1ad1025c486ac229eac83b8bd11158c684935753f04bcbb936b495d0891631264089158541040aba0dd5751133aa489b95b09f1f2ab84dd574bc24a4d89796a2cc538f94fc4fd770bd0bd494a499d505750b72d22e4574912ca2c20a930c46c9311a2dc48abace8b494f14b1774fd570915845a5710cb17755d5d49429eb498216124c29ca109313f36c5b85b8a333c61aae0a14bc30ccb182a58b28cb504204504b7122a4aea62829cab92636c618ab8a727cbba9e608a785753b11a2056115d524b70c7ac2524bba3641c5e45bd4927e375110cf16a3b42d462a925dc61aea1962ea5ba8215716158c63d5b15762c63d734fd2534da5)))))
(br 113
(br 133
(k 7 12 0x9f2f45d44faca55c24cbbb322aeb18b28fa2cc5dd794e45dc55d2f6741771f5392aeba82bd3f2721a229d57584564bb862d594e4b189caae2eea7a4a518588a90bba72126ac8c08935b5570498da126408d1152b28a08b312f4fca79571771f49895e2826042cac696d55c30ca0b325095a079112284579662d629e574bf08d2bc53ca72f42c24b85797a29d5735419d2c2b48b38b3adabaa82574ab8bb9794e4cb)
(br 105
(k 8 12 0x11e29c4356109894e588adaa637424a2b4538da023d7732d6b22298854c282bbaca5248f14e599560ad13132c2b4c90935dc9889faae2291eaf8af8aba62bc811e3babe2bcb3059abe56ca486a9774fd8f1251654e45dcb38b3ada8895754c9f0538b28bd35427c2bc4f9aa1925684faceaba7e14e5744c55713132d4905389f59c16c5dca923c3b4ac9669ca462d64fca98504d5236445770ae8b5a826a91159c2a4bb95b2c6272a99461461aa4e45389c95a8685395d59cbc853a9214629d3155ccf)
(br 84
(k 9 15 0x67427e262ab8bba96cea5e2ba2eecea362d64bca083326e89bb1aab94b1a346d652b42eeae8c197760426eae8ccac60b64dd8108f2c6c6aca2ba051b16a5aee19b694b597753cb1ad2296bca4a0b2a62c095d0c95dc9b8c695d027caf5dcc59635942babb84bd775a498afaa5a222f231a2b6ca8caaf2b48a79575f45dcbcaba15b16d650c097d2ee5e47d4dc15ebb9669c8a08bbb3a09f5dd250b4b3a5958727e58cc095715e928ae89f46c8f0aea9613eb493115d2c66954f4444fc8d82d97923c1da479669c8236ce93f2c6b29791656041e433c6189358d8d1655f431a8995e568c096924a50458c27ca0aeeae8aea9e4e4cb57c1925e49f1631371770c36654b19c53d31444574a08bba728d833d11139033ad28893e17d2ca5e49f2bc13e30d65157634a1092ad22b6374a5aca2ca6354124cad1770dd0b69c94f14158c56d790a7a2298996bd8b48b487bb4a34aab8af0598eecca4a33a8d8ce996332568538ed08f047a7eaba4a0810d2ab95ac68b29410afa7e9795317913f6742f581199302b28af494284ad0b4a826598e14f2ba63a222ae2ae5694f3756d)
(k 9 15 0xcb93eab8568b91ec29430da323c15e5d44c55727ccb08f14a2845789888927c771570ad44468c8f0a793e6592e0af17a4783da222b430ccb29c31a978224cb5d42bd770a568c8f1965e45dc5796692861cbba4a24aab8a9aea518bc86195e5246595a0a50b32457729e888a08a4aee14258d6b098a925a42f4a499d15a13e57a7e54d2f09f11e1461025dc8f2f46356514f32d250ae8bbaeaa48b4a9e8888614e19c27c53d1128c102988a116656853c9f32cdd0d10ad504a495d14927e598c0852aae146578cb435615b463415e5948f09f91eab8bc9969283d8cb2d631a978ac859aee92b3a31a6056118131a55c605611615a417a52448b3a166cc859b028d8c09992d255cb099605189f23cbd13f2cc578cb0b0966c0817a47a7eaba4ab68594bc848ab21236356d2d25e8c682bc79332b69692ccd505e97216663cb08c78ba2baac85993f48cb59aa0bd355570c313f33d1b0d515d5843fc9f0a5494cb5ec8d))))
(br 118
(k 9 15 0x8f8bb1464f8548a99495b4ab0b693e62897826d4916617a9caee5b81e55913354c55c888af8b7565391752222ba2daba96e235490ccada0a94455d2c219916d6342dd5d4445756158c574b09794e53b30c3040a1634b09821612fd6d234284609522ea574a498a15f2f450862a921394eca49761635b45497e4781129c92f2f4604b30b31dc4fd7312f2829d8b08a5112a496e7f859c54966122574494ae9392a4a3111524b095d09b5d431d5313f1522055719d23658492a8251ada1590bd5d539137574235490795b4156a48bb963152598ce0895b4629468385649b15223eb68b69421754e4b896d314c104d97a1dc2f29c9494bc5485dd3f2cc2b65e88faba58c225495042a44991a5b99e2ba34a1664dab216660c9994f09b166c091357c4fc3054f26627eabada04f89b3044cca493f23d5f14f13e628c083c84da0ea4adacd841c26cc157c1792c64ba765256d0c123e5b85b8973144ec9c94b111276524972cc41c6081e49b23ca130c57446cb1820e4da92ba83151166460ada2da5489c8c6939292838839822daadabea98ae8ba8cf1752cd1b0b74942ba9da72a09b615224426c688b697e224224770a90a948ca70a72cc2da5f8b307731465d395dca306296d27eba8525231492cc1dc53a7e88848c4faee276ad866d112ee9faae102224444915844fc4fd81282928918bb9661669d85dd3b22448c5848955d3923c63453c9d8abaa65dd6d16d5f45b4abae22ee2a699aea18127cbb93b58417aba97d0bb98a54a72608bc8a70d12c219e5397547c5dc53c9d98213a58d3f23c27c4e57713b16147d41161524b32dcd3)
(br 123
(k 9 14 0xa48f913b5844c49da823042f2a0a4a53c4ec2d2689332a4ae8b591b15d32c5ba9e2ae16eae9750f95ac9b1652ea2ea6751b5042d227eb28b4a8229ea5952296504a793692b2e15718d5052512532c31aab85789753cad13f28233c3d95a24a4faae1f218f5a54132c4949da0e4d826d2526623e26d4f3040c126d6b1750d13055709f982b0868826c68b3a3053b41c594196b1a82928fe0d12663e549030969224548ba922a087ca9e5bada2ca3444cd390ad0a9594a085693e9282f46891e26d0709f16d272929531534cc11e5585692626d4f3044ec4ed4129e3e4b734c2fc4985f89d94e5d8ae9960bd2fc6584c56316347c935b41cc23d632828f93b2ac282558af276418b18aea7634aa79b614158ca785ea764985d563141584ae9591614ec5a4aea9e658578ad0b1a7e2f42e54113b53cab15d276282b194f32c0c12f4a789f47c63926b696e1f22c424c4ec8f2ac24c4cca79b627e2d44c54f1dcad13327c0ee5689293e112244b52fc2ac5ac8f0f924ccb16d18b48c5b55304fb1621ab58c5aae21a5b5612f29d85ba9e539a66a815a5384f9a2575570c15ac09f29d8b29e9c96113b0b34e4a489ca9e16355c6349ca9e54863456aae2fa9c863d57272b29a609b2dc9cabacb829c2a4d13042744bc8914f304b7694182ac94915914f5a4296b48569a2b2bb2068ab2be98d7142d6a4b3a14b5a4b2868b1ab088d8cb16119d4ecb75757b13313b54cab868a9218254d4f0a9a764fc276539531a2ab8a9a9e575c5195036d5724c29d3f5ac5a4d12661b6a995d6740b72950d0b71f5615b4dd)
(k 9 16 0x16d4445ac619820a15b4cb0b34e428c5b52f1672c22c2539961a22ccaf96d3042cd3923415e32d1b0be8fa9c88d92614e598ce86114e5195216b32cae829c79146b0840a2214e6098a106146538499112723e8539662ba344574575632d6605491692ba538aea720faa799629e15d444568b5ac26054915d4e4c32dc2dc2a4538b4ac230c9c99e13928c2c25f5392dcd313108930cad05496508d162b082c5496758115729e52d6916b29e9c996314528b720c1847f0a523c58cb484fd695b475058d7516ed89122965a45d56d2440a9302b5aca5241aa16326cad5ad6d2c216d4fc9dad23e80ea5687d345791652da4c4a9865cbc860adaab8abac20bb18d1fd5757d3b0c509757d4b0ad0ab98a11f5acb75d54930c25c47c225612dc15f47cb196e6a82a5690890b09125baea6589da72a08a0829665aea988b5a920d507946c9717918a5b97d31ab1a661576540613056d2c2c0858c9b9792b42b4c1594584704b69692b45a4c15f4302bea721520ad27c34c8f55c42d3709b15a3b86892e11e0c227444a3e1dcb76354f36cf9))))))
(br 156
(br 117
(br 96
(k 8 13 0xa706eaaec585b9d20da12a468b523c62857ca72ae8690d55ca9867535564c68bb95923c2ee21a62d8155cacafa08d1222950d5841a6a997d2b25845c9661a6ba82aeb095f5f4c53b41ba1ba2f4abb1a74825439d852be32c8d23c628c68c685dd816956143423c4342946eb4a14e76ac23153518b18113536c3266daae86836da53a44ecc519617a3424f87b9b62dcd30d357c73afaa78778aba6a33c62c8d17a584db16e5dc6195343411a679d239c4f455d0d0a51125e99609f17a5bd7b26a5982553d1753b45985f557434c584d8b32f4d31692ea2c246865aee54cb28e731525)
(br 90
(k 8 17 0x505750bca1a2f5571574f40fa5eaca53c2f55919915e5d55d04b9263fc1cc5e4932dd5b04d97d2ae3e88d0b34f52f0499966298aad95d2b25b82dcc50932bc8f0ad96e2ea314cb0e24d8bf9733149f8a62fa768654c55d4a70ad96e32cbb08f1965c84347695d3157915f1753b4be8af95b32cac9662b22ea5997a15d2ea629867382ea9a8a932ce30c51752ba152bc8c51f41dabc90d07126a3e8ad87d2dc62c9117d1da102ae891315a91252f216e244ed60462c8694a18a5c85e90d10d2dd5933c434768224ed0e925459832c890e25eab22ee5cc29d5f13b13d5949515d54c5f4aea9e1ce2dd5b2b2112382388b311114e11e5d4e716ed49da10d1c4c689515d5f44693d0931ce2dc889daca8aa08f07715e24cb74345748d27a21a5e85785b97a4a85e90d56c62c24d0d10d23c4a8c53b49108f19e2b6498c32e4d3)
(br 84
(k 8 14 0x2c52332c29e33cae962be8a50a795d5f4e70378cf574738ae89314ace8ba29e19eae8479ce368a98478932c424c1fc0f2498a61bc8f39c5286599e30d0d3140cb22c348af604698658aa2ba5f44d8a32f229c30ce311b0aa37abc8ce8ad88b1075e5bd57441cf732c7d15d09ba7e34ca308b19d14b2b653d852443e8a51c41266985c9162363e8a532cc50679462ae6985c83b9a62fcb70d332d0d2f41166286294a19653981039c1467fb3ac49991372dd5d302302be8e08cb5947d37446c2ae4ecbb94b0d353d7d79453c34c5e46998b5f4366be8c319ebbaae56dbd0b78738db56d790bc9b62f269aaeca8c18ab8d29a6bb97d15b34cc895b0b746da55cca594f0c7aae53d6f18954c19eab8db16f2b655cd35e45f45f4698dd694c6abec0862db131233a3745dc6757f1ce6297d6f4314314d30d32549bb2a27e27e6291b2e446d79574ed)
(k 9 16 0xdb2e436c6594a0cb53c26a5287d166619ba30a056d412e452b0a8683485567416f2b6c2a1a584b482ab3aca8528b496129e3aaaf8aabe86550d1795f45e56f30a18653c928a7afa5e5696f46f565057a4a3b439c57d0d2e45287d5d4c514f2ba3a45f8cf0c5aba5bd4113b5749294f5f4b28494cf5d47d6a4282495a92cc1ba3e83e9663a5bd0711d2c08598a79253a5590de8519623a4cf1b6bc97a19e4a8ae84d8af1462c45e42bce911e28c28cb11f5bd023ce720422c6904991e11e348f20d219e4095e0d25181c4cf14611e738fa2fa57473962d498a08133ca78c30793b4a51b410d12a4d4db2e416e5c99e34c0cf494b91a511a26e58aba748a509f16e03d8b726d250a99411a64d8de6785b9da1720ce5f98628253c769b62ae3dce3055069a7a768698afb3aa09252cc34c2dd410b73b42dd252ea30d0d03d8ba8e228c56caf96e678fa5e8918930933b425483838aae6185b82f5410b712eae8de1461b486986097574c48ae96e312be9753b4db0abafa1462ee28d5716e5955d0c31161f428c710a0977574b72f417a519da6785e8868db05b2042be5395b2cc8f04353f584b48be840b2aab95f29e09b6955d2dce731491))))
(br 127
(k 9 16 0xae93f0a913625d4f166c4844c99836af25685491e266598479861662d454996738578b504898632c7108914a2cd350a5a46294a795d2b64fca938c2be2b4548a31751465a9c6678274ad30e196a784d4548bd32c8f09d2e4274b394e0711674d4ad11a35857d5908d1522f55b1594ccb31670ad2666d8498b3b122ce73a9e7b8cf3042745a8609720812cc2dcab08b30cad0b30ad966569360bd24c0ba97a2cc912ec5a85e8b32a4ad0bd2dc59c24c2b261acec098217a52ca333c39c5d8c088f2a4519c67685e8738bd56c6755d15916a5ac56d5d29e658ad8c15845bc17abaab60af27432cb517a3055906749d31c32cb55759715d0bd304cf03e8910e2ba96a33a4e85e8da6385fcbd17532cbb0cb166578b08cb0c75945944a8bd196ac98238c2b2b58469da504ae99ebd82cc6095e25c2666d92309b2b648c9309316215a274b72ccc70bf98e2dc136639ce304bb0bb38c5945fce31666785d9230274bd48c598be94a5a85295e17a2eed196b29e60996af9d20a32f45f89d1960cb2b24e96e2be0e228c26e1c46d2c44689557457cc315d15f30c9d17b29657d330cf15f5644dc3a4bd13aae8ae96eb595e14a14a388950598f25688889ab3a0d27480ed56535674888e24e98e16116157c57d651a96149a8d218911aa785bafa0da634618b357c1864ab4a14f166468b761430c53aca09334ab095f2ce9ab021862d6d28c585ba6631653cc30c35ad7b17d266af8c69da26629eb38274ed2cd35564c10ae8a32f453c56ca7b4a65832d5d1da2fa1464ec32ce75745ac2b6658cf575651f5bd15b0cb53ca51332b62b6b58ad9da1854354f15b2cd812a4dd)
(br 137
(br 115
(k 9 15 0x2b44d4b1564dd3a42ccad11e2742b49a9225e8274c32dc282679720dd2dc599aa2fe23c65c6a9672e6ae8de95d5a411eae8dd0b75a54f2ca179574c48ae83caf21264eafa2f26556517963d573145d46a87c85b9aa3e87c9862eab29950fabe82aaba6285f4c50c5574224d52442dc9ab0209f3144097213332c6a8b32b6ac89a8ae98a2bcac99e5a85e86ea6a2b65a86f5792d25942e44895b2a6ba8ad96a12e19e48aba11e19e366a9aea4d4b497d07d5946d31417a3749b15b12e374c52740de22d5b13356429e3c89d25c2b24e9ba5b98e2b2ac98f1595ec30aacaee2b2ba82b4538b9565732a6585351772ae56cb7045ab655d8709306e89d59d351851613a4b7074b4abea9e15a29e55d7d2d26298219e0c719e36caf1652ba30c8b0ae9724e97a1576541162bc4e92e11e368cf5742baf29bd32a32a6f55b614122de8d288693a575955a41664883eb7a65565314574575bd3026e84f459b022e4c12a427a31eb29791875f42747c87c96acaaae2ae2ae7c87cac218ab4a9e1970e9224225330b938d772d233d5d0bd0bd2e42665e84e9720bd184ad2245a8cf166ac8166acaee5ccb48be95759cb08b49612fa3a426a4e97d59c62a9e608ba8378b76b465d872f6c28b2b4a624c09592f22ee61d752f4282c999516a5d50d27a0bd23c6a9070b92dd5d56cd3)
(k 8 12 0x15714a2ae698a989a97d53c59c4b8b74ccc105698a54834cc30c361c9986d8d313a2a54f3742a66e99e0d23143e88d16e1a6489aa1221592f4c75058f56432d4f0db55caf1592ba5a8a798215b24c57453cc732c53cab8c72bc6086099ecb8998de3755d1822ba0d21b4bd31c5785a8aea9e55c6099606d574cf3145744bc4f85a8ae89d2bc5ad752dc27cc132c31ea095d33d7b04e8be96eab857a66276a08ab9221774ec4f86596e16e6343149f1b6ab85acdd2bd4f0ab2760ee32cb707727c5acaf2d416a2757720e0b74ecdd19eae9a6748594ab0ad16a2b659cab97a918b28bd33c1f421a6255d23c910fa5e4bd32a19e1266e823cbd48c2f4db6045c9521673565d46997a2ce2f4cb4d4e3))
(br 157
(br 115
(k 9 14 0x9d0db0db25e41cc505387d32ac99962cca90b306e93a5b86286293a7486289d2b45cc5cd5d32cbb1731962ccac96a13a04493a4797a0e957cb508f3142ccac95a698274274c52ec2342bebe95d11e628cb2d46143b4db1575f4ae8cb2a42822be5a9660de29c478b5224d318d14f5f4599825c85a82d820cb7354858c28de4d45b98a54c9d2ec54c419560bb314769820c51aa3a45697617a314a90be9da609b60ed3145f4b505a98a6096630a30a3b4b31d230a6286d95959455c608748c553d7d0bb8893a462aba30a0b35ed5917b574565810b35f50d34c910559aa2d206b2ac4198a216ac82dd612b25db061071aaae9595cc57cb315d37416ec19b605a9d23159316e15a449690e93e423cb334caf05c8b76341ba5bb0a59431425cb70af3755d0838dd574ed0af18210754d7904e98aab830e5ccc541c6eaba9a8079315792cac384e8c1356bf8aeae631215262b066d8674c115d37423cbd21a182598b5564c3)
(k 9 17 0x14f2b214e48a1a2759531a574316489793bcf70c115d1232acef1762ccaf0c592211e6098615e182618f73e42bc4d8b58ac936136ae97609b60453ca50fa56413a4d8a9574b71862ccdd03e8a794a16eae85ac548fa314a795e30c599ba0ae89d1e4af3bccb1da0a7afa6142dc374af57426c2ccaf14a5a8a7982659d22fa2fa608a78b5b0e185434be96a1734fd5d0beb0e608ee0b097735458aba112be853d7d30557049855c6f0a9aae4985723c9b13f18221a26c93166538574b0a4611e60986768538768574c529c29d9748c3a43544794e4485e8e915d4fc76823d8b30cbc85dd5d56d570e90a71da488b918530cc13bc234bb8c30ae8568930a3162ae91248c216be98248848844a7e579d228211a769665b8c290d0c1634614bd3e416224ca715d2bc4f8b70c10349592758b18a619ba1ba29e6088f09d12323c6097211e2b2868c290d2f4912f27b9a60913542a4dd09b2f42b2c297d304304658b717a5283dca997a3145c8b096930a694be9821222a46e8488a93142dc658f72e55d0e91f2578de15e1021ee3497a18a2b4634a90f7274b90ae877b0a5e8c52454109d0aeabe5485ac9d0bc98a54aae1f26984795e18a4b85990730457cb2b0e176304b730c55c2750716130411e91854a0e20e6084e8b09824b9862a62f230c5cabac38aea8212230cb73b4db))
(br 167
(k 9 16 0x1d21ce628739aa1c61ee6a82a4cb09d31c354f725c09b39cbd1562dc6585baae69aee0a932c6d8c098e30a69ab61a63bc16720cd339c39ce30549ce638c5054ace6d82ad7716e44459cdb306aea7e0c53bc604ab9d21612fa59d8539c4d4ed1a52ae869821823747b83b455c4f89724c23cbd1966083746108f32cf736c09f2bec09b66385f87b89f2f411e444a926a638be99642ce329421a2b4c106299624cdd06a8bc9965b87c8bd05495a3744d8b962460cb736cf70bb8629462aebc8afa666a9de0d4981374f934c55cb0b065acb3851aae57cdb18a3743bcc71592ba162448f91ba1bac09a60dd274cb3a42ce6e8699560bd1babb93e08f4fc748af94a2e42a4dd1aa6d89f8b497a112bb86a92e2950b38c2665e832699855b064b8b09f2628e30890c53e45e85e93f2b42b4b734c38cc196918a638575672c20e961486ab20ad36c6ccbba1618a2e4ab25c216488b118ab49aa11a2f442cad30426c2a4e3374e72bc1c6b38970768529c65e83c8c137438c374ed1de49b021b638c6e95d32c2b45a45e8c69f2304ef0b4b1a574e30db0d317a315773b459c6295d3745dd7955c1da3755d2d22f2c2a222d2374608868569a630434d67114694c50c6ace16a868ed1853146e86355937a61447982388434614b491e5e8f915d0975a4c50c53742aeb39824e82e45e8ed25d7939cc3)
(br 97
(k 8 14 0x5683488d13a09d55c48caf5758b088b165c87349115d2ea6349d0488489a6c5848912478349821f4bd047982ce8274478b3244434b39a62ce23c38b3a4ea6a56859c9d1b423c8d0cb11e08a5697a071274274ad11a599821071664e84e9825c8478c29825a9ce17a0aeabe21aba8b30ef27cbd216488b938c1e459cc1060b32c68608234e759d852d617b2755d3743744a95d0c134c20e33c9109128c224b39a61a65a81c4ad14e0e24798208934c9d09d2ccbd1070638b9a0eaf982059a6a608a337457c182b3ad667855cc134c34cb724c16e2ba374d362c3059d0bbabab385b9668885689d0ad41c244b316a1671675fc5fc59c2757f2cd9d4d429c598da14e2745997a3025d4bf91e60826c5b88f31c1822746991e5e847a1a0b731c4d4c12cd7739ced)
(k 9 16 0x778929331de698595bd1a66d82b42b53336cc108f0db2ce9988d16616734c718a711e4cc494494d32cc2ccc12f4e70b3071112718c12d4196ae8b511a0da5689509e95d23c38c574ef62cb383e91a11a2dcafa1a4885e895304d503058d07d6f434c5e96ab586a8c296a0b532ca50a515f1b4cf06d17a2d44685e88d254c14942cc5ccc5aea65432e5e9672eec28368951912f434d85182c684e86397a15a60b3a9984f8c70d2922234d508d0d32d4951732ae6749d071a7e1b64b90719e5eaba7489989a8951352947904488a08a7487394e1f49d05b81a4bb39c27c468b73a46993a2f55d0af86355f26a73a66609ba0de738930ba28c5b9a61a6658999251252ba739b60d22bc166999b60e724c2cc8d16e6984d8d316e639d215f216658739a65a83a90b0d31ce469aa0e72744d4739b633ced10d3821a63bd5d0479de31c679da1de30a574e71616547691a18e9a8f20ed5745e8ca95d39c614868bd3541665b90d102699ce3dc354ef0d538c266738d51c65e8be89b8e9574cf059a666d8574cf3b4551752d61f438d252fa2349e85e9da316444b9abad2876833ced31c6982a8599da6da6a4886a84e88a1774f456a4a29c5a8c6ad60ed2346149d0e71b656a6a2662d495304b9)))))))
(br 96
(br 198
(br 165
(k 8 14 0x1650b2aae6d8e71655dd8114f5f455c738eb0eb4456925e0c336c7b836d4f374374d10dd3ac604ed2d2594c31b637436a758e753c374d11da5486e8d11da46b1229e1331da638584979866e9fe3540bf936ac9da6784cd590b0ab2618b09fe2b22b2ab9752c2899ce1593b43fcc305c9861427699e75af60a5172302619b60b0a9e6182cc69186898618a7ac25c9ce1a339ca78599da19e539d61d63b415eb09ba36c584e7181236b29fe1d23ac166689ce2ea9985dd1108d5fc2e2614e758430cc297746c44d573b55957c29c53c929b63dc55cd10b930229eab85a9575c4186aba62564e71572b276a6a0c71da5dc9b8b09ce55cc30619a25c85e86d9d29985086daae14a1465789b3a54f13718b302ab874a9e758a79574c4ef)
(br 167
(k 9 16 0x46c778ad0933a4d316318e76824d2506189f1e4ad1421634dc295571b42dced36c2d2929612ae7382c4468da2aeb88ab942434dd0cdaae15731298963594b0866c6e8ef4c473ad21573bc748738d344c7f8558519de36caf0b6aae75ab22ae1425b8d11de528186538539fe2fc284b718e2c2739ba0ef31c44ce73a427c5e89311a17a39d1317a3e5571de374b091b30c1ce468af96e29ceb0ef1313ac7392a6986e88697a2c642c312b19364dc388ab8e726e58d352b465c4d9351de2dc95026c858f923cd3aae11e5b8b19614dc26cc7294db6046116b1d226a5b4a10c32623fd650db47c1d63bc3bc7596e4dc162699eeb087f86d9de18b3546d98621a4c4d35ad3b02846898677869ca324644cc99b617e27c6e8c98dd2dceb0eb18642c6d8b704f89896e29ceb1310dd22cc3184254b934d575bc5941deb28dd60437423e5b9b6b486ea620e76d46d4868a51a2b48698e71b65ac39d714c415e30c4a9b61b6698869d63024c4dd13139d6555c0d355ced1d61ee58c23d5707baaeb39b60db55cdd16339d6d1712ca2cab481b4db1713b581494a906da623021862e4d50e91fe30d650e939d7f02dcdb3a436c899cec985b4778869da3746aa7613b36c778dd2bc2bce91131866045c9ce1862bd650e747d6115f1fe3a47ba3613708f1da529131d226cdb0db42c11e26cdb30c36cef55c97)
(br 169
(k 8 15 0x26a5da22999cec282ed67344b7ab24f44dc5bd3d5c455cb1ac230a4d4b093d6041dec28aca6a26eb893d5dc18158d350a116339d335b434caf8baa6a1333bc5bc674ed2ea33a33a76aae9a830283a6673ab22de1da152738e22cc2cc778e74cc2ae768999ceb1ada618c089e89eb02c4830d373bc5bd5f0b516f494b1ada2ae21a23cb18b35b46755916d176baa6a7583453d17516f2da176ba9da9a826ad1ada73a262da2a4b08618619112c268ad22b25d8688ed64c1b6d18ed604284ac850b02302b0864da319d3b450ada1b6344b48b92b2186c086dada2da7691e0a53445b4ed435570f71656c42dad39772ae769875bd3b)
(br 171
(k 9 15 0xb90ceaea758738db4c42e41da5c9b62a4cf0712f4778d105e9da6d8569f22c60bd2a47112e739861da2f423c4991a39c6d85c98675ada1b52da08930d9d3b41ee6d85d8b398676ad6ac8c0963054ac644cd10c31d65a85b44eabec58c4a6261861ac6312c08a70eb2be30cb568c312988f49c95b4d2b0e2c60db66c12ac086d94abe9d692a7a30e1deb58345591b6578738769b61daac8549a65c85496d1231ce33ca716a10d11eb69593b4434478768b9ae211e3690d0cf1a64aa4a2da59476b4621a2e46996ac09d69f80b726a2d58133cac8c09b6758b58ef1d60b91a736ceb1bac09861da5ac2a4c30c33026dac60ed36c61a269b8548c304e9861868999336c1861d96f34444c579aa0d130c6a8e70bb36c2ec51b2616e14e73a26c587386e98630208930ced0498e2b286196d5acdb28439c58461c30d6b62cb69a630e758698ef1866a85e8cb89718b5bc5d9862ca5b58716d5acdb1590d1674b09da4785d8db1a630e7586d9da8682d6619a61ba75861cd339c1c468d6314a5acdb4c53b)
(k 9 14 0xb68619252a45b5a50688c35b492ad22ec30c3bd3b0a122229c839d6b78758698c09d6b6833ceb29426cc08c096d2cc7582e9b62ecff069c970a962436c998ed0ed495815b45d97502d56d58d712e457c15e528739727f86e8b29d63b5811811d625d6d1810b89ce769890ff344b5ac61ee11a4bc2e4e73b40692e4d16c412e28c2e4bb345a30d11ce458528ed1ce3546994e1aa3443445b9b6b5a76b0a7e13f1765ec62c4dd3b5bc8f9de2767b89d9ce2fe58439c4693b1850b3344b91611765b460d9d3ad3f0c32c2b78bb8c30c33bd3716f4d4ed0ef16f34c6e8224b736c2de779aa0db2e46aa765dc5297617657836d631767fb3a584748bbb165b4b390b64d3f0e91ba988618d14d41ba2ea7684d4c35bd9d02eeb79867785b9bac59670b721674a6eb5818e74b2631e3550723616e5ecafa221ce2ce6d8bd96b3bc1126d8d33a46104689b14a2ee578ff26ec286990b1115ed8b17b1a6b39352ec42d6f4cd59)))))
(br 180
(k 9 16 0x26c2954f0d14ec9982753b29e2ae5853d2966189d8d28d2afa56d3114f5b412e2ca5498e9f868899a622ee59d8152c694b59652daac9ba0b74ec1aa5b93136c2d66d86da624d8a78c394f5b455d310569b63555914f52caf036d812622ceb6a9e19b36d590d1266a59fe16d25c548388ad14f26c5b4ba9a2308a7a4a529ee13d15e15f23ca58b78bb97613a30a5ea9661a4a5ac30d3356414a62a9e16b16d41c5b9860d530ca718a04e92e62a9e08d15ade85bdbd5b42fade94a68a7615917552c36c6aa7a6186ab0e2da1b6a58cb4cc2fa5e9ad53d313bc2b45b49985ea9e4b899a9614b14e9897629629630a5b5594cc9d8858b329c6f4c096d61c2cc2b4bb49418a5585b455ac638899916a795e27624aa793102becea9692ab205494b58cac95a1221ecac97a2f66eaca15f24c2c6c093136c5b9594f43464b9530d2aae548b3a9eb6815aaca9615a9896d5d4c30aba7a186a584789d55d3d1a254c6f461a96d18a594e18629d872661575f4b6a9e266aca262625b4548314ab0db5b4598a91769f8a7ab22c29d84cc68952181585851851a2628a7aca2623157552cff39c2c255ca99ba2740d2a0e9896d57c29d530b1a7a2f44c4dd13a5d5570ba93a1312546f49d15f2cd3d17a435b10dd04ab029e95361cc304a9654c4c288d0a92ae5e8a5852d57704c293a1b6302b0a1a152b6a9e3020cb564b18b34f45b436c5b8c09ce9eab618109b2a53d17a27eb686797743462aae54c5b54f0324ef19d2348f0e72cc6f4c517a4354b494eb)
(br 186
(k 9 15 0x62c36d6322621a3361865db161dab1814a2f4eb4942f59d60418468ccf1d634630cb90ed1770b566cc3172b78738508b517a6192eb68c08e70b197a6182ecd361c2f56b4c5350ad0ed7343b44bada16b36c738479d608930ced67426a5acdb1773a43a46d81725d96f30d6b0c31aa9985e9a27782227784bb2e61819ece9865dd353b42b50b4dd5905ca6a0869b6618af9dac089ab260b93b56f0c098618617a69a6642c17761427476b3a12e2ece730d355643b4c4b46c09da3464b8ef05a92e739861ee3bc64c619ce99826625cc33b4779361b63bca55b430cc48674769762f4868674ed21ac083b45ab02b6a6a75817a25c434284db604ed1c90bd14e2d58139c5bceb4d43acbb44d530b7077b0aac89d15a1da1aa39c971a2b690d03bc27d33675592da57825cc70ed33c6884e8b697a6d8314688db25c5d9ce7f83bc698e729c6743bc31cdb1ce5e830ada99825c7bada5a90d4c42da5a85da4a18a1a35b469961604ed3ad3f0ff22626a4344d4ad09d3bcc30988989ce262779865e821a9a9865a857d81073b020c327c56c2cd771a76155f565cd0c31d69a9da0cb1869a95f09d21a2d4769d618a1969a95f3fc1ce9aa2618e33c6a8c31ee0af9864d4bd0b52b4e70619ce186758ef29d3168c0ef2b44d4b907793e5eab20db15a1ce5eab219e57c57c37a44a6a5ed593b4c3036c739669a854c619772741bc4f97a7786d98a13536c61a1a75a4a0b944c15a738e90628ad39c3127497aaf857c7397a77a621960e6ae2664c28bd39c614ed57c15a5787397a0bd142cb8cb9ce619de05c9cec298b4d5594cd4b)
(br 90
(k 8 13 0x2262ae9a95915727eb684993b0c344426c61aae6982e4cf14e23c24c5ba2241cd31071dc2dca113c0e2538e22fc53855d31254d311e284610a152c1c43589514b2cc26c8f324494a787b85eaae4348315741caf996758ac8ac97d34c34c5c8699362bc63a7a13d34c3fcc715e3ad6514f09b2bea58758b915e9e93332ce91651651f25685e97d2542b25ea4a17a17aac8ed61452c76ae24d41662a855cc34c430d130952e452caf4f454c25d0706592eab9255b4e7)
(br 210
(k 9 16 0x13d3ad571ce09f55cb08ff374594778d31b613f3fcac9bab584a85844a9d62ca74a1a3821ce3bc6992ae69b5594c29352f41d6368e721ab681dc7b96b16e698699d22c27391a0fe11a21a5492616e11a5483fc8d12a4991613e3a8988a91421b43494e12a1d4acb9a2ca21ab088fada309baa78ab95911a5b423cbd14b3e40da9e8bd0bd58cac8ab93d11aa594f14f5b4e71571610a9045aca4a87048f1b5572b29e855d3b29eb68152aba7a5b4ac97a296869d60d221626c6d2b229e0e722c4faae5ac8d08d2ae4f4ac8b0a963883888d2d65847514f2ae29eac8b09595949e92a6e98618b4f4508d30b09860da4f9b63a42b22e4578c34f4e7077a960e75653509f9d627e73ada0c339c748cd983135196bb9d69e91a0cf1711614d48d3ac6da1a0a59660d2509d616627a52c4a9d217b3ac33c738db1a4a156439c9113f5b4bd4941b913f7757b13f69c6b54f6144fc9d94b11a8689d85ecb58bbac69fb0a2faa7869d852c212223450a4a17aaba96ac8ab93f29eb884692f1ce53c6649784797a27686aae11a294488b90e71a4585ad075b1e57cc18b927c33d2f4fd6d0675a7564b58acaae0db494aba9e08d1cea7846aae2e5614d40e711ad382dda75bc46c2cd1124a5857b06d17a4fab20cf1b64d81423a952234869d61d62849116125e9d8a508d21a5cab62c21a739cbbac6a587585cae61d636d630c49b6898498c49b686826ca91226981c46494213e3248f30d574f4ed)
(br 222
(k 9 19 0x3756733a21a16b4d5851da5f54f2b654c1dab783898f4ecdd8c93b4e686182e4ed4d5870619de27676ad618642c73a4aab8b7a662d654cc3925266b38b581b6724ed4d5570e74cc9293b58c1115bc1b676aae9d93356c55c2f48f8eb15739c624ed7040daab91b28431c3746daae868abace1da1526d8e74954f5b40ce986aba6a3b4c2a960c33ac2da2465ade555d3b13b54c36c7c8704ad2f4da836ca91de1675acbd6147346d0a91a6468859ba5b54f0eb29e9281f261836ca953cad0549d629ec48a79de5e8a79baa5aca1ce2a66e83bd6f29658c23439ca904691e4c4ef1ba0db23c6d55cc31770a930c648779570ceadec4aa61d6b8850854aae2cd6d2ce0e961cd7ac60a90a91363688d3ac2a8759222942aec4a2631e58c1bcdb18e5cab61d622630c6daae58d4b3b40c73b430cdb58c336ab94b0a917755cad94a75a4a9e8b598507057d53c52d857342845699d1ba33a5adcd26a9982f69db0a192a78c28ef52c5c4c284d9d20ef1b5af4f46159d19b09eade83861aae9a9da1351a426a9e94a17a142778e91b466cbb94f17a1de30d4b0bd1429a82446d142739da2163bcad49559)
(br 234
(k 8 13 0x1ce30cac8e904948d39c74b3a5f442caf9351615f4dd0b29d23750d19d3b42cc37461b0e0dd136898599862e4ed07491a92a7a10d33ab0854dad2b486ac26753504d4ad58499afa26a29ebeab208d6b436a15ae0a9ebe857cc4a9e23461a1a1d66b52559434e234bb95f08d276bd94f61455d353b439c184951ba1373ac7394e1ce0b29ceab9863a5b10ab95243455d350d3234649da1ce1ce4a85489523474a4a9e87a0daafa0e9222c29cd3b55914f494565350eb10d30c2be869ad074946bea9e495611530c30a73ad870eb0ff37473a9e17a3ad255942c661844d5b135564ab9da58439d2506189a9da47869a4a758e94f46d)
(k 9 17 0x11a2625e816721aa794ab683bcbd2542944aa7a6d86d9f22da2da92830d3d0b1986b297d2540e26197a7382bc34d0d594ce812a7fa1a9293d3a44cc59d4f14b30c1fe30d610e2ae2a7812a74a6623ea7ab2c284354f15329e54ada4f4dd0a994b4d4b082f55b276564b1a7a768a99610d3ada346b29861b6b58565850db1ba39d6d2ca6b43829aafaa782da778dd1ce6183ac7394e0e096741d3d2da584c361c5b4aca661922da434db1612da4c4dd1de2c2748e753c6107fa7e2d65b4bd0ef1cea78a79852b26e86d8dd1d2be90d0c306394b1cea79b6b28779874f5cd1b52c61ceac8b19597341ba3bc4691f136ac94b0e09522957161441c9ea6a30a234868614869229aac25f4ed05e9b63b4598768eb28423c598618eb52ce70e70cf1ce36cc31feb38a59611da5b50d13d3a5250564ed35a9a8a58c495f216a793b26210b73571067ac29aafa2a639c23d57027cc355d871b5665576d4ac9dd142dd8dab1e14b6d4b30e9b12e68c90eb0c72449db5a768ad9570bd9236d4e0ab292a7a29e13636cef19e15329c19e63c97a4a29d573ac63859cff0549d6538c73744ccab9ceb6839c7594e0e0aae1dee6a7a5644dd4b30c434b68ef1ba1a6d68e753c39c7f81c4e730c34ceb495658146d))))))))
(br 90
(br 174
(br 117
(k 8 14 0x2ae0c0abe38a221225b99e11e2f223c4da22222518319812dcd309b1571a62ea658b10c38fa1968395210288af21361a630d1b0cf2dc8391162c5b41c41249b1f41f41f4cb2dc26c1ecb7244a12f439c39c8f09a9ce049902284e71625baae19e51867867a928d85e4a093f39c5b93b41c5d4e712e2e84093a1723a88d1422c43882e9520595711248113b1ce548b11f4cb3142764442555927c0955dc6330212a5896e13e4ec9313b13d2825b82de55cb71574ecb12be45856cba96e5e99616e629d22ae15731441c2bc459963e8a4a36388594ab98a5242926299620e5e45e9571965247d157292b6832d6d6057509b18a03e98a3b8af59426cbd14f32c2e4ac8bb98a5b4c58a5af2aba4a05b8fa4583e9525e460458c919531263e83eaf24d83e89513e5ca220d34ec25d5f09b0b99831dc1464a8f6bb82a8952c4b716513b2c4a992612626c1c55f09534c9f3a4c9)
(k 9 17 0x61aae0838e228cc316e20e604a48b744ccf09e9862ee2462fcc334d110cb2b26040950e2ac82dc95224839a612e6595e0b72b269883b020ab16e4b996898504b72a6055a264b95b32c7d0224af13d30a30a23488a7e9d9a625c8392212620e698469965c9d205e9364ec25c25c4f4bd1264d85b84dabe9f98e09331cc517e16e224cb3a4688cf3fc0459969d865ada5b84b88d19eac858c3108b34c4f9727b88985c85c996244e90b935488831cab17613a2e4cda966545caea30ccb2ae1a28880b95d43532c42c65a4a352564489d20b932d112242c6898af1720b72ac4b8af564d55dc05e5132dd8955c12226cc718a226698b93a42f268a221729285c9133555b05585b8b934c17f244b7314e90ce1ec13669aae16e15e69a220d32e4579aa9f889865818aa59965c85e986ba86aaae17230d25069ac630d1133c312628cb1aa2da61832c4d8932e411e7691130d631351755f45b8a09771495f454d351dac48629d22be5dc2753b27a6aa26839ce29e19ebb98118132c152659251aa738bb8225772462364b99617746d5715930232c48d571ce928ac9571232b25b4bd354c309724633c52457cbb99e8d8ad891996ab8679462d619eac9231ce6a8af8d33a5130bd1ce24a658246a5996ba8a315f3a4ff0d11120e22b267a360ac99e929460e72ae2ca55ccf564498ab8aba9e919aa08f1aa918890d525ccb027d594fc2b242cd525ce92bce3))
(br 192
(k 9 16 0xbe90709aa0eba9570ad1636242dac797d0ad30c4d4b955c2b45c96d5d4cb1071075d45b8564cf4944f44c4838e22c622630d576249297516d27a5d4308710b707f4d4ac8fa494a132cbd1652924f42ea38ada24c1f4548baada2c65d50d32c22c498ab9861265c95a1862c6af8a9861a16ba89e9521921425183fd3f2ea38ada0a568c1cc27a2a9fe2ea6185d48f2947111314b2ae2aeb1a621162a4a517556d8932c2942c65498618613d1c48591e48a4a5e9c605d4b71727caae13f2a62e8388912f456a0e4948885c9c6698c4867aea4bc0911421c4b708b1222dc50a4a6781c4b734c24c26ca941cbd1891575b455c9784bc716c40f755cb1b4653d892f40bd63d6d26a17a0714d50d52d7516317528446a4a658979751312ea0e23e97a4f44bc2b64daae19b52441d535d56d03897a2fabab626485d4cb17d14f5949a8478b91662a64d859b0e9e9921592f42cc910bd4f45c9a6889d60c338c2da9189127e14e254eb34c3ac254c333c38c3acc913d16e678618eb0cf285494bc2daba8a996333c5f85c9ce0ba99e55d351b13129e864a926186198e83826cb90758b74f4cf0c31593ac2f42cc47a7a489a6889da17a1ce41c7539d630ab2cc27ca1624284284bd13e3685d55b1312fa4f54903d9ceac96e0b1a620f659936af89891317a4343fd3d6f40c25ea621b49b0b315eaf8e26385785e8be8ad9574f47d2dc5f55f3ac27cbf04d95f0a7abeb1aca2c6a48a495f5d43e42623e47d14a17a38936be8afa1a0ab29211a57af69e82c65ad750a52c6c2a92292ad82f54955c22c5245eac62c657a7a2c62bd4f2dccb0598ba97a65a1612e27c22c5e99621a4f48d04b8914c427ab89722bd0b09131ce300ee5cad6ac9330c2a7e5954f1571ce5942aeacafa9d82e2a7b1a5d4bea621133b43b49515a2443b48d5241663ac49922122ac8ab93606d564af09109f0daaba621220ea4988d2e53d34ce9)
(br 165
(k 8 17 0x56cc7177246658498ab17a1fe564d10b9262564cb0bd30ce709281c5b132cbd3ac30c274c917d10d1dcbf996136569114c4758cb0e2be87f95a2fa32c568f23e892847a222625692221a5c9ce06195a7399e1fe68832c56a627c84c59917d244e931431c5f48699624415b25e5e97d4c4528ad9715643925eb521263444bc8d97a13e748618bd32c7f38c7c8b19a915b2f2ac8658888e968c26c205b11225e8d195a2fe5e50d4c43fcc30d2ab258c989727384bd311d20cb5f4c51a3434eb57c3144c51105fda34c45fcc32b21b12f25e9d61ce5c87f9ee03ca1a739f26585e97d3244942f4cb15a678599110ff172659a20fa43430c1fc5599628cbd0c3172569c69a89a833c9a8c3734bcab2314ed)
(br 183
(k 6 10 0xe9292678cb1a689865a6214917a55c8899e618989f21727b8ff0a498a4d4b685997a17a186a482da9197355d3532c18a3893501f54931455cb89592f29a9961960c6508a70a128c9196e678a98cf222282658bd34ceb)
(br 93
(k 7 14 0x31469a1a38c624e90ad5f4354bd24455c86821a489a642c9a8af9daac9720cb15aaba1a628c70cb2f4e719215a2f4d34c4769361c60ad21a2f53139cc305b99657c504ac9493b40569d2918ee32cd30d319671a261da2ca2dc6a498abe9f8748e7564ff1071961852b2a496e4d42b62b628d2f5245953f31419e9f89b0b7062b2abe8ed5241f49290d4d55709b0c9315531350c5504bc93157ceb)
(br 75
(k 9 17 0x629ce32c74a625dc25e39d5b2ee758568759792f46a4ed0ed655632da0ca9ce988739fe5b53f02b4b718a35a7856d1fe3b41da62b32b1a8219638c73886b2a5b49a8a4af2ac8628b913516d26a5c92226aacaa6292524bc9a91f452959157292738fa3a4acb9a5e8acafa1a20cf39c7597ab684d5572b6868869353b432a5247d3522e498b621aa0aa294b69da1923547d1a932a5649d1491953157d131435990e71a20c52bea09494bc3450739c718fa444748d50bd2aebe8b69da25e3a455cd5434916942aea495319556444c98ab61494c45e5590d55b4610a4ada564619da2be5b476a8218a3b454cc71aa15768ca49863441532ae7398a2b2688d56543b46a95f5049109a9c63ac54cab8cb186738d5075a9216e4d5593b44d4654b6a924c579030d495b47f85256d2b67589f9492b698b461daa0b322a657c2aea4a26292ca8769722827f826a86aae504a4a62d8b6e10739c3ac4c42f4c30649b95b421ad1b2219ec59d61724c4e355d352b60cb4d5590eb4dc1862da7599613a2da4bc5b91115a32abe9ce6283acbd15a1773ad6d33c32a899a238c314ed5242926d49887c95a3b462ac60d10bd1f2b18a139c6a817a658c558ceb1633b56d075a3635553505c9)
(k 8 13 0xcb32432ce913f34438cd30ab9c66a8f90a4ada292be8aba1a2be5e9d627e50458d492da564e70b71d21c4889da2da17a434e48e232a292b695926240862827d57324324e30ff344324e91f41d65e8e313f4347694224839ae88e31f43a4beab243427eac8c33b4529310989c6504a4ada308768e91ce1da3456d0a49a64e89fa1a0d12dc38d252f43b5111312826a92210d39c5dc718cb4cc9a82f46d4e72daa08888acbc21dacca7eb18989371fead8244718368e334d3115939c39c658a31a638d130ac9ce3447cada2b6758899daa48b58caac61795256d0b597a5b438c6aac69888987188685ea9273a62ad831c659d2216688578e934c5b4d510d39c31c679daac8c20699ce7590b0eb4d419275ada0b939d5954d93)))))))
(br 84
(br 180
(br 110
(k 8 12 0x4ec75a0e2da1535b4eb16d53c5ad3155c5b4caa5e2620d11a4a7a2617a32c979fe1577b4a79bd16b4c453cabada3442ae98b2a5795a11b574931462dcff15a2ba8394b15d2ae898ab96b2964cd312a604d9463266891355c55d6b16d2d661d5b068a0e4bd530c516e192655070ff5ad5d4ed9d05b51b3fc6f468d6d4ec8dada56cab95301f4d155d3b262c389d95365428c57a7646c658b73ac6ed810eb5b48989f9feae832c55cb19ee9d9535ac36c3d844c7d2362c69896e18b46ca31632b4574c28c52da4c4cb53d89)
(br 100
(k 8 10 0x15aa796d1fe1965283891112514b444979fe0cb4349e8ad44d5d23649488888ada0da56986718719a611118132a5796d1112954f15e888b709b2a6ab8ab9860c326d070cb2953b16d2d60a72f51115741d313bc12f2f56d255810faae8e22ae54c7d2da3e95341d3f0fa54d1b5759d0be95d55cb6a9e17a07d2762559d574b6a22038d575b47d09d18aae83ea7a6184bcb719d2ca4f55d19527a25e4f43569faeeb6aae54c5b54f07711e2954b494eb)
(k 9 14 0x55c46d891131fe4ed9d24a09d6744fca794b6f4ad14b5f4ae9b60c31574ec989de6985b4db19e14b43453ca09775b4ae86193a658ae8b6a7e2ee4ea3614b28265a5e18609b37a4e9262c5073ac31e5e4ad04b95aca89db3a0ad4ed7d2ba0c36f465ada04ea82868988bcb7a186ca95a15abe8ce8cab12b6858829c4e9262ad8923d2f04eca093f5b59d0ab9536f45b59d2b45e57d16d0db6755d41c30cbe8bea9e674b6a227382dd332c6568839574c42a67b9312956520e55d653dca9841cf75053b0af30e618312a795a296659fe6d826255cc314115730d3b125196a79de69823cb6a4a13e8d91109e98e46cc3aba4354f17712f236639115b4c314f16d44453d250c358ca50b114f444658a5a5e7f8618388ad31c5b415e56b1aab82a9962fa53d114c4e301066d89d93134d571fe06f55cc32b429eab8d32dc4eca78b19861861369da5e3fccb0b6a824ec14158c832a6282699362bc136338971892ba55ca98de61a0e738b68ab8a592f32c32ca0a0e388c08db282928929362c68391b16e6da3638c26ca316e4445399e37a2828d8a59073dcb19963e83483e92f13f46c658a989daba83b7a24a528ae8b1946282658839411775749292f1c56d3143146985396e14b494cb4341c431a388c4ac6838634712dc0cf634714bc1a6a096329e2e86194f445313acbd0c304f8cf2b43e88f2bc24a21a388a355c6394a13d2943e8ad32a658b6a221b606d8fa234cb3fc53ca51074ec36c504af2ae4ed6d3dc4440cb30d5705795d0b75b47d14a88857857986838634c318d27c5b95a9d855d7917d444628c695aa79de18636c0b11f42448d6f4ca96e16308d634ad5b444c568ba22652ca781f49b4eccb0b68b686747d4f5132dc18aad94b3fc14144c61b7a5686846f0ceada5b8b1afa9da5e0568b1b12b695d5049f87b456846b1ab697d0af5753b41c2b43fc7d29e5b51139cd1)))
(br 136
(k 8 12 0xb89a10ba2ce0b67782e9ce5c853ce72ac5b8cf0ff36c5b062d896f4ca96d58c0b6449c63e8c38ff0af236a78ad8cf58c3129d8bb9867789d9a627a624382f29bd07f6c47957d1f460450ada13b1f4a994b27ece9d65e82558109b18637aa78fa1991a69dada12e30c332368fa71822d8109716e26a65dbd0b8b7a9e84d5bd79432c332508cb6f46f49b704664c08da3e837a4d8fa5dc1f5355b4eb3244fc2842dcb398623d3d0d31221736742dd852ee618c097213658cd14ec17230d8553c53c3453b16330d6d05e8519722dc2dc8f17e26cdb050b7a2e4c099e11e6996d3aced)
(br 146
(k 7 12 0x1367f97a0479fe1653fc7d0ff24433c1f57730cbd38c0af59448d8153cef0c08fa2ae604f72e414d8b14229c33ce30a11366d8c49963e8a98518cb52cb6af218614b26a2a69b97728ccf05e5650bd1f5bd1355b4db0b1a966598a1796c42eebcaae31217d52c7d26a5dd810b8aae629721650b294b5e5bd17928462cbbb3a5b47d324eb)
(br 141
(k 8 13 0x9727e226678bb8cf38c324629d60a094b3b5131fe13f3fcd09ba1922dc1f4324ed4fca084fc7d2825e84998a374eb05e8cf09faee54cc93ac688759b619e7182f4eb0c52f276a262eb3a3023fc3fcf70cf07d30ce31733024f4eb0cf0bd0cf17a76a260bd33cff0b8a7e296899ba19e2a65dc4d97a2c41f4c90b13145dcdd3ad9d1c41b6658bb8cf2c65e81269f8cb2ca7f85199e2f4c09fe302498db52c6048989b15e2dd4f37436c3fccf14b29e6e9ee1961c633a658679772846e97a26c374b11572e42ca9f8a0926629d613d694bc8244b6b3a274b197a2c653d1f08996d6ec33c75a7a375813b589)
(k 9 15 0x36d3b0cbb126e83dc624bb95e6e8b68dd22438ccf6744ec2bc619136746789d9ba08b3320bad08af064b32af8738cf27662b3a7583753b06753b2c466d232ee27c3dccf3ac37513075b7a618e21231f54f0db4ec89b7a216c083eb2a2f233c75ada0ba06a5e9721622f426a759ce2da678db1de6285fc6549d3acb694f2266eb120ed36c4ec619de2ee738cf0b68bd1773b4713ac5dc3e99257ceb1ce36c25c2bd3b3445dccf0769d661b3a0e72bc126ce9d66e8374698b126e7583886e97a5791318629e4ec899a20d297a2d9790eb4dc4e97229e34c488b698626e899dac496eab8192778898688c94ec58c9fb027683249f9da26a5dcc53ac17305eb0eb69da619810619b637454c4d8c3986604ed4ec5b46f49f9da2764fd81057b16284dd0dd1794d4c53adc51c43b4738659221f45e8c51366d86187d3446ea762761066e95e0bf1ba6d85e96e30c13a5e9961862a630c7d3242846e9da1865dc6853b2a6629d60bd16e32c4e89d98a7386d9a116e6e85ac5bb0e6644e9da8986d8ed19216e32a4986497a17a3144e83e9926d8629967586d8bd1d64885b8bb1ce0e72ac4987393e33cc508b13a7584e8659165e8c39a2898bace89d8bc80de3e9a29d9de276504bd26a26abd85e99689834c5d2f25c89d0b3a824fc30c6da76b19ce0a093f58c4d51302eb329d9ce6285e4b19862da1cebf99944ced16313539c16326c7b0bb19657a766e824c5d01f4a12f4618b909d17213a628f726c2e58d18713a3153536c314d309d9632824f4bd32c126ab96d13727ece9810db05e9b6a98fa06d8fa24d9d1423153b374eb62507)))))
(br 174
(br 72
(br 117
(k 8 12 0x10766c2dd8119e11eb085ba220ef1f46788d0cf13a4f81f58919e5b8af84a96e234b10db1622dcd33a44444d91b09741c5b836c5dd1123641c9b11123671b3a2220f60e213a4da0e06f41c4b94646cdb08d09b1c457d110bbada928a333c57c6d9411ce26cb72842e44d8888a34fc8d91126c48c3d96e1363e99e0b71368d84da0e16e9281ecb7444a10cf0ce28ce309f06728c838b734d8b2f412eb185e8db1c41861654dccf28c73a4a0a59ce595251624784dcc30b29b65e8ab9da39c3126d9614ec39c274db4d41b6a993b0e249a0e15f5245257307341c11a2c4cf186ab846a4a1da36d6104eaae2c61864e9835842749f983494e72dc2ae368a985c8a31bcb29b62dc19e3696216533c8d3a4c5)
(k 9 17 0x8b41c4e91b2f43bd1117227e33ce90b935420e77825c4fce90b741ce73144dc4e8bd18ace861a6a18ab098941c51876a22051a7e629d26d809d3a4e72dcaf8c50a742c13a1e4b736cd54ec46c36c688c541c36c629d22be71a2618a0d12dced04b9373144e8b719e749fe0b19720951166aab228c1594dc7d0c55251333c5b9aa4b889a0e628629621262ec8589f907314e909f04cc952dcd52e44946a97a1612ac2f5251aa1aa859a213541cc31071132b2749110a5ab26a99e73811e5b9a21594fc2dc67972748ab97a6d81f461a2211e6283d89713b1771c5072c217a929a23a407b12e48d4b27a2ee9b91f5642dc48c0fa91aee558c199324c6d8444b59235dcc34ec48c4b84dd772d26158b09728460c998933a54f354ef0678b68338fa888a30bbb124797a1de53cb690b14b10b25c6b06b33c36c21646a46288a58b0a9e29ebbb122ee55c25cef11a4dc9f3546246a96217e159354cf3a40fa6a8e90d5234b938caf0b7030cbd1729291139c15e3bc8597a2c45c9c614f24a738db31431430c7107398ab085e85ca3e3150709e972889da2b227a26652c2462f6839869e8cea6eac850a9e779131b66a833c838ff2dc2acef13609714633c524518da274ff31424c27c4e9360a31f44e96e314b90a4ab618a8389b83798a6787109719e4da267498e1653542c4af1112e423c355672225e82f4b70891594fc4fcdb0b927e5b8cf354344578174bd2e4564d51132c662a0e444e710711124a22220e478a7a4ac5861a3e5e82553b0b698613b62cc2ab2478aca3e6a89f89d89313b48cd520e629de058a7e3154f2c608104aac65b8db046ab258cab4fc11a9e99e5c8518679624cd13039c5b9621ce628b956c2225ac5b96208d1bcc50588de11ac09729fa76748628c313a1364ed1113b3a4344b73b4d3))
(br 172
(k 8 16 0x5096e6a86985b883b2e31c4b9424bb3a308e2234184951e45e95e3821072bc71123284448bd0478a3224d330cef0ff0af41c6d8cb0af09541cd50674612bd9913f34ce90d30950fa29c5095e0839d2578659fe1d21249b07fa4ab497a2ea1a52252530ce71790d28920c265942196749693ac1d6508e93b415e186ba8578d3494ef1850cdaae32d25142125196196619de0de26cb704924a32d35674eb0eb3b447c9d8758af0c42ee0f65b89f8ab92e858d320e27caf05b8cb5dcff09f19d5dc6cd533ad993a46743bc1bd664b4b3a3e83687d3a4af354c90389992d2ce86182ed35675070468790e25a59d2dc0e2284af1866a86387f8eb6640d52dc7d0de5788985b95e26cbb3a42dc26c354b72bc10226ceb15e5d8759a619723e62cce89d93d1c45096e61a226e81573ac73a4a174749110c4b9)
(br 92
(k 8 13 0x3f8fa6481f4ef36c7383f9d20e732c518b71d26981dc3f8ba6282e92518a224950cb29e1b67b8928c50c5614e70c924a32c5ccab88f39cab86da6e928bdac2628bca227585d82dcdb4fc315070b7196324629d60de41c7584a96e698738c513f2dc69837a76c29d2188638758db0c4ed09a8434eb32c5ac9a90d0fa6245b9b610739c2c28386856155c2dc6494646c658ab8e7494eb3143145849291123c2464eceb1ee518919962dcd30c5c9039c8f1461ce658b096e62841cef0839ce629b63b479)
(br 202
(k 9 16 0x2dc0cb0931612dc7925c4ed071aa6283e942738314614a103c848c791f4af4ecd53bc07d39c695612dc2c23e87394e6591b142758698b98e70bb25cc5099aee41caf0778bf2bd3b0478de7f86d9d6748ed01f4af3543a40e65b9d6658d31865883a4d304454f3bc25ce92bc2c43a46d95326c22ccb18a7583d820e629d61d6658aa354769861963ac1543a4eb2dc3acc53fc09ab62284492c23926c4e09350a49c13bd99444eb04f46c59d3bcaf3544ccad9071d67487593b2c2355691f4c90b0a0e5853b2ae284b713513b6749e9961ce4ec1a485ac2674e91aa19d4d51107f9621d634b1233a445a106990b31235e9aac226a888859890d22853d189075ac29ab3a7046105099613d2a6758bb8b59fea49133a41d27f8758ff6243acd326a888d56640e2ce85247d44409234b1222630cd572467432d611a90c53544d5611611c47d0c31fe13b29e9a87126c69a223c855c839112c215ec4a7654c36c9d8d50932765b87595e3fd3f5a4dd)
(k 9 14 0x4ec7b8b08cb20e738ba8cc979444889129da92bb96e2ee4d84d91ece8a118a0ceaee5d42dc8b0bb99f6749f324cb19d2c4eb0ce9350648c2d2ac2624cc8f0989135665113740b11115dcb08db4ec4fc91a9e374af2266a834cbd1ba362748ed073a9e3146a8bb826c62b62379d20deb195e22224a5e8ef0e73145dcd51da618284db1962c4124b49113741026598a1b1124e93ac39c6c4e9075996196494e709b18a6d865ad25e8ed0c71965ac3151b1d26e9fe0b72b6658758494b70929492dc8139c20e3adb13327498a11e32c4f4bc8bcad2524276cd862b0654c12577674eb060d3b2bc4cd7713b58c664ff19d3ace93240b8b62111625772bc2bd790af5a54f06c4af332222bc861ad27785798a9d873a266a8705c90898c567444535664445491996246746a9115a4dd1f5bd08d89aa0e6e8e90c499d41c7497a1866a8748619d641cc519d08388f39c6e98a1866a8ed1e43146a865ad6061afe65aea1753aca30db1ba1ba4d8d51a63151b1611132766285086d98a758758c32f4374ed1aa8387f8eb495c913f06da266a8ff1861a6758224db0db18e7486592534c3a4eb0c3354bd0c71a6768505130db1ce7598ad882ed130588e92ec3a4bd19d324659d60c91143244d8c51bcaf0eb30c354898589d21d2578578cb1aa19283a76074925314810bba763a49289d996648b13ad9906597a18a32ce71122c44ec46c30d0724a28c659d664839d130af2f417a6d9d615e54cc90eb17a0de64a76748578c3354324759dad88aa18e0da1964b89da0e3bcc50ff36c1615fca08710bb16e659531d2629d616124a153126ce8cb124eb08908967424ca13a4c904ed352bc758c3054d9d30c490d2ac2518674791c4c4818a75b32749ba1630b7374af0af53cd51f5a9)))))
(k 9 16 0xa789298a1073158514f3547c8d68a53bc49453c39ccea4a29ebe98a2c433a9294f324eb0b73745f43fc9d94f2ae1112ae4087925c4fc5853b2a655cbb39c53cc914f14144c7f8be98d4ecdb0bb2761572ae929769f95305db3a16e86a8253c55d6f12f2764b98a276589d60c695ea78ce8c514f2bc61861b1a9d873a266a8ce9912b618535431561222a789d8c28eb2ec7fa7e216276c4aa66eb2a1b61967584eceb0eb53cc50a797a17aab9a62226489d99d3543dc30c899a60c34ecef09d94f32c6d853cb711124a7799237453cc53ad6f0bd0810fa2f4e708918a2b4db0a78c53ac53cef3243122aece8ad222ca87d37453c619aa4b82f4539d61ce3823743758d32a675574ec35492a7a504276c5977226a99760eb32c6d8c91aa22232c494648d553cef1893742ae4bce724a2266a8ef1ba08f494518518cb186ab92f3ac2f2978d512f3ad853154b6f429661975057d4b6758514f186c68ce9854f41226a8ce91f24a1861869291e7789e933125196618d50d31aaa79ce5e867411e69a4a2b4ef052cef6749e9aa648a784f4b314b0c32a623c5bb3a64a4a758ab96b19d44430cd537559)))))))))
(br 141
(br 114
(br 127
(br 94
(k 9 16 0x12f16953cac9021362cc978b91f44bc529811c41243886ea723048d0830a31f659ca711e29e2ee5745715d234a496e19e5946184888d2dc9b65c2e4c287d4e41baa7aca29eae853824cdd5753f0a72d2a583755b2ba9e8b92a43164cd4f2c214f133326ae98e2dd3f16930c9713931c5b85aa7e53c99ab619e61c8fb4e67c24438b0e2d2bf94f31c31c6a55d5dc33cf752c9b07b84898e2d6595b115d2dc9b52433a614b2a7219e2dd3f0cf186a58488b75248d6243165b866aea0d1aea4cd3956c4e44ccc597d614302468c696e16ebeac2a78adaca1ba614ce8b91854cd5d0558fb1662357733627261846acaac85486959d574c095951c3624b8d8ade11ac08b719a1a12b66149b0b725c538469ba0e244abaa4af609c9d22925987493609126cc125c38852cae8e263833ca708f30c1864d9490e2292ae853d5b594c70cf166a391618e18613663b52248b78c093916352d891815944cc31d4b5dd7d0db14b29e6183f97617324c4e4c317663ace11e668ae89f9395dc2446048d0dd185892dd5f08b04b334169584b4afa5642d2d9aca4d8a315f11a49a9e17729ced33c5587b96516925cc693316529cdb099a723344b9660a763414edeaca59cba8b3ad214623c4e4ba8a92de3f8ba848939182d492ebb98615923415d772dd43)
(br 136
(k 8 14 0x29e4fc638ae8b151c25cc30c309733d770c30bb8a333c352bb9864b8b28678c35dca714f12ecb86089114a63b120c325cb3829d5d2ce9f82ca678c32b4594cd0cf07d7355d53c594aea960cf575472a45645a57d2ba0b1afaa78a7ad2186b386e99519aae8d2ab29c8a78aeab629e5ed611892c253d8b09359c584b32b29f8564c39862ba2f6be962186d2858891625492dc3042a5652ee568a716a2a45999b33c5d4c694a1365886785397636c594bf5bc176b785d89b13f2cd772dc37412222ca708b25ccf0c092a2d44889d31c2ce549b61756a4c08912dc374a56255f05499a18629c29c4b99e5681364b95a29c6d8b30971b66082b43699e19e6696219e55afa0fa3441f4dd1820f66696e19e177564b3986177564b70ad5e429cb3ac20ad30d6563543)
(br 143
(k 8 15 0x5240975bd41574574a4ab62ba2fa5756131a5a54f061a9e2d653cb706192e322bb98358cb981827d92630d672dd450599465ad4928e2d216eae936cb8b483756531a2ca6384daba136b4a963025f46c55d1baa481f4b70c69664889d0ae9225c86e95d2ea54a82c48a483ec5a573173504d119a1452d260a9e1a2a496e14929451424d4914928cb70c1aba4d97e1731465245996e6385b94716b17758ca3136136b98514cd2925999ebd8634970c329c342ae96531c2ba615b10cf5ec2bad798ea48a4ab65a4bb856c6e848b0ad485d4c32e6335775043122c4c7063aba12ec296906692ec698636c574b196ea782cccdb0230649a8eaf84b8cd17717758462d691ba5b813a3759719a4b8b48b4ade5b8cf8a31612be5b8b18d4aca0ea2dd452c2334975dcc30b084baca6198216515f22c6697d1464b830c64c9b25d7709319c57cb0a8e12e5a4af96e678668cf1412cc618c136d43)
(k 9 15 0x19e0cf26c5f8c72c41ec33c63962528cd1451661666691a12e25e528dd16218e18953caf93f3455d0bcae620c518b3334b71812ba14ad285889b15a31d5f09e962302568e217633c6c4c095a30c6691a09b2c4528c091ac48d216233c5d5470cf1861662b4cd25c334a70cd2dd432beafa8252ca19671415e450d590a099a5994e312282bd8b3a867b83889b0bb296c498e28a2ec9e85748d0c1515ad0aea7e3d85d5454bc4f4b4b121613342ed5f2b6176b48af8fb575412dc36c2be56c7f30c5f85c8c398b5ec2d2a594f27eaf8678db50c1ba1d228660966618b919ecb92e2960b953c669525ec1b6bf866ccf53d433dc4fc30c9b0ad18230d431521b65c854853cdd27ea199a2965a43353f57ca70b30c126c2c47131d650b31890f64bca50b74f41892dccf2b607d2dc915742dc8d0d13740e26393a0adaba618bb0b731c6e9620912dc5d9432be52cad0b316e049674b091a2ca2dcad335490d291a14e588d295930c0db2e47d8a796730c76b2e548a587bac2326a79630c756cae8b4ace19e30c8d16116357453c9eab613aa496ec4853c304674bc95aa2b4262c9f866d4f2f2368c299d14f5f4aea921563065f8acb363ed475ec674ae98d35a0b931cb114b27e2e4c2aca2720cd29c510b331c5c96730c2e430aa498627ed696e2965746354f15d52460d3f62419ea585998e0c76253f3b55f60493))))
(br 123
(k 9 16 0xe697a30232c8f9ba11917a5685eac22c269460b02181585890bd189605391775657d1430b715350d612b216ec0b1a065aa62ec9314f36c3068f853ccb2c655d972dc1c4ba8458970d25685acad2ec1961c4bbb3ac08be96930260a3231627a6042c697a3e4baf623217b28c5acbbae658c59865a86678574cb2aea3832d4718f53ca481765757758d1f0cf2ee2ed572dc9b5142f45ec8c82ba8c98958ca1aa6232a392613d2a44d9560c11bc504a2a3250cdb02a4b097a4e49e88fa8a152abac6182ae96e1812b4126b089d6341b6b097a0bd3e424cc159454cc297716eaea9e12e1822b45ea3228e5dc60a862dd592e462cb3847d4558c515570beb1e5ad4f163504244245631754cca90514b32dc2dcab19ebb858ca792616e598514b333c8d0b596e53c28a8faee07d24ccf26c2eea094729e5dd612665b8d511a2ae5d46a8cf26c55cc16942cc24c9b0bca9e558b2a5e14f3e4574a79813741f46eac614547cc108323ebb85d5410b9514b32dc17958c9b05b8fa4984d9412f25999e28254af626d4517e29c2a6a294a1265e8514bf09b23cab06091e282b19b616f2cc468baaa6ac8bc94509351ca48b5aae564b70bf0bf2f429c4b9b628a528478c10bd59cab02358d3e4234c12dd4f01cc8d11f26c2cc8f14525c32c832dc1665e8f629e19647956bb81f4931452825997933d1914f1751775151f11f29e4982ca2f4a753c478b736c32c598b751c2b44d8b32f267a866685f8db0978b13346385b9b6a482a65f8d2678458970b72fc518a70b726c15d62ca333c33d430a716e6d85052f1b65997a29e0e353daf2e660c2f2b1953179152518baa86678ba8c99832865bcb72f6a38678d78972dccea5e65819a8c8db5fc54d4f17f29ea38304bda9e5b823ccb18e2c62fa6354f2dc16ec3b160bd504b30c13ed2f09b28253ccf24ceb)
(br 143
(k 8 12 0x76a96292638b70d30b297725c634c72ba61828ca50b963430ac096930cae96ea786384d8b91aa4b8a5182bb96e1730b359ca785dcd558cb765c3544d9a616e5a460d670c11ba3065b8c1ad230663b2e0a91b334c2945ba324b82ecb723d7730c2fc28e4b8ae97225e5296e1aa63af6a286385499a2825b8a516716e6182ce6197e3f8c10c3294519452dc24c2b45285b9826198e0f90f2294c31525381c4ad0c32fc634ae85694a539220dd2dc5684e8a30b716c2a57929c6399a1610f929d8d30231abc853aca574b953cdb)
(br 103
(br 117
(k 9 17 0xcd8ae849b1650d5f29c57cc78d38d3abec58282c5abe5cc932dc2865385188914326cbd5dc32c32c2be2947f1267182a458a224a96e1d232cbc83a4a197ac785eb02be94317d624cd8c31625751116131a4992e2fa26c0bd3e57d1625ba922be0a95f4c684a96233456cbd25d6504aaf23a43e85e8a526cc70bc92659457cbca22524196be98d17aa194ea7863830ca525c25c469622d454828231aa79c6af96e2823165a8889865fa5e1d25741823345a8b15751117b15f3a4584ba8bdaba2baaf8fa2ba2dcac9612be11269849936c585057550cbd0b116abc83a57d2f2574604b1524152ae824da56bc28ce917550c2d4b78a95e4cb51c294234669620fa548c69792de4f45f49e9525a8ac97531a31abc84685f99aa2838a7a618c683358d5842c64b9a503e952c096f4f44fca1aea5e425c2a49b196a29da2de0b125ebe92e2a45f4a48c6ab25e4cd18d18f2c6be97951450c50cbeb6a5e56553c28c66cd797738c2a43357730c3355304088d18b225e50e311e9e8e9069254d31772fab98a38ac9815255f57557)
(k 9 14 0x55c468ab9624bc614235612d215f4bc524b15f4162beaf21692f2c08b096955d8d53c0b761431d7d31aa78a2aaeb1846ab227205b2f465afa17ac685e4975157716316b2be097515770ed09758d5955c2f42949311a0cea18a71770dd50c32ca496557c9715d2a54f30c2f214e698a90a750d4f18e1460fa2cc1f4a70f65e8a192ebb8bc8be9790a35755928a07b222bdaeea383e95f11e05b225190a7162698a2824cbca8a4783eaca548be9592c2362b29752f2a1aae668c68c71da1813125e4c298d53c514ed1a41572a4e3025c7d53c2dd63163504ad091152224a71472cccd36c2fa8c8bb9522fa6383356b0a954ca72be11e3a42a455af22fa5f4d399619aa48d3a22bc8ae8c085aa22595795dc5e432c5eb4a478634d8abe34c5dd7b3a4970afa2232c5754929c17ac49490bb91e24cbc9654642f4d331d4f05997a17a668a48d20ed24466a2233a2baba8b30cbabac59792a45bc5257d060afac08be979316ae8be95d5a46045998b0cb5e5454642f23b5812b20a76056919a1623027cafa1622d42c57d5755f51d13))
(k 9 15 0x2c256453c60aba05ba9e718af9b652862d191961b6aba8a2ba23c6d86d88f57c57d7917934c36cb344c34c9b0529c6668af8d297a07d9496ccd317960c5e5330a49f66755f0b11830f65e858a22c585e9112ccb70bd0dd57cdb3ac38c0932e4669c6a38eb0ae834d8b29ceb2b21892954f0a717a5c9b614517a5c82e55936c31e6d82f4e35ac69a9e2be5cc2cccd2fc8d1ac3e828c9d29c234b30cd26c2cc932f428c4d87b058abe49aae2be60c60d7715d12a5887b4442f42c4d30b13745d4cd08f2d5493acb74fc1b6a28be95d44c574b90eb26c2e4d30db0a4979574eb57c604b70388d338c34c23d81162295790bd3a55f0e915d5e5473ac24c38d771625046a96e1795755d2d2524c6abe2dc936ac2f4c6945292c0869aae4445acafaca6185e8a49a62dcab15f060986b48b70569861f4669ba12a13a749650cd5e4eb17d05eb1aaf8b7294db53c514126ac85acd353cb90db33453cb70b7156bb8559361b62725755f13919d136ae8b32dc2dc23c9b1652cccd3ad3f31c52ca786197e16b51cb18b091329d190126c5a9e5395757c0b530c668bd4645a429e498e2528302a7abe3f98e3022cc18158463cc2ad2634a4a9e52832cc35146045985997a32cb92dc29e2d45e97e17216e5f8444499492dcb33342ee12e76823ce32c62825995703e97a49b5e674b732c0ce25ca52220afb3a6591113d28aab81bc9d52432cb789eab624cb32dcc309317529412632c47b4a674b707d11e3a58915b149464b30b30930972ccb75ec63460424d4f181635af18d2fa748c0b3aaf98e7585b85c8b702f6b396b29e5bb026192616e0931665b9d65e8a73ed2f)))))
(br 156
(br 131
(br 122
(k 8 12 0xad18a2f25a8a313a0f25d82a6a295f0790c32358d5e427c55863aa60a957cc30c32dd750618af912cc8bd0892dd593345dc56ccd15b19a6184faa61522d40ecaea7693e2ea634c33355f3ac56c2ee558b7186a2863aa61fe29d6518d57cdd1592ca5a45dd672b247b1e2665789316e1595dcc3049aca1252f5750f915930c61cbd6355f34c334a9859d432de0d3286b7aa66185d430d8d61c29d7957c2dc2f4d31522be2bea999a928bc97516e286548c514362419ac68c697631a638a99895d55f3b4db)
(k 9 15 0xff37462830c57cff3043fcb53a418633cf91ee668678669b62b2618dd34c1a6618c79b61b6629d60b2a862ce30d4517718613a2fe3e98b2ce7faba6e8504ae8a0b1e6e9a618e1566285cd6333c3754305649d2ac5a8c334ce92bc1fe2baacabe1820c7a8ab98b9ac63025655f3b4cf0c516a7583ad8f0eb57cd30ae98a1a64e8ad15d304314a90c350c2e6aeabe18e2c6c09450a9063abe304314a95cceb0af952619da6d8a095d062a820faaeaca0d3595450aea2615d6a4a29d6b98619452662665485495316e76876abec09ba4986389b0a31533343046f0cd2d4cf09b1122be2d4cf0cd2a4629861462a4166af93e1653fd430f61666183e87b2dceb0c70ed16531c31cbb16a7f824c9b3ac15f31c5a93650c4698609d31cc53a418e5c8ae8ed282b1818a5d8a957cc32267694114e574be84895217e2444b98a09750457cc350c2824896e7585c8b714e2be5499a6d8388950ff0896a41864d94311a60850cff2a46915b18654cafb0216e1466acff2fa1feb28fa0ed5f4a53740bb91a504b72a618b504db14318a619d66997a31257c5744cca0831c5e89d3fd5d1f45055f18a6e85e95d16e5646181e42756731c294b50b3abe609fe1673045d8bb8b72d5451770b79125b8bd8c757c27cc5334ed1a615b3fc4f8549861af5dcb796e34aaf84f8ed2be2be5e8cd0cd2dc334a92cc2ead68b509f15f3fc5b99abc85b85649357cc53accb))
(br 151
(k 9 16 0x15e29cf30f331c2bcfb0fb1952825dca992e7582bceb0eb0bea9e30c76aee4b9870b29d653cc714e3d41aa38c6e8ed58c515730f55ac54911374658d51ea38c5f4b096b3b42bc3e86785a9c6c58c52f54f09e96a3542d4ed1ba3fc63cbb8bd2ea75ab65bb4a05a4d519ea78c69453742d62f2b4a9e7182f4e356cb706e96e3dc7199a1a30c36540cd654b725d5b0628bd1bab4a9e54ceb1450ff1ee668a79960cd374cf0f72ca1daad9451852faa79d62ca28ab585bab619ab39c654b2e0be8fa2347693d3ac3b43b4c2a9e0ed2fa758f91eeb199e0fb166314690b28da3e8c28a7afa594e89521f229e5494a1527a9ba0f52d42d55b0bd17d58c6e820cc73d419eb18c352ca795271b120c316e6686698e14e30c2345499a2fa5946849b31c5798b37431c578cb3a419a6e99e29e3a4514dd3ec0ff594c10b39652b6598bf334594cf07a952594c70594cd374af3cc17a32cbf15b65c374fb069da93026555b15b584374658a099eb186555b65c5a4584584cf2b6dba9e4b856c56d4125ccd8adb5e30a19e3a462afa6354f5dc34ea29611810c5594126379962fd5b17d18a6354f31ceb5ec67418e18e5ea9ec6866ac631a13f2b65e57531cf5066a8218e16e30269cc73b5791b116a33aa08b498153c33488af22f27ab1a758668f506792e282674bc98e444eb59430216a222638cd38c3accb53d7d14f3ed5f)
(br 127
(k 9 17 0x15f14e17b2cca19ea0f530ca905d4af9527a96e1865e85986196a22c5d8609360de25ca3057d8129c5b9266785985482ccb73d4cd09b2f4c70b31672245389b5dc2cd5b0b733cb50b529450c539461024e8af8b72ec2f4ae82d4bd2baaf9821662be5298e65856ca92be1f60955751109523431654aca50caf9821f616a2355d2bc29c4d854ac628c618b197e5e8a185b8638b727a5a85a94a2ba609da16e182a18a795d57cbd0bd2de53c2f55b04197aae85eabe5499629e2eaad95d2ca2f229c2dcb30ad96658c5f8a71655e4975ec2a4478b30a911e2cc9718e0b1444658bd18b166ce96eaf82a57d0cf2222f497111196d78be8bd2ca2dc65abea199a7585e83b8ab2bc24c16cb197a28230c5f5970c122caf25c11a2f42355d2be6081dd7713d2ce14a564bd50c2cc294b397aaf96a6582ee5eb0232c2bd6515d12227424c4e83896209b274bd604658488ae982b2abe639d217a2ba12a2cc528bd30c5f92e12e548618b317e1525e94e1962a45e96e15217ad4830c7d98d2dc53d7d0c359415f24d8b59d810af0b395e5ba8a1361d22cd77030c9b5dd5f28a2beb382cd7715d0ed515672a4104578bba8a302af96e3b82d8fb2ce2caa189d1432cca73040faae8a78a783e952aeb1229e59c255452825b8b3065a9e29e5e8b2a82a19ee05589330456c9d09d574528bd5ec3042743d4ad30c5e8a557c2224a8c12ba2f4b707d15f3ecb28a286795b594b300bd56d131463e9456755d13d177514ae84997a595672a4c70b291617b30e57d652c2468b71652822caa2829cb3604a918b2c62dc62d5f13aae99a6e83d54b1ba2fa30a6ea9e1722f46eaba14a304c38c1ace29c25cbb1331892ba3886e95d17a6194107f594c719a2961ea638a08b3374a957c3342fa5e965066aca53b4e14eb385bc9f163624a085e8c11eaa78a7ace2de1ba25d7f594f750cdb)
(br 123
(k 8 12 0x3742e433aae9ba2d66095e18f37432d7704ab1e6aa9e2ee2a4f51af3161ba38c59aee5e8b1b0e2c60af374668cf17aa7854ccf0cf53ceb0ab3d4674479632f257aba0574dd2bc5acd55156715d5bd791aa366d79670a362c24c5199e3027985598f5ad4f2dd970bcaa60a930a5c95d58c2a60a72f46e9b6548b73d45f43046a8c08c0ace6e95ec58dd30a26c63cb70b4b1e15271b5e0dd63d672f40cf1f4a92f259c609960bd1bac298d3d54f6241ba5783186a941196d7864ccb0f52f54f5dc32c6aade1651a1505770cb1aaac96f0be996a799e13e374678679d6a985c85657f2c66685e9d661c66c4f9332ce61cf5183133173634a5afe578b1ade31232d4f36d43)
(k 9 17 0x2e43b45b95208f29ccb87696e608cb95f16e66811a748b96343e8bbafa37458ccd0eb03e9d636c6a96e14650c69aeec795e0d3302718758759a63b8614be84d9431d2bb8c792a34a63cc53ac58cae9b64b8634ae8c7afa758e365c3346094e069abe58c50cc58c298ac78898d3286bb9d612231a5dcb538cb72f415f50cbc9c60c53b45e862aba75853897304cb0dd0c10ed16a304eb0c51526685e87b19a2c4b75f438c0fa25466a865e4c29d6bb8316539523361c6d79795dc3cc12ed7aee5b8334e357d5d4445f4a9811e5494a24a3683699a2ce608608af8da748749a51526e86087495a2be1f63a4951526e85499a578548beabe6583a58d0af9d2d28718eb0cf2be74afa5eb020b723c62469ace0811a6c6af20b3b1ab4869af2af8ea8d296b2bec09892d2654a918a7a8c48578eb19abe83b57d1ba7d84d8b75e43ccc515d6551131c24a5ac7695d33c314c719b0db0b719b2ee669da8887987199e3346daca1c65e85acbd1aa0b39e6b595d34c1a6798b53a429cdb0f317f33c719f657ab21b61b61b634c5acc724c66865d9b060b4ab586e8e95dcaf6042c25a4bb99e0dd2bcb763c5746da22a786289f1651671c55f09f2be6984796716b53c629b62b23142ee2d2a798e718d51752b65dc5dcc7a9e2eeac9a618f53cc09750d5564db2dcf50a18d31431a638caf1460ee4789b0d987b5dc59434c9315d5cd9b0cd09319a2f58d2ca1c6aeabe5399e36629ecd8932e61f61415d4ed2baaf8598d31732ca2e65955d314f317f15d5ccdb31c3347683b97a3745f863c60d6f2e6db8dbabe2e628669aee29e574afb2e2d86e85895e30419d57d7757cae9bd1bd1f4cbb16286d49590ba8fac097a1ba2f4c51731a63026e9263885d55b2be16aac9ea2ee56caf9592ccb73ad3f)))))
(br 102
(br 174
(br 123
(k 8 12 0x3fd4f0f35dc3cccf17729e33d530dd5043049b08d5dcd51c60ff04d97ea391a758508504a16743543ccb99363e99e0c09e6a38e328254828e54b3a584dd5ec51cb197a27c5583c8cf35451cc169429ecd8bcb365dda551c5d48fa820bf694c12a43cc548758c151c38d7761c66c6793e41c932c6679aa342355410d561c20e3ad4730e928b18b18f3694c1234694b187faeeb9ada0c7584718db1531ba6084985c8639426d8659fe758478eb0eb54cb98dd33d1904b8a38b5a8a839aa0d1514c10b914541c539b62662eeb094111a23e609ba1aa136318f333c1f451ca789f26c24cb914f32c53ca70592fc5bcc09571835248f3acb7)
(br 121
(k 9 15 0x2d4c52225ecb69812fc5785b8a918a26c2a4629422ee888af1492d40ee4b86993616a5faf6678468d518e25c578b70b9136a4945694bcada1ba26cb71af28a5494b1f428ebd8a3ada5084d9472966284097e67aae08d3ac55cc08628bf1427598e374608af16e11a2ae594bd8cbb02548cdada34c2fcb70bea9255cc50c52c21a66a9115e4cf53c0eb2da5085a91e2ee2e6ab98ad285cc9b32453c2ae628976cc2849b111142548355a52e655d6d2fc28e2048d13617e5149995234caf0cb90623c6285a8a30f22bc0af5dcb6b3a444a903c86d3145b46288a50b4a3241f46293a6384e86491e13ace84eace2e66296e9f8688771ba17e344234b39babd8b38a908f694bcada17220c444578933742ce6e8ee1a2478889492fcb70ab14627c468911731731d6638bf1492dc4fcb519e498a09a52f23056515e629fe16a55c4e84fcbbaea33cb08ab94730417c6782a4469a24b8dd147304675452dda505497e17ed98d10970c11349b0d9aee6283044d0bea9e5dcc512ed28609ba6985b867a8e5243554f17715e9f82bd4f3043625945aaee4bb2e12e09b2dc25cd35dc25c3143b8b934cb98bf33c674688c530453c2925ba226eaf62ee30e2826d8bc9522eeb9ba22ae2d46e86a972234234c1062aea28e609422ee182a28d0a8e17b5d5412a5a55b51f)
(br 117
(k 9 14 0xbf16a2c447b626754508f34c564c566c6757719d54c2a46289313e8c89b18aa9852462b3667863aee2dd4f0b10c70cf13e2fc538b744460a9eaf8285a52f232ed78bc8a92f6cd8bc9a62ae26cc509b1a638d5f1610d2ac22c819c9f19e508c51ba5f82a4cb19d09b5e4524c51ec53c5e55f15f24cb701f49f32c4d94263a8e17e27c2dd490bd93e13e17a5b97ea38898d309b524a9abe8382dd4928e04093a5f88d0cb2a4588a494e2e5790dd11a13e6588c94e282292c38a4abe4cca7865a8a5b8678c714732c444b11ba548fa2ee2eea29872be50457d4923c28c4785fc5cd5f504a392612216240a922de61ca7aca629fe0db31c5f84799e18a33c930a116a28e4d85fabe34c2e29299d12533a479112a436c28ccf31426c1423688933cc108d038cbf1b6508f61b61428891e11a126509821b65ccb28639263425e9112a44516ed282f4b714e16e57c4991e0c396e888931f436ca10ab96e16e4998a08f2dcd327411e6790707b09323cc70cf08f31ca104fa325f8c08dd11117324c316c197357c9b08f2fcb73253f)
(k 9 15 0x2344e9861022744695618e4985ed6132c0fab09461921965885ec999624fcb744423e4588d18a6083b820c7d14629c45933126ce9522c23742da5e8b093e0f6afa7e30c0f62ee4fa8e27e1964b87b09f24c619520a94fd5f31c2f4888bb84f8b151c2ae888a39112a42a5751eca10a90a925ca595f15f2347d0b12ee34c284ab9492ee3d888a9e28eafaf21121f422ca12ee53d9b09f24cb591a14729ecdaf614f4445dd5717927ca908934ca3027d770a493e06ec5a8e8c8bb8d2aaeb6844d472d616abb849a9e69862c8b0b534d5f23ccf38c34c0b60b65096323414246af2679aa0608608a3314ff2225845b9ba0c09522be4f857a7e55ca79c634c5b8c533cdb0cf05c8f25b812eb08d347c89060a0e4d88394223e08f33c9f89b4447f9071772225b87f97b044a32678d3584651070a9ab25dc6a4235612b22c2bb851982d2a3e58c3fcb193f5ccab8838ff2e633d793144fc7c45dd3f31423ed0a822b26658b0bba3e55cc10b999e508ab8c719e605bb0c50e498a28e60b4ab086096158c604abaf218e34a67a22b6852d1f08999ea38196d28b70cf0cf28d9b1a536cafa8e8384e90719e9f831c4fa8e18e9f9c60cf51c24cc5046946659330c54fc2744488f504ff674ed))))
(br 162
(br 106
(k 7 14 0x4cca38698b730c30d6b41c51c97829e8c94322d8f55cb583697151c174a3aee27e5999e7182dca7a7e186839b61a627e6d8bf19e7c84b857a8e16a53d1f1712f24684697e31c1364f822c9b1666784695e1662b64697e31d6d0a397e0bcab236c9f47cd33cc28e19e565af1824d97719d3e42acbb8bb93607d26c5f9793e56d04999e15e6da8613e19e4582bc7d1120f2658b93e46084f85c89b3e5772dcf7)
(br 186
(k 9 15 0xed0f09a25b9990408759f25246896e36276b2e0ad1e43d49117d22419e56902698c78619791da67867a7e1b68f8bb9ee19e4fc8f98f2dc344769fea18838f71861da6784486358b36c36d57089292204eb1491f23457b2dc0b724468b6a16647d4909d5e4d302f271aae3b4cf07699e9f8768eb08f36c4f8cf41c36cf70ed040aee7588f9b65b827ced16e3acff50ddd05aaae41c57856cf315b3b51f18b4fc5e455c3fca39575e4eb11f34c2d66797938c664ed16528e2d633cbcaae19e838ff23e2ee76b6abd833d8b2ce3469f8ff23e1b61c62ae758b91a631e5ad07775790f50c311f5ddb53b4594594db0c70a327e679c61b67c85085d16a76b9a14b15b2ca758679c60eb3acb85e47699e2ee3b4ff0c31b633d070db1b52f276a3ea195210754c99859ad620ec786754963cc1ba2784525b93521f2c09ad2eec38744dc87f91f1673b4a3876a0ecc8b5b42548774c09d12a42a4b5b42ab836d0719e302ab9a6cd88f8f71a13725cd635056d05e49f9c66791f1fe0449f2344db19e5dcf718f15b3fc36c30c658b53fd7f27e2f230d5705cd575e4cf3ad19)
(k 9 16 0x24c53ccf076b828f85948f16632c8f86847d31c33cd30cf1a64db2e19e32ed08b89633ac634891c15dc3ac24d8d1a67c96e09b1ee5dc26c594b955ccf0f72dc8f82ee659d67fa863021b45e4f90bbb02735a10469eacc99509d112c6838ca909d1527cafa8c85986482ec7d224524b71e4b3664c08bf2342cc33c63ada5083b9072a4dd0c717e71823428ca938d790f906d952b285498b1f21526dada2dd410f720e11a7f8235490f326cbf04fa925b827cf720e7c86589f9072847f9529982ca7196d5042cc718f94cc3e433ce330c4cc1264d9662665b83e95213a20e508679521fe33d7730c589d617936cd10c32921861f4f905bb32408998d098141ca916d504204d13744967416e1eeab91f34419608d1dcc30b58ee25cb33fc09d2acff1921a24997e2e2344f7045ae20ff23e41ca9184234d12dcdd02bd4334414a68a321a25482a4970ee14f464464af2da27cf74cc184b71866d8a18b68c323c5c433cc328423c2ccc30c328587036c8f3dc5b49f0a13fc2da5097e2dd333ac1a6069a3e598cb11e26d8118163419eab8cb5c5b507f8cf5c433c5c50726c4d0a10b916634a66425cb347c1b667942548d10cf5c56d0930c35c45c56d1711a2ab96e7698223e1664982ce9f8a65a93e2a4b68c31a21a24ba3e186679e6186839a616e7b82dc9f9ea09fa6630ca9067952a78d1282b682dd8d23e52d4302a4c31a28f868a7e33cd30ff27e3dd1936c12e6d86498e33cbd9070618cf166bd9362822e234454ace0a25996e054ae2a7836ca94cc2a541186152688548c623e58c204f51665bada33214168ca90b352420cd14643fc36cf703d8c222c6196e33d430811a2699ba19e17e13f2fc9f09f17b51c6d8c931c0f62824b86493e508a59261265799e54855c2d49733d4338cad)))
(br 204
(br 164
(k 9 13 0x1790e319329cbcafa5659d19d18a1ba1f41eab594e7f8a723a14e7ab0e11d34cb52f2be95a0ff1d6a083fd7b30c1d6ce88d0ab33aa18ce86e942628ba0dd3fc5bc8f9a61a6af8699360db4fcc52b5650bea2606e98ab29fe2fa34c3ad9f5e44bd8b0ff58c27eb2ab20dd2f650c69aca25eabb2a88841c41d63316b288eb3a33aac820e44acaca9aa1c61c6b58eb083ad66e8508922d6618c397d2d6d185b8b29b638c6987a94e2c62cc57da119e41cc30599e65a95a16b33c2c41425a9e636d3f07bb2a5acc3a0e6a8718978cf0c39ee2c5073542c4eb5e43cc374718af9473ac3ad8722c2d69797f11f58c5e56f1652d6c39861873aca74456d0d50d33cc33c565470cf1735b4f764c38ca50314c73d438ca70e31a63d4b52829f87a8e356c2dcb68d79432f22866d9ea838588ff0ab91e35e978b6a7e5a87f8caa5e55cb79860cf55c2d4f716f3fc29d3f19d2da97b461a635a1a6a998f6bc3fdc316f5cccdaf22de58d413ad75)
(br 160
(k 7 13 0x31a284ca9aa0b799658cff0b19fe5085098f3dd2515f67451c7b87f9c63b475afeaf98b0af9d6b98af832cc72a675af22beb78a9ad60ff1eec7836cc70eb3dd7358d750afa8e5dc6745fd7532c1796355f14358cadb1e14b67452cb1b1a0dd3fc9f87fab6caae6b8867456a5e19e17e758f763c3ac932d636c4bd63143092af657c5c5431795d45ecc3867abece9d63cc2342344915a2a4dd3fd65)
(br 172
(k 8 11 0x15f23e2ea7f9da3dc38c355950c12f6bbaea18e27d6d11a769da3acab91ab689b1a530255cb71673fc758f3314c5af692a8e1da47c6542da4f9da08962d252cea390734c1d6b68d354c1eac696757cba88eb4ab5839abbaea7682ce4f88d18acdb2a0d359d650bb96b57c62b3a1da32a225652eeb58449da2846099d6956d4fc4fc3ad0719d3fc7b8db0a70893d4718444a73ad950b99d62ee678a59c61fe3543acb71a336c58ccf0cf52cf749543)
(k 9 16 0x32ab9862b0ead8c395b34c3cc7f8718719865e45a9252a44689b17723e69a9630e1ba7f8718f95e49fabe19e3fc1d66797723e3dc222759febc86d8759feca88f9672ae5dc3ad5f09f1fe2de57cdb41c3fccf30c38c7b85bcbb9d67fa4aa188f8838eb50c50cf725ea985c4ed30e28431d6b0f347c63c1f2c7ad63b55f1750b595aaf8146ad8db5ad9d0b349457cd53d41eac38c38ed57d670d50ff57c3cd252d636d650929a63cc0d563cb524a36c33c979da17836cd30db1874bcbb98f38c7986e8931b60c1694f35ac14e979da2285cceb1a62d62ea5a9e614e31ce31250a75ac769b67aaae15766c3fc5aaee5f45d441cd50db1aa8f86d9ee3fc3fd116542de83857cdb47c7bb0e0c3a3e634db033d5f5d4c387f8a7444eb0d338c354ba9eebc8b2834ccf55cbb85ba7e2ca5dcff495430e31955d4758d187bb0e23e284f3354c719e3dc798db15a5d42f2ab9aa1c6888354bcaae5aad60cf2b62fc444c738c19e41d573dc2a6ce89f95a304dd026d1119b32c444a15e4608dc911654eb22c2cc5ec6e93f2ee1a16ec13ebb93f694bcaae71861c8f9b65e4f9179088aaec39d653862822460b4a62c5e55747c14aba8811126582a44daea50833ca10cb4bc8f83cd8755ca9b3a09f336678c70b718e7585384f98e15734ccf16ebba227685f8bdb721422fcc3b1e34a61d9d0c3b5a66d811070ed33c638a19773dc336639c619e698758e32fd570f32bd2551d6d))))
(br 192
(br 164
(k 7 12 0x1428c95f5f41424dada1220752ccdd2dc3cc374db1666995aab95b133464bc88cad62343ac9b03fd7d266654dd1c6bd86e8e357c28e54ccda6634a2bebfb0e0b33756b0eb5e411ad19c6b6b3a36a17b5ac1c6b691961d9d16d6b4d2861cb70b769427cc38c5b468c87c8a734d7d0a50eb15a8c8d36556118f0f916d24431eee96d3ac0cf29479694b708f19e2dab7867a8e14e9f91f34c2b432a529d61873aca11a627e4bce346575)
(k 9 17 0x30e0c90bf61c6da9e2ccb38304c3a9e1d634d2565c5d5a51255ed3f088a9e29e718db1ba4955f0d197d18b0cf182a787caf26d8dd2a44d8619792ae4948f9a6a586e8718528d6af275a221713fcc7a4a1d63dc36c63cf3284b391f3047c8304ab8aba4ad28abae61333ccc187992f55d8706d8f53e56b1ad1fe69cb5a9e1ba14e758db0f32b492aca0db5ac698b59c61663d427cdb494366499d60c727cd6a661c66b4ed57d3f111063cdd1d67b95f20e998d311f19e41ced54c2bece8ce93f61c8881d51169419ede9da26622ce884d9da29e3b497b4a0b14ccb3304182cda4a0c109b2cca13162ae62c588a13d41d66392f694bd0b31b41a6ba899a22699110e32b43ccc11b45e5a315b1d6c386091153c7683cc6d04f8da75a4a1d662c31675b4a0eb234509ea1d63b4c39665eb5a0dd2fa7a8beb1e18225eceb4a1a75ac695252665987a8b10b131c7586ad337455f0eb316c3ae2061d7515a6d8eb29c19eb59160bf30eceb460eb116ba8ad5e43054f3e5475b42444685b853a7e2daa39d6119093234e313f08d51ceb0913b46d14f11a6e82cc27c6d1a6718c58c38305250daa3966758369da1365297a03ad8729cb5a8e17b5f464d8d2daa78538eb0f353d3f3e56118d1da0fa7185dced0fa3acb70928afb3a7593624a6987a99d1ee33a7191a0c71d6928c133a2be19e69a9615a9fb8229e28e1fe1fece9da69cbb9c662ca799e3dc0ad6353f28e6d8634ca9774fca79d68c88cb8212529e759360a396e758e3234704c5af6063a7e11a679c63ac0c74cc7193e30c469daaf85d4929722b4d35c559))
(br 198
(br 160
(k 7 12 0x15a0f7584b186dabe598718ce9ee4787f8f750c4fc5b4c58cea86ba8599aa1ee3e4a1863d6d2ccceac25e819e3dc6d3922f25b4e4ae2c78bd16d244a10eb0539fe2be49a7e5b81ba499fe6392f16d0932dcf72cc36c7b8eb2eea18b195f09b232e4942b983e55f13f11a27e3fd6d0eb1b63755f2cc2ee7f87f85e9b67ba860cf286a79a61c150ca159429c5b82f56d2c27682dc6aada5dcf70b6ac22f61a5584b72daa79e63751f)
(k 9 14 0x26ca5875a9e296079b624946091e59c8fa9e698d49d13c26746a5c11220dd53c5c52530434c7b87a92533a75827d7738db150c1eea79ba3ac7188faf64687596e34c3743757b29619e69aae306b98a7b1ea591123e1da5e82e275a9e33d5746453d5305ad6716b47d4f1652cc1daafb160bd4642355f0889662f4b73fd3f03dcc7a9e58cdb0ed3fc0f7344a79fe6e818f53d7133ce30538bd41c2f4444a72ca7f8b28bd3dc53c25cafaae3dccf3ad435841825e4a78d146423ea59a6060a96768a79c63ad5f0cf075b6a46838c8d2ceaf8ed1b6c5a3e274b2ac22ccb38f515a698274599da17a758409ea5b82f4db1d617a718d14653f0f50f536c758e306d891344679ee15a2ae36a2850718f33d9d3b43acff1ee6082c2d2aaee48f55c43dc1b69984cd9d3acc101dc34b3a609da33a4897aa1ab223e1a1305710c10d518f26ca11ea47dc10f92ee2c660ace0cf355790aba6657c69aa61ea1fe6d8d31c616516f57cff70407936c9f2ee1a27f8b73dc3426097933c33c4b8bcaae2bc5b91f2041d6838f7067a0e20e8f8f715f2dc910ff0b736c678678ff3acc12f429e1a6e48e4abeab8e48cf41c53cf70e4b1e59cbb9fe1652e67f8db1571b6678a79ee60ae2a186d8f31d638c284ab94283a86675710eb1da5e91f286354ce83688d305710811d63b4bd6945dcd10db29e7c85e1621570a163d7172438c769222fc538a13ac2bcf31b6608d08ab8a13ac7698259571704244d10d319e126758db3e4451572b218e3c8a796e34caf8d095f244f50b296b0b2b0eb8ac22665ac68ab20af38c29cbd0e3594354db0d13d4758ed57cb34fd6d))
(br 84
(k 7 12 0x15f0509577446f4f0b3a47d4715f54c0f54bc7ca7e34aa385dd3f18e50d5f2ee63d3338c6d8d35ac18ad2b2a34abc89f9daabb422e63a651c8fb4a50c4cd5f7242ce68834a68b42a39530bcaae54cf96e42bece8678759fea18a18ce9d619e7cb6223e3dc3fd4b5e56508f16617925e899630cf3fc34a6e4bd5b4ed1533cc59431c3b57757cb19c611f1e6b69f218f2e6b184bc7fac6b686857957cb285fc67abe4fc32d470cf54d9d3ad41)
(br 216
(k 8 13 0x1d661d8f36647cd30eb1daafa8e2c68c83e433cd32bea391955c2ee69aa60769fea38659d66288f8ff0bd33c6d84f8ff17b17a678b9996758ab8bd38c14e61ceb3dd4307b8e319e35a3fc674bd2e275a861b647c50cf71431a6ab9f22861d6afaa6b287186bcbc82acd326c63d433d50705b9473d46d86d8cf58cf91073fc0fad28d30d7a8634cd997b6f4594979470cf1fede98a067aae588b7b5a2251907baa613ea38b09653fc30c62a5eee835eca99b55cb28d991954c314a19195bd9d3ad49069aee38c58cbb9ee17333a768de9b61a650ce31773dccf0db3e462cb18a98cf1362ee5bcb7044977584b1a327b86998b09f0bd33d4318aa38b885bcc552458d731772e62ee62aca7f8658ce97a5cd5f3ad41)
(br 228
(k 9 14 0x1730d16748fa7e50c1e4f96944fd5f2a60bd51cd50bd28457c63c62b4a47c6b4a115f2eea18698ce9a22eea18ca9f2ab8af8f951da10698ed136336474bb8b692268868baa9f83b4b70c596e688d30bbb4ab6a8e34a6bcbf98b5c41361fe38d770ed47c3dc9134433cbf8bf95726c55d7717734ac7ae2a1ab217a2e261851c71b0e688b68d349463c688695476b4bd812ebb9a2ab8735435c4ed0d315750c5c4eb54c2f43165ea4a16d2ee799a235a1773443adad1775c4c593e768bb8eb19b494316d687f9a25c4ed1c6bda7eb083ad6d0b698b6b4eaac20c738cb08b6922688674eb0b71a6b097a3e42867b8c72be1f28faa617a38c2e2759fe1d61a28c8b72867b87b87f8509eeb999eb1a820ab16e27eb795728e698ff18e0653e4678b11427ba3e41c688cf11f28c1a2ab8c5204508a187c8c30f955cb716d34c910f74cc3144fcb731cdb1a517b1ea1a2d28d2b165b8d30d111f26c2dcb311f34c50ada2ae2bc2d4cf0f916633cb718e629e62b633a62d3f2867183fc451711f441c5b49f0a999b55ccf0c53169796a13e31697855d2f30c538539fe1629fb2a28e1868386389f4fc18e629fe31e5ccb74cc51c2a62dd0763cb78798b718329d3f02dcc50b762cb54bc7fb0e05fd193dd530ff58d413ad49)
(k 9 16 0x2da74579133142584b2b5224a13eb68a10a0862a4a758ed205a10ff13e75a8617924a75a8e2caa08d51413cc4bce31da3685ecf30ed18f28675996284584286f88a173557161444735655c4163504c50eb584734d4ae20f56b4d4a32ea87a8be9b6286718b292f3ac3544fce30c736c744c3852b4a27e61db53725e4eb5b5490a706d94eab86855730ca097b2661a65a84e92f0a7282679d67c857da93721416e4ac96e2ca422aca8624a6d43d5b9352698568afa4a674a0b4219e23ed4824d8735257ceb08f9b638c38c6d9ee09b744cf50c3cc838f719edc8508af9360a126d4168436c63c5999e59c14133db962c5251f34c57cc59411875246846754955c27ec584cd8b2ccb391f6e4564dc9a9354b75b433c684a08b70935842de5b8cf18e3fd490f52ca524813ac2d63e87594e30c27ea4a826d82d42d96634c3fc9f9b641cd10d4ada764dc8ac9a23522225edad584565d53b4c524450c978f72822826d84fcb314150ceb0a9a0e20e2ca57d3f25e33ceb0cf25e7b8d526c1411da67a8e41c8f9a62be6e43b55f15b61d4711f19d68427d8f50c56cafa7e0a151db918f1536e48fa82b68d4aca1d61c6618204a33b45ec48853b2a9f85188fa7e5947ba820ed5b4bd17b1ee0a3bb2c799659525585ad04885eaca1c830e75aca3b4c50bd504585197543fc6287fada34c28e4fd613cc27eb09b638c51ca19ee17a1222f4b327e1fe8f889504d10bdac22ca7588cb726841857912f0bd2ca6791f1633dd413e41594fd1916d3dc7f831cb69ee2dcdb16b34c44cf90ff15b2b25b82dd3f5b45b49b0ada3e699e615329c3dc6789f27e4bcb5065d793fc54d2f30c63c66d6f27e51c465534cc29cad87faca54d8714714733c7b89f98e2c663cb7504eb525e1)))))))))
(br 162
(br 84
(br 96
(k 9 15 0x4a89d53c1bcc30468ab0b74bcaf14729e1565798e57956508de2acbf0ab32c1fc31c7b0a125cdb0cb23432cb10fb29e66c6d8b124c24c688508930932bcfb1165b83b83598eb29fe6e8d31070d22a62a633667a0e18141cc31733fc33d2f24c186838ff030cad5c426d7d0ad5b41925686d604cf284186e68c594b1b6da8bb9c10d3734bdb0213e30cc0b4a0bb8db53d712ae56cb3b421865c5992ba30268431cff14a3264d867986b6a3e768678ae89716e1ba3442da4b9b67f85998e498638639725b4618a797e17d34461b3a28e33d8b55c0691f66e8b959c5995e19e1361d4c988b11c2da578a518629e3b4698eeb395b3fc398c9ada2ba5c89b1862bcc586e8cf22c30c69ace4b8172678732345786d93e30cb747cf30cb09f1967f86597e2ba51d5709994f51caf06ea9e58c51d5d0b112f37493177050a667fae62ba2c6468ae9ba5782ba508de22c618ed55cb707f91a0de2da5289e99d2ba4699e186234d30b727433c34d573b425e5b9ba3b88e82eaba27430c7da7a1533ec998c36741ec4cc930932dcdd0a51421d56d0b99267698e16254cae89f16e36c284c30dd0dd284ed41ceb)
(k 9 15 0x1ea2f233d9716a7687a93d2ba18e769c60f54f424c8f88f9ea2ce9f9da4743b49d34c15e8e86d1ea2d43242ae9f9a62e6678abaf2769d60fa19ebe83acc71661262cc18e8f95726ccf3b45947686d98e1da5b97207599e3e8d31b61a636d1f3245d6c40fa3ccd113f0d10ab9a21ea648fa639c613f2dc8f8bb99e0831f47d844c7d38c26c7f85b87f95633c712842827f93316d3ed1f47cff07d2843fc999ea1424d8a0aca388d66381bc6489314a3883896e578dd98f092839ba25e1962840fa65aba2bd4702dd5b09718eb29fe16e2fd4737456c6496502bcb73240e26498eaea7e11d13abc84a8d08faae8d09baab84cccb2ba2fd070b719230cf53ad9d05097d1760690c347ccf31c649da1961966786792e27c5f83d827cf51a4658649426386895e7181654fc839ea6386185b4c719e3489314225ced0c92bcdb0db16e19611f53c769ea06f1027a9420833243d83096e5785085099e4d8598e30f536c33cff1da3498e6e82bcf31c61410af3eccf16e6e8678690c30c31dd1f0c324ced0b28578db324c703b9da234b709723e4fc5a93e08d2dd0711f20e619ea6995a0579a216a15731c569a2b6865d4725ebe9c60c75ecb688f9a60ad2bcc93cc0ca142332ce8618ff19e658fa6496d067ada2843e97d2d4eb0c909f99238cad1a20639d618e718d35f4b50d35b413e1c663ada1a6648da274f50e30978ff3259111f1ea688a09b533c18eea863b26bc8678a98c32b68f93f0c5aaebd9a62ae2847a8ab85b9ea2eeda9d627e698b18d11b68f847cab9865dca098ecb841cc7883aa6678b727e1a68f8ff50c66c734b98509b966ccf0c319354cdb1a219e47cb393f34d6d3b575))
(br 96
(br 174
(k 9 14 0xa396525451c3dd570ab186838174d50fb254cf4f4352594e90ff3ec354619426e826a3e23e32c758a38d09fe5acdd1a533c55c33c4f8f33dc3b5074f48d04da8e5ac7444e88d60451da904e9d61366eb42ce88f8c709f3ac3b4d109b23e3dcd50c316216730c4d8a116b2bc8d3741aac98b99da1dad499e0ea284db5b43ac6d8d5095169342469ba1923b424c2c44695e6e8db6044fc1d6bb95e3ed771d63746d8cf27e5083446e9f67f86d8ed1e63747faceb980af345733dc6d8a79af1775cc5f9d62ce79aae079971234d1025cc3134579ba2ee374d51731866da3e5b89f8192c599751c930c70be8cf1dd6516ea78a78a793e09362cbf17d33c23cb755c2542546db165dc5dc12ec38d2aee79b9a3522dcdd47c3cc4991f0b9595670c5aae59c2742549b47c83ae62e61b68f85baae59d6d11f13e659a60c331c7f85648d0a115e62c9533c2ee6796e1d6116126b38c33fcdd0618bf1672bcdd3cc1d423e55cf325423e7991a6884d825c9547c6e85b9573acd30b385ca3e30c27caf2543dca136d19)
(br 93
(k 6 11 0x27e13ab597730c68a0e47cd30b70fb2bc34cc337434ced06da7e47c5dc688ed0679dac7a0e1a2374f750c37519)
(k 9 18 0xff23e232674cf159232232b4866519594b8826d713a233a1da4d91f6656d31c3b4b684989b33c758284ed32c344db41c3fc3745c4eb0a536ca10a50769362957147c3ac24c6e9f61ba798db2bcb70750eb1864686e8db1a613a83830cd31d63754f09f0ad1ba5b4c73ec6d04f57b1b4ed0fb0569f65ace91772ae41ced0ed1866e8659a936aa7853c3fcfb37426ced0ed33d6d0769b633c234dd2dc18ea791f09f3ec47c8398669ae20eb2344e8db3e401c57131cab374464c908f9162da509673fc4a9ba61815e4687f90730c952dc186b88e932c2b4cf0b7053c6d5b4a506793e468e091927432c33d6d3e41f6678c31b533a5b919254eb0a51990a13e5190a10dd53c6196e6d8235b516e5b4ed1858105b87c86d464619b62661b6a79963a42dcb69da16e51c2dcbf20e69834c770d128e34c35477068a8e6d97e14736caf0758ed51cff0f91a223e7988f8db3b4b70e91b623e2da658db3b418674ad6838658db13d344f76941425b85ba3e16e8388391f34c3b4a38db11e6587488f9b657b263986e85f5a9036d43595992b24a8f91991bab685796d23e634ab879ab26883ec5a8d13dc5943448faae56cf309d0c9254e91652d230c15e4a87d91acc8b18579f61b65f44588f96e13a254a153c53d575c447cab8af12a689bad28b688f855d7d664ac813e418db53d71694ed0798fb2bc3cc7f8db0e92d56506da0e53ccb0951da1bab48b68749f62a659ced1bab88a98685693cc3fcdd3451f64c1863ec1f64e87518674874862cf347c9534c15e3ec7fae223e3fcc30ff15e4a8d18d353cdd0e919e7c899856ada1675b45c4dd53cdb02354f0db30cb39572ee54d713b58125c55c55c29e6d92e678748ed0dd2ee4b9fe15e1ba658cf3dc1b6a78930ed056aca12eaba9e2aea399e0c336d1f34c23e698ff1ee46855c8f9a612e7f8f726c3546d87f94f3742b437456b3a634d14654b)))
(br 90
(k 9 15 0x11d0fa574eb17128634c32c9b3b457432ced38c47c6982dc4d16219e6589fa92719a2171102658c9063ae2768d107320e699ea0f51493acc905b9d63e4cb1190e350ccf03fd7150ced14b1f219e5d95d34c5d6c412671871831c5b9a6c98970e332c30cbb3d41126585998e186142c599e16e5d86792e2da33c4f8b718616e63a0e7685249714916649833c5b95e15e499c66895a0b73b45b4f90eb0ed3fd93050c972320973d4b73acc916d1432da7699e18e33ca38a383e55733c63c648c74fc9738c23e2daa486595738c7d1491e6568f534417733ce3232a586385b82dcf547c7315733cd310702dd073d4d301dd3f50c979c6464bb5d42cc5245c84b95e9f85ba5e0c20c2bb8a795728e5dc97119286a599e15e13e2dab493633c24c4fa860af41c678fa15e50aba09e8bb8fa6888b2bc970d1244224b48b48a19162848f92e2ec9b2dcf711f09b24c509493ec0b74bc11a488af12f26c970a108d2bc615b42fc9d3e45b455ccf0ab9262bc6704995e4f8b69ee166638ab84689b574bf0732ba34459a3e11f2b447d8d08f9360f91f4568b32bd7b08f8af122c7846926b692e799aa19647c8384885791f2544f84f84faba2bc730f318620e3983993ed2863a9620e5d9a61771927f84b8c920e097325a50cc9a529213e508c2638cb26c186508d4922ae883883b4a574d35ece9)
(br 60
(k 9 15 0x23aa189d1da1ea254d3325b10639c618e12a2944e9d6648db0a19762ecf70bb3ecb70bb1964e8659d61922ecca8712d6578292b69192942843896e63856cb29fe4bc6394b0b72ecc309d14216e2746487f9627b85b976ae9bace81f48e8d313a11276992ba81d6769962ba5d4e30ba9da678ba9b62ea699721a608f992699ea1926d8a497106495e16e166b687123263b022ca53c33d4352c31c31ca4a9e3ec970fb06f3d4578a598669841c5b986464bb37430c4d86594b20450c284812eced2b414f3cc3749f9b65b4c70bb41c3ec798e333c1965d8a791f3ec3e4af2dc5b433cb90c71590ab2daa38932965784583e8a1116ae94b33c5d9360dd2bc57aba5dc4b85acaf41c6784b9f23e8679773ec3e46e94f19e15e60daf22c19622c9b19d0aeae6d28d295d704b68aeaf257ad25b853ccf08b2dc53cdb50cf7030c574dd2bd0706ea961ea4b98e1866782ba618dd3cd1f0cf0934fc27c6e8b747cfb34cd5)
(k 9 16 0x29e688569da0973d4d505a4d52ce4b9ee13d0712b4469a21c61da6786887a8fa294748ed15a6d9761262b25b8db13f23e0af5dc6d9ee33cbb355430d11910978cf58dc913d564469aa6040e2688d50d511f3b43544d9ea4b87ab0233a1a926cd5574c75ec2ee5a42bcf9354354db3021ea12e2b4d11aa574c75b426630cb38a49f61b68f82ed3363cd508d09320e568af23e6882bd3d0c30e24a8ad3a42eca78d13d415a8f87a98e166679da69856cae8aead25ac3acc91b6ce81f51d1361ee284f504d9ee7c84d9f66a8324e905749b2ea6482bcc906131ce93ac38a4b95d3025745b8922ba7b8b7574b58bb986c08c716b2ba62d696741623e5813a4dd1071362ba1332bc8e85a51d5745749b1225b9ee15e469aabd8ae83acc931c15633abb98e6e8639aa25e24c3dcab32c3b4759860b325cae8b91921ba638ae9da04ba9e09325caf3dcd50618c967433a6e85c9962ea6492e192309d65bb2e0af354648a79b60d53ec6d83750730cbb0ff0f732c54cdd1b60ff25cc33ad4305759d3245f8c318e2e4574648ad0ad176b48ceb0216918eae9811c4dd0a79e66aa3206f2bcab87586e95e32c3b4f50254eb604a48479ea0ab3a4dd53c32c7aace14f2ee748ed0ad30c6eaae638a48638574c095e524e90bb2b46f0933ec768768b906f3d4b74fc25c1562c5811bc23c2bc9730c30cbb0d55750704a9863ec2ee5798109f3ec5c8588fb244e905c9867a8704ad3b51f34c9d)))))
(br 96
(br 174
(br 159
(k 9 14 0xc51a633ce90b909d3b4db0b39a613e578b70bbb4ab69e626633c66cdb02e4bf1dc55ccf16d1720db594c531c2bc55cc524411ac389d1772bcb70b72ee61c9b3cd4f0db0a10cf1dc1366792e177314c70a12e65b8508c50c53a4af3cd1d0bd0a7834926638a337424ccf11119e0772bcdd3cc0d26e879ace314db0c504f98a578bd17357ce93fc27c5b4bd1772daab8bbae619e1b6b9a3a2e6d48b987997733c34cc49e614e6999ecd82dcd31e6c3829da90fb1a962c629a6af84a85e8f31ba5088f0b7314db1f636caf26c893747d9262da19e7d9f629c5babe5e84991e0b724c5798a1192be678b711d13e6d94238ba218e1e6498698bf0748a127c34c62983594c736c5dc24c518f366caf99e38661caf8c195f62c15e358e20cf2348e9422ae6296edd8ce8bf977594b9827c7509f2542ee6794716e469720afaae4f85097a2ae2f433d735dd6d19d34666c5dd850ab9a6c586db0618ab2ab216a594b98508e92f42dc5a9653151d69416e24c799a615723c7485ccb7284db0348b111ac09ba11a2e64998a4e8578bd09b1ba254106639f63a42548f09f285810bd0bd27c2be4f9425955907497a0cf65c5cd5f2851d324eb)
(br 163
(br 100
(k 7 12 0x1ee3cc2f42f44986e89f57cbd92a2fc6b0953a58115313e509d60bd2ae2eec598504f95f2846649560457d9d3ac6aab20dd196674478950bd12a30a54af60f6af828cdd4658107b13eac9fe0eb26c254b71961d21cca115e071704b0aae1d61d657c69b0a13634ce96051d)
(br 78
(k 7 11 0x1da0cb1336054f36c1f6284b707f15713e5f9a632c5098153c5f97f074a9eaf98e2ae629d634cc736c7f0c725c478a713e2dc3ccbf44c34c55ccb9b632c13e748db6051d0bf23e2222f48f98e23e342b899613357cdb0db314ff)
(k 9 15 0xac86a97219e3cd130e94742fc6e84989f31c44c7999e75844d5f1191525f8af95e2acdb0c52e213634c62b520ed27c66c6d87d8a127ceb0bd1a61da628d21fe468d55641da8987988d08d3b46d9fe0ea13e4483a942758899aab68798cf1a60d2758769b6354b90cb0d355c2f4db47416a898899a92e4584d49d619d3ac3ac6d97244dd11851a63cc6acb796936c3ccd55645646d8758f37ac69875a4a17a47cceb5217a6aada1a68e88ad2823e69b0e30e6d87f82a869136c38eb374a587b88c8c536c33a6286789313e2c56d3ad9b0cf075b16698d557c1567f8bd3fc5b8234a333ced1ee2ee3525b4dd3cc6985c87693e3fcdb09f2ee2f56d09f2dca117f065ab2ce91a1ba226678d362c7d8ab8cb314eb113354196758db475a507d9723cc2bcdb0cb0f32bc47cdb53c2c4bb858ada27c2bc6791a122234b718357ceb0eb1b611a74a3a0bf98a6387997e1423b42859d33c33c6db1619e478af9d289b762d83ccdd1d23522f46295e1772bc910dd17ad4b3a2ee316675bd55c19b695570dd6756d0a118a65857c4f91a2f657c95142c09d60d5674688e909518a79855c9b0d35dc55cc70c1abe5b46297767430a5b4af942314cb15f382675813ad590eb17a5b434c65a0e13e638bf16e2fe17a17a5099e2fd9d0ce9d218e6d8dd1e6578ac85fd5967465dbd17f30eb6aae15f3ad8144c17ade85e977162d4866da95b46a4ac96d1b63747995e15f2f4ac8c58af1b6b685c56d32d9d06d9a93ccac96d3268f85588f9e633c11a6786e95e75875996095464af9b6e884689f0dd17a2359d0ed18a658d69771773b46d89f47da53fc1961421a128557196678c53ac55c5e9b617a342ab9d20a13ad8147471)))
(k 9 17 0x5b56f0eb20ebf841d7f55c5fc8397e57c12e6d8302509e666caf1961725581bc931530c51d2cd9b60eb1d2a986db366187593e2222fa6288894212a3a5813cc2fe758c313e324eb1ba3b5810bd196284579b64455f0eb1862ae444649e61d255aee63818aaf83246b5dceb0a12ae798799ee5b855c649113cc3dcab13e2ce6d8b70ab89f3cc6db361d6af97e1ba16ec5857ce91b62dcbd0b18c93a428c749ba36d813fd4f0f318a5641773a4352619f6678ab82e4930e909d315570d14445098e79859c2e433d57314f329c1862ee679d20d531cf32bc2441d2284c316313a3b4b931c30caf0679722bcf336d4f0d11d236c3b4a718d14ec383751959c3a46e8db2ceaf85785794e32cc50c31962ee7481fd771223b4cf15f15e30d67049ace6d8ee1ba1f613a749364643b4ce9730cb5dc53cb9aca6288c8499ba315670930e918158da933a59d5f31cff0d32b218e14f27cc315e6d860cc306198eafac604bb127698704998a57c13e6295f3b4c718959c6d86a58d1a90c3604c71466e9fe8f8d48798464db6054f2b211e8e818e8c9b65c86e9367ba9603691e1812a4a119b2eec59d63a4274b18b19b615704689b55ca13cc2a45b8cf04f94279ae60cf5dd630db54ceb0b5ab22b27986bd7758caf3dc2c65cace2c636c2e4ab8c09571b6508cd99676831cc337419d24d5315327c2f6509862de5b9d615918658d7b15934ce941d3d)))
(br 180
(br 117
(k 9 14 0x28620e9f94f0b71252fd5713f1965387d9ee1f6a383dcb311e1ee4f84fa0e16a5b8a705e8af50c31d4f14316d53c9796e2868386794f27a54c4e94e13d33aa1a8e30b260a7b0ec583759d4cc36c2ee9f99e9289f8cb614928f9274614750b71ee1dc8d03b893274950c34f48f0c90932741924d8d32f44fca3873254274dd3ec31a0db2dc538f72f432c9d1ccb36042745e93d1470bd2ca3154f34a27a9281c46124a52b7a0350f44a8349ba1f651c1a8dd1a43897a1f64953d6944f45991a1472a64fd8524a28e9e93ac0831492b72674888929530fb51c55d4f6f40e22a97a11217a528c51ba1832ee928dd235a55b409d18a928a755c11eaba7a266af8698a717d0d36153351c61499aa68e9520c553c30a99899ada53c5f42f5852da694fb51c374b287d8dd0db2ccbd13313367492a3a33aac86e8d298a1b659ada9f82cace84ea4ade832d7d29433c628619ba17a30c2f5770cb3e5a50cb2cd6d50c14e6e8cb28e15e2f42d98b33c4942bcc316a648db4f56f)
(k 9 15 0x19e27c538952f426c26d4729617aa18a1a9e5782bc2bcb74cc2cd6b12f28e7d82f4fb1bd0b73ec2ac8f8fb60447ca18d29f61f6638cb5b4af53c89897863a9e618a5825cc350c50c62a9e1855ac594fb2beb39851f662d4f18529e99863a7ec08298d1b16286368a18fb34630da52b616659c1a453da52ac58a8e16e9fada19d4cc5e93f1862caa7861a9632d1d3fcdd1a612e0975b4d118624c31c3b89753c6049d02fcc795a16e52a9e23e6183153f28e8e88e8a518647c9d3e42dc9985b44e91d04b97a6889518d2325694aa789991d14b494b58c996318118d64d330a550d4f2bc2a450cac9a228e998aca962da2da52865a3a594464b6b1ea79fe7b9b611f30c1a22d4bf0b533c61d2f44c0a930a6e8d28db30eb6a8e56cac87da962da51cd13fc11f274c0b1a31a56856aca12a5c434863cd2b02c29653740549b6c09fe24419eab94a1ba57afa1f61f6578c798a18a444314af6941526e8db47d6d53c55c6185b5570c54ccdb0a78fb2966e84a98a2ccaf19e159314ab9aa19e4fcd3474f3))
(br 198
(br 158
(k 6 8 0x2b231c5b9e62b2758798eb2c697ace284748eb09516f3ac6899e19e344db55c3022c6ab9862d430cbb89f16e2ae6d9d6839f637450cdb1812de758acad61aa3acac94e0bd354b50db06a95e5bd59344f7)
(k 9 15 0xafb021932dea791f1631d68386d9ee2de2f46d84b856869577254cf3a44744b9ba7fa860cf1e636d1d02f5433fd77053ade758afb021ba3cc474d31d60cf50cff09736d4f4fc53d53143022d4f3fc7d92e55c3fcc706254f6043fc3fcc7474dd0c79ee6a87f86a48c9fe286578c317257d4f36c1e61726d8a753c639a6a583ad0707131e14255dc919b1ba1baafb021bad296f0a134a31e6059b64d4f02dc7d9ba4b8eb0ff165694f7075a0e34c41cdb04b8b7374ff0758da2f46885e9da6787d9873dd6f0c796569447d711635cd9350c16536c76863863a6661ceb57c3746a8d31b60931b6399d6ab863c36cff61cc998118f23a3545c5652eed2a9e9fada18953d871ee464464bd11a7f8639a614e3dc3a4c708ea9629e6a4b68b72f4dd4bc46426c8c8b753cb686d9a68f81fe6387f9ba18e69a9629e6d8eb57c3dc36c34cf304d9d29783a54b2cec7a9eab8a595f54c3441d6618619da1dab1a0e17a55d4f0b69da8f836d4f1d67b816e5b4bd3747685b8b69ba6886e9ee1ee344619b67fa8617e31c6986896e1da67833c970af31c5b8639726d841c2e5570a531d810db18e4987d94e1e636d6f0c714e2dccf3ac181374a70469ba5b85b8f31262ccc714f36c3a26a4b6ae613e234bd344ff4fd6105c45e96d12e6384baae1b6c7a9e1aa36cf70c991f2ee6385fc6d94f31d5f09317a47cbb86057716331d5f0d355ccf1770cf3b4638db3fc8c8f752c2be638db0db34c1663fd5f0cf234234b71a6768614d511d34c18e5a8ed1a2b6847468b4a5b9e61a609329cab99e41c6384691d2ee5b9d69f867853c7d8e6aee679073a458c55c5947b87baaea5a9e4ccdb0bd1aa688678db23e0bb30d070a599e7f9da1b633ceb50d59))
(br 158
(k 7 13 0x1f60cf30c32c678b941c28e0a151c6d33c5b9570a11e697a2676851db118e55c619b615e11649451cfb26c698ab869a0e619d209532e5b5251f67b8a9869855daf41c6bd2f02a55341c4bd5761cc308d05c8b736ca114e3a84d94a16658c8d2a45e82ccc713627c23c5099e316538da768ab93f19309f11a69a8e30c1b68393f60cbb8b98d30a3b4a548bbac667a4a16116134d4716f19ea98a39594fc54d2f3eceb)
(k 9 16 0x9d3a4768eb57c57c6988c95f36c1545c5b5036a3a23a4e99b1935ddc133a46547296be8be8674ed51c3166743fc5c9daa3a4a4fc3365dd7d53da50ff13f064b4aa389993f29eaf9d612e32c8383b53f28ebd9d217367c2bea39d64643cc695475eccf13f11f14752d5f2326d81b45eb7a28e47ced0fb20e4fd1d34d850759ee0a12f433c6d9da6942847d9a53ac2f4d30bd14259cdd06d9d634c14e7f9ba36a9e14f33c638f312536c63cdd03698f23e6d8368b3b1e6ebda1331331b4dd1da5981ba3aca11f2cd86da4a15736d871533ec929d631676892af60a136d330929d661d5763c1fe6e8c39d659b7a05097a2944692f3b42342852530e0cf284ed1663eceb19b23a1425e847d4f1da3ec8d37455c66d4f36da551c1871a6798c5831cdb28457cfb166758da1fe15e55c7595f29e369ba0db1f67583aca791a698d69da16b474759bad2a7eb6857d7d35a3e44bd8507fabeb38f706e8eb29c2be2bed88659d6c296d3b41ba498f911d07bb4a7597a7d88e8ed16d1a634a599d692a8e1a61ba8c95f19b5b55307594e0d32345689d0eb2f43fcdd3ec614126c29d676812627d4734c3acdb4953f0538e96b45b8d29da3743b42dda51ba16e5e9a60d2abe66dad5ec2ce28e74bda1d2d28255a50c58c23a46d33c33cc98d31ba7dafa18b3ac17ad29b659d250fb034cfb615a55b54f5842b42be26c549d65e857cc7034a7daf67f9ba34a678d308d2da1f6d28c3a3a1f66e9d629e24ab69b69f875aa62be70c638be86d8e19feaf9d21b6ab836d4f0c355cd30fb29e55cdd52d65)))))
(br 90
(br 180
(k 9 16 0x26cbd0b732a156b681f4cf12eac8a38b896ea184da3a5784d84d94b15657922047a8e57c23ca38732ac2acaf16d3162de558de2864f4c309fabe23a5dd472dd0713e7a81f25792215a2965f4ae98a30c4dab20f92bd6d0890af13e9f89f98e7a867862a7e8e8294ff2b23165d51f0c714aab8b788d0b74f4f50ff2ba889a21360912b45996d2bcd53cc13e31c52ccf2ca09f2dc732f44bc25c2252f14733c7d32c31213e9297a26657ccb0b70cb1c51d2942f427a5b44f54b16d574bd474910c7097a9e0fa6799631ea382f25fa8e31d5744c4f429431c93196a785e89e95223aa5a5e618ab8a094f4bc6954705b8978a79ee51d8f64c64c32638a9e29ec797a27eab8c216e16e12a589f229e15aac9a24b89f84753f4942dc689aa1b35b43555928e388a7af2ae8c785989719e2f46aab2159494a515f4754b2bc51c1772ed3f13f53c55d3d0ad2eaa396e0974fc5495f099952152afa9e1e630d4b04b96d1c44f4a904b96e2a57551cc73d4e3051c8b11d2544082ba92aae286be8b71dccf0ab86392e679261622dc2dd4f0a933c2dcada8e1022da54a5e6585b893152ababa7185297e678c30a916e12a1265b99e18f51c9f9a67d818e5b85d4cf2a4e31f433c2bc5b98738c5649550c29425e25eb18fad79961965997a1ee0a94fc0a934d3f55cb70c54bc122a784956d5bc31e4892e0fa1891f56d23a5499e2fa18a17a54aeaa39f217d071474575956c427e474b70cb3fc23a5b95e27a23a9fa0e27a55c5753f29e63a4a05485b947695bd2f4be86589297a8eaea648324c31ee57ca78838af0f715ebaa8e065aeea19070bcaea3154714357ca796e038952316b796e16f1524f4b715e64a7e29e03e96e9f95229e4b82a49e8b32f2d88548bd2e2baa8e639ea04d8b7614bd31a286be864aba2fa2f4ae8fa19231cf5444eb)
(br 174
(k 9 16 0xa38d306184fa266385c8b999e58c2e455cc35b4ed0ab34c57c899aa838618911722f407d24cc50ca8afab23093614141c6a53f1c4296b187127a489d20bd09b31c594c33a488992362282ba9891773a4cb1a27f830c53c9133c52cb9018a6392ebb9d21591330c7324ff3a53f3ec13e4d85dc9708d33c25c9b09f284af0931365c9ee07f92625cc716e29e1267f97e12e8f80ff345112ae4b91f15ebb847c7fab63546d0c91aac2853cbf23a0d32e4c71591aa07111e639a618a6495e04f86d314af2227f81593fc97344b74fc12e296c58c35645098ab297247ca482d9224443ea9e0b68e8be9112ca51d1307d1165645fc8894124cb28a0a3e7f85c8c52bccf3cc1522dd5b0ada92a38b28b68d794b565570af2ae30d490cb2ca2f2ab94957c2265b4911a5332ab91d172a399e16e2ee4b9ee0b71cc13eac8f315933c1c4b72bc2dca4857caf1d2ac9222ee2963ccaf53c2bc284cf2e53f38c27c13eaf98e3fc15f0fa7198e5b8c30a385494e2242547d0951865fb160a90a63d8b712a152389f61222a43124a9412dca133c09333d3f0498f32a66783896230c5baae09113f2a4cf5cc0fa0fa488408ba362244ac8e267a9262856c31cb119e6282dcbd2845c83e8c528e5499618e362312b681c4916a44fd592f423c508c732c2daba8b6b3227ad89891755e5570cb0614914fca399e889da2b251c27c5654f093136162af83893ea384998a2b24fc2c547244c709f41c09f26c6298e7f9d20ff4445c4bc9532beab86c4c29592f45e45e4c50b718e92aae1852e433c7d445471652b23521a95cd710c55942544447d18aca8254b7615b112515e0fa88b3222254a7e352222cc8698b756454a7a13e4441f4e90c22ae3064a866db351c4fd196c4474d495957d49324eb)
(k 9 16 0x7191f18a6785e4cf57c33c629193fd4b1ee1d60ed55caf8769575dccf23e1d6354f750c474bd86291f2f6c28e68678ff23ec2b4a1daaf876876abe5ed7f0d492e0ed6a59319ea186952530a19f3b5cd32aad97951c0f366c7a95a19e31c6147a8d2b324f9da1fe244758489a65e8579aa1993d51d4fc34463d071073ac38c2a4eb0d109f34cf50699e633c71833d8b18a75aae33235434cf517a345594fc57c57ca155c976cc25cbd30e7587f8cf32c2dcd103458f2dc2f2ab99e718564f73543fc8382a4cf20e3fcbd3b5430699da1a62dceb1c61ea688d50758bd63c38c314664bc99e75aae47c3acbc996055a0e2dcd319131c644cb1a27a95225e2ee768d312f1da2f2ab8f333c688d55bc1d6768f51ee3e444c6e4769d61da798a99f66785e4cf18e18e7a9c615738c2c4af17a3d4d10f3172474d525d475b41fe568eb17a1a68e8adab21995646191312f2be34cf523a17a7fa960c341c7b8ff19e1193246189f05487d177315a509764c8c96f33c475713ac6a8679c6a1aca30a3143e8798e32b444c2a4eb062cc88fa75b7a5e85e452ccf1e4548e32c637a489da1d658c63c33c75abe3e457ce325c41c1d6d58e357c8f8e62be1c65e8c20e357c5cc6589798b2865e9d65486790706599e75833ceb3dc8faa6b68658354bd3dc51ce3475411590a1ab2718719ea1d289889854ca393f09f16e569a67a8898ad3a4124eb6f42b6ca841cad1c62a64e9ea15b4bc1d697aa620eb78cb9a551d1305ba0e47d636b44bc4bccf8a19c633e699ea25e3ad8b1470cb4bc718a39a633d1316519b33d595f425e33ceb1aa1d6698184f522625e75b261c60e34fc7596e1aa8f875a0e39833c4bcc53ac38cc70bd1f21127a9961e668861891354975b549)))
(br 84
(br 180
(br 117
(k 9 14 0x30c2749e98e13d32c6396e17e34c6d86d8b115331c51c6397738d9d04999e1ec6393606a1c436d8b29c36c13e7198e2a6146b18c305b0d28f6af9c66789293328233aba94f028eb6b3a53da5574cb1f414e24a29ccf6f4494a78d30ce99e53ada1a67185b4cf15f2ca7f87fac6658659eaa18638b70710972c60ee389361ee5f89f94729c38cb733c31c5f8b734cfb2f424c6192f14f28e28651ca73fc29457c7f92f0f65e98e2fa18e274932ca29e7a86386197e25c18e9294e5e9b6038b4a2ee32d7524a2ea2eada3888b1773ec539250bd1f44fc4954f5b40e27da8ede851d4127e55d1d092a7e51d5d33cc50574cb13a0a33fc978694ae8fa5b97a13a5880fa50cb732c1dcbd234504db05ea8e0892dea3a6628e28ecd8a3aeeae87baa61532f54309317a17a5ba8238857cab96512f1075049f8fb24dbb1072822825b8fb63c5d6745745045050756c5b55f18527a979572a616e112ae85baae24cb2a7e16e6543fcfb282a18595b530a2bab6a9ec49ba2224945f4928444baa8e4fc7d03ea4a9eb7a28e28e4942aea19476749d19d13f1f55d02bd3f286ce9baca81f65e89d6143e8e0afa37457434257cfb071aba3ea8ece85ed5d1473ed3d6040fa18ea7afa1774953d1ba7a8674c28ce87aaeabc8fb51c614aea7e1574fd250aba4a30d3d474c9)
(br 105
(k 7 14 0xf30dd0bd33c388ab16e224cf31e24d89374374f91b6a781b42b48e99e628c091d11d6242ce9f9475b4dd3ccaf0ad0931e62acdd07d8f333d1d26c19e6e8db44c3cc648bd30c17a5b54f1a230c28e5b46d14f4745e86d9ba4f4c70468c347c9e96e0348f929c8e85693e6d8639e62ee474378a71a25ba7e28e2dc6195b0db55c5b5531530ba956a3a660b751c6da7e0c34953d41cf5)
(k 9 16 0x1fe1fe0de5789e9892a65b4f514317d24aa593306f1ea23aa78449fe2665299623a1eaa78af1fe5397a12632c5787f8a592e4743d4a791d1bcbd2b44f4a5899a860f550cff15315a594a1a9e649b616d2942b46593d1872f42f54b3d4e3067d530fb32e28ed2a3a26634451d1d2825756d0518d151c28d5d16d286998aea962865b5413fd9d0a0a9615e15e644c2b7a60458cc7ada2da8ea9e0cb53c688b73d45045054b0b698547c5198b16d50cb3a9e34aae9fec48c096f05e86f36c1bc6146d3245b9ea29e4cc9e8cd9772caa18a7a967f86754714b29ecb96d474604ca8f5274ad3740f72dd1d1863fc38ccb0c31ba41c7f8cb3d46787a9a205e9ee8e8a585ba7e2867b9071074f4f522631257c52cf72827f9b65d856856ada08f474b6837a9e0a7a227f91323a6285787d14a30caf9926d84cca58de9471ec9f8975d4ad0da2fa4e8a394b29e8e89994b1914fc1191ec4bafaa789faca5e8629531a557c57d5704197aa393f5b455ca3a7a6d9ea0fb0af23a2da7a9411b45b89e995274ad0839ea67cbb87a9362ee52cb291d2bc2dc346b68d1a3aa39411651a2126a0ab61654fc5b541574146d189352cff0d1a8e52c5c54144d9d16311f1f65b54f2260d21f4282b18da0a31f43486d694594ae96d27a388a093d2cc24c9d3fc52cf5624dd06494a0fa6e8ae96d0d12b425ece9673751314f30c13e312494a5186a797a0af17d27d4719f57c3753f1a51ba31227cbd53c37411ea397a13e9fada28e16eb58c34f4f538cc7)))
(br 174
(k 9 16 0xda2ae6e8c33cc8e9130b936cd311f2261412c6839760cf24cff3b43749f8a78b933ce31890b71062ca5196eb29064cc51b3a0bd624cb4ccc488313632c1f4a31c4624933fc53c504c48c489f47c20cbd0dd28cff08fa0e12a67986768769a60659132ca2bd9d08314644d893743b54f36c2ee2962bccf09337448a9e18933c13e678dd51d1314f2b6619c61fe53c1b48e8a79723fd3f0ff09353cab8af07d3446487f9da679e66386d8389ba3cc0d133cdb071147147126638a306b4cd9d374ff0e30c72ae6797220e14b2f44a99e8e9ee3162a65bd852e60c75cd5f0baae6b6836cbd0b71266eb3a0dd67464c6598a7f85b4c497a2eece9ee0c954c374ff1af55c5dc5fc64aa67b85e8b68cb16ec48639a10f76146eb020db66c31cf355c3245b4c74454f4cc58ca989f16e0c92dd771532de18962cc08cdaee0ed5dc649536bcb9aae6784985b46756f36cbd0db32454c9f07130cbb8b796e8382f4cf1963742e26847d302649fe9e8324a11ba1623242e4a1302374bc9962ea4946295e13d6046046c4c0aee375850c0aee928d09815b4bd03157f17762c9eb621b330ebc98b0cf3157517717a23a64a4aab8234b70dd31c2dabb99e0cb374b10c509f31ced19519734a32acd95f32c19520c7d2bc0a131c285771bacd98718357d813246945edb13423767245dda15b457c4eb025eb3a2ee684b69810a10cb19e3e99209517a7d8a131c16d27cc717a2dced4454708f19e1e633c719721f623cc70a30935cc6cc2dd8336c494b698e1f66985dccf1620f624c5b98e7197a0f63fc284f316219b33c930cf5cc33d6515714f2da2dab998e6d98a146302624b70ce8ceaeede8624bd162b685bb2a0bd675811c4dd0a111d28e57d8b3425c4a78cd87199e23a638b991d2dd77050a3ab286bcb9b2e18e2dcbba321baaf8a395f16e33a3ed776158119d16e44471893654c94fceb)
(k 8 13 0x5e9b61ee7587b98e1da34c6785b8d10c70c72f4e319e23a6daae19113e7187a9a633c6dabe1b62ee698c5069aae67831cfb57ceb4fc1b65e86d86d9532f4f70f738c09755caf9d667847d5f0b75dca99a62ae38c7a9a22a61d6698d13b5430c70f31f22f4d30d13dc7f8f36e48f89f98e6d82f4f50d10bd3d4c738c31ced0b907d30e3362a6c8a4a5e82a66797a7d9952f21f61f2bc865b326282f4cf18a34ccc8b719931ced3ad47061a5e0c53e4db11d286678d306d8bd3d434d1d4fc1465e8be8ff07b8ff6ccce8c32f5433ad650898bb9d676889aa659456871857c8997a3459d7443b43b5630a198f30a5e85bc9797ab19653adbd0ad6541eeb18af9c62c67684bcbd0f720ec7833d9d0cb0c7a8e5dccf26c674b107d97a63abe7580c7a8e674cf14341cbd3ac6391f54d6d028e65857d4733ceb1530db58cf70eb34cbd47541)))
(br 174
(br 78
(br 117
(k 9 15 0x1b6c285b92a0cb18153c1fc9f136638db0254b131cd33a424c6995306a4951a663abe1f65b8c30e90a114f31c710a094228e8e96e17e699b616e53caf82847f24c4f8ff32cbd0d88cb3fc3d82dcc70cb3fc9f8af24c126639e620e6183483e8a494e4082dc8155c0c4b9081124b485b86d2ae488799426d98a18a1c4655110b718a2c449062989124a102dc62902234588c3125e108d1b60fa584c48a12dc618c216e11a2e6444ab96eca8c30f719658ad21621161ac7497e31c6d8c30cb18650b026e841cc52be2dc4945659d0c42e43ea221831e6bd85e95733a444b71a6a384d8b74f44942f46942fcc555c55d191246559d222525e10ca8655832dc162c598557c8e87f8b996ebba7e1726542dc63a22336444931961725ea9e2bc6593634c5e855cb92f23ecb70b717e628658af8fa0fa62995674112b897907d6751151c3145b91904fb4aa399b1a957c5883f895475496c467417a9f95728e8e86999d2f628ed28ab98aca8af925565691770ce8a798618ebb8fa27cb70b75642dcd304d97a32c578a14741d2ac874a3aaf8a493f464610af9d22dc2e41659d14216e26c3ea2213e15e69857d475ece97042c2a78bb82fcb727d3f1533dd19604c9)
(k 8 17 0x15e79a7e14f3cd1f20e69847c7f90731444c36cb909720e4fcaf06da3a5f85dcaf2264f9a67488382f4c334c5c9da07d8e953caf11f30c7f9ba14f13d4f4c360434a223365dc6f5710716059d3127f853cb70bd9927f95e0b7675133743ecd31aa18a62453ced36c0ab1f441c693142be838649fe4d8af94f23a2be13625cff5dc4745c89b41c2ce5ccff08125c3fd0717262b621130dd3fc9b23a308558499fe6241fe6e93f09341d5f08395e17157c4f8b13fc7160441c24cc524413e8989f95f28e5dc24cdd2bc5c9a6748ab89f9d23247685c91d06d0af1723155753c619a611d4fc5a4ada9e6a9e663812e17e1f45085095e8e96e1472fc12a3c8a12bc9b35416ece8498c719d32c7101f5195846a81f47d96e4d87fb12a79ba2e4f7))
(k 9 17 0xc50b70f3314a136c2eeaf83b93628e524a096e14f55c2844ba925ccc533c13e26c5f9d60a127ce30e334474830d1f17a768748f335416e5944f9fe1daca96d0ed564bb8368bd1da2854f1d66298e1b638c6a8e91a25782b2629e63445dcbd05b9a629e16e2be505772f4cf3ac2dc6985b85b9e628cc536c1f6678c507d87d96e5e8679e6698618cf11a0c733c31d4f3364dabe6786295f31d5720e36c7f97a0610fa3ecbd2dc31c6d84fc4fcc705b55cbd33ca13ac09331cf315e18e719a21e61473cc8f8c51b63ecd3354717442fc1fc3898e1d22ed07038cc757c468b7146314cf0cf1b627e33ce30b296d4fc33d4f3cc8395e05f8b703698a57a7e24a354cf3cc14f31d3f06298ead89f8628be98ea795733ce90b91590c0ab2bba7e71861a0e23e2f430ccf3b4d30b70b733c63850831c31ca11c55f0930cf30c8d0bf1772be7d9a606d8b624ca10e31f453cfb2dcbd15f0cf234e908d18e2f4b10458770498e25399e41c55cb298e0b65b98a75b7623e2824f4a799e36c6a84b89b18a41c14957cff05f4cf314284d0abea78a493d41cc73a43422dd5f38c2c476816e6dabe33cbd031d7b5245056531431c16e5e82f4a12da314c757d4f3ad63))
(k 9 15 0xb750c26ca185e8f50bf5642f44ba9e1ea4d84a87d2bcb73dc2dc57c5ba0e6385b9f606354f464c73cc16e7a853c6458d0b74f4ff1193d4c70c097e31c684cb0ca8c753caf0638e2528658b597631cf53dcdd0c698e3743e4354489ea0e62cc7a97a5b83d4c305ea4a16e14a5ea9e1252f4ff3dc17a33e7a84f9922966a9ee57a860a552c5d8c30bb3d4c536c31430c0dd47caf0dd604f30579ba6da9e44c0c54fcf34741868f86d85396e04a95e57cd530c30c4a95a8384b9ad38214e4898e14e1867c98a12e1860de92a0e5e9ea6986185b8bf0bf62ca185b8e620e4b97a2ae0b350c1ccc52f44891d11d504bd28e17aab8af2dc7c82f5071433dc639ea6d87f84b93d2cc16e4098a658b88bd2c450c9e850cce8925842dc83a4a445a514f14f2dc6984d8af0ff16e65a861fe4bcc564c2f45849299617a0ff2f457a4a629115bc0bd5844ab4a28ece87da7ac09920f531c658638952bc53838989185584655110c33d56f0c90c90fb6146127ac086159d07d30230aca8e205b95e4a98558453cf518d44497374eb)))))))))
(br 123
(br 156
(br 131
(k 8 14 0x1720b75dc33c5b86327c408ae96eb989da865d99a0489466797a2ba334c115d15d2ae54c5eaf26589295d0799162dc62d592c65dccd0bb8bc8b13cd5726c266ac97a077b1626630aa09595dcab09297a918594a097a6785597712533ccd1412b25b9ea6982dc6598215d2ae54ca90b734cbd13b2c654c4ec29d530812c4ef1731665e4b08b9ac65b85dcb734c4cc5f45baf2a199a7582f4255672e42f4b19360ba95a5489d1651793d45e4eb1725e8478ab9a619555d432ca2a634c55d435e4ae99a5385284d88f2ce2953b1723d41de34d5907f3ac2765cb12594bd0ae9a6102b289f335250548911ea26c4eceb0c4aea5745e5a5286b197aa09b63164ec58c3e84585b9591ac2a47d2c6578bf8af182a285485e8fa2dc609d615234ccd5742fc59caf13e28a574305592ac18f59d7705793eac9632dd3304e84eaba448b107d2a5410ab95916e9994150cdd)
(br 145
(br 174
(k 8 11 0xb296e3044685e9ba18e4e8779aa1de2e66395709d34cb95642ae588b71ba1ba54833c6e94634c2a4b72f45fcb984d5596745fc2e4af09514e5eb16609d615e3040b9234b72f4ff0624b39726d8608a33942dc588ac8b73042ce60b122a4dd1691462e45855705b96213660851972c485884aaee1623e8b583eaee4d8b93bcd50ab88f167584b90ab972bc8bb95730e4d8b48a30c15dc5cb1669a761af1f44ecb28a71161f58b0bb93b2c417a4793b22460b3a0bd276c58d98c6acab38b395932a5dd5734ccd)
(k 9 20 0xbb0ff172638e30bb1362bc638779562dcd506e9ea2867f8b2ab2678cb9433346943d543071b3ea98354b3a76ab8a19fe1725cc9d9570ad16e2e4578b31fc1f4478b32ce54c3bd652ad59062c9d8eb34cbd0bd33c31cab9ca2ae3d4d55e48b036d59047ab2759822e45645bcb08d32c67585b86d15271859d5936cbd0ca9220d295e5eab23d4564519726a811e758bb97f2de77ab22ce6999a0bd6747183d4eb17a38c3324f9b6bf8cc9aa2e6354588ca972598af0af3545486695a2c45d4b95fc2fec998b18b5d4bd075afe2ccc117f1c6cb8758678c59a67a8b35bc0c1634d517a15e26c1367a93e2cccd5dd650c69aa0af33e9d9b6b3a86066b02594c11722ca5e85a4778b28ef2bccd5dc1a66a85c8cd3ad630cd2de17a17a758d51692bd7f564165334db0eb2e45a4244bd1721365d9aa12218f4fd690bd156b79a617a15a3166a92215a2accd33cf552c0b726c26caf2b26a8b90bd16e7a86547197750c5b99a2b267811e50cc106d3425e99e0d093ea199a758684f51a1334d3026cc12b44e85697215966c4d8a1aca5e8b38ca8caab2a199a6daae92832a4999a066a9650ca9b1617d2ca4942c4448a95d4cd0eb295772f43ac5e9721823743bccd2bc2ae6d8bd09d1226a834d6537432a54877aea1572a5693342e4668c58cd2f4334ad16935434c6aaee1aabca967a86e9430578bd50c5b99a7f8c680b735469b4ac5a7e3223341eac8b1a5843557919d2f2beaae0db2f25f55759c31a3fc1ba334af5dcb7a8632e2dea197955d654ec2fe6d82c8235991b465c7797a668c284ea86694d509aade69823ccd0913559504e8913544f4c10b934c2f43c8579826e8698ef3356b564a71612a6027cb715a6e85b982578d556415eac97215eb1827c26d653045c8a19593542dcdd4ecfb))
(br 146
(br 102
(k 9 14 0x2c64cc498cb0ab20c7986582c4ff14f1694fcab0ff27c529c62dc23ccf067aca29e659e654818255858d3f5ccc396e4d86787f2665a43acc588923c930b1152678c796eab8b09631612cc4796718f18f5a43d56b62d3f0c5ad210d5a58d53c2769f96963c931692825b82dcc15ac5589d93e1752a45689b33c3ad7965c2f459cc11660c124c468b713e2cc790792b45a46095d2740f55a54f19b32aab95d067aae31675aca54b82698c58b983d8c79262dc60b169d8316ab82d94b5fc3056b2c2479b616f20cb594f1a608f11269b160fab999e09f38c20ccf1953165baee2ae2dc6d96b1771b67585cd7733c106408db52c4ed5d5e4ef0bbac659c5dd7531a19eab86d8b1a7e13f36cff0a90db2047f9d60eb3fd770eb18d5ac58c931fe36c6999eb281bd5dd655e42a455c62c59aca1527ab82c68c6b42053cdb20cb98d330e548aba1aca87f85b8ef08333c798799c6bb81524199b55cb996730e9db3ab48ba999067acabb86785e98b5a4ba9831775ccb384f8d19fe33cbb8b75fc16e33d772359d14f1735fd9556543)
(k 9 17 0x7916e1a62dc294a94f4152614db1a64e81224fa7613e13e5648d08d2dc27c126cd98113e58d0d63cbb92a069926b28b2b1e13eac826caf5dc8d33ceb041a762c646852846a86678931de1d44e9962762bc2e47fb362ae56432d3513b1967c94a09560450cb91fe564564a527c0aad48b9594db0eb059d3527459865a867f8af0d32ba5c86d39cc106798218116326a4d89aab22ea4d4ac8e218117d53c69172548579de608549ea6d84f836d652e4ac8549ea6995a0cf304122609a6588488a30a309994b2ea6588932c32c7d0a32e432cb71bc4cc6797e548a185dc6f17e5192204d9754340debba86679821fe639d62661762b25999e3041363fc891662e4609967382ea4d8e730433c9116e2b23ac549720ae18b4fc609362e4684eb4ec2cc0b36f56930a594910d2ad2614624912242ce4896b5d44eca93d4d30a914f2ae29e2faab92213b31669ac2352166c08c09523d56b2b2d28b58778a95dc7faea574369c61d62bc2bc34a861de7a87786248f2bc4d9122941a425b12398af0f526c7f959224624a55a40d33d48914a9f8699722b21a65c9664e8368369121940f51ec3fccf1d6378d20d26980861e8451bc34c5d0ca224b913f2ac5295212a112274286b29366a46905799b2241a6349361fe4eab2294c136cbd01b4b10b4aba4e8c16f4182bbb5207b1f23c88965429eb4ab217a34a635692c655c614c689d17a3bc2e65b9852ee32ab5b4ab08b1aca089305592441e42b49104992213a244b73e41364899e08d4ec4ec913043043049109133d592bc2dc14f5758d08d614b28c2ab26085acd31612ca2cac49222ba6d858ca3161244b718531a60a7e09158cac99e5c8568b485e98d614890bb13a2b4638b74fc28ccf1852e40cf2f4c6867926b28b70bd3aa17a635855a4913d4d5))
(br 154
(k 7 12 0x12e6d92233c758758468569b63ac11a4d99ea798217a17a302bc9d6548608609b6528738609d633cb10ce94a30453c9d06d2ae53c1f5632a4448349623041911f4ab952184a56f57d1612d60af3045e89d09d2dc304b0946a7b026e80d25299d1e4244b597a2b559)
(br 161
(k 7 13 0xbb85dd571cea78669fe0c159cfb19a9d96b1fe306334528739a56a54f5858d05299633a5842e62bd6150416e61c658af584a73345c85dca78b199ab09aaca81c42f46e93aa786a9f619a58c598b49aaca87db3aac87d82e4a71aa335951634ccb5aea0dd352608bd14f2ae1771cea7b52d299509daae1ce36c67a9e5c9591572e61829d8cb067a9e73ac619d05b4eca72c633a5cd33334196b59332cd7d)
(k 9 16 0x2823fc1ce9faba5ac29c2ee5fa66ab8b98c68910c13ad770c12ba2456b15d2c25e5574ec1225e8beaee2ae2f5790911ca122224d50d539a60ac21852f43058109797a5281e4d565569038caf0d539d770b90c7355835754f06a9f61aab58274dd0b93541d69d9820ab14e4e99a27673aba15d4ec35457ab24cd5709d0bbad2998c098f1e638caf133356604930bc9aa30466a760de61d5704998e73a9e19618b266ab829ccd19532d532c61823354f0cb0cb3355d3ac574eb14a658b306599a558658931665b855982282136ae94f33c28253ccf28ce50eb04ed952bab199a31ce30eb075a964ec6049ba9ebe8a9852a9ec29411a5163664335c107d6855d374a965c0e509d31c6797222462cab8d52c54f04e972ae81aa5c957574c10574dd5042ba6ea762ae528718529d118d604dd0e89ba33c528b198d604ca95ea7858c7395732c679721574cc54d792822fa17abc98553c1ba3041d59d6f45caba07d32d953aca917d2c60bd3ad792822c6b58ab9955a41e660d3b0a35ac30a9dac61775e417260a766555757433cca8395795f439431ce71a91a95f4dd1aaae8c78c7b1a604abad631e6056906daae60461467b1e1b6354e758d4f26d890cb055996998bd0be977574bc981053853926ab99a1332fa6697a39d4f1750c292255cd50932ae608a78b58a666ac612632c6e8538cd3545eab231a17a5182ba51a7e1fcb90b11522f45caae31a55c5f54f0695742bac69572e4c10db2fa5e43e429c891822d8c68a71fccd0655a530217aaca7e5f463cb18bd161695851f214e34a7d97d304914ec28229e9997a2661a55f54f0b909db422dc8d57453cbd30431609f0d2aeb5231ac0982302614ae952564dd17318f17753c5ba6627611e6d89f29ccd3acd3))))))
(br 162
(br 131
(br 96
(k 7 13 0xab0b934c34d5d09f16e7582544682dceb1b64f91d046aca2ce23e6d92a5b4b90b99ba2ce7995eae8de2ba6592e2ec50d6d1664697237425c33cbb2b436c469222c61960e67991a528798a509716d1de4f8a511f23cdb0a50ea2444683aa3e5b99a68834c26cdd60411e57857ace28427c5bb022d6b9aba15613e798b733533)
(br 102
(k 9 14 0x5d85596e1563bc799162cc2ac32cb70b73bd330bb14236c234815e43bc50cdd0eb0ac9d65b8564b73bd331335b44913e468cf15636c5b83748d2044e889574244d16746744585ba921e61a655832cef1360ee588cb3cc5b9a64582f2a496e3eb8216e12226cab2d432ca184f9b63825a44896e1b6699a226616233c559a61e632c699a21965e4ef04d8fa1a23084fb0e1a2bc9b6b695a16e3327585b85b9e6688689b633c558d98579435ac999530a9a667584f96a196294d10ef0ef16e689b6ee8558cf081056922204ab11d2dc3934c6845a8688c5ae6b5933068a66b49790a51562dc6d98f61d6d5d42dca98f309f1730cb58cb728e34cb507993650c2ac4d91a1360c72dd73286156234f31f41962ad6d34d6b0a11363bc698b72ba2763cca9ab215654c234b69e616232c7a9a6a38698578d31965b89b2a61a633c5ecaf3cc19e69a86b59160f50b72bc509561770bf5acb72a62accb0b69432bcf30ab1472bc9f4ccd5)
(k 9 13 0x5b4678ad0a50a52ec578b10bb2b432cce85795a31d3309b574dd0a126c971561420fa509365b98e12e4ccad16f2c42f650c7d13b1364597632c458f35bc4b8bd845a865d8d2a661de2e65b8a1574af354045ada16e3eaba27ab884692a6a8ad2e42e4569362dc2ecd30bb234475a52da1f2524235990bb694b68fa12e1675b42dd9d3e45d8955041a64b84b9562dd3335423425c5b47d354166348bb0c79762cc9315e569a248832c34cab16e16b23a5ba821ea26c3d5692dda503bcab3d56f0a18d35acbb2ba4581b639826c732acb717b1332dc9709b0952925b97615626c5d822450ae64cc285632dd5d1f4d509730216e13e57aba18426a558b109b2dc5fb3a16922c5785b8fa26c22c99ab217e16e57aba6a84d8604974ccad3745c93a1721562ecf50f326c5d4569a215a1566998e1a23d4cb013c58cbb9767a95d34ccf03c8912342345b54716d24caf058c4b996574af1225b8b79a628e28e2dd5d26c2c64d81965bac6bd84d9a616b2e427c9b50cbb35426c468d33acb5)))
(br 142
(k 9 14 0xb319d2dc4d85b95a6682d4cea3253c1b68caba26c53cb73046981cc51933694ae96907d374db0aeb4a4f8b195d2d24a89f97716f5644fca497319eae84b866996b49de37a4fc33cb71ba33216eb89822f20952bd9d1ceb4af6bf9aa0810cd6646d4325992d4b88529f26582d432d334641f65c4ad34cc10ceb325c4d55d40e32e6b48d50d558da51650b70c9594fb0cd0b7354b2af219a3556316319aa7af60b8996a79730fb54c11666aca77a5e0d52ac1824d9761ba798669660c1374cb1c627e5a4951166a8cd0d532c27e6a8b7b2e0ad27e3099a6d85d85d9aa1992e230982166669ba5b8284cd066996718dd09509509b1122547d95e32c574a136cc14642ec334bb8f932c2929f85e56933417328d5d0e333577354ef06085a58b35408f3056f65d3b17727eb9856823d3f355490b332cd35ac1b62340e7464cbb9a4a96730435427e33cd557431c5d8d53747d05b8eb33432c5b9a62e4674dd0c919a5682dc62cd34fc6e9793548b0e099a13a334568c96c45c4bc8d335439c5b8a31b60e669982a78ba89b18218273875875982334b70a48b74fc679aa0cf3543accd1f2304d32d557)
(br 140
(br 171
(k 8 11 0x508518cb27413a2d4f309d1722d4cb0ae9ca1924e83e88b1a6668b52dc5d0dd0dd1e4275b115d2d4374728c96043944e8c0875aba5a8575b1184b71c4394302b68b696e274b507c96e19e5a99a19a294d15d434c2d47283954f52c3d4bb33c2d4529a214a33ccd0d119a9f82deb591629ec08a799a344dd2b42b4b69531e62e58b0eb2d40b72d5731e657aba1ca374698bb5ac1e6c683e4615f4604e72ca1f2b68336beb62aea9e16a2b4574d092a0bb2dc5c91a11a5b4ba97d294d10d116e27c3455d334c1)
(k 9 15 0x9b3442a66894a2e4e50ad3042ee5696a14230456ada17f23e284ab2de0d1266bb96f2dc58cbb96f3fc36d533342b4b68a105694a2847c99a16f3943e4285773359d1ba0cd5bc5a8b79ca1ca4e8ae9752e43e4d323c5dc3756f1732e45bcd32cc29e11a5784799d32ce51530ef2ba3357333c5946585695e688d30f90b69f2344a512a2b45a55304dad2b29b609326c6683595e19a599ba60ad60e55f414a72b3a1924e8389ba13a05c8e55f46498d175b105d84f99ab38b5ade13aac85accd13a345696742d427c688bb9623e4cd5d4b705a99a16e3fc2849d17f2ecb7aea2de4cc68b3a2965bc5d85b99a468388ce93a6e9960ce1e4308668da28c3349717614b2bcb333c5c8cd05999e32c54cdb2942bc5dccb2dce50db13e54cbb852cb519a679a6176344e704ba662661b4cd1a1322a784d833ab48d26686134422cbb374ad0cb1a205d92abe8da1b61841d4d13346749d0cf0fb2ca53cdb07514a1c4d12b415a2bc9734a7386694f1335f45cccead60e2254d10d1594dd3054301e42c44eb3a6047104d93a15e9988b2b4dd1a20499f22b4aeb625d4b9032c970eb604b4ada2eac68b48cf1d62e55d0d1136568af2d4674274a58a5aca23e32d6f0b3ad6c095d53c1261ceb3b0232c57857a8699829e699261f2b38b323e32cb504f8b90b92cc8d0b30e2234ad0b923e1cc9516d15a52847d5d26cd1304f3))
(k 9 15 0xcd2ba6d8b513f09b24d7b0ab1b6778524c78d2aeeb18b39631635b42acbb8dd1a56bd5d60c136ae8bbac6b996e0ef36c5a82e4e705aac65b9ca0cd5049d2da05b96a56826d3f2745dc5a9533346656d35468cc396d1f660aea08d1352fe5bcad3446e813e5baf65b45ecb6aea6684689b1755b4d50d52ea2ba3745bcad05991a669a26083055d15d19212a608cd1650cd59c2456f1821363355d3442ca4d9aabd8688c10c15753515d5b59d3cc2c63041bab19aad286a8be9a261c2dcbb0d1334bc8ce86ea6233abb8245312ee6a8334d1305650738dd5c54f0e51820b72b446872b3a334d10b7066a82ce9bab4af61ba1ba608639aab68bb8b9969156a58c58fb54cef4bc2dc32c5b9ca2a669816e3cd3f0e72ccd319614a728c109f8b727c26cc1354b504a9820c12cc5d859922ceb625b9ca4fc5282d4492cc2d4e0ad20b75dc9f8a50bb5a4910b915e6fc5a53b304ad0bb9761592445653f3422959d19d5a42c61cc5185b976bb93f19d5a4ad1f412e12a57982294dd0db1e62c65e41a4399665681d4db0ad1124f84d94a0b36748d30458cac8c12dccd344324668728b89ba658192569e639c362bb96e698568cd16e6d864836d914fc6e9aa069879b9a4a8a59b6b88da8dd5a45bd6d3054f50c3546585b9ca3442dcdd069a62a985d87286aaba2ec28cdd1731766896e0ef1ca5b8d117e66ca99960b50c1344b734d770c12a60a5304489a218253c304d366cdb0c09b63546e8d106898229453cdd5bc5b42b260b4a262bc85296a6685c86d8d112a2bcc10689826685dcaf3755d3cd57))))
(br 174
(br 102
(br 146
(br 157
(k 8 15 0x2d86349326d2362c62d612e66a8f369434ab99d60b93ad790eb58c0eb3cc6d8e32eecb9522c21b64d9690af1062ac5f88d0e309f36c2345dca95a42a4509d6d288a16e38c2dceb0e319d3ac8d1362d8d09770bf41d790db1d6b1ada0cb10d09b1f45087991a5785b8f327c3045097e6a862d232d2718538799522f24f8a119b24ceb5ec4fc448cb9611a55b45bc608cda7e5a58b2c64783542759b24c4fcab13f16e588b793e868b085489d3cc588b2b1a58d670a95e4d305d9262c44f9790479121125e8bb0af28427c2849b2a41a691849ad6588ae17616924c919624585cd9d1825b824ca12fcef)
(k 9 13 0x7f87f8bd66c36c558b760c2dcc0aee2fe5fceb60c30675b4e1ab306bfa462b27985e477afe6796517b0ce95e91891a3217f26c678cb3bd7752c48c3bc6792356426c67a9e5ac1de5ed4b16ebbaae0930935647f99e2ac1d6b99813051915926c6bc24ceb59433633d572e6779b668c4f8b99de1aa6389b564b297b48c33cf304dab2b5a6e26e6d92328436d632d21261d64e96316ec183bca12c6b59770930f32743545b4f35c42acb68ff5ac48cb5aee2c65bae60f31fe9b89316b24636cef1a61b634d6359424c698b899b36c5b5232d61232857716eab834ab4b0626e58c5a49d604274d488eb4a5b4b1ad619d604d09610e32acd4aee5ea7e08d1a55b53312331c61c24c6a8f375d7b19f05baee5b53318e5ed7f12315e67826cbd0b697a304a10cb2ee548b73ac16d2859d2ce116c5864c6999e1a6a58d794b3acc3af20db4643acbd9de9b85ec759de34c9d60422c2c48f18b26c34c2dcef09b354759260bd19e758b698136c354c72841af2f45b9d62ce8385e8db304cb06a9961aa5b4db16d3ccaf6ac23c1235b5992845b50d0e31362feb8977694c3ada0931c6bfab2ce824cef36638cbd8ceadac08bb8d321a605610830eb2fc6986999e1d6a59875e446467823c9334c13627cd336c57823cd32dd8b55d47))
(br 106
(k 8 13 0x9f2848f8cf1e4588839232847d08907d5dc27c7967433a3ead230425c4483e99e3050d16b19e48cb185c85c8fad881f50714909b675231e42256918246838c790558db4fc225071990f26793615e16c5e82d916163124524458f24da46196224112f897919d2f49b162325691333056d09da0e5dc23e22d231420b148c4f8fa33a678c126c2da6740facead2919c617214e838cfa4617ab48c136cef16314948c234498458a748c99b3a5ca7eb98b98f20f24686496322422497045a764fd231072464eca796961c5304e8f223441c4b8cf2e4ab044a1a6757104e94e4ccc12dc05b23e5c823c8f91264845af22f45884491a328a49571492ae2f58b0bdac25d4c68ccaae8f8cd94159c2f4ab8c95a420e3c8cf2d2bcada1621723c897112112b484999e09d94e13eab9124ccc1434d3)
(k 9 15 0xbf08c9d61d68e826c5b2342ec4cceb1a6bb8ba13a2c4b12ee9fb3a9d976778ab1a623a276a09b60f22c436c895b44343025a4b11f422c86919274dd05c8b111249886849b3a9d8ce97a75ac207d1124356912e16e75836c5faae2242842c55737451c9d9d6ce83d8b10e51a65b8ab09d1a513a6d8ab16233a5ead22da4343e9d61a5162869bab099617f1de1527f85b4b151ceb1b61a6558bb8eb12351c51c2c4a3a46ab8bba662ae2ae5e8aba3e9f8b399d05a92e8fa825baea0cf12e0fa5a85f8ab16e4e86887d234234558b7674b68ab8208b91a28684b8cf7343ac7d17b1d6ce96d2a45d1492823ac3fcbb89f96e33c1792a50d33a75b2e1495dc2841fccb14926ceb5ec23e504b98c94fc678a4a461792845c8509363025e4a93ad6d0b923e1dc5948f94923c27e8f9361d6659a6ba85c8274b70ce9624d8b95ec1362826596e17e6983e972d28694750b13241bac08b91f56d584f305489d93717632c6a5773bc3365a4324895b4db0891421e6bd85cc8911a5b8bd9972a422464ada7584cc9d8eb5ec48cd484da667782a4ab1d626d6d0db344496745dc27c27cdb1473acb70648ce98727ceb0a393e54cdb5b43cd7b1cd0604692a56d34c1871f4e6b5e336bc8bcaa662c274448a1152ce826c9f2a6b68658918d3524a9aee77aea09f37423e9d83ad772c61d69db4a4fcb71a60f211e4484593a778a983acb4912ce85a48917ac5adab0a0e16d3cc24cb68a90ab34d0d1610bbac29f8369695ac48d570a123ea986996b16e54d0d0b753c16e24c64a1a41c434778d35ac2fa86886b4ab0a761369b94e2da13e2f42ae4f8b6448a905b23459c2250d4dc0fe6dac66884f90704f947126758db28436c16b36d1916e34c4d7345ecdd15715967567050b3611eb4ada136196548558cb5ec5ac24c4f8c955cd30af2dd0d4ccc1)))
(br 114
(k 9 14 0x181624ca9d618132a2e4eb5dcac835e5e5232bc48c9b1232e53b09d0a313aca9812c627447ca32ae9f86d9d65c85c85ca763ac9a9622f5610a0972086962624739d6abaea13f2462ae6ea762bc5dd591feb5839d570ea2dc3126d83c96eb08588af172172b088d6a41fcbd9362ac51a762e4ab8d20af136578d20d246886aae9d826d3b3fc758b2972de8a384dd7b1b612ab0836d0d55d3b057ac20b15849b073ac25ca9e10d11ece824c588e22e5613ac30a9d83c8bd919255611612e563604276d481a4af4f4c2855c8c91226c17eab91ace8ceaeaac9822ea13d3045b8b092eb1858c5fa3e2e45584daae0bd17255c9b5853b0c10bb985584b953c2c24b8dd1120ea6085491a11e434ab19e5784ec99a1a30423c67867a1a1472e4b75d4305613accb0c12b232a0fa57848cb705f8b73129188904695e609360f23041f4af3bd6b09f9231824d89f9232dd574ec12a25c3c96e3043045bb120a348cef2e4d5)
(br 96
(br 142
(k 9 17 0x13e2542ac9d8a399e17e0d34ec8f956b593605d2842e628d3b27c55cc705b1364a82853b2bc26c4a97a5b85389b5acbe8b705c91a5488f89b27cd302e44da7616e8f9a64a8ac95e2846388f99633cf304a97d16f3ec4794727c658a38d32c42545097a30a5fcb9892aae11a2f44a84d9429f9530a91612ae4a8b51532f5371931a6a399e28e11a2f4479a628e5096e09d12ac29612da649d615628c4b861434c558e25b447cb99571f658c3ed33224bd26c1d4b906906f2f42f4c290d0c9a968f828cab8de9db122e42f4929521472f423d3b2dc6593a1732c64ccb706246f28e4d8398b92dc9d03084d03f8e62dd251ec16b1cc5ac9b61430a4d981342928de055a7e3787d8971ed6d16d1a4bd2841720dec49421e65789d83795e2f44ed1f26c106d797318906f55d3b0f353c999472dc0fe9d91f1f626c5e9a615e0af14b3cca10a14947db0229653d65037a4a5e8b5a3e136b0a324a9b613a13a5b88d034dcd17eab8be9191cd2dcf30b396e62cbfb520a734c8cac24a8bd97317719e36c5b83697a3523a84ccc72751911a29618d4ed8728e0a72542e48f62cd308c93a2e65b9429288f9670b712a2e6678cb0b90a3b164a9a69285b89d12a7985dcb70d356434d893542f44a8b758585047cb39965e83545ab4a5081bcf32344ed635b4e7)
(br 127
(k 8 15 0x2e45cd6d11f2d447c9503495621a5196d09b086a7616e8f946b58a78b996e2d25ec518b74ec4ed651670a711a9d95e18917b2fc29c4a95e9d95947cf337447c868234a909b34429c9d3cccb09533c1463d89a93a1565e8224dd03cc6f47c9d11f2558909b04a9e66e89d27c604494a914b46416cb9594db0db08d3cc27624d4f276c48a593b5ecf313b2dc4ed6d4344357502bc9b4356109517214e584dd03cc6f26cdb1472bc1369297ac5833d652c23248f10d15e21a4697532ceb14704a84a9bac08b916e23eb6ac208f2f44646593a2dc3448d494e7)
(br 117
(k 9 17 0x13e16a254af0db0c927c5794f0950464951529291a6792615e1b633c9b14e2346e8d492a5e80de33c579721725b92a2324f9ce0db19224c9d09f1523483489d2f414e6e8ea069274890c93024a89d827cbf2fec08b719e4687784e88c9ba448274dd23439ca709d26d590bd0cf2356d67424acb97b12523426c679770bd27c9b1c439cb70cf17e46ab20cf3bc5bb4a2466758902359d74413ac28951252341c4234610ba1d59d605190cf1920bd49471027c8d674c59e607327e5eaeab68174678b708a4a85b93a12a268274db1d433c8d2e433c2349f15227a234ceb120bd13e17a6da4a778d25083a89f09f1b409a105af09f09a5c827c41c6f16ad7b5202685ac08e70931ce2dcb962c1359d25413e9d834c9d93e1ed570db24c27cb7162119126638a916e58464cb08d797555cd339c2b22dcbbaae2b29d9921522c4649964e862ccf2da2ae2c6b2a464d4ac9771a1316ab99e4ec34ce70d32dd25125126659072348f09d0892f45c89d8b71632ee51ccf1ce9289296f1611ce9b94f64c2f58909b94b28e928dd5fc0a133c5b8e74942759d5d416a1d52504da8e46ada7d81ec9505fc69624b28cf24c6840cf62c9d92679879a8e4684e869b525883758916534c9f14f0b297227cd336c274234b92dc3ccbe8b10f323455c234cf0468e2274274a79a619e9b9e61a6a99260ba1ba16c8d0dd11a3896e14f34c2dc55ca79363758936d8114f1774fc2342346eaae34a66ccb51c11a6583688d3753b5b50d)
(br 87
(k 8 14 0x16a9e9aa1420bd1ec17a6eaee17a4f86e9ce4484f8891d45a8107374a127c7791a08d1c43bca108d1424d851c8d1424cd6d0508b54f42d48d2665b9aaac855c224bd12adf8d51bf3cc0c0b126e9653cc6f0d50c92b279aee04a9e66e8db1aa5b87999e1aa3cd470d49b658c798fb39d4f09f126c49691567784991ad484684696a28cb90509deac84d88d10d3cd6d08d1722848685a8e25b9aa3246585189b1af2ce5b85aca30a932c5acab02486d2a45182d92a79a3e0695ec2ac6d1462daab9423ec32c28e4d9e6302ab836ada0d09e63791a11a518b09572dd0d3741bc136ab93e11e1366e8d212a0ea509aa6d8c199339d3b)
(k 9 16 0x1e617e2ec8d1570468b527c13a23493434f311f13e55cbd04e9e6588ab34c2f45d8ef12328e4f8c58a30ef5ac48c6d0d124c62d471a416c5e96e14f4945b8c5af655d5915714223e1a25f86d1de1a65eb1658d6d1931e658c2ac8f23e2845aa0e6a85e8ab1e66589f8bf08d1561bc28cb706d27c5ec0ded48da27c6909bb02ab836ada868378b728413eb09f66e85e81bc55ca12f56506f25413d1fcc19572d228c4fd631bc9d03ec9bb024a8b68da4f87d9571575b45656909d28cd536c5fc27c494db27420e39c8d69424c39c8d11436c4f88d1a23a85d4e72d42d40f22e8890ea1735fc9991a2d9aa1de3543548d4dc1e61b65485b39ca99262dc950d21b616a738ea049a4a738cb02dd5734c6785b9a27991a12a3bc2d5a535428e6a8a98d536c12a8c8ab39d370f305a95734c4346391f3cc39ccb24c62434c34c9339ca99b61b65b93aa786987f1370db0ab9b62dcef1ce0e72dcd316c9515703790d36c7f0f30b59b63f83790d55cd327434c34c9528c11a698e72d413e2ac434d30ab3bc11e6891a11a1d448d572dc5b0d32d4d54ec54cb28519aa18e10d2a63793a1a66a92613324c8d0a116514226cd533c2345a9561421469d91f133234b708faea06d92a3f8c7584e758cb9)))))
(br 84
(k 9 16 0x142ba87d124296678d31793ac714742dc758624658ba5d4b91330b69d633ccb0b734d1d14f1d61d633d1d28d5714705fac626e4d45dd4728c5c9d623a3acd30d331c2665d428c998fa758a5867a8e8e8d332c2343ec4ed795b45e4b91fe2bc32c5c8fa7183d8ff29e2e417275875a7609fb9ade969605891892c628ceb29e0fa7fb7a3623acb929e48c3fd3f1d6de9852d2c0aca13f624b4ada0a314e2e450a7e03da8e5199e13628426ca33ac62489474db4941632826d97206f33c5b81fcc394634c26cab36d1d0379b651c9989d85f96eb181425189736c4faa61725b41bccb24c24cc717934ceb41c276798cb20e5d411a9ba4a09732c83ac612a4ec3a87d26c08d32d250952da1963e824d37234f33fc33c25ccb24a41caf34432c32cce89d91f0eb32cff0759968e8ba0a109f1963eb3a2bd070474a11962da41cbd33a75847c659e67f8af07596b32c3ac509e615e12a758a141c1e675b3a3e8e21e620e2f23ea3a2bc41c7182a65e4f31f40fabc95330a839422a60a16154b07d11d5e54732ceb5d4c90b11812761d64ed5732c2c41a457a762765cc8f96d302302349fe0cb4345087d3acf30a989f62c7047d0bf15e1a45a4518fa3ad3b41c1e655c5a5072bc0af4d4b6a0e15e1928399616e799d60e307d06f11f22d69266798e21961f4a316b2765b9fece87f85f853d1f2760fa65865b2a5b44dc34b027f8b394f29617e9d95e33a6545b8cb3025b43e9d6798798cb0f316e7585f8cb16e9d96d55c54c5b8349421b62dc7d0bd0bd0ceb022495e0932bc691d605eb82578fa37658d6d4ed07624dd)
(br 90
(k 8 15 0xcb1fe196224649c63e87395e0b6aea6485e85d4a107d19664aae5b8f30c941c22429c678a11961c47d494eb0e712520e699360d35d4b908c88d0c42e417225c434714ecf326c5a45cada2d2ac8d8812e7996e2d265a7641c7d1750cb1722d27389b49427eb29690e4a46246d88c4ad29d85fa3e08f33ccb3ccff05a4e3246928cb20e579a20389a20e225c479965b84f9421a20971c45b5691a91d4614b487115636ada588890895653b0434892f2112b6ad28e88e94227e21a8e88e93e13e18e39c5ba3ab685589316ea7831c868a11ec8395e3c93604f862196a48bd09f0a361ca110712e48c518ab2bcb710712e15e11f4ed230b74fc47448caf5a5b308fa463321e4af23a25c2765ba0e15eb4b0e1875a54f0972ac9b1f40890d61166987d0c5b11361121426782bc8d22c2bc50ada26c26c5ed2327c792e4d5)
(k 9 14 0x3ad2502e5332244cc9712512624a2c8a38b707f24ca13accb0254b74744d81d69296e5c8448929d6658ac8eb41cd309a98911d23c8911d12a133474892dc1124da0e0c0a4a348398c49362dd1d2842244b99605b9427586983f96e449726d82ae302b088fa0e5c9a632c27632cb91752c28e8b73bc3cc2dc7984d47d41d9d05c88c9425b81f4ef26a83822d850fa65aea1853bddd13b5ecd296e16e9a82dcef34a0fa9aa0e32c13f2dd8108b32d19584eb3245a419624664883897284ef01f5251e49b06116b1363e8919425bab217b48d630a11071595a42ad233bc4682c46d1461f624892b164f4675791a4c5b3a6146d8b16556903bd9d5a55905b8fa30aac9420d20c60b62ac2dcaf162778fa0838972dc7d2547926d3b08908916e778838af2843bc1c48b47cef694c48d315e558698ef61d8508914209d9121c5692ac07d9125bad220e50a4a0fb2dc7926c1126d8a383c93636c710712dc95031d073bc2664496e0c73bc5ba7e0c916ee08c4ac25e5691f51d3542dc6588697e19616e838f30bf0ac96e638e21460648c65b87114621a798cb4ed612bc3024ecca95967448d8910d32c16232c5b9811c4f303e98b2dc508c58a11c5070d31951c92d23e8868c9604b71a91350af1264ecb71f4c0a0e0c921a3e9963028cac2758b48bf15904ed7b2ae5a4999631f4a796e234af3541c417e2c45b9891c4f33fcdd))))))
(br 165
(br 114
(k 8 13 0x1332f21b633d31067ab26685daee1b6a7866a62bcab258cdb0d15dc2f46d9fe1a236ce707f9a253ccf50c50c564a7a32b088c9571573445653304d8b2a32b0a9ec48fb26616536cff2b25dc918e714f16a67a86608558638b558cc086793316a1565785caf2ac85d4b52f24cd3104792633c5fce73ac26655cdb1ce2ad4f32c614b28182b4a9e33a5957b18562430ac4a822c619a98aea548584cd1a22b46085f54f32d431de0bd0cd2ad630ab53c29e498cb3ac52a329784c52329e26223e33c9b12f246bb8c689b53d7b0b9091aea988634db53cbb85c8af565431593bcd5)
(br 102
(br 186
(k 9 16 0xc788e99634eb28eb23a5058f18127d2512548c5a45a4eb0eb59423ac795e798a08918a50a52ad255dc594b48eb4bc14158c24614249aca75a4a6789284f8d13cc6789897732c2eeab925196718608cb26c48c48d1f0919764f8bcad233cd55ec26248c23c5398233d5703049f36c1525699e13e15263ccf0f5152558b38b282e4eb55d8b36c26cc5a8e47a4a049b164784c4609b648d1f1313165649f04796ab185e89f5dc679aa12624a3b97907598b24c8f159344f307f1561561567991e47ccb34c1a26092f01ecbd62c33cf507b1652f434a5e8d2b324fab22460b494e3d89f62c678c5942bba4a1b648cbb9aa28e4bcbb996778b18b79e614e91861d2313324a30479892a46ac8b9891aae9893e15e192b29571961652ae2ca3d42f59d5a52548d770608b2ad26d8eb2ee7f8c394117734458c2957734292a5e18b2b22b2cd8acaee9294133d431592ee2666086886795aab82d4b0b0e304a08528c134456a5e1632d2cc84bd8f23a2c6a09772a4689594940c7ac69792625e5282d4eb3fc5586393317f2f2b496f36c2c57732d19)
(br 198
(k 8 15 0x17b12319ea183454324633c9b12313a5e49f162ab8ab19e698919de58436cac9570a75851905797727c7f8b096302e5a55855909155cdb1711a20a755d6561c1b6a196153c55c3fcc7ad2565333041a313e71a822321c62a4ad1de5385696a16660a5e19e3bc33cb08539b66985a44f9b633cbba8623461d2335450419d5a5331692caa78b2a825485c85a95a698ab8a08b48bba82578b32f22caa78a62d445a8617727c53cac926689e60cf1235dc6d8a796307994abb85598f48c63d410ef684c195e31658c097b8247b1ea792618b48c6d9773d5690af2ae6048cac23160cf34c2ce6999d63c62d231813b2674a923c62c9f1d928462c9b36d97036c67b1ea798b0cf0f534c1b675b1e5dc62d2365dc10d39b63cc4f9770db2ee6783cc15e46b52bb8cf48d430499e61a92345bd8b15e91af631617648c8131e0a9102c598136cef59525)
(k 9 19 0x196354569492b2286be8be862d2f15a316608f359415ab2a92c38355655e41771433fd2f0ff3cd655042ae19d55d4304f8d36957319d5bc50cc5af6ac9630564b33cc31e759b61b69f82a49f11a608b79592c69186a89198b0ef2bc9f071af655aee1b6246564bb8db50c304d30bc977284ef33d65494266ce853c48ccea92abafa0a7afa699e61a553d611c114f1964bc53cf36c41de2ae69a9e6083bd4f5843e4b08ad5e56518b33a5ec34c598c10c13ac919770ef674bd21a21ab0860b5a09f3ac316919a633c48cef0bd36c3ac2f57b1de60aca39a1d62ae31c33c4f9d62ccdb0b319e1973ac6395736c9318b48dbd2a5256041b650413332c59952798a767455cad0ef06da862ac5dc5dd436745e4a7a5e658a18db29e15ebb8f550c31e48c23ccf55cd31dee08bb8db19e0d3474bbaae5484994332c1c6a78ef4bcad0cb286674698cb8b518f674688659a633aa19792b4f309b0dfa8632c5e94f2ae68868b4629c14327ca90a7aae698ef4ccc15f40db53cad33a33abc8568c5b3a3bd2f0a795a5e42a59d3cc53c70468aae608e086fc6fd77344d1b3a5e415aa79776c44345685488d344c150d65053cef08fa9ea18a79a6beac214129eb297911d694d5063c73d8b6f4a90db43458cbb87747ab82c5b322c655c3bc3bd8f5dd7919b12f10d1e6a78979bd3bac5897b02c786f58b2c6c18c596f5645ccbf85eb168e85583bc8133c62d230cb3cd776944bc136354679ea3cd8f079b8e6ccc5862d8f36d1d07aafe2fec7877adeac877b020bd2042bcac98f33c5649f0a719e5284f8a51661c62cd8f48c354ab0af0af50cf35dd9d49569)))
(br 96
(br 180
(k 9 15 0x37e1bf50c79b16316d19a260436d3310d3163ec0db55c6593a434112c58912ee294bd4945a8868aba661b64e91e2cc2758f09d29434cbd21a9287394725e7db02758569b514312f5f50d0bd25e0af63c529b639c39d774942b4488dd5944bc79b0a38236c21a7992f63434d7d17d5845c46958f61433c698e70a536c34c2b4cf1cec690d4958153c1b51331a2ceb1a55dbf2ea1ba2e2c6b262eac2868afa1a553cbb8d133215e295c114f6141ce4e89f1662bc5285791acea4aac86589b0d31361a62fab09b630a6585947395a32cf316aa7839d4f29c16625e4d9ba39c464db0db34c26cd53ec2ae2aec491936c79827caf2ae6e85495739c6a87997534d3304d9a60ee1665e8af03b9360568d26991e15a26caf166c79b609b36cbb8d325e6584fca79a67386d9aa92a3a1363ac34c6d8699a54743cc979436343cd850cb2d54f0a19ba3541e6a79a653815e26cdd1aa979752867d81a67995747419639d9321a21ab3aea1a6c682b465aea50d7d4cd31)
(k 9 17 0x55c4f51d3ac3acb08274eb55c778e70b0a3a698798e72d58703cd0d4d42b43748d1b62d45e869a1ab28ab9615f54f0db1616c46397b0c28bd584eb0eb2d4fb04a8b198e5642bc5caca2ca6945caae1a62945c93a6d811e63d8b1592e4d326a11a579ce0bd0d347433d9d5645656f05e84f91d2eec2ab2b989aac60bd27a435a558439c2d4cf1b6b29d6928614bba4a55c30a8c9356740db55d35312b8a660869226883ec9d35221a316348c5867a4a4897a75875aee1a20db2f41bccf16a18f33cfb3ad630eb19d4cc7d92515a0e229d25166284eb0913ec9997a1d65ab0224a274284bd1de36c6894a0d881fcd13fd652b44e97211f147494bd87394e698c28f946415a7d86d855cdb2b5250ad0e7494b55951d0bd30a50c474d5056b465f45e96a1f6e68b898526a2f4778ff4cc1de50ccf0eb17a6d85e823cbd13e8e9a631e5ecc29ce33a4759901125e95e73a6a92899925099a4a5e8bbafa68ab21aa30e5f48696a14256434d670b395234cad4cc09b475592fa434fb4c57505c99e39c474d5034cb53527585f4dd1aa31e2aebe9a636d1d079aca584ff0ab9a63753161c34c738d502b56528436c738f3366b297734d5725e1b30ad13ac19b633d431bc50c2f4b556415a6d8ef1ce6ac2b4cf0a52ce3e456972b082e49311d39c26cbf9431a66e8509aa53a9e17559c5c5571714d4354799575653311d0b88ef1a6464db0bd33c73ac214f36d43075aca1bab08d54bcfb0db1653ccb08234b95642c2564db19e48caf057ab2bb839d430af58452ac60890895844a89136c5d83488d2b2799fe6886d873850d6536c1fc255651aab19722943164989a96539c5d46044eac2594529b618b0de48c368c79721725aaca18158d3d2c2679d62ca2c6678e71aa0db59453ce734c26c255195851d4958d))
(br 180
(k 9 14 0xef0eb0bd5645da862b4db08e9ce24c4bd253ac50cff2f4568b132c24a5e865a3a69832d4325e3ccdd06752556462c51cfb09734d1d35432c39c65aae2466a848cd30c70779565e85e9266a85e8d33126d839cbd156658c295a1ce58a4a7a826cad0d119e928f30f91a223a3cc2bca792f49421a75aeabd9961ea2ea4d87a89114f26c6587aa4692824c4d9ea1253d4912b43acf334c1368e88eab20579368684da7a34d313540d15f40fe9297a2fa8698d5642f4ac9d61a22ea659fe0c59771a64a8bd1a2928cb3d427a6aa62a187a8294bd1967182ac5e9ea698d1464b5026cdb1ce7a8674a79b639c678a79a61ce5aa3a19233c26ca79ba1fe68a5e0a786d97a324739ea17929e6d8f51c67f9312b54306796a0eb06f1652acf506f1568e9b60c5aca7a818f1b4f523c449b66987591d33cbd07a94a2bcd149437424a58cc097a324eb17d1253ac53d6329419d0ad5f5436f4c49753fc5d42ee55a4a7a83250d2ea98849436d7531224a7597a03e95a738759ea5a836d333242c6a79333742acd3474cb05282bd4113328265a3a6e86596a0cb3fcd13cca9)
(k 8 16 0x9786151909b12f474578ab97227a4d57f32db10a48c719e978d362426a658659c619229e679a65686498911d34c2e46495a7981d66588e8c739c464cf031a469eac58bd18f474d35942943accb19e12309133cf534d3d17d0911a65eab292815e3e9923cc32434d312b40db4946495a65833d6510d32c504284434cb3ad630cb2867f83ad410db494494d3474bd12f1b634c01bcd348d252f4ad15725e64855d3332cf5177086972b18f5344286718122678ab3d4d311928639c434569a219275a5e0479d6678e3073ab258cd109b0cf15619e5e9ea1ce759a6928cf2625695923a17a1125c8cf0fa7a88e94a13139c4bcb913147cbf93625e578679fe0fa23abf8bd0bd434eb32c1a68e8d10869a2ac9e61594c4b18b1a460aca1a988d992f58d430d4ab26251d09110d4c42451d34cd52d41261ce658798cb34cb50a92e434c16a758d332cbd0bd1ea6d8568a93242bcd527575)))))
(br 153
(br 102
(br 180
(k 9 15 0x32ca18ab8a195732c50cf35f42f423aa3820d575dc2fc77aa650ccb09319679827d471e62ee5b8ab41c2a65e8ac96e09b27c498db55c5cc5b5070bd2e6ab9430bf54cac99624b3a2d615234a1aec9432323b2bc81b68eaae2323bd472b250d9d0658f5224382c798153c51c474db1433cc705771c12ee69aae1e632e62cceaae382166cea86acafa1592bc2dc5e4f31b6ab8f56342ac55c4f9526b455cd109b1a2ceada56863d570ab85eab253ca1bd216663cb19a2c6858cce8bb89b55c7fa861a636c2ae8684d89d704f30f350d4f5f42a4ab8c794716e36d0d17a1b6688648a998f192869e60d22f45659d50d6d30421abc82450d36a3d5a50778af2ae09f3bc5b97a8e9436744347799d0bd34c5dd431eac682b235aa3b3a838a39772e6a184f8bd1434357f1870db1a460aaeb69aa0cb96d3cc5baae5cc55cbd16b13e13e2bcf31fea18d299b1076b4434d518f18f0ab5fcbc8e3ae6d296e09b354658f31c6bd86d88f16627c106ce97f2bc5ccff50c1968e8e3ae65b4ef17931e69a8e0a9675410a91a633a77865a32a9aea30266cdb1967994a2c43cc9306d9266a85f8db3fc294ab63c32c558ff5dc63cbb8bb9962ee5e96e0ff5dc5b89f50c1af63c3cd8b53c63d670a1b4a1fe6bd9d5dd5918114f2f436cf54fc23a27c6982f49b15a136498c714e1d64fb366d82fcb718f32d7755d25)
(k 9 15 0x14316b2f4c116b2ee838ad0f533a6aab20450d316eac9e62b26daae1a230450cabae2be8acaf20d3565530f30f518f5dd252861e62eec786a9b62e6b5aae20e2ae608d55641d663d0754d6d0a99aaa08ce87982f42f59d2e2ab8b88bd2ce6b52551d6d03cd570c1a7e11a758cd90d295255b54f18d034d572d6608cb0c141c5c4ad5b5530a115a30483828460977675250b333ad2848813e7794233a48a4a09b2eece9825eab22da20e09f5f557675496042b255d8d3941de13e69a8e2e266cf30699e6bb8b996e33661ccbb1e28e50d672c61a15dc2f259cd11773365490d35aa39630cb32617f2f4aba0e3bcbbaa6b6850c6aac617f32c6aaa6a0834cf32c61b62dd190d51f21af08134d950ab395775ac2ae8caa6a4867425c69a8631eb697a17ab98e50d52a6a488387b3bc9f41c8cb361726ac72aee2e28e82f5a52da2e4d50839de464b6aa613e24a24a688d569472949245c904f8d552432c6a94916d286bb883aa65e8e57842445b8929de33ab884f88caa6a4b0216d66c3ccd123a39a4dd7116d3543565e8d15dc5b553153394c156575))
(br 84
(k 9 16 0x1a6aba6210754c4c48eaae53d815c4a0863d4f2ce50c54c3ccd119b30e6d8929a639d570b5aae54d6305caa624a6354f0f324a2a68393f18514aa796a14a38a624eb0bd304738db0b532454cdd55d810ad312143634635533059905ea4a5ac28e92aaed2ada20e2eea18609fe1ce9f8a38f50e74fc58d4359c3043cceb0eb0eb1de23a50ada6588e94a06597a28460ada3bcb9077a0e7aaa616d2ee39ca997a196284c919b2a617abb8e72e44fc6985e8cb182758698e75dd1d07599234c608284c136d3109f16b28e9f9a109f5dc988989ce7aaaeba8a0832d315d4e50f31ce63c98875ada0d216e5eaee0e730439cbd0d29e639cdd0c106f2f423cd31ce6d86d9928e826cc79b639cf50cb20e0cb435310d334a34aba8f55dc20e7a8d2b3a5d441cba95eb682daab96e17a3246ea0e21a798b6982758ff07b34a6e96e36c2dcd319d28c36c5e46596eb585a95a0bf8ef2f4cb19234d7519d2ae614b6869aea60a3aa38ba81674755736c55cb70b739c36cf54fc7fac616d5dc2bcf305eada32d471ce33a0db5b5731ce7f8608c919639d310ce84fadaa38569ce7aa8614a63c55c658d34741e613e23d5709f41d8f3ac55c839ea1073ac988aba3a77aa61ce304c08d29961a623a1a6569ce1ce6087057d17d47434d95179182b69a53cc2f45b4ad17d304db55c3366d8d288e97e1564984c4dd2bcf30bf2f47a88e996bf8728d11a62da694e70c136c2ae608af1ce32c689e6c48d2864aee36c5e8cb1ce3d5430659c633631e8e8c3855b3611e1bd892f4db05e8f363cd30a53452553d69)
(br 75
(k 8 12 0x649071431e62c63acbf8ac95e658d11ce1632b25b89b355750698ba9965e8ba88e9962b4c919d15a6e832cb70fa3d43d49b1472bc475593542ea64989065992718d11ce14f2bc26d1d354b5015aa395e6a9431ea1aa5e922b490726a4e9355d45d4d108eaea5e8bab32ac8ba8ba9ceb18ac9751961635d4af1ceb88bf8bab3a31aa18a7b262a6ccada26231e32c79a3a3fc1aa4643fd4318f5b54714353caf11d39d690988b926e7990727e2eaa394f604c1)
(k 9 16 0x1312a63d45b4c12920cb2f451c2bce730433a6096d17a688579aa245590ceb1e30a9889894a0ad5f4c29751536751d19238229eac9532aeb681e6578bd3542da688bd38c758564af2624742dd4f156658f503ea3a3fc758f539cb505e9aa2da688f524417a738a784dab2304db0f5179474d50b71de648dd275691672ae564e503c9ea1c43cc32cb723231ceb0f505b47d5d48e9d6648928b59963cce30698f949432d7539c14a388b10f52d45c85a4ad2ea41cc9274488494d30bd1ce13f4948387597a698cb0b7142131244494eb34cf92d42b4dd0ad079a7e41c27ceb14a5a883aea6485a4eb0a98ab96a75ada14a988ff075aa6b184c4b69362e25dceb4fc54cb489d05aada5d51d1754c47fa8e30a056b82b4afa0f36f46f52516ab6a9e17a1191a6baa3a1cd2f459dbd49416e6d8d35f43bc3bcdb6742f535564c1185810a784496e2fe24aa78ef32cbd159055b4a8e8559ea6a87786a96e6485ac6d4ce9a217aba8ba91961439d995642ee5d5594d46346349aab2b88ab8cd9ce5ccba8b9b32b68ab8e714f4746ac635572a6b686d8ef13a39c6585ccabada648ba9a228659ab2b486588c8434a54d4475573ed4f2a652ada11e3a853d6d0af14f3fd3509f1428c95a1364d49504354f4d49d36c04fafea993f5b4b482fd3551c4d42f56d53c6bc8cab2758564ab9b627c5b8cb3bd8130436c5f8ac96d0db2d2ab8b69752d25e84d5752d27385b44d8ef26a6db02609222d253ca49530cb564b58659632d6565a539473))))
(br 171
(br 114
(k 9 15 0x638db19e0e31366384d99e36cb70c74bc58c538b53042e45288b0b9274464b516b29e60996098982c497d10d32ab097916514eb28b50af5e5310c116e2f4eb0b70af32d3b6c424452865a7665498b3233a13d3046ab4aac81c4a513d3125d4b517a19e2626595a0b73ac53cdb19e4885382dcb526c734bea9e60b0230833c5a9822a64ec3ac5799e6584ecb988ca866596e10614ea19b61d69185e8a527614a988568408b16642c4d52c25d4c08b59825788697251ade0b2996304af1a50e3604ca8db5a41955a54f16a16e32d793ac594bc90d27a9d84f4cb0db27a6097205d50d2d45394f32c5d49194f33c0935954f305312a41b65491928632a1791aa918c12bc2bd8113d2e432c6094a9d81a4a516b1a2578c0972067ad6578b714a8c8234d1305590cb09b14e5b8c13ac63c6a8568a70b76357905396e35587097aea1365698d0d54f45296a98976019654aca26e4fd751f41b11223eaeaa4ad6075aa663c931735dc5dd2f14316e9d80f6caa862dc3f98736ca712f05b8db584cb0db2b4608498db65419b50cdb59438c6db1aa7815a25eb0afa634ba94a18218b6746758d5a4a49611775d4b7344cd)
(br 102
(br 186
(k 9 16 0x2b2232a984655363c32c798e351c54ca384099e698b682da45ae62da918b398b34d3f07d4dc22c26c45ada2e6779191232dc62cd35256b0988b711230e9193615e26c5ba862862dccb0245491e6c3ada07f24c27e4196e07724ccf0810c626c4991e1e63d42a4ad27cd3061d435dc98869a7e0ad2ee4f86a95e919c620e2329784d8a1196798919871a60869223e936136448cb2dceb2d426297838cad17f355231771873ac69891b2a5b8ca832a4d9aa32a698eb48c34c34d235ad3f0d30c3aee2da5dd950b796e75a46a18a18a4b162925789b1493ac336c586993628675a7e6d8758db2329b827caca8648c1c6918d35dc246a19191a67592f26ea994e17715a7185299615a6d8a996b2ee1b6a3a0e08336cc107c9b65b84f84fa8618e5dca90cb26c5dcb73cc1e64f8b72920f350c50cb75dca385b8db18f3cd3f34cd111d33619b48c21a679a638c136c59b62dd8f069aceb88918d359426cb0862cdb5cc91ada2e6778bc98b34cbd93e1b631669a3a2da58a8e1c627e91aee09fada718cd9473ad2f1631235ec8c8759733bc3ac919c69b867833d5904d99b5652327c588ac8cf1953366daca136182cd8b151c48c3627593e1d66784787b38d7750d25)
(br 180
(k 9 16 0x69b160f96842dd7706996eb58758d336ca70b68c136c63cb71a53ccd10c59a632a6a9192da5a83ad9b2d633abb8bbac619d4645bb1e04f9c6d08db5b45b4b390d34c0b734d6b1b619ecd97762d250d30ad16535433d8d2da5a80d327d872f25b55312636c5b94e9885ccb1a4a19558cd12d64c4bc85cd3f5b52f063d252a4b68c796d3ccb59770831e626c5f99e11a2c4648c792611e1024d89888f24ccf07708698f2b48f07726c539b6698b1823c86ad64c423d8f1b6698f32dc24cb18cb0b69523bce30c115a18f434bcada79a5ea7853c592f22046345accab1653cb097934a089182c584face2c4b0979494d30c108f29e6996712534abc9520a9674c5863c60ace1c63d4c99b638d8f67436d8b3442bc6e44d94ec388396a53c1925faf219638c2f5a10d097a1991c6d093e758b385e9aa6d871b1613e13ecd8c59aa2c4d34956d0498d322c70ccd8bf1a65394f071b362f2674c58588c98b2e085b952418bf047b165e4d34942dc3e8c78f523cbc9a277a760c39aab6838c6996d16d3548b0b69aa2f4b51955cd791190d2845b1e5e45fb3a1b634c5691e1b660ada2da869a2a389d8cf28e3cc6a8c584f8e32b45c4ca96d2f213ec39aa0fa2b4af2d417d4eca9b0e2765b89daf209f61c61cb70a55e5770b0a0e2da54c918cf96f4ecad1991f26a891aee2dc2dc66cdb4359529c34262c5796e24c336568c116e354db0af0b715ebb9e61e605a95acd9a667a9e14f2ee608578b113e13e434db1e622827cdb2763cc2c4b71a55dc5b09f16e7a9630deb626346859d2c2bc9a20ceafe32a136c3a762766858d6fc6356509f14e68c1a69d8cf63411e4f8c59aa4d8c985e9a66db362762dc919620479d626ccf18b15e32c7596e1c691832ca56857749543)
(br 192
(k 8 14 0x2b4635b10f95840a959422d491ba3cc8b1c61366d8a99a6b695a20e33c5b4f916d3741266e9231e615a71916ce8c15ac27c1fc699c62622b4a4b625a86d85b5070bf69c5b49f2eece88ca5e0a9374262919d634cb724627d3f0f52dc498b69b618b2f2b2891ada9d9370c396b5b448d9d07cb82bea9256823c838b761c34a7c90d6556105b9d624c2dd6b1de2d66998253863c7786798b34c6daca21a3055929218f25e60829cc166d6d1772761a6678b69a53cc694db5854f02f55915934cef0c1050ab25e8a916143421aacaf27585e8a521a71833ca3b3ab885b8b09a65c4549b60a53bc11e919c611a3bccf0c78c3a8e4f8ceb360bd6853b25e75828463ca921a27eb899b27cdb5b43ac6789dab219ec796b16748c3164996b24660833c758c12a44fd6d0a934cdb59525)
(br 198
(k 9 16 0x2a61525a94f062ca1b32ec8ccb3a26eb598723a654bb8b796b62d997047041a260bb216365c1672a4699b6a786da86928bbb3ab883bcb190d4dc2a448c7c9a6b384f8b54c436c798ef0db1c63cdc10db34d4f02a456b5e344539b632a5dd2334aa1b62b287346c5c12b4344c15f422c56af214365423edcad661ca7863cb525e30ebc8c796b16e36d713541527a8d52f2e28489793441a6345c530468411ad09a21a15ac6d94e063c9794e9db32c38ccaf2ce87186d830450b9a36d231730db34291b721ab14236cceae2435a54fc48c684d3123342718cc9b634abca762762e291965171342cd891aeea1a4ab686a86956d3164ec4ed9d26eb59790d553c5acc109106916d224469822b4d10d316e354354f32d5590f92864341a6608a51362dc18e529e62c6d2860ada19b0d4b69226883454361c5b45b8868d14ec7992f19ea78588791a2bc8e687cb2a2b42f43ad4f0ad3e5b11a514f17ad88f95e453c40b923626883456d2448b12f0db3bc698c596e16e36d4f0ef0c134cd2a760cf3ac91a321934356d49561)
(k 9 15 0x16509d98b5945cd6d2b2ce83bd650b19b6b68e32b41232bc3bcb116eb69aa2f21521de5e4bb17e3165e4b70c5acac3b3a179276b28bcafa0c93cc718b39a6b695a17925eb6959044adab884fd6b246b29aa45848d071962dc61cdb2f2b695967411a838cb59432c0da2623b93e6987b0d324c27ce317d2b25c434c3c891136b28a90d31c36756d36cad1232765acb883bd6b594c1187026d3b61c26cc125eb684bd6d65467460ab20838c7a46c3ada2da48d955242eea1ae25e4d529c09f5f47195a28615ad896d594524ac83e8a195ab284d97109191f11e2fd8734c5b846a5eb69aa5a861cdb13b59c36d431a3136c5977075a5e5dc48d4320e62ceb0c738c9f05f9d638c6991a1a605b27cc724c304838638c148c32d7735468434d8f18f62cbb875a8e3165dc57a8667875875aee354244d32dc1123043042846093ee884fb7e4d8a3b3615e2b454aca13f1e451ca131cdb5b42dc2dcdb0b69b6838c394a2864dccf5e41761764f84d9822dc57a461aa1364f860b366d850d9d173694bd8758bdb4a63d6d060ada6758b51c5ec63d6d17b26c34ccdb169d8d2923075a8e4f8a199e2dd7717333a62d3756525)))))
(br 96
(br 192
(k 9 15 0x13d08694a2dc3cc9b4744d5070b762c13cdaaea758e70589e627c5b89d1266e8ef29c126539ce0eb4d44e87596a2da9d821a5393e39d3d2ea698db61c4ec4ecaf13b23a698b51de36d6b0798930c79524ecbb95e1463167596e0934349d9366e82bcc595209aa1a7596d184cf08d1961ba7586e8bd2bc2856d39c15219e30a1a13563cbe8b0a765ad8b17d684316b28b8a62e6841ada698b599b09ab361636345a57d624136c4aca2dc294cdada868e736d4f0d30af1a612a5c85c9967385e89791e11e4985b8bd11a7385e895057b3a4f45e8b68229528e9752842c68e84689520cba91e6784e88d38227639d3d34c0832845c82dac791a2948f33c27c4a9cec586982a469b1e4d4cf0b6a764f8b70cf5dd0d3ac26c26a5795a2942544d93a1a6254b6972136ce85d4389d62543e44a97216d4745b4b90b958c5795a15e2ea5684d8e25e84d59324658c3094a4782bcad12a152254b90b92745b49a94ab3829423c692f417ab6a3a1524d4ad135274a10cd8eb4d414ab69654ed0d36d25)
(k 9 16 0x91943494798dd08d106688578b72d66d82bd3b0519a234ca718b68c2dc28cdd1aa1e634cd116d33c6da9e2da3acb50d316135433ceb4943d069cdb0ef27c638e74942dc58cdb1ce688b193b08e9ce48c9da4a27eb585397716ea79a62fa25eb896d2d65dc15e2e48e9aa23a7394e1712e48e96d11a23a2e46d9613552516d2b2234d16941aaa78918ef16e928929d636c53c3cc69a760a54ecdb0db2bcd15bc7313105b9baa785c8295254757d17134415a5c85c94e050c692b4469729286e8624dd1b6a79254742e4469a23126c448ca74c5650d3086b1e694dd02bd3b294d11a119b6254f0a50758d3382735711a246a4ab69520d32c29d8489610db11a4ecb93443551d02353b18b58d6523a172b885c85ca7643434d1d5845c4b094a9285ba6208d0ad2e4579a2ac9760bb33c738778509525b4db0b90e75648e96d7242443463989d5645656d23a2e5a50c5a4a14eb68a3a3a1aa2b53161c0bb2f55909f9b63551d5ac5a85d856854ada5c9a20989d65a820c3bca316d50ccf1a6928579a2b7aea2763444ecba94f24a2da53c3ad251252942bc9d9a2de9522d6ac89e869ad631646412a699529286ea9e2d51d0324c7952538b54c58b2fa4bc2bce727621a5b84a9b60bd24434cbe8bb93b2dd1d09111a3556d0c5b82664b8ab29285b85b9b631610d4754f34d6b09514a68836d2514f0cb09d11a69a4a8e80cb2ee75a4a468869bab68d104a8c2344a52a44ec2e25dc9ea3a0b74753b13d17a62d594942f4d12ec31a16e868dd53c16e4754f1ba53a62d2850c32c6da76928d105e9d65a89e99d2da17d6e450d774945b45c450cbd14e75b460af4f56b5642eee08658f32763ac6dada2da4883445490652a9e14a16d29cceb0e53d31034ab68c2a796b0d313b36c65a4a8eb2614a16d494a79d61a21a65b4176579aa92a761a25ac92892a7653d59069a9e1a6b58678699aa92a3a11d694c68538b768d315bd69))
(br 180
(br 84
(k 9 15 0x6597503e9d68e8719222941c6528529b614e19e678c72dc594db494710fa36c5f8a728c54d0716d20e659d631259416211e4da4a698e712538c0fa839969d8a78b19531467581bc732a624a1bca336c2b4399ce16a196a78c784d9b6929a68e97a18f34a8e8af2c61431893aca726218e34cc496d34a8eb2a23a27631e8e8c79d6274a70fac386d57d2ca6946951d18f5b46959509896d32a23a6558d1c4262c4b1e275c5036d1f32a5788fa3a31a9895aa79ba15e1ba2ea52a6215e2b54f14f14e2e6778659ba1de5d86d94612a69a3a071474ba832c7108e996ba8952d4a79d6648929890db2da578978af6546349186dada3745f4b685692508d5b58d244724b7b7a0dea46578fa26c4f438c6d8715b463d9d31252a766885b86dad616239c5b9a21b65ac36c529a22d6344b716b23a654cb08e96ea788391d2d58906385a9a60eb474c908e989116a79ba5b89e9a20a736c698c916a0db374d141c4f42d41f56b13153cb3a3a274cb1c41b6518538a30fa64829c654b54fc34d472dc2f2a39963457513b12334c0965a8c727c0dd474d32465b84f9c60c96541a69f9475ac29d7902ba3a63d4f36c13e5a8a70d353ce72b40bd16e2953b32c2342d65946f24627cbd34c2dc529a20d309b2ca2246f2f414e5eb3627cdb494f5)
(k 9 15 0xc767417aaca7a1eabe8d2a3a27a674c906ab3aca8ca9ba0af16e6a84d8cb1b62fa698a72f41de8e99201127a91e11e8e9a6928ce9591b69297a2fc29c3e95e3825e51d354175564bd08f97a8e8a532c474b0992d28e61221de64853c11e39a4a488399926986995a1a6588b88f921a6eb0216e474354cb19213b29ca79b623a065afa3097a0bd254b711d2b4254b10eb324d30d313b29c5854f3756f03d4d31bab586d8cb05795a6e8f519253829cd313b26c9e85b8539a68e853a866a839cbd0bd32c3d48e8b134c3d48e862c8ead65c4d31911a6ac8b88c6b2a5dd43355252ec1d6b88758e33e41d62bd0d0bc9a650cc4afa32a838344af12f35441cf55b434427c8f9a60f32bcd516e2fa738b699ec5827cd319e382738d54745b45f49e96d3d438c699c52f4c48659f2c08c22760b72545f8c93ac3ac3444a8bd1250e24f84489617d254913d4d31713543542bceb14a3d4cb5bc1aa4485e8b724433cf51a2092a3a23aba93b05ea766a96ed289d91d0e716e12a5dc5689b4fc1bd3b0b727cf534c0e33d57704199e48ceb0649d63d55304986f16e26c8f18b20e4fa7619e52a861d6475192ecb5))
(k 9 18 0x5c85689288d25420e4897a3242b45252327c11e6796e7a813e568b734c6586597a0d3474658c59722bcf939c6d46d57119537aa48548bd4f4bc90d053cc3ada274ca93504dada4d4bd0bd634868e2e288684747ab4661c4bcbd18eb68cb1232fab281f25ba3a1425ea923665f53d6242dc7388e9f21962a4bd05b5475e44ed0d0e762cd3051d1d5b4142b68b962c464b68d35942a44aa7a4d4cf494eb07c97231620c919313d4316929d610d5b4c68bd24a624a50f55242dc16e7c996579c61422fa5b4c914926a6590d0cb39c3e4638c921a2f4e30912626981125baee2e4488be96d2f234c2da7a9921435b4bc9964345e9d63446aade0d524639cb90e73d44d8204b90cf13e7a9a619e1b350ccb3ac4c44c54317312350ceb0ad1d6a496e23a8c8758cf13139d352ec38c678d316a19e34c494db4740d19a62866596a6542d5872f2b69d624a091891af25a8a3b0eb699151cb299b25e322bb831ea3adac0a4a7586984d8a13ac34ccb14739c2ca5ad3f28e6da3a16a19e92a6a5e85a8d30b94748686d95a9881631f4db4740e35b4b50a11963e9d6648718eb14a0b751ccb016e91a864fca38e72d4d312536c1c656834d312f28e85aada64834c718b6b0e5a86d8e35ac594a3af21431914fd65494bd3d415ab1841c678892e452ada68952172089177204d33d41965d8c93ac548d527575)))))
(br 114
(k 8 14 0x58ca79591811855044ec33a9d9aaac8c2a9218219a5257b5956b1651311722caa79aac48ac828266ac616e98959355750a796b23e4d82f54f1ce8c84d9a21776545c91f6348687d53c3087c97716239ca70cd162244634668bd2e5411a510d5d49e8a08e7312c69a25b853da51950c699d2dcc48779896549105bb4a66a7656428cb9355611311d66041227f87fb2a1a2528b930216666ac21732c28cac6594a4a5e0d12cab1819eb29a27f94f1630caaeeb096516536d1f1690eb1feb29612f431a5946097533a5eab232a312655631315a45a54f05c9aa305650c695a6942e4d52ea3055939c6946547d8669a25ad7552543)
(br 102
(br 180
(k 8 13 0xad16d5d4838d168c2e65ecf325e0f551d756543b2c68daaea51cb297312328e2e648cef159464bdb3ab59251750b5aea5a8d124a1aa31ab89775cc2c6688c198b2c6ca86dad68f8da98d16b6745656d24a5e8ce87f97768c6d4c91ea2de59b3a36c5ab2a1fe6746dcbaaee58d6b0b5ac63d433c599fe17a6d85d8b35dd25595430b996d2ce928f316321a674d55041f2ca9250ceada2c6c69a21b963d0d494b68d363c695953443cd412d624a5b53b24c494b5b0216d5041a279aee31ab5a3e37e2da2eed082444095634da549418f21a92b4ab5824c6dada3bc598b72c61aa69a825eac20933cc35423ec698210d34d655ac36c634c10bb9826356511f2dc6aa8631e47cc088fb2a18f2f48fb1ab08b890d069b5e12686858d8d50d650c0834c8f16ec7b4a594bd0b68b59a6479670e30b734d8b4ec1b6698568b133c34ca70832dcf54954f)
(br 198
(k 8 15 0x4c5415d45045cc435414956d1a2036cb35cd2517a34cc5886af617eb683bd6f23d254ec08f4ed2522c63c172bda7617a4ed6d3442dc5cc2c56d4342dcb317a0791e62dd3b47d4158421aa08b98b30c79f28f8ff16d2f434563055b2a2fc62cd311f2e53b5856b09dac25ad67016aba8d5654304382b9b32b5a862865d4d10d4a1a0ff09336c1e6b99d6598ccaee0cd99ecc8db036952b89ea2e635e6dac6a1a4a32a0932463ac6d9666946758f5b41a2a18bd3fc182d2a76b0aca2da2ca5c5430d32866a436c868b291e2dd41023d8f0b76953b10d59434cf55b42a4b690d2e2c0a4a0ad069b1e4dd255945954109d98f2ca928c15b4f306daca3825c46dada6a87c8c58b704e9a65b50d4ec694b3943594304bd1431aa1722acb69e68fac2a785b8b88ad3cc5ac2f4913543cc434559992e26a96a2d62b42f56111f1ea2f4b70b5199244d516b17a5fcc129c0d2608305a52442448d34559)
(k 9 14 0x20e069a92cf8ac96d1af5257b5ac60825e64b3e20ebd9955845b436cb0965304594b69e6a786b54f2c65cc2f40fa5eb4a0d3694b6a1ab09710eb1b658565494594b68b6a4a5a88f9e61e6688c10a105bb4a489aa0d15fca75646946a4c1152605650f358458c5c56517111f345591a52da724c0a9223e2456106a96556450ce4981524386488d0b3e3ad6129d950cf9c32458b16a1aab68c716d5ed591431431a6d4981594156bd96e1dc3f83457b31de10bbada62cb5286ca8e196e3bc698d29b91a56bcf0af648850d9f1375eccf0d3605495ac0c116ad48ca952b29a128e19b21ab98cf8eb63c698bd8ab16e34cbd17b1deb2ac29288f97f63cb996733a5942dcb3ac29285cd612c6978b08d3059a3eb688f96e7986d85e84926c47cd31612c65b9aa0c7a4ab18f32ca54a82ba85b5590f52da16d565495d43545b5431435d5651752920ad41d59063c91564d51651755245d55916516552450cbf9752e2ac9aa5ab2a1233362d4e1aca51cb881c159cd5594ce8b299d316ba8b2b7e63cbb9656945699d5b460ab233a1a670c41c79af6b28488ad18e2d56d02ac8b18eb6834c978ab5b59516d6745ec5aaca6a8bb9071e64bc2ac699aa16a5eccf99ebaa92b583cd751aa2eab2a822da2e23d45084dadab1835e5cceb50c698ef1771772ccb1af65b56549599)))
(br 96
(k 9 14 0x6e85acb0b4a161754d28eb5954f0db07597a13b3750d5843ad2f3ec0758e72346db4aa78d28d28912f45689d1a54356105559525062d4f3ac53ce70f3564b50ac8e71d6b690d3acb685c8eb58c2b45eab27d8ac8fb7346a45c981584b39f61f6b2b622cab58ac91d1de3ac3ece729c17a33c6dac20eb13ab09ce0bd3ad654940ad39d6d17a68aea0e75b42d6b18688cf1b67faca4c450cb58d505ead60b95ac9d9aa5382351f1ce16b244b6a7623e4ec9b16b3fc529a20db172b585c9aa7dab21aa19e2e4d10d50b919b2e6519a29d8978cf1ce2945b4db26c36cef09134c7586894a9d8b693b2e4fb09d0c093a13656a762c66042dd3b2e41226a8b95b42b4ff0db07c9b69d94a92ac215250c8f9771435c4c783551f5ac494d0a76d2ada073b4ab6b023264943998f3cca192617226d6b1b73fcb59252865b4ad1ba2f4db0929b634c3746d9e68eaca05e8d51cc63d715ac2f5431a25fd590f91ba15a6d8b28694d34ec1aab599b47d6f1a51e675c34a6d8d55ac5b86d9fe13a7389d95917a59434c6db02cd8e614a0db63c5ba761b67f92eb0a9ec680bd5853b3ec2c29d9a231e2de9da4a17739c8f98f18f4ed4f0fb0c597a4ec528db0d327613d63cdb2ee9286ead6b0839d630eb1366e8db13b16d276435252d6698868db9ba36cf353d810a19f61a51aac494353d310374a31ce36c1b69d9651ce79831e6dad60e65b8b589b3ccd353d1d0a7a861854ec47c5ea3ab58b59432d43fcd10b72d63457556569)
(k 9 15 0x21a6a89b0911ce26d1d0639c634415a4086792227cd33d423a7194a1a27f9312ad1d2da6a82e4d533c2f4d308eae227c489ea3fc1eab88b723275ade1ce07f9a23d54338c67858cb923a2c64d9aa4b86985b89b1ea5e8bba864643d44d8d359412256a9215a30a23ad29aa465592ec5cc7391f1ea2861b614136cc4ada9297a1ea4c45b48ea82b381ea568d121a1bd58c7a97a32543594a90a919236c3d45491d172564d31aa4e869897867a4a14f494839d60b93cc929c614f2b22b4f31472b2ba8c5947494d32d5810474b711ea79ea9294309b28c839a6282494b08b0b122b2a19b65e8698eb32407db7ac29221f42d6a18b5a8e29cf50f50f55bd4f18519d0d33d56b29eac829e3e8a7a4ad782ad4f1361a52dea79a6c58b1ace8e9aa2c23fc584eb0d330a9d829ca0a0e7a9ba0d319e928a79e61e664875a0e1e639cc089d91d354970978e241c16e13b2dc9b3546787f9592da3d4d125c92b4a14309119e27cd33d41d64bccf2f41ea6998e12f3acc90f53444ecd55bc33c738d11a623a6a83ad431fe20e286929ea4756506aaea5ad592ecb503fcd11f623eb5a8618d23ea196e17a2d46896b41c2f44ecd31b6928093344648bd3fc5dc34d2532a7a93150d6511f10d6c4474ad086aca0bd1ea56b1a5b54301365f9ba7988696d3445eb120d33d438cbd0c58eb2f4cf0f534433611e26c499a61365597a2dc639b692a9e25e25e2f47a96a3444756b13b2821d65a8d141d472a569))))))))))
(br 117
(br 159
(br 156
(br 174
(br 177
(k 7 11 0x434c58638cf65c3a462488b165b8919972762dc7398a2ee6998a34c6d8af0db4dc594c499e2226382dd775cc73b663665948886797a2ca7f862a7618a0bd27662b126d85e94113b624bb8c2a222eeb996e0c198a838c139da50c198965cb988897362d5f)
(br 155
(k 7 14 0x16f62c48d7718912357c2beb79892f419a718609de2dc628c72f5231e6bb8314c4a46bf848d7f2be49b3a2ee33c5bc2f5770cf5fd231773cd6512355c3cc5d4bf98a57c3157739c2c4a0883b360e73159517f24628c1ce629e618b2f4cd5dd73)
(k 9 16 0x679071ce65431c3cce719e48cc518930a32e6157713b2eeb785395762cd30b10b124c6782f57748cef1890abad25dc83b165d462d8357c36cbd09b33c910bd3a42f4e50bd34c224dd0910ea07b33c26c9f1264a83a9a612a3a4bd30415733c62d5f1e6698e72d42ca40841cdb0a333c9103499e6084096a12620e488c139cc50ed10711e314db0e333c18e34867aee1f4f30c50ea4ece70a30fa1a45c97a54834c910ed2a441ce720e5788f14e2a4c51ba16a7486d8d3091314222479521b67297203e907244794a91ec7497a3120eabb841d732fe1a60de62aeee883cd773125fcb995f17f595a9083b16ac982228b769436c29d232223a4950c5204394b90c11ca4687d1952a40c66289d9d219e3e9225b88891e1a65fcbb8e324616eb9aae13e2dc39cb99260b7314314db1bac18af9a6838594e90e92d46e82dcd4a1a3a4c10e70a933c5f8c294f1955cc39d832bc11a1f4912dcc53cc2de5cc58448d9d19d5cd77069b4a70c4455f0d8aeeb9b165b8494152245a52dd831775cc29c5dcb748c48ce35fc1a6bb8bb98a57c34a69b1666c19ebbae6ab82ee869822dc548bb8b9b062eec498a798c585b9ba31623cb998212639c276549b61825b98a83ba22ee39c246bb98e41c48d8b32a2ee18324ce719e1ce18ebb9e648cc5063a467785bd9706297e23d772ae2aec5879a0e69865d7715720e38d8b18b60d5f6ec5b0c497a18e6e85786791a2ee0e355c83b1619e3e838c7d2dcbd1521b62ee6798a2d491091aee091b4abb97f18b57c48cc48b72be5eb3a0639de34c33cc51b36957718b57d7318d2de5dd3b6a41f419d33c9b1a60cf28c5b8af314749223946e8ce85e8693145dc7d1773944f4ce8c53b41a4dd2a4614ce9a92c5bd06996a12636c5798a16a728b165413e15762d9b0c7674bd1ba0a718ecd8b73142d466cbd5dc2eece8c5aae4ecc156471)))
(br 178
(k 8 12 0x2f59d31a37423c7493611e5484790734ca18c568cb51b306291e50c51b466746094e0e523413e5a87d31c2225387fa0e36641c41d5b2d4cd05481a4cd2e4a736c2c4ce98aca8538c505894e6e82c52331c304e73ec31a6781f4cf11a5c85a891a7a698a9034d8163424667a7a6087f85d5430a9674cf0cf24c63ca18b327ccd0cc8a907b204cd3142cc54831ca93144a86298d2e4334c69826d84d9b133c6d85dccf65d431433bc2359d0b334c50c5d46db3a548ce9436240fa548ce87b244c52f525)
(br 186
(k 8 13 0x73a1a05b9ead187a9852f4346ac95f6343fc57cac98e2b25b8b1b2a18e2dd5b1828696a19a0cf18a3358f2f419ace85eb16585691ad17763c8682dcbd18ac483d577335630cd20e17ac485e9ceada4a21a34c628ac95f31c739f619a06db16b095f2f40bd62dbd05eac262dad58d410b70b724d952a4e7125624166c49a6ad873886ab216e5e98a1cea196f0e719d56d4b0c4b6a18e4bda907ab6aa085b9a95dc2dc24da939d6315b1a920eb999d1b51596745cda91a93d5a357c434738ce8488d34948684898a5e8e5584ed)
(k 9 17 0x12555c34d951631a676aee1251893b431d951b6abae65bc0b7694838b562441c3b4b996ec18548bd0db60d2556c04896e2763d48d0e720e5e8dd5041223d4b727a5aab658d8500cf694694d362c694b32f462a4a6541a60e716e4898a19e60860b02d282c45bb021225e8d294a3158503aa489ce628e56550d1811436559d17b2e605b97ad2aee316928fb32a9e8d983162f65991ad6a4a6680c15ed4f07d9ba0ed3046e9a6c0b1e06791ac797230220ea094f2f405392a608b134c768bd1b60b32342ccb73753b053b1e31e769410bd0d34ecb3334294c08b90e73ec35276b460cd11a2e4ed29c2f466a82af850ccd14a254588ed6558d5840a18c50f4910a91f4245a537ac4833c9163c0b7244cf18ebbb3a31e5dcc116a5e8244de97a29439c39ce565437a6782dc5ab2a2a46cc2d4f316e489ce6286798286867862c62d416f412562ccf1b6ce8a098a5e85485397a2d41227398a16e624c1435850c0b1205b9222d4cf182bb8c08c59773d42be5a98e305a30c13ed3d0838a79ce29d851f66e8c7855c49b3a2ee7a95217e31e2cc8d2f45dc3fc6ccb76550d0b76b4cd17710762c33e20ed996a60450483b16d18c08bb86991a608548b331e6682a47c8952d4f5494302608529ba7d85e85e886b02608dd19a0d343465ccd63c7aa9e086aaedd98f1ea29e5ab2ac6ad20e734c2f67398a3366686688694f1f6172334ed0953049f0cda1a5a8a784a860dbf3b465d4f27cbd05a96e36a674cd1ba33c5e91a17b3b46e88397a332609ce306352a7aeec6855c5397734c738af85bb1a63834d81336302739770a508d305990bd182ce9da22219e608c096a39cfb0738c72d5954f429c304b716a17a34c6791a0cf65c9b8fb0d32d483b3632a10d654c529e3ece70c510d53d7761559))))
(br 102
(br 136
(k 9 17 0x528ad93e1a527d7706cca75a5610d32d2c095909f1622865484bd9915218e29c34d07177525951310a91f5812d42cc548d361c5a41b533d8134a5c4a953d6502dc53ad2584b2b2ace829c4d97314365d991433023026d952302698a18d36a42a429d4305b94e8685dd8b17750c2ee538bb96e86b4a14eb285b90d2fc52cad96618e09b65d5b2862eeb2b3ab48ce82dd5b5a4d2ae203c93a1a62dc91102d2ac29285985a8b32dc2d4b91312840a16745ba4a10d2dcb526c4c4a585baae564b294e11e2e4988b304e94e564b093e5dcb31232e429cb52dc5081731e4b74945a93326da51a909b16ed19870638b726c50841ca916e59a4a3b57b01da4f96623c2c4a7047b16bb96e10d2d462d2533cd306a45ba1a3465cdb52d427c31c5bb3a13e31d0d4cc584ed57c4cc5885c96a1723e83e9362b60f21f5490a7584b30caac25659d0b91362665dcb362c524ce9428caea19b25e5d4c7aae20e34c794ce9520b9a4a678db09f41d435942d55f03c95220457c1ea53b6a675871b56541e628662d7755cafa6616e1a626d0d1653164785384d96ea18bf14b2cd255a46d48c833c638b76fc27d773b42aecd96565457ccd9774cd591430528b12dd9523231634c16e48840972d2919494244ed5858d1491a762c26c5cd076745cc29d0d09b142ce851c126649631775cc7733c2d4508a31065384d8a741c0f327c349421428698ecb855d732fca90cf0f317e0ee6786794e47829ccf434d30549722d41232fc8f1fe4e829cb91f432411e4f98e36c564bb99e508679628c81232be4f9363e84343d8af8fabb857c5f0cb9ba3b8198d329c2664097e4f88f2745dd6304647d16a4d8b097229cb12dd5d)
(br 146
(br 180
(k 8 13 0x16631e2a4cf18f27c1de34c8f16619ea19920a548c6d8608bf18a2a4cf0bb98f14a678c78c927c7709997328658d7725e34cb755c4d936bb99e14626cef07d31c1ecbf0ff2cc3fc6da0e1432463d8c16945991223413a9198f2a4a704e96319d3249b14e2fc31e5dc53b6636cc19665b97a17e464698b70b73bc177274ef1f41dc17e4e90213aae8529526286286929c29cbd03ccb756c41d6114e59a7603db4a59452cc3b1e2cca717f19b23c23cc3a5e1412ca629e663813e478ef0a711e67b3609b18acdb1e30e97aae1b325ec396e49831cb516e15b2dc9108a1122860b724444b3a4d97a29c2b65b8bd2cc33a33a5b912b885387998e2ee29cb72a4f5)
(k 9 16 0x1ad56cce833a1424fae618f28427d3b61d5b0234b733aad9ea5dc26cc599e1ea5b8bf18e4f863a5e13e48c11e719232fc62d875dc1716949f5cd575b45bc1e6ceaee5ec5ec7f8db2e230ec1ab61e62765dd9d20eb983146db0eb6852ccf0a117733ca72aea1aca1411411c121a6853b1773d54f0c1187091942434c3b1ecc838cbf4bc2e64f97733a4bd7155d6d09308f12615214640853926c799e050ae267a4619e14ea19fe1fe3d455c538538c14758f20e2865993e14214231ca90a130459853a866daca12f5c42dc6b483a765981febd9665b5653162ae2dab2a1ab0b1a0ff5cc2e634ac18a127c61d2f2ee097b4a25e63db96646657755ca0ada5c410262957077b1634cbd09f31e17acd977435610f302ccc724c5382059933c664a1314698628a13bc33253867b52a18ee8bbb3a1b36757117731a2e25dd9d0ff14e31d9576433db50cc9de5edb92a5655d41fead8bf92607d0a599e508c70c1434a9136cb8509de0639421725189f14e26d9736c56c868b334c29c639ad1a556c31e6d88d29ec38c3a8e1470d330ec792312328e31e22b724f8c3a5eab84345993e37eabae625eb18609875956d031eab93e18756dad5b45b50d050b3216533c5ba1a549715d4316b684641827f91a0b25b8369265982cd4762dad04e9822950d585810679fe32427cf30699232e6678c918d36c4ccb98d32dd570b9011a5cb02cd91e18e628678ff0e0b02314a91a615277aca04699e34d9b13e1b66cd651fe538b08c7302a387796560c5cc4689f2dc930ef0539de5b4bb8b762c6045b43247d6859d2f43bc798c097e11ec6877aee29c664b99812c65b8cdac29d83025390760c3bc3cc604db192cbaca302a38324f313e60577064a4620e13e639b62e648c5dd6333c6945ccc0b2e5b4f35c4316d29c10b993e5dd6d09d19e4685cc6d8f619e4988d315a12855d))
(br 96
(k 8 12 0x508ff13b2dc5e8629572ca49848d572c21265385393b0b71dc4998a06955c336ab97f306594934343465cc91aae246bf867aea32e79942ae82c2bb8ee4dc5b8a1916126050a46c6826d65434594bbada67aae1262f45dc34c9db1a5b4106868a118a91aae0b099e3fd0d18ab2855d8d18f0cf6956550ca753c41c798930b695d41cbd0e0b02302bb9711711ba2d286b1a5d4564ba9696d42ee63d69177564634475695c42dd756740a12fc9f16e2c56d55d3315d1452b25c5b50a92855d15d604ac8cdaeace869943166b08ae88d31417a4fada2c22f52f0bf5dced)
(k 9 15 0x5184e9374ccb98ed2ba14e65523063a662d2bd8b89653143155d0aea46b69e616d2d2c38ed50c5b4c08b6a82978ca8ccaca60457c2a5952cab4865d9b16e5b429cb693e32eb285944fae6afaba159634665710a96042becdaba768234ff14327c7984f96e99a0e03087d2dc2fced55c27c18a518a90c72844daba2cc23c3d84d93e17a5ba6683817a5ba66a18921da2465ccd19fe2e663ca48bb9471332ba2d43e97a09d1dc2f53729d57048c9b14e4f85b52328e589260acb4665423cc3a865a8ed2827a96e14b1dcab9871411da57c61d6d31c3b458d4128c55c24d5f2dd2f031557058a6e498f52dc598434989722cc574a10b3152b68172498ca9624188f0ee6298e1775b412626e50b465a88b1da504cf3cd7310650c0feb993e28e588cd94a2be5944f8ff61c524b715f15f2927fb4628e11e798ff17a34650caf8af94361c9f07714961c26cbd2dcb5054b3631497861d2f5b4ed1730caa92292cd9fe19d2e63d8d316ea3823cb113e2dcf34cc1f4b68648a1674675650db3155d41d751231b62ee67858c8f1662ea5041caa0b1a3e42c65cc9b8fa23d5d0b99668692629214e868ca9875d421abbaba3b83e8a721a2ccbd2dc162ba98d1813b52f14110d6043b57502dd414358d09b0cf17e628694932dd5d3cc2e2302a4b2a2865e85e89789f5d42458d18a234ed1471814ed5d41d61))))
(br 114
(k 9 16 0x8d08d5740b739c49aba5c89d14a0cf30424457cc13125886094a8681f4b921a1f62ba869823d824c34caf2dc8f05b95e1829d89d8c1434a31312ba1f24785289319e868312c5aba17762d8d2ea08d304aeb3a0a4b121621f59d5752317528a4f462d5d2a433c608266988b95d42fc5dd756546053d2a45dcac9811812c434c911752e4244c15742ba6e8c10e729cbb434b755c3fc0bb4cc5494f2bc5e96e16e678678bd29c2a4538bb0dd304e750c4ec1f62d56548c5287f869a76578db14f2ba14a5799e0608af9620fac4aba2d4a095e09d5743e8b52829d96e17e31c5b8b52f4e90c70c716e5a8dd182978b48b48d32dc5a40f65e86d8e71622a42ec5486eb2a5bad2998d48434a72b25b96a2ee182739dac68d482945894eca85b86394a76ac21895a43756917a5b8b497e39d330dd21a5bc5a55f29c16e5e96a0b75dc73ab22ee524564e7073ab2254b73b42f42f54f1813b5616144346a4434c707d14e5b96a0b10ab94e5ba1a16629cbd0fac3833a63ade11931c5b97607d2dca94cc2cc528c115223ced5d41a6304a70fa2a45a858860a9e6eaca18e36c12ad198b0dd60c2446cd952c448c58b5a1622444e9810dd1f42be74ac6c487489b0e92d4434a717e3d8698539ba13a5f85a9361f426d6339cb70db1821761de63862d2334cb10ef19d31cbd0ab9366784d8a70c197a2d4548ae0cf26c28ca71823d8274913025896edf85b8539621d26d82dce934d3b57511)
(br 162
(k 8 15 0x55c325431690bb564b28c081858161cdb35e2e6508ac9a162d5d15d53c76aae3cc68d2f3042dc18d2d4b72ba3b5570ae98b55c9e9822caa18599e6d886082dc60a8655c799ba32419e38d775759d02dc7d2d45dd6d01f4c92dcce93a33a5b4c11daba8608af011669aae4eaba504e90304e70c12dc589a63b4274274c709f1a65a9d21d22ea1ce6099b3b41e454a826d8c58a109f1732dc3b439ccdabac59821333054305b8bb4cc32e5b55d28660941674304e937507)
(br 96
(br 174
(br 100
(k 7 11 0x2322a44a8750af13e388389621621f64a8a915f15f27cbba322084649f2844642aeba8afa0e4f8ceaee1a6b2ab204ab3aab84fa7630ab285e85b95f232ce8fb05baee2c4e96a45505e9772247d82dcdd2c44787985e93e50ada15f16e4a965037a0e9d862c9555c2dc694af9d216e57ca10a15b4bd08f2d51d)
(br 103
(k 9 15 0x5bae62f45c4af9592da5cd2317324c65cf30cbb36564b695f55c5fc5fc3154748c2da5fd2355c31466c8f34c18aab9775cc147234a10b5116629e611a2eeb98d1abe5b828c7995e1e6508bd0afb460c2698d197f48d5715718e18eaf8469712dd731c5d10cd97a2d43cc4898a0b73cc8d07714e23c5b9a62fe5b4c095733e2aecd85384696ec5a462ca11e336ab97734c11122cd357c5fcb685388f62d230770a92845f9e622831d9b1231e65789197a17e336918d355c55c91abe38b760b93cc8e95962cbb97331212a2845ca2219d30a5dd893ccb0baa1e6b68ce873ada1e6c28b6ae61e65cd7716d585bf18b15728e5c855d4717a39d6d0d32e68e8889a35dd2517f1771ce5e82345ea46ce8739e60ed5dccd9715cc624bf975595a91731462e62f51d0ff33a55c8d2dda517f2e21655fd1d316079b2eb2b0212366cad97f2de15748c2e4d49813cd4f0629422545a8799468e851b16c48519230c298a79ab257c1da2dcf35dc5dc65c8cb022e28e9653522ee32e8e96e086b02ababeb9a6e0b9aee17731565494302c4ac21626242dd5f0a15dd1111139d63)
(k 9 18 0x7f8b10ab8ba1225887b2dc57c5b93e05847992657ac255c578f3126458bb16129c638b131428424c638b131431d635b4314a905085c9833149309544418a675575651905089325462cc18931621e6266a78ac9262b25a92a1e61cc4998331cc50c558cb739c20e5488d0f30f326c13e62c9b48c162388751234dcb70ed0af48c738b72358904989191aab88696e316888b1a0e6155f08895727c126d39ce8c89d87f87991a578a393b2c4224e71260552243148691a18ab196e1f65e8ab942b68c48c597f34a0c096e9185ba7639d890ce912b6ac20952dc7384595e15e4cc9f3cc62469c605892dc2256d1732c6af846aca83b522fe17a27c5b4af9ce4ec57d812ca8384649f0c58a127cb74445fc7496d1423142dd8b55d593741dc51cf320e24614e0f34f4869228896218a7387d8254b2a0e6290d0b10c53ccc711e49851c59463a1aab831d5f276478e727c2541dd570932be44411ad08ababe9d89d9115dd0d2c610d2ae499730b113e88b1612615b2345dd1d4ec8891e5b84d97a6984955704fa4a8885c93b13e498ed07512627c9509d93e5b841c8c8b739c5656507b16e39c91083abe2dc4889b2324f8ac9c1352604375891a413e7683a93a1192544d041c8f2746909d0f60a91bc8c92a2e9721ceb685e858c9996ecb8c29336248c96d474a10af93e1d45b84e98e0de4a85b93609b66c1e65ccb196ed289e88eb0a58d891632e6af888a3217ab69421a957c1c58107396e5fd590c096e245891520b760cef0c493760457d5926c8c8224dd17ab6b3a0ef2ec254af17e31a474b71232be1bc9f0b912ab085e8b70d32549b0830e724cdd62c6b05b93a13b2749f0a115e1892768e96e4a87798911d2dcbd3a44dcab83482846f5950703d9425f8624932ca6381bc950692fe2e4a11220f64e9ce04e9ce3d87393b474b7314db)))
(br 192
(k 9 16 0x4a8b7048d652544189e965284bd0564832f49d18316e48c3ed5f27c6fc5b8398a9284af88ea32738368b55b42745d59d23a1613ec5b9874f4998ab82bc5e9361dc4188f2d47dada0fb5b54f0b315927a5d4b69427699216d2845b86d43a49563417a91ada6142847c952b2891ada2da5b8b54354f05ba1a34629e5b96a538458459522da2a4a10b92345b9da17a2b25949ea224bc48c26cbd5842f47690d5d468c458b09f24983e57f5ccfb02da49aca1525b45bb1ed1816ab6a8e434cd886aeeb98a38a3ada2ae2daa7ae2137234b6aca918b88c58abb1eb6854aca32ebbac69299e0ceb1a8e9751592c27682beac9613b48eb0a33ac396515716e9e85849d1da5954f0e71574cca7ada1834f4ad97113d58cba8ce8c1a7a13a8e8bd0b72cd690ef5945d43a83897a157294c58c391e368b35b52536c2f41dcbf14e11e0ba888478ee0c5a4a51a8e67824c4f91e11e888b697a638539ce11a21a474738b4961275251472c2498538b95d45e8e903093a27a3aa225b8678b726221a5f89d9d27982d453a7a5d416a9e9252ea4e82d4930c5a4a274a71da1b662d4f6344948e8ac8bb959694c4853aca9e84e8b09654946d4b092a4f426cbd11ac68c213624c1f25a90d0da5381c49f1262f4468c2b688e8469316348683688d5b4435651254f44f49d0ed5d4a955c51c798db16e16612a5389293a73836c9b2f50734c28cab9230b75844e8b092621a34a625650f31b555c4356163411ab085389355d6d53c3a455c1856129e2a44e94e4582344dcaf584638e709513a889f60afb3a69cbfb0a0cbaaeb89592bec68839575b53305089d56434c5bac24f45486949f5b45848d3b4dd)
(br 180
(k 8 15 0xc693a12a53c7c96a29e8684e8a390718e39cb522c306b69771572ee8ea4a21a29ea19251772ccbd14709d39cfb09f07113a1d4b70b7314528bd18e5386344e9ba17a2aec69ba3156d0bd1bf4c50d4cc262a19f626652850d6d21a2ca98a9e14a2745b48d16d2f4634694941a6ab89d8d298d13619e538c555c639654943cc63c4e97555d33474a90ff2b22864949f1622dcdd16636c6495e0f32c2494375072bd8f1612cab98c385baee51c538dd4ec2544e8dd4442dc2449892a3748e820c449bab68b30c7a6219eb694e222ac97ab780cf53dbf5dc53819ccf11d29d250b09f623a5dd2516553cc7062a4a24a598a739c5dc739f2a588885291d4941b6928cf09da4a5baae1b6838c68c59ba20ec282541a49d3152539c21aab8ada4ac38739312b27d8274dd29cbb)
(k 9 17 0x30a41cd319e09534c474dd29c31c5c853a627d815286b123742a5571231baa18d49b6a786a42ec8d12352c5499e1a63fd1d14b36d250c3a6257c1a53b53155ca594f5c42627d9254f4157234d32ca36c5e817a39d4f50c4bcce94357c126e484f8a121ae4abe999a506e8bd1713b5c961ca7aae34ab28c79712ca929520cf0b52bc684bd05e94eb2a8620eb18c4a9eb7ada07f39c36d3b0c59723ec930d329cb286d97a18729e494af0254d32dc6da762ca29c4bc7f93b3ec7697ab78a78ed1656a492a960b93b47d89da4a374bb58417aab834d8517a0b357ca197676839c6e9767d827c4e9ba998444bd2fe197445331112d4444ed5bc55c5956f53c6141fe5e9f613e284ed29ea5ab209d1612b25e9f62ae2b6584bd4942aeb68b6ab25a8bb8ab85e9ceb6888ab27685aaca0ab9632f5b11330e7073b12509da2ee63d255b42f492aca54857d6d15f2bc3155916d58414eb69312b25e8868b18d6ac220eafada2da435315cc2daaf83b4bd5843b55967414e5e9594443ec8685ea4a315655bc34c2f461d1d21a5a88689d3ec434b285ea3a928ed52c32433cfb13a04e9ceac9da4340933b47d9ce628a717711d595252ed75))))
(br 90
(br 192
(k 9 14 0xe91110a38f61064f85ea46749362a48c8574e90ee15d27a308868e92443c9362ea4bc928e92845244dd5d2624bcaf91e5b85b826d952bad896eab82da4d9312dd751b12bc7108c95eba84798e2be306c396e978c286384647d2dd5d2ca15212a3164d96e9ea221115ec4f4aeb7e4d8b32a42cc38849936af856c9b16d5742ba4d89557cb741c15d26c7d12a1366b457d5d61431c56cac9572ba5ba7a749920ee2da2eeba8afa5e5b8a389185a55f28e17a91aae5b8a496d1872dc5b4a90ed57c38a5e638ae88693d2ba5b85b992234e938c3a444474abe24a4bc799112a48c97e3621dac485485749eb621a33e476b125baae0d198b21a5b95d55d75028ced3468c8d196e9785749105096e28c17ab29473e45c95205391a4884987b284538a32f42f47d2a458c7a8a92e56d0979521225b8e20a11f2b695d4652509295207157c8b12518c2545395f17e5b876a328899e1571ce868524bf09112a08f38c71131316434a704894ec4848848b622c43897e1951ccae8a704894e86aeaab96e1492dc638af10d2ba2bd573a451c918f30af15d3a47a96e16e49823cb91523164899e08694e5b9ce16e5ea4a17e3242e423d7733c4989d8e90769224785f9e628c9f0a70a727c2442449f23cb715d19eb283a48313629cb107110d2dce744457c2f4e70e72be24cb709308f2dcf341cd3)
(br 180
(k 8 14 0x3cc5e82a4f50a91ea574e32dc157152ab8e25e96e05396e5ea863cc594ab8a75d4143244bd37a18b2f51d0d98b1b125e8adb1eb6a4a31624aa18918929765b8a19e624aba9ea1852f4d6868cbd63462d5d444cf0ae9750e750c6c42a5753d434aabb125b85389324631e5b93b1ce9287a9e612639c7985e8b351d070c397a316aea226982bcb110724a498389891892dc624b68d8aba838176274b74357505ba3a0c1b4a624915746956d494e711d2ca5b4244244f30912dd5d12552c4744956d2a4cf3144743cc8388eb6250c6c52f1c40bb4bd1d0b711d2ed075d45dc5b4cf0cf55c1523d96d11d23cc70c541c4bc5b4c39735dc5bd8f2e25b88e96d5752505987d35a5e95d444c9)
(k 9 15 0x62a924ec124e7624314738628e7172c4b623242fe5cc5cc465772dc315716c448c2fced04898a5b45e96ec4aae026cc96c4710c50c52dc2dced18ec4a0e2be2dc26cc905dcb896e648fa1226385bab212223cac9a61191a6d88a92e51104884cc6c5831ec2bcf32045ccb885c4c1b4ab69266285cdb118e5b8e316d054ae21712eeab8bbae6cc85ccff2feb298a2ca16e5eb12678738bd189244d30315650b74459923a614b68ccb521191f45c826da90af31634cb95c4b282bd773145951d6c4c94940bb9222e6d49592dc2c42c49113eaf8c531c6c45c84ec5e96ed49592be6489d8a38ab96e488b9111564d33a403e9d23d48f1a51c62ba3d48f2de398718f507d3a4bb2dc2fe5b91104f9227493624a2dd1905ea4a12638cb72a41570a95b42865bab286826cf305fdb31ecb68b74955d0d4ada16eae85b976839ce6285e8790bd4745bd6d1a95741da6b5490bd59457c614b705bb523e85b8af3155d6c441c5b4638e652c5d85c4c5232ae82923eaba5644656d16d4bcb706296e7682ca92a5e8eb3212531c474b3063ada7185b498aae3d4b718a549920913cc44448c8f08f0ee2be5396e2b62dcf31cc27c274564a70af2924796e13e2b25b9e6b78748928e92442dcf35740bb8ee478f5049ada57cae94e5b8638f53cca90b115d24c5e9470a72dd070ca95d2dc2dd110c53cce734c316d88c5922434122928a307d2dcc503b91e122628ae8c7a8653ade1021da509112ba50ca70813142da3b56f18a50b3218a16e538538b90813155d0ababa38b6225e3cc790c50ed2dc9113c49428429d4328c798ae91e24a62a962962f419168d5715b4c4a08b6aba5b823ca13cc978b686290d1dc1f48e9422da2dc9795b2f5250b9444a91112864942445c9520ee4dc3d48f2dcbb33d75)))
(br 84
(br 180
(k 9 17 0x111031c33a409ce55d1d0abb3a624baada7992f0ce8b11b6df8504ae9b62c53b41c19e0f933c3e4a79ce379e68681e6578698bf3365c5570d9abab299e2ae2ae5742aece93a499b69298a0bf4cc36ca72ba0c5a46518bb85387128c5dcb733c12628ccf314366ab9970c528c1f4b736c1b6cd86cc7b5dcc749414667857cb199e5b8539b639d430518fb16e678c54bc2dc2dcbf03ea4a574cf05329c312928b731c2ee4d95b34d1115d15f189306928de88918b58d412ba6d8518e728e24c5b9a68397a1834944959d02bcab8bd1f5256f441c33a2aed2aee27655d2f17a92ada0af2ee3e85dcb6a4a5eaea2ea0a505ba863ea4ace93a19d444518629e61652da3ea4a30619d1f59b19d3150757412aae97515d30e2ee638a305fa764bc23ccf17731d570b312a5ba4a18a0abb3a628f50c52f5251252545747d41d1d32418a1f4a0a0e3cca18a0a5e06b36636d3309f38c5dca311624d5709329ca096e093146a09430c68ba9984f95f5750725e16e79b3a1e629e29eab95d2dc9782e8ff1b61fe36d3b04f9b6ae8930b1a821f427d5d2dd07624dd)
(k 9 17 0x1812c44dd891891ce5dced181362648bd0ca871126624dd1b633c5e8b6992ce86295718e33c33d651ce628b916e1422fe5b5573b5890b908b2ae2fe7398ad88678dd6746c4c0992798ce8931631633142fd8d18d2e460c9b09d97e312508b916e799b6157314c70b98a32c66d97a18a698a08b69996745b4ceb0217a36c498b707d16e2849f112c49ba33a2da57cb98b72760fa5093e3628e992838b288e85193b624b69b62ae5c46656505fdbd595891775cccf0509b3316de9c517f6bcc598136c41cff16ec48c4ada0c72766d8ff16ed28604cf0a399e518b718936d9d1b330a6946ccb299767451cc7067946bb85197718ec485ccdb41c1f4b76c4bd0c19772cacc82bc7d5c4594cca3a64818537acbb02694b697a2cab883fd810c54ed892e52501c4ce9223ec33ca12f43ec638b7058b021692a302674136578bb1231e667857c9b27c57d071772dcc91f42dc4f8a30db0fe3d9720478a162423c2e4a127c2dce736c2fc479a61422e4458b733ced44405b88b0b7494b91f6444519a614e17717751cc7494519c611157426e52d773362dac498f18f595250a316ea099e0644afa629996e5042dd5d11d1835b462d89163504322674a159459543494db2f40b9614718a10e36755d0e71570b7284284bd1ce6782862cc6396e739b617a50c799a6b69da04d9e6738a08ed1464bc1ceaea0e508b28839ce458979f20a3ae663cab8aeaca678a50b9ada284ae863aca6d8a09892da5ea4a6285b459a3a0c79776656d17a928c583e91e17a17326c718b29e63eb3a19d1f48e9421a15b48398aae8ae96d2864bcfb055d994bc2becc95d5dced32575))
(br 174
(br 78
(k 9 20 0x2e8539332e626c638af204508f610d2bc9349412620d4f0810ba5f9e66281223d98a5c80e62d29998a3d97a09b17a24a46824d571692e60e6bb971494232bf9955d4306929753cc8107d122b083994203592a1dc31125244b9314b70ff0910c218a198a12dc2f4831e62e62dc9f3a439c1e6468e71265c8888235811332fcb720e2767d8cd907314bd0ab85c89509522cb73a4519626981ed810a12dc3cc2dc738739894957f1460b71ce189722fecc81a4493325082281cd071ce2dc6f14e4883cc675572c223a92902b498a0a12dced031251a0e508444a12dc0a13bc5b850b12c5a4a071146508b7312ce81246f0f62d22e52516e628cd84d8c5474c0858d811814cd893a4bd36c2bc1c4bf0d3071315072c2063146146ab9230e2ce8abb121a5312654588fab0858961604b70b10d327c2c44696e7481d25b8a131c5783487387397f1995dcb7564bf03497e588564588c48fa5b8acabe5d82fcb1069162699196051137441c15e37e63a224942bd071767782bd0717662831d1146441c70d110c0b06b9837a8e5843824d83eac29195f2dc0fa07b51c60cb98c1a465b9de888d308f0c0a225b8e957c33a66511464b11070604c74451907d2be2be998ca95f316b986947d48c1d21dca311e24d970c0ae257cc1a325b85b9a64f819d3024647d584b70d899d1195d4b705ca3251aae1a529627caf0674d48fa2e4b75cc62cceaae2f405bbea3eb3a285992d292833a3e818972d89d21251250c4b900c46f2e4b705cb82c0817f48caf3bc478c395f2dc2dc9f1f5115dc2325d5571b10b7362bf9751c155c615813a461c5b9772e636251c9daae34a18ab497a28525474c9)
(k 8 13 0x4a8889da06512a1f4db2dc2be7483e8ed2825b99e24a4682bcb291a698312d094733c26e679230d351c7f94614719e9287199d19d246678db1f449436c67aea624a12dc26c5dc57c9f15f1ec5199e19e5b8c595716e69a2209b1466d828c4d8b71bc6394234d072f41de2dcaf99e2c66986797a588ce8468e24cc4dcc4962312b085785885f9462bc5dcd996eb08b699eab891a922ae678bf4dc63aca39d890cf0fa4359d0c499e2fe73aea7986d831ca15d45b8136ce84dada16e399ce5944905bac61ce39ac20e62dc7141c36c678b107715e5b9d204997a698246624bd67456cba891afeb29571631653cd771235cccf02995e24c316bb8a3afe14f2bd830bd15e34250ada3d87f8936245fc4cd773121e65d4bfa6e5cc26d832dce7494c5))
(k 8 14 0x2661114cc9184d92516ec58838b72cca19b617e316839110612dc28d4b34c56c5dd570b74744744897a55d2525e1cebb90708b3cc7112505ba1acaac21f2079b4a73879ae62f41e6bbb3a92a9620e20e474db5bc29cab9071074740fa5b886862d574741edbd0ab8f6ca8488ce9025ba4a7397662828cd32c4674c2833663c2ed77296deb3a2aecaa4a0a54953d02eed2aae52d25474c913325e43441cc08435952dd613121c44cc7d88b16e2de09b6fc5b93b2ed95444dd)))))))))
(br 153
(br 131
(br 102
(k 8 16 0x31e55c4b8ef066d5722c304ef2fc17e77b0e01fcbd5bc778779625383bdaf2e625c5b466ccdb3e3d87f10cb9afeba83f93a18f4c4c129c1fca19664f8d307b13a34c55cc12fd47159065ab6564564bd18f50d7709f16f2fe0f6b9ad2136ae8658bd13ebb888962a38888c197730ece83d8bb93e13ec7aea2c658a925b84d94908304696e2a49732c5bcd316d16e314c70524c934c4f8a496e478ae8c11a65f9e617a17a608302a393e13eb98c691a2da274baaeeac816259a86b19451452722f55b0bd574574ba8b104fb3a5d45cd771625b82c5755b417727d7550d493fc2da60d491cf1492da5cd6f28662c3155b2c6292c1ab215927c5faae1755b456cab9523141dc4786493ea186297e34d7705497e34c3148f1373bc25c9f54cc3)
(br 100
(k 8 15 0x1432a61e60f65b85b9773363f8f6a38c30ef17ea98525770950f6a39536643bc9f2d2ae8a4892ad2ac82dce926a5d58105f5475a4ad95303ea224946442f2c8a4a2dc55ca9996baada2f20fa615950baaf21a6e0b022a6b684e865d771775b46ea8e4faba5487496916e2867f8c085b58154c8f02f58155caf0c32fe34c5248f14711e5b8ff061ae257aba1532bab694327c2fe23cc3079aee57826c47a925b8ff14927c1711ec5895e15e7f89f51c23c6056f2da27d535d4b513113560416a5d557286b689a85ddc12a6c297d2daac85e9430b5152b6ad205093ea38c088f54c30ca995756423d6d574c1)
(br 110
(k 8 13 0x54d8b0a93142a5431a50b687d18aa38caab62daa99520bd2a543674382888159694492dc9ab3a31618ab684f93534a08d2bd6d674a90a09732dcc09d2ae860569027d97604605351972a6d4aba13515311acbaba26a5d89f286ac84688908d3142244fb160a92deb4a86b69821861963e82eca90b717e30c2ec2044e96e5485a49d2c4496742b2cea8605b93a2bc611762a450cae93e6084e82e95216e16eae98250ca1093142089304af30274a8a2865f4931a62344d89f09f11a5b8be830c9511aaca866086098a2945a4be9621352dc5789f15926a5f4a50be895564b4a8626a50cb10abafa34aac98a3c81f46054507d574a9b3a2a65745bb1631458d432a539)
(k 9 16 0x1bd0bf1cc0b126a4b8a9b26ba8bb2d43fc5d98233a5a45d56d14716955d7d2a430c28251c9d12a7f8ab8409fe5a851cff2a423cc104a93a30424a4896a5f826e4891628e116205572d4af5742fa3b429d5d23c17a5755915d5cc5a45f4aeaf25cd570bd2bab195e2f25a4b197d2b25fa7209c8fa3157528a17ace83044eab255c2f5536342a65e85a85a92a2b25098626e0b51ed7303e85792a5a98616aa096eae98e14739c5d5d4175990c36956d314468b69630aba8e2f2675535d4bd0ad9532f4314a995917a4685fcc513e76a721d13022a6458d2ac618a58d6d2f55d05d9623b4508a508d2a54502bcc50a398a5b8ef04998a5487787d2c5690738fe0c56741a41ec7f284bd1772a6ad85e9daae85ca8a4e8618f316e11a0975b45488d0b4a8ebe8be97a18a2f4b75fc3826bcbcafeae8de16d2ba12e2dced0b72c65e8deb782949897a5f96a15e142778548c51427985087f39c1535fc6f24c2a49885e8a9aba778a9ada2745993e609962ea25c2d460b0206091aab8468469827383049d08d2a4234b530c1824e96211a5bb1a16213a11e549ce2dd7d024cb78cb304a291a1863045496a16a0ba5498ab685785c8b50af314c328e15e7382bce72a651c930951825baba2d2126ae857aee2ba4e43f9ce15d3bcb78bf54c1c4a98bf1595dcc32f4d3))))
(br 127
(br 136
(k 9 16 0x18e0b936d5d053c7b1e61ca47aba29e19a28e648f63cc36c8f5a45c5630f313923d5b18d2ea2feae84355b2ba9c8574c117d3954f624a90b19870a10a923ccd0a91362d2668cdaba60a9e19207f1eccd2ba19a2a43255d305475b41babb8374638ae986bb96f52cb194918b2daa386d85897a2ba2c661d791795bc575712da6384e56f30e394ae97e08f3049c95d15d394c353d350b10a79471665898236c2c4a39926241ec508a52da2f4ba98d434c499d2fa5b4b10ae86d176284b6962f185e4aea9e564b68a166cc703d98e5b42847197f2f45f4608c72c45745754f325770dd09513a2726e8d3aba5b4c116a13a5c9ce18e25c1523d94e2febb8588a723ccd57c07f1472bce52f40bc8f65b4b129c274d596325ccd1631831255dc53d955a46357118d19aac96d30c2eebe8ccada648335713120a75dc73afa1ceb684d86e8cd13a5389c8cd2cd69305430dd19a2c6a482fab7a925cc2e6a4aeeae8baabe1755dc19a2f5774e43355f5641923746696d58c37466ab219a19233577312afa8634a5bc6046496a2a45c42f56d3042dac099a2f20b13757d19a9c8274c90c1195274729ba2da29ccd17713e5ead23125f42742545a99237458ccd694728b48c93043046149157d5d53cb7)
(k 8 14 0x52cbb8598a75cc29c5a54716952caf1690cd29c5d5590cd0a75a56d2f42eaac85eac61ba314474bd19aaf8ba8aca8a509492dc2ea5085b95e4785b4af9825d4e705b99d09d5cca4aba57cc71ba2dc648b5604325450af3942e66755d292488ac9751435142dc5797317aae982748ac95b2da1821bab48b4a961bac79592bc2dc53d6d26a060a9e6db12c09493cc3045a54f2c656c29c638cd0e95d43056316e5e82fa5d5a90c116ebb98157c33aafade19750d632ba57a7217a2dc7385b87785b99a315372deac8b18648cd2e6bb8e750c19abb8c485b8578bd5dc65d63565375742342de60aea0c12bc182c9860afe5e8609ceae8c095d3354717d06716eae96d18f5a42f43a45e9b6335810c715d182629ce0a38db18e39d815b4a153d25))
(br 155
(k 9 14 0x31a8c9750e7674778c50af15f1892bc314bf1de18e312578af97ece9b61babeb82ac9713125d4c50d3abece9ce142142ce85659d23cc357433a1ce2faaf982ac869d5f5d462453ce717f705b31c1564bc85d559674c0abeae86098111d5d4564cd63cb70af8bb95f634c10b55d4728498579b617f2bcc318129e2d4ab98e3142f4a49815fd4708eaae674c0abe14f3026385e8ab9826db121825e4ce8bf9892bec0973292bb96e1572a6326a393a77aba7486141366d8c33bc2ee3d8c13345f431d9d19a5b85e97d19a5ab0216a4642e25a98a17a66861953171334ef5d418e648bf8f6604c717ea386355718e5dcc32eec0afe624b797a5ccab96e29e2ae4786291e4e8629825f865d572e6778a70c497a5ccab96e6d8608152648c52f54717f30c6d95e1b60bf182478304408bf23cb517d53c17753c7b11e5798a18a0c75dcc5a9e5b9ceaea4a2920c72dc5f4c508cb02142b797530466ab206d9425b85d4c94643058911918a53c3124e846982182a796e08b6fc5bade0c94641823798a2dcbf09d1ba53aae5241250beb3e5dc8f2742d448a9e5d4c517d17e609ceae9e60ac96e2b2beb1e17715d5e4e716e578ab9635fc2bc6e85f8b736c2dcc30bd08f14f29c6cc4795e16a30a574912dcc51772a4e7039d75314f36940fe53cb70a796e5397a16e57aee54c2dcf305387f11e31eba8ba82f5595f42b26088f2eeae95e628a939d9702a45e97e0c12f4b70b72bcdb0ab96e2b658c30423d77574c539d8904d8c115e6d8b73bc2fa5e8c314f2dc2bc5baae1a93a45f4c11812dc9357d39)
(br 119
(k 9 17 0x5489d2e619a5749f0c71a327c31d4757c618a396e5bc17e19a192bab0e5754711d57c312a98bd18a30d694746256d17d1475749d05489354c2a54715f30d751472ea2dc61827cc7aea33a4eaa66699617932ce50a98a9ada4f85096d30cc155c1966494518717a2ae6599aa1855c2ea16ec095727547574e92720c153c2f55309d36c0db2da60a9ec386596f31c18160d4f18750cae96e09f15d69c5749d18731e668d384e9a727cc115d17a11e5493917511e6682849f11e60b366d85a42f26daba6285486f49d09d2855d3243625d49d272316b497a0a762c1a6478479261ed792e266866ca90bd34d6d16d0a762cc11390c5ad24e8d399b574324ae866ada548bd0cdada2843258b3049f54c2e627461d8f36cb755c32c0638f61266597a11d694b71571571ec658b73249d0c719634c628c92a55d16d2e22e22a65c47b5d40f62dc9b04e8f627d4b574cd02dd8b17f55cce8abadaae8275590a9ab25e8c5aba3166685e95d1523356d5d4142658cd09d11aae8c7ada15d3a4296ae9425b4db604c151d25)
(br 115
(br 167
(k 8 14 0x6245a4c6865aba16a39479b121812d25a9b10a9394b755c5a43157d2da1595a42d2dab022d2c685a5810c57055d0a92bab6aae608ae96918d1a55757705a85e9725a4c55f456d794e4394c4854982a185a434c244af57414b2bab4afa2d2b893a62827462cb71a6ae848a725e85e981634be8c096e50d692e238250c5eada4e42855d17d2e213a57569057abab698a5a806d705595f43024e98517ab485098b5c43023d9695b417d2e45085dd35142d793a2fa62847822caf31455cb762c6ed6d574c14942741356045ba4a2847d98b5749d0c08a95f5b1342232c098931658d5d254c29825b4152b18574c72d4574c117d4e4ed07d14b3043164eaba30a9c9ba13a2d45897930a5740fa9c85ab4a1622455d2dc574a939511)
(k 9 14 0x36c4e44e42449d574c50db30424a5a8e517d2966284a86104993aa596d30424ca934c152ae8c10beaf2728a9aea5b4cb04e4c51825382b29c98a5b89c8c116d2e42342353916d24cb50e516a4e4b734c474b688e8ed2d45f476a723044e8be9ca65b1e32e5b432d190a714b3045495d34c152658548cb2e45ead25f4c69752da608b896d2d24e4dd052d4311e65812cb5182539a6c78ae8658c12a42d2659751b6a18549392ba182479a6d793e2722ba4e4bba4a0d33946ea221752da62963304ae97717a27262a4a5dcdd1ca2d45ca220dd574375393cc5f4c599b26a624bb982d78ce8728e232e2c6b996d3045a4c095d49427cdd65cae860ada645111912e69c8988c71821826e8c53cdbf254538b11392e46d86d9ca2f42dcdd18b0db50cb688f30452c5e5393158f2bc06e93a395195745756d0bb067cc123cc5aba2ba7284796a9a813a928b717d2e660aba628ae9352a45f42f59d1733142a5794e4bf14b0bd3562965c9523042a460aa61da2962e48f2a65a8ac94b3945a4628ae9352a4728b51752da5ccc1072b221cabc96d16a4786296eab82ed5905c9962d5750a93942a56950c9c832cb51853049c8304ba93a3959d0b493a2d4564e5634182c2aba139564a598d18d5c46742245cb22ba985185574ed0a9182b68b48c6a96394c0860aba2d2604c695d2745f5393751157c39465ccf85495363c7f05097a3049f09f2fa98aea574b893e5485a8e52fc5d42babaada5756d14e2fd9d054ada2ea98b2e15e2fd8b3055718114b3043145b4c10bcaae5f8cb575250a91824954314315d4942745a8e50bf18157cc115f2f2ae9750d9b022a4c58bf63d572dc5d4ae9e618233a728c28608a95d4ed19d5a43056d0a91ca30469aba16d3040bf62d5d274dd44547))
(br 163
(k 9 16 0x1ed9b55cc997716917155c444c09255b45dd5d65c1691ed5724ab98ba8c10c1574799251712a621a5e55d32c15e25c7f0a91bd7532c9282745aaba748ab95d304c504faae1731731bd7532c152ae8c0864aba6081ec7f33511060aba335255b45048e888ad25b42eab48d29692741364e8d5ad2e192e61c57413eaea227d8d285d5a527d7309f23a2ea2c4bbae613e4baae5bafe0f3222b482624faae2d265aea196ae817a4eaba15d6cd752ae1e61bd690cb1693ccaf3145d4c095d4d42ae2e66593e3ccd36bc17355c5fc5cc7b2ee8896e3cc2dd250284c119a2a51124a32c61cf3088b0661cb98b9aae5bada1572f2674a496d2e63d8db1572dd3505393e2dcd35bc12e7497f1963040b765d690bf9875a56d0bb9796945483057f5b55d15d2da39535444604b88d32da92a9e2ba0499621824f83049f5b43346945093a0a127ca91828eaea658668669755b46055d0548cd5b437ec0aba58860433460ada3d8604b6ababfb36888988b11792fe8e82dd1d6cc27c16ed9a3ac08acb3611d10d444a91752d4444cd1750e2324c15b55757c16a2f262db10cd0cd2759d1ca0579523947b04eb3a3946747b16d33ad996e54ccb1e6ab81734c4b48cd5b4332b6b3a2eeae8ac8ccadac5aae2a62e63d8f332cc103941c4ce93a5baae33a2dcaf85b9ca658b486656d15f33aae86755d5a45b57d55cc15fc15f5fcceaba7483a5570c515732427c694d596e1b6578d32f55d13517f30232d6d3042842dc3056d574cd49427c3955f1692a49a84d44d8a92f4648f30bfb564f8bc9a6ae8ae83a8a53044883d826cc11a64f99ab68b8866ab219ab6816a3347b0e5b164fb4a2c55d05fc9f10d33abbb4a30aaf8294c15b4274b15a4b7444bf)
(k 9 15 0x15d3a58927222261c608b8a4a34cab89c8929631ca30469aba30257571625a71812ae23c7a8bd1425485c47b275250690930d2d3813a49a4a21aab8af27cc10bca6a2d226a869795f4434434c12f2ae84f90d2f2b68a14441ec5783db4e5e4394c48ae74b3616d1c10955e4c496d575111112dabf8378b693e658e905ead233434c5fcdb13eae8b4b1a92aa617d3046046255d3a4658c08d19891b6169304c393e5dd7d0d38bcafecd989179302362a98b110d624931811793023cabf886aeed593eae8704d0aba2bad28548c12f2b4ada88abe04a94219a19abbada3022eeaea6a0f654a2216d444748508e9182cdaae054a22868e94e4574574668b6aee4790d0d315e7485dd5d2da50a4a6185b470d5d44417a7d872b0e1ed8918327c444b11a703ba2225dc31a616d60d8730c2740dd5a457857b060d66ac5758327460a227d82f2b4a224946ace5aaec381acc334d771792720a137e0bd5a5892eebe8489795742456d44416a2851132d5f2dc5a42bac195e13ecd84e8c952c324830af22c4d46488c8e92d43256d16e13a5749c98a13a66b7a14226a868c52da14264982152314284659820832755707b2bcbf1351821813056d2d2514314b699ac388688f1811ea13eabb4e1963d427d576fc1dac4aee31a5755334cf3)))))))
(br 156
(br 131
(br 105
(k 8 14 0x73aae0c52f26184a8bd1e6a1b7e17717a618b71bf17a6d85e5572c6a997e13d2ae2f4669862f266c66ca736cef0e71265dc55cc31de186a9b2e06b234538e71b62dc498dd0bf12e0d6738b715324cbd0b51baadb1e179191564c30dd0951ba6195926a2dcc33364685b8dd2c42dccd057986254bd11154d7713d02e58d3d48d095304628ae9ba0fe23c54881334f30b918212aae8619ba332594cd0c31462ccbc97a0a92f54136d6f17516a2b22f41865e8b73d417a6192ac68c585b8c368d3d1ba5f417a489591656a4594c51a91264a97957430cae8db3355f)
(br 110
(k 8 16 0xcd09f0893348b0c21853147f87fa8618a978c69692caaf89f1e429c2543b96e27cc10349592f44a8c48b9a6a28abd85b9594dcaf89a9feb99865789b08d27c2e66188d2dc27d5f3a4222594ff62c254c5304624ce8c519d116a295215e11667458cb72a42a4c51f41372be5b8fa314cd57417a0f24a8a297d2a44d4be98b302608c5ac258c6b0be9523e826cc114e27c58c950b1a8a54a862fa564c50c5912312514a9574ed04587d2a4b18588a957c6354306d31541)
(br 101
(k 8 16 0x7a8a507a916548614a91575f5632f426a2fa5a8f27685bd5d2ae28a459022a4ae8a2b5e28acd8c7ae62e627d575ec13e3fc8b16e152619533bc204d68468a957457454b3a2c6be84d953152baabe6681fe1bd792f416f2ae57cae97522c2eabc8adabab197a548bc97226a76855c8d0b118654cef15b2dc0b65baba165112575991795d55f15b0a9aeab9822d452ea5f4aeaf22eaaf9520ae96e30c971361862dca958ccd1f42b257c24a4096e668b10b72f427aaf9352d42a66695f1694f4a92cc31e54cb7a4a57cc102046948d0face8b28bf9da0813b5796f47905d55322caf8ba845b0ab197a0a917a495571dabe8bc97d2d42343e8710459632f4a95741da468578bf926ae98215f1165b8ef0b71fc30c97334c5)
(br 109
(k 8 14 0x4942e437abc97f2de628af9995f4ed1e45e82ca2be73aba628a50c50b7316a0848986102bc8a995b2a456c54a4a5e87a9452fe2dc2dd5f314911120e7564790792943143c9722de366c797f19d574af95276aea15f2a457c3b5432f4ae8cd8d9aa61de9283c986d584d83b55f18650c891572be5286292224a07b54cab94e5741e4c32a59933406f2455d14a2ba548b914318a57c186af81bcc513662d895745745496550415262a4a5e825c528a32f4294790c4aba18a18aba97a294910ba97a5744a97217e57c31468d5f39ca1892a8232a36aafaa62f25d455d7d2bac49527685755f0c350ccd58c2fe57c5cd570955bc625631bc6284f45e8b719a61b461362c254cb315d1526249a91e13e2cc55c9b50c5d42faabb362aec48489ce629da17a254528574951266284fb1631e302316beaae58c8f18f2fe58cb3494c1)
(k 9 17 0x2444a82dcaf15715e9a96a2ba62856455cc08fa3697a16e30c27c498b72d4574bd30416e18a6186cd532b62f2af91624a608d58d5aaebe8be8ff16e604b98f56557958c30c409115d4a90c6af20c32f2675451790890fea9957635ab0ed24a60840862889102d58c1595c10b715b2a62b6bc8d7a86ee82ddab2c61027aabe2ca1da30c56cb76ac60b820d5b1abc8af9ea5a40ee29cff182b291ad684f8a70539fe61854cac8c7a861795f4c6abe598af9792fc564be96531454cac94e9d86185394a2c42ecad8b994e2f2af93eab8bc82a64fabe4d84096e17d29c5a8c350c54a221861da4485987688d2d4538769122449f057ced2b64f9520a927c8116315f56c12e44ab25b9eacc83b4458b513b2ae538af8fa4f8bd9e614e1222a4ef30c2b26198a1634ecb757416e3e85e55f0a98fa778a916eba8ba9532cc5942d476aea14e61a861433fc4d83d97e24a5744bc8b2dc50cc358c2cc4188d304bd3343d43e95924a0b330c929223045e42b2619412444d422d752a4bd0b196a0bd2e4caaae5657d1a533a65456caf8bcac6122acaea32a2f56108117abe97f1750b724457c5d48f204548abafacc9da1725d42b2578d2857a6e488b520457c26ace95e5484784897e2e6579160b515e4082f4b72b63b491152b18c1574e7)))))
(br 155
(br 91
(k 8 15 0x50448d7b3265cc38cc99ab5dcaf0608af5dcd597a0af5dc5dd9306195e5dd7b2be73aba2ee6047a8bb86755f2ee5eabab7839d5d069caf97a3b5752baa0ac615e03e97a488e5162374628c78bd335412beb08638af1822c6574b795f2f435664d6163c326b085eac65bd811eaa78c08c0b1e0935d46d97a18a2bef38c739c7aab62ba5bc58d5f18a19a7a8a785790d19a928ceaba3b453c335251da15e346356b78f65a97abb89e88d19a5cc57d6f0cd3d4c301fcc524c37424cc764c5cc6195e58ce75642fe5e4a798b2c6654c0b120f948c58c91b121f279836da7024d135fdb32c6738a785eaf297afa18b5e467513302226b0b1e2461b62fe574c539c3946d98b15e314c356434657461ab2346c596357d57)
(br 119
(k 6 12 0x15324cab84991e3d4578e52a4574619720c32a42a557061a46579821d215226cc12f4574a996218a1263fc24d233343047289318f2a62f5571ea6786282f525304494cd36ca3)
(br 175
(k 7 12 0xb185d4c5186ac8912d4244a9312ae98d067ac6be8b1aea5c9ce18658caf0b96043024999a1575f45f49317d29e5787db025d4c10564c36742fa57ae6604ab85797a748769792ba1dab18748c114e302302ab8609d2679263d416a2fc55d793a4bd0c717218636c8f2bd23)
(k 9 18 0x4345955316f53cad8a997732a615630a35e458c60aba14f5f45f59b047aa666d5d32a0cf5e4adb1e15b6047f84bcc3655656dc182ae8aeafad081da4d8a70abae62f2b18b2aba4986086089b28cbd33c574ff62c24ab2886ab6ba829e679771863fcc125e23caf0b90b90489465e99e2d42e4c70cf1572ca2f55d30428c21aae8fb304dd07398e06d14a609a13162ba5c84342e55d305632ea086982ab9753b458c574c110d5d422d252f417d53cc12bccf09297a3b43b4c136c30260824cc15745188b15e6e952c486783a45c99e5e86794e0a715d3a4cf1fe1ba918b92bc17a22ccf2fc2ba67867a463fcc11ce2ae4346e8e530c33c5f8b3182668918ff0b91863b47d85fa4a2fa63d4f30417a5386797e14e498c30bd3fc91946548336624cf2ee4bc919460aba1a29e326bbaba679230cf3fcc107d9773049798e19e66936bd822cb197e0608d233430c8b2fd571262462c62fea99b62de798b125e0de2fe49849962b285289306f36c799775ccc70c73d458c31c8b2f41469186ea5e578ae87b14644cc58c4ac612514e499591ec5d48f146304cd07dab2be874936bf98e2c4ad97723c798a309b1e65dc588c7304b7abab285e5650aca4a5e59d0869995e458d250c153c595595f45f4336be8675b35fd5903059b2a64d8b117d3cd8b575570e902455929e4585757d1865043e81f4a95e49288b58ca32f4564b29ea0ac88b5745754f123494c1036afa2f45dd5d3a43e45645657d2542341246f2f45650d28caf33c32a8685aaba1636142c648aba5d4751f20b51daab95d067ac665d4f0af5657d0b122c0b122d5d3040b32448f0ac91e5a8599820cb9224788b1992ea3c8ae9825386198f1822e60f6a584895955cb095d6ccaf49430c538ae8a931e5f57517d2ea5a8ac95329e4585a8a7304f339cc5))))
(br 151
(k 8 13 0x5f86597a0da638cd0bd062aae6696e17d58c5f4b70830b72bc3358b55c2a5530cd0cd6555b17d314b51a52c66242dc2dd6318e39d7b1655dd4106eb0a2dc5e4cd17917b5845e56963458c1ce2f4c4ac65e45796ebe831c624d29ce55d7d32a2fabc8c2ad262a9e1da37455ca78c72f43b4cd0cb19a5a8fb0b331c47b460e768c7d0cd65455cad8c8ac62a6ba9da11e62d4f1f654862d7d2b61915f56302eced6bd751575a462cab8c2ad2a796e1861865e8fb3bc56cab9890bd157334b71debc8c58cd17d0ab9161165b99abcb3ab1afa2cc674beb222aec58bab122eac68beb023325d42e45a8bd635793b417a38c1f4e5346d798b53c39cfb57d11)
(br 127
(br 187
(k 9 15 0x18e37430ccd0cd27c2c65494333c2d41dca18b307f15f2245994e6089286e8af94e538dd12aa1863936608ce12350cae94b182518519ca2860a512e61846a4a1825195d3a56304baea58c235232dcbd06094a14358c58d5d2a448ca30c129c334294a1ac60c72f4a920c5e42949f1661665391216665c8d304b1821a61ac6574a968433431c5398258c674a957c2d46dc54867525684cd12530430466abe1da6e8f218209b434b514a0712d44097a2be13e2f448ca750c8699a03e97a28666a4a654a095d2a57532c29672866866866a86bc86697956c6096a19aca8d2866ab22f2594acac6336684baab60bca8666a96618694e51821ca1622be609a56a4c89795f45f58553c57c2e5a519b17e1e62d85babe608ac8ca9ca3889e98558c3357957511023cc339413e6585b9ca5c823cc309b32cb50b737432cbd0dd143494c139c494588638469965a83395d1d2286928a30c72dcbd0910a92f4b90a710d30cca9410254b730d5d0b731ce518521a1231cea195d494c10bf90d1d21f55d374af)
(br 175
(k 8 15 0x578bd06da76478ae8b51432f453c5a99a88b5230cba8658ae95ed28618cd5e43358f0499865986e93d186b18b0861a7a0b330d8d2f22f2ba8c198b2f26755d7444446e93b1961122346e97a31ac0b1231e1ba3353b08d122334bd14f17ac0b5a196a096e3022f418258a220cd32c57858850cb12f41fccd166888d1876a86186a7982db87286691e2bc664cb0b31861655a54330450d6f2eacb8335110dd4ec234bd17532cb70334c14ec2f25bc8b32c5e85e4cb5d432caf48ca70bd3525646084a8a798232c5b8bc9b10b753c93604564c09411965785655d09353c2c5631f60b160c335635e459a2233a2cc2f5792b6b298e0b91867286196217231c5b96a2f42c4dd0790792e42e4a932c57429cdd304e7)
(k 9 15 0x33c6ea6a5ec5e5110bd2caa185e9de11130c668a18a31f65e4cf65c2f43957b179296595891960bd565351852b2584c106e8cd48c3056906ea462d266ac22cad3a862b23746683ec92aca60850d2332c565691795759729c1232e4598bf33427cbd05655d444a099e2c21f61729199e57891911091a7658d5d0fb24630caf15d2f4a09ba17e48ccb2dc5642dcbc8b35ec52c32d5b624182ac8ac961604294cb2229a8888af1622f45b8cb08317ac99de638a58504cd4ecb28618dd4442c67497514328cbd1112d4cf0cd2e4598bc95d2f4578dd14308d594ad87195261b2e2760bd3bc5ed3b077a76cbab21a505e8af6dcbaa46b28acad2a18c5846ab263cd396152ca71b30cd1962f46e94128ab18e89792c64455d059ade0b51c45996323412ab18b330d590a097525c5fab65b861854af6186c4860a961253045bab61822223d8cb16eb1824c953bc56c9b31c2dc59543076aea5a82dce52e42dcbd14330423460ac62ba5e4be9752d25946554128a2b69d8ada9650ca939d7f0bd0dd1793347b14b36e32c26c74b024998e2f42fd3b16f2d22fa4d4c705750d31da54441b7605a51a5444b717b1b7584b4b1e6088883c8375a531e6096ed58d586d9a1304e70c10974ec234604932dc2dce7066af22de2c4bcafa1ce2c4c297932ab48c29a52f2aea227288885f4bd06796230d1169c172888b11522f4c705e8cd1ba8883ed1162cb71961b6304e758d4f)))
(br 119
(k 9 16 0x15d4ec3ecaeab26047a9792dc2f4c71751822ba6688f29c2f41225e8ac9822e55d44411a394c30c33345d47297a08f1826693e08f334608ba8c12f45e4aea226786285e972334db0389794ec276276389795741c461ab2918ae98b15d564c08539412f466abe24657cf50cd63cb705c99e36c48cb71ca2a45885e55d11129cbd15d334971531a6152444c305498617a67a46246196a99622ba302af8f52dcc75bc3945e85e8619ca2c4668a18cd3046294e2ba2f4668619825b86291112e1c630cb72becb88895316e57cc753c2bc48cb106692215e4a8a930c33c9b0cf08d27c5485d4c32e430cc50cb18e24460a4a574a0aea15d5d45515e2f26997a13e30c6799a3b827c2f5115742f5792824b85c85797a3042f4e50e5125304cf0bd3140f2ac8c106097a3d447a466694e1722ea5e8791821232e6ae94f14e30ce50de8f25d4ae8c13142862d8f52f26696ebb853cbd06f46d5f436c13ec68b72341b64aa7a608468c52a4182182bb860b56d28be9a6091304322489a6de97a2762d2a98b4b1a2d2c78ceb0216e305770d333217a60aca66a4a06da7a2a430c304db16e668609a52f5250bd06099a2a525635a30548d3332668b91623959507486992209f66c224bd0d212a368750cf244244c50cb3364698218a304a90c58b65dccd4955d0a904091a11634ca93345c8b109d8db2bcbd5e557)
(br 115
(br 167
(k 8 16 0x458af96a116348588ac87d5f426c6e8d272817d2ba3a91e11e3e8b7394b9048ac6394302634ae84f8935f4224b71a6af96a76834c2dd635f47055d2f22d215f33d7d1a5382ae876af2ef95224a2dc58ced2f45e436847ad26946e8bc9696f41a647afa11e3cc698bc952ae88b06d06d2440af6556937a2dd8f169695850911a6ae8bf98930ab1a1a125244c297a37432617aa59a619733e7985888123c5b95e0b169c5bac6beb920549a6152b191e2dced3146b421a5c8b517a2a5a506d858c8f16e62a1aca82c65c823cb115226c4b8b73150d10d375851e71892c6bfabaad86588f2f2a28be8a930a0691522c49357415e36922234314768af8a91b44691e3ec3745a52550cc1)
(k 9 15 0xf612e2a44999617622630d5b2dc4347294e2866088916e29c469ca152458c512216eb18c12fc34c5e8b11722d424aa18db3049f0ed07d1965a8bd1632e45e4c50b5494172a184698a6099e2c6172548769820f225c14e16eae996342678db2a429cc13943b43b4ada1a2f2ae869afa5a8618469825880dabea4a3b43b5791772b62d2bf96117d58c2e4548b55e50d0d30d2afe60aba6291e0b9394434c517a30c31abc96a18a4f417231cb51592d2584bc98a1f50d0c518627a5a91aca8bc8b90bd1ba16a6296e173314bc8b93cc07d2e5b319332e5fcc523d5d08f05aa7a674f50b505ba1a234910790d240823d7d1b433a40891574c50488a620c234c31a65ea4a18a15d3145ca4a6095e2fa1662fc488d581d4c758cb93b426c2c6c49812fa3a8be8b9302564b511a1a6549ca17d31cb10368d217569c2fed3afa4886857d2ea5c876ab22f258d5d3140f25c8a916a2c25f4910ae9792e45483e96a3062cc618d3245770bcab6c086985a9f630c0ce34c910f27695d564b715d2ea3422babc8bbaea342be9720ed5f42d5790ed2f2ba8394b9575a905aaf2c082fa5a8f2ac9960911812a41f454aea2ba2a4b73b4604e51ba2ba588674ae93d1d4368ae9ba2ba7d9821da08f0892dc4f8713b559089304c088692210d24c4f8812e433c7d05bb1a1522dd3d3d4b54455f))
(br 167
(br 99
(k 8 18 0x19e34c5b8bc9e619e34c13ed29e6be82bcc51795dd8917d069b2a634c89c15dc69589177312bc96369c0c127cd315924a17d694bdb261a67199e30c694bb97d3cd9b17d2ba5e4625533061e6bb95f32c0cf18660b36182bb8cb069aae60cb71775e4bd10d0579614343ccc19532eef38e20f310d1f6618db304728bb95e1da2bc6d86d9ba2f4d36ec6245857d2b267b360f33422bd9b27c3ccc30b095b1d2cd97f36cd38898619a63cd77306d282f5771772bc6d9832dc4349aaf22a634a5f58358c126699630b1afa39ec695e1c3306d296eafb0237a34c6285b95f58cf50bc9632be5a50d1a50e50b4b4a57cc1434334afaf218957d6315f2c660cfb5f41772a4bc8b72be869c157511)
(k 9 17 0xe503358f58ca30f65e8cd98f16326aaf8c48b1abe66d7d44457caf1a73d463caf8c532c5bcc78c7b261e6bd8302c59e6126c99a6302304c58f55a4bc95d624d28c09931e632d7b66c4d553181222af81a67995e39431e2f466ad2222af95d724604444e53b42de868a1b1e336a98c0abe314c165c57c0e2be95d4444457915f222c78305bd1ca5e8f569ca70608af62412a31669469ad256cacb6e1a51f6db98b58c4444992e1632f48688d18d584ac95ec7870da51ea63cb18d58e52c663469b6e62d5f08d2be30a634be9f22f2356c796362431e57888abe58b2e069b6e25cb795f2f458cf50a91ca2c51169cb7062aba069a1a161435431bd3ccaf31ac781822e50d2f208d634be9d257b0214618119366d0d30428ce50b734cbd05e8cd34cf509a95d6ac31e3528697915f1f57d0ed21ad28c98cd5742dd8539416f6a57d17b61457cb7305115dc3cc31a27d610cbb1a315691693e4bc8b163c31ebcb1204aac26458f18f58c27c28c6996336c27cf36fc5e4d38a28e537a34c3c6daac6c796218f6d4bcb12be856434d7d65c316b48b087950d2c2698869e6beb4a1a55f5890c79a543464cc55ed9b0d58d3434de8d8869ac2694305251c91dac8869af2be94517d0e532630469b4a6841a6bcb12ae86986992a3b4928e09253058d5dd57))
(k 9 15 0x50d11594a28cf90d17a172be86683e9620bd3d4382bb99ac68c6b4a0cd29c6f4698cd5dca75f50d6ccad8beb3a2fa2f4de99d594a2af205b9825c9bd0bd1ca3e857d0d0fa668608b719a34cc51930fa3342e57d16e1723344a84aa1a3823e866af2888cd9532ee5e4be843462b5ed9b7ac5838866a1a2541c4c50608e2ce82f472b16d2ab25155d1452b262c5dc26cc58c8aee3e8c599b18b5dc8f5f45dc58d892b2a18b1ac212a2eecc85dccd5f4a28a95e411ac09796745dcde8bb96123c2557933aae8bb8c5b7a3957d0bf304332d2ae634cafb02312b18c0ac25742ee58ca917d294c0af20f22fa224b511a2f45cab28681a57d3125e4ae98a7683d4b519a18a0913144aaee2ee1b4a51772e44d456543081314b519305a88d52d43246c795e08d2f46295205eb22ac85cd5362c5656516963c62d790c533662d7d13516ec091605b66cc797d1435944d44687c96ec08a98388693144d43891a2dc1c4c7a86ac8a984194e0c632cc0a6a0c632d431432dc18a418c331d7730436aac9691b5604bc815ea18418bf315775f450cc5aca12331eb2b2e2fe604bc97d0c8ae623cbf8c50628af20daf0b71825faeed2ac619b5cc2baac8869535a4c78acade5958b0a9952316b2af231e1a52555916a31e66d8b5f41da5485497a09f4344f48d16a2f4c10a93358134d25))))))))
(br 162
(br 131
(k 9 16 0x2741a526a142bdaba30c28479045986588926e82740b71f55d374cb17e2826d8c30ba54b3a1311a65a85b9da0b8986505c92d2186c0850aba14250c3e9412a4dd04c4cb2d42dcd318619676b623882922a430d5d6ac2742342dcb11422a4c366416228454986175870b714245b3a66832c9d0be99634c62cbcada5a85084f9521764f8a5112274ef0792dc3d456ccb2a43bcd31775b4c30a51860a12a49f1a60b491e27cf51365b96a6685c45499a5c831e5497f36c16e5a8a132c5245ec9b1b52a4b68c38a950ccd3b5750509961574c4658ab96324c1266991e1522e220cd7854b363086e84eb3ab98b528423a4a87791a2d26049d19a171284668c21762849a8b7a866e8b561c2ae594b1a7a17732c8d1812d24e85b99ad898605b97e2359d1361262f62a45bcbd91a11ab684696ece9ba09f2eeb99deac8d086193e54c6f0cb51c30c930c32c62a4e717f04a8de779b618130cb72843164a8274db2ee9e84e86199ace866ada47aba1426d4234988ae93e2cccb13b0b313e65ada30e152bf8bf8a55b4286da854adac7850ade6d85998e13e13e2dca19422864e8509521ce24c50b166e9da608a08b70b704aae615eb78b999758c5f45cd5d4d416ecc9815ec3fca99365a98e0952dc274b908b16a589a61772dca09ba09f06d23a618d325427c9d0b70a115d254c33746a423a4a8d330c24c9d03b8ae912619ba2ba3026e916c385ccb726a34cb5304e9)
(br 116
(k 7 10 0x15730e30258c5244e8dd55cb714914f4d436cd30a48aea8e5a92f1491830974bd4f17351c9d2dcc719e0ae8fad28ae96e324a38a19feb29471433fc9f3ec2aeae96e2ae4bcc33040c725451c2dc7d1feae93a504619621f61473ecc12951d)
(br 186
(k 8 16 0x6583e96e648ed0284b7a320fabb9966687d8ed30436a3b4608fb186bb8284b51da334b71cea1814266996b69fe2de3cc13e6582d4cb5fce715e1527f8474a09963b4cf07f96d32ca302d4cb19ab48bcab25bcb7182a385b8b683351d5e45bcc332c609de0fa4746688e8ef16d0b5334cf0b696a73af223a18e5ab2a30218e5ab0e31a1928e96d05199e2ee658b7334c30ce8cd30c2d5870c35b4c10d309f32ced55c334658d584bb6668c718c355cb78678cd0b519a5e4cb066b165e42e43b976334b51493b461aae394b709b1ce07d2d466996b4876982bd82d461ac619ab28609cea187d8c33bc32266cb51635042dced0b5304c3ada0abb0e39d6d16d5040e72d4679b95b45ec678c396e66af22da7682dc6796a63476b2e19a8e80fa648cd19e5048b1f630d9d2a52f)
(k 9 17 0x2bccf51d7f032d9353cc71873fc0dd51cb71861de1debc99628e3ccc702bc7d0b5474c91ca3b4cf55c5a45885e57112a648375690aba3abc8ed1875b429e648dd2bca90dd27432461c57ada152b79712d25a8e54bc2d267833d572a54305b87686596abb9fe39ca782d429ebebba14f5f466b1e29e5f8474b522c7682e5af19262cb9aba5b8be9a12ba2baa485aa3a65aae19e50c2a4c91de29e55cb196e978548c39723d43d49d1da334574c93cc33c978f32862ba658f507aaae4bca19622863b43b4cb14f17d55c979433d4b505b96a1b42d22f2b1a5e12a2d5574740b55e5575742a4ed324716c430ca082551d05183b96e4a83b89796e11d55ccb1e63e95212f19629455c284a92551d30c16e4bc4927428e518a196e7d83eaba64830c9d15d1867982755d32c09d30cff50c16e7d8c34bcdd1870a10f2275570f35042755d12f0cf55c8b3340a95742a4c315d0a95e4cb55c979cace8b48b799e3bc05499e7d8ee30c3ece71da53c1f65796e19d5dd6f3fc1060954741428e96a4f430d6d33da304a89311d2d4458bf39c5dcef61c3bc738bf19d12a6786385b84ea327386492a8c88d08d6742d4b72da678bb9de5089e8ad9532ee4f41c4d299e4a8c59136742d56d23d5d05758106d5f46696d33c5dcb296d30c6d8b29712ba1b12557d1ba5b4e753c2fc26cdb0e72dced55c1862aeae8ed33c2ba358b30ed50cff0bf0af30c5a9ce1ce0e72558b1ba5b498a9e79823d4f1c10508e72a4ed14f22d6d09b16e5a8c587f89e9522dcc3187186a181fe6e8c9594375693ed1d4bcc1))))
(br 114
(k 9 15 0x17a7f8cf05395e1fe4dc3bd4707b1865945898e2f5610a739cc10c48ed186348ef15e19e2ba67457d0d09b4c4c71de39cc155c246498a18a72ee11a1f425cbd14a2ba1f4a955ccf07b15d2820409465e82f5752a57933d470c4886aba07d2a4c497d5e55715717957d6102d58f23c2fa2ae47b4633aae85eaf2af82a47d33d7529e73855cc31752f42f45299e779962ea63430413a5e8c096263826cbd0af9622f4c725c2be638c32bd4f15f17933c33caf51c33c33d354dc23c18724cc325c4d44d98e0e357caf0af50cff0b117a779d22d219a19a3b5815845a4605616740fa618cd0cb3b57507d19eb2a5e0c333c30c9715f1363bc4798e0c71867f94e053a1a2544d88687523cb539c31c2c2594ff161176738b29b6538638979ce25eb28ff0b0b1a2ea4e9de61b0e0cf29c12e31cc330e14a2f42f4b10bd5846694e7f86798d2faab85a8b126aa385388689d0e21f432c812d4e75e41432f231614eac9796355704db165e57533c5f433d754bc32c608b31362a4e73b432e57cc4860b52465652f22fab08d09c537a19a16a2a4588c119abeb6a2fad6ad205a92a2a45e4bd19a0bd50cdd5f459473a1ad28695794d54f06da9e29e5e55f0fa5e8b516258a6a5e8c116aa78ce95231653ca7179152674588bc99d29d5f19307d3354733c51c30c950bd33caf0b51621a6c58608b16741bf57d9d2a4bc9ce028d772f45a8479824d82eedf97930238d9d3269a8604a719a549fe0910cf1f4bd12a33a4e8ce95237a6044a96212214e3e89d30cef57511)
(br 102
(br 127
(k 8 14 0x4fafe56c3f85dca929caf8548775bc56caf8464a0926bf8afaf2232b798e2f2a3aea332196186ceaee332538ac8659655bcaf8659411dabbaeaa1830d9d2c21191de2a48f18a16a3b4618a0aee65aea9786299d13a286286658418cf0fe23c3b98aba9873cc32c5845e8a10bd31ea189329c1dc9b8a18a19425385dccb2ca4798614e769822fa03eaee8c83e85c91e32d5f57428432c478a1464c315d08f09f2e4509525a861ce316524c2c42c57909f23c50a32538b286194f5dc68c27d7918d1864e8b294f304a750d11)
(br 119
(k 8 13 0xc3863c564bd29cc12ae18d50d6125e0c3304cb1770ab9964bcc328229c5741dc5098660aea2843b8a736c5286999e13a6184493e2ee61c33c4f94230d75175564b49ea1425958f0a114a595816646488114a1596649f09f2a42eaa99775755723c14a618ab93e0d22ea5088117a27ca319c15355d690bd57428c538a51652ba508c0952112448a1122142c0b4a2a4b797aba82984eaee60428eae98107f56425e33aca508ab891aee4bcf56647b19918157436c338bb8c918736c770cf18653aca2ba14264811267aa663cdb14a15d2854755c2ba50850aea5e98215727c9184fa8e13e1ec51cc109f2eeba97a2b255cc332d25)
(k 9 15 0x17528230cb18664baaae2eabb83e8ed0ce58c62a5e5184f94251ca91362e655cc515750c5dc4dac60d20a934c58d771dc58c2a4934dc34c1a4699525391e11214ea188c855d19664a11a6338284a94dc538a191918aab9475d417aa382a48955cd313758ca34940c32857508f0b91dc4ba860930471864188f5d43b98a2ae699e62ea0ce1c650c775dc5dd6302ee508ce37a63479464262ba9521791da4957526c17a488478772a45888134d5715f53c3b49285489b1a629d5d51d1103b9363b4618a78a782a45e94eaba8623db503b8ab9da508a194ece824ca731408d1dc8f172286332ac8ab93728eae9421421a62a49b91e5383681eca70ee5498a9298267831a498a5464674a918a0fa1e45c8978678baa5ebc90d26c24c5298a12648ca98678c918615724c9f0a12951906792f24c5298a47a4a1da2c6a784983b49324a2952f0cf25e3d8b1a9e4d8988989725481365a8b1a9eaf91e1425dcbc8c680ce599862d575142978ae97953d194440fe3d8589262ba49426c49af6246af93e0b146458cc52be27d4f05889f14a3d85e57516353cb28ba981494934bccb0ba9722cc47853c9314f32c5d4b912f2cc478f21662ba3e8a111e4e84184dd7523c0cb26e3f92f11eba83fb323c84bc93274c53ccc7)))
(br 96
(br 174
(br 115
(k 7 11 0xba8494cf1962bc8d0579756045c91d2a4a106daae57c9a86d895674468468952a48f09294237433c47a6a157284799520a723c29c9309327cd362c57c2e4a93ec638cf15e498a78ee23433c578f615e126928fe15e5d83fc9329c26e53c24d5b2fe929a909ba4ace8675595d44956123cc5)
(k 9 16 0x6da8e2c2302106abb2e142152ce8c52bc60c494464a115743523069a1a7988684449d23c624a10c098956d5736c1e649879aca36cc553c464c48c31e631418a26d971591e6bda8ebf823d7706f24c7984997f36c12657a8e9b821a8897f352a7abe6388c8bb8c7494c484a84a92507119258da731c3a464d255dd810c092a31692a220d623c24a7492a12a2343894223a5485ca32508929d20a12545a91e3b826ca112a17a7485091e638d39530951224945098e16a0da6391e628c584a94211d2548f0a10e21b4c529d57074aae314ce97d1572ea509a957c2545789b18a15f604a119d0ee26cbd046b3a314cb0af9423155709507d92a2a462b3a2be314a131c604b90a10a164d1151c18a278549892ea3f8db8548feb98bb824d25312b298e17331c3f97a18a5942a48d17ace8254254a912526cc70b92d446824c495a10a1474951251d25e8fec086759b0630a130c51aee57866c8c8ac91a508e90cb9b32548f15914664cb998a142254469e62e2624675592ea6055355d3733c28e55ccb0ab996618ab866d372ee51d2533c13e36d112e628e6586d8a984fa8e928a712514e61aae4e85188f31206db022452528427c678c308f36c244a1172ab823d5704533c674c944436caf2542febb8cb0ce19e27c888cb057992c0a8e0cf17527d25142ab830ccf4dc1ec9184e8a130cc70589065397a2ae1422ae5399e2345898a7783488d0275a91a4cb12256415e4a8a391a3cc1ba2d4af3a41d232657d0d5dc3a4c728e65b021f63a4c299d2f43bc6fd3713717a32da718e306c38314f35dd730ce94f3cc5dd751933123cd871892ea9baca0dd09533a4790d6fc37486afa1f629d93444ff))
(br 180
(k 8 13 0xff0ff1d4aba3a4343bcf906296a0659fe5a98e0ea5384e84788e98a5a8a739da309d1cec98bd08f3e58d02aedaa865e84a8e74c57d17d3145f4c69313742fe64c374628b514abe98e2fa59426cff29d0d10d6154f0c702f44994edb9fe65c1f2af9ce1cea78618634bea227f88899e222739755dc6ec5197f51c19e39d970e7374a3a5e7d85383384698a1522f4a755c1b68684a8bd33cc70a729e50c474c514f23450cbd39c27437aa9aae18a13a52aee2ae18aac8a52341f650c770ce2ee638a72f4ef055ccf2f47384e98e63455c6386299e39d1d4bd25)
(br 192
(k 9 19 0x50aae678c7047aae62cba9ce19e9b84d9194bc26a5949e98e1653fca709f3bc34c11e6994e73b0e0e231c31cef17f3fc1428e863aae9785094e2fe152979ce0ea2324bca11d223c86a6e56cc590d30a2856526a67439d3d09e9de57da91a95d47a486985585870ef26e7c8635610c2b52ba82f56130ab289ba7a4342229e8b8a3a27ace89ea6a35a2f5611615943fd0d6fc1b68e90d3e5b130c25ebe8c68dab82ac862c748e7254be8dd5846d4479314d436c9b961088a6a63a1a10d585850bd0bd6d4c286158d2346e84455f19334d0d5954f0ac8c72ca7f83fca710d31c625375845fd470698cf2f5750649de2a66395f0bd27a6786784d9baa79474441dc51ccf17704a8bd1dcc95952f11109d2a4b08b091a739f62622844d4284cf2c2a785d4a118ea3831d470c753ca7054aae53c488af8fe2342356139c564435613fc979da1b62ae27c2854715711e12ab28b29426d85d57730cef14e26a73862ce70c59ce5396f0c59ce1ce53aae0ac9613bc9f51cd30b789f48c29e6daca1debb80d65ccbd1ec6d8ac93e1b6ad97526a585470b339c5852f31c51c778778235c11b41865dcef09b03daea778b51c434c8d2f5590a5036b164a87791ab08de877923235650c2ab214223a46aca8c8be95728e08f0824746d31ab29752a462c478674bd5d53533d25)
(k 9 17 0xd4a22be93717730eab8be9de073a5e3463b5570a72ae39d4f5c5311571934444c4a7afa9a847434cf9494c283fd0d06db62cc9866d8c99fe6259d63c978ff2be625d90db1fec2a3a24a5c892863a1a1fe31c63c9b99e8eb524a81ce7fa864bc705573125e81dc3cd372ae30aa799e1de2bc4992349424ac78ff39c8d11d0e713e4bcfb1896a40950ee234539fe8e98653cdd5942f42546e8468bd6d557142594738a79e536a614b50a195f1112ae7784aa32509861fe0ff664b88bd50c1fe5ea227d813e738cf142ab9daac89b9570bd29c2347d9ce31e3fc474db61c13a67433d73137594869860a718e5e90d26e11a739f6d48c784a90d55c564bd1cea788e8ab90d1ce2f54f0e717a7dafa2b22e44357d3b44dc21aab8bd2caa789b95714e53ce764c3bc4dccf1ce3ecf914f0e75ec36c67a3231677a4ab085948e90d13ad48ab9f221a55c5a8314b521a21a5e98e19e0cb5bcff26e538614b518a2ae539ced18c58b53524741854bc7f96a9887387398a53b0e0418d307436267b3a31cbd073a3a0e234cbd2d42f58513a314869f619d0e768c62ab26145f5613b417733c9117217ab284e8bd2944345eb522ca4bd630b526e4bc73a3a1da4344e8d30979365e8244bd3bc434c55842748e99d0ef6146d4c29da0c91960f6678db08330c31c658de19232c9f3bc3bd430ef34c7397a1ce1de33c31c738692f59d4d55949575))))
(br 90
(br 186
(k 9 15 0x111079b2e578bcade32e3145795f5fc2be65ce91312e23b51127c18a3b46a4bca6a658769e61da8888e8719da3e4be95d332604bcab663c634c598f465251430e32ba332928f94641da508f924a62afeab8888bba862ae659255bc23a988ae98a2babc8bc9a9444196ab8f62fe5e48f1b350d5f33c11e2bd2515d1524d4574be9793144d46285e9529299e18a74a6e222142102539e632c20432c9326e4787991117133caf14719e4f86385746957d3cc1bca38cf32cc50c50ada1a659112a43cc65a86bf8bc85f5311a32b63b50d08f19ea184795917a3b57932d5f39c2f4658494a10fa38c6484c4bd32ca9064873afa989852f2af822298936262548afaf26381dcc919639c2ca928971ce67a860c09928e862ccf3b51909d2fa62a5e10d0ed2045484d4810832a4498af9420ce4d97a6582de6597a32543065926324509e626a2a44d85e9b5325110c70e307113663a1a0e230e3e97a748565933523262ca39da95745fd7d02a95913a26c509961ce47873a8628d0d314ff)
(k 9 14 0x37a66457b622b25e42bc2fade996196ccb62ab855caf0ff32c15e274f339d8904894731c4f8ff3a40f353c53cab98627c5fd4731c464315992ca08f55cd31370c55dd631632aeb999e2b611ecc84988f61c274bc9a60811e61ecc51a6579ce9286984899e39c24457c579927f8e4839d636c4549722c61a6de869b32aca220bd33c0e21eac499e19ea38649fe15729e629ce7982f55716333c53d890c52867f87a9890c4aae8e9ce6583247da3a9783147a98e17a53869823cbc9a646412a57a862ba474c533d570bc97d314314d2ab263c63d4f18b07a91eab853d7d17aac9a6738678648cb18e2f4af0c555c37a629ce97a4a0679ce2a463afa0cf58c2bcc72f469817a578d35f44e95d325115a411e8e873abe2bc678a39371fe33c196324710c71ce69863b0ed88638a133c2858b0a12bd5714f39c9b8ff624f304db122a4625190a4b6231ac497d30a38a5e25e14f23c659ce0af53c34ce713e51c2f52f0bd474c704a83d48f244389a658c57850a3223a62ca933d250c32c627c1a6ab99e19ea38464c93fc4652f0f539c17a5e4d326a1a65749e89ea6a649192bc33c33d470d329c7f826ced39d8b065aba6a433cd48c75f425cae84e98e6484989f1ce69abe8882352f09f04d8ce2755f14f10d57cd329213e09f51c799a64bc4355f2bcc702bcc726c57431d8957cff3a581))
(br 84
(k 9 17 0x17a1a6674e71de33c31c6746399639c36c3146498e31273b0e0649fe33c712bc314314cf1ce51cd33cc55ca30bd15e2ca2845e98129e1e632caf062aae6999e12215736c678bd0bd32dbd0db15e34d813bc53c5e8af0af33cb913728e19d0e8b3a1de4dd655e5bd3323e9929286183898e32451c62d230de8f632c9d30e1e658ccf05fd7728ede98733a7f8fa1631f461d9d2f42f44e9632e5111410649fe2ae5dc9799e518c0862cbd0a36045dc5dd5d324ef06d98e15e2a6778a991e64a6e4bc1895757714a3161772447b2f42bc7d1773b431c69d3758c28628cbd14e17a50a3a1262e429ca31da23d8133d250989863ecae85ea4a0c30cf574bd6740773ec7d24a0ff6f55d32476a22055d5d55c538c324ade93133c4e90d15d17f434e7314157314cf0a130c639da1ce1da679a62fa0fa3155d1da649e60de99e3fcbd0fa2a64e8ce9630e74344e87f8c9474c30c08c08a1614bd0bd0c96747d1720fa30a5e4b93155d1471722be8e87d18aa084746055733c5dcef0bd4bd2532d750bd0c333a17a15f3fcbb986ba89891d504ae94f312658678314778e719eae873a9e624ba87398665aae07f98650473886a9e23aae98a324312739ba7980e261a3a6343249d0bd1f65e5751ba9784e823cba8ee1de7a84783baae25e6395e3e8aba3a2ba434c50579751a67786595733c26c2c697996638578ef29e5397a9282757d1b5097afa928989bd5d4494bab3a5e825e7d8a72f58d14f1fe8682bc7d0d32f55d44569)
(k 9 18 0xef06d8a33bc4947f9964bc30c9785794f25e15e2b2474791592448f49424a539e67398a073a4a4bc102929966298e1964445e4a18d30cdaae34cbba4a24a659de0af1b629e65a4a73853d2531c49439cc318e9797a18a1966f49e97d3bc0f64d8a985788f12532d773bc7711114f4bc971793fca387d83e93629e3bc8f31cc9039ccb50c39cf325e2fa889ba1771d224a26a8889288ca22918b10b15dc4446593e0b9444ab986a785c85c83f942648a798a798798628af3a45fccb13e0a727c34caf445470c396328e8889194f32cababe6384f869854cdb3a4658889421b61473a5810a132c2ae4dca39b634d59494bd0e92c411e1ec23c3ec7b2e423cc5a8ebb89712320caf1763d8fa30d1109f1570675771f4af1423d848caf22247a4a2a60fa9185882f22ba4657a8e30ccb3243242f4e918617748ccb314ef0c50c514e14eba85898e33aa3996149664c08c0aea674c985eb12748162639d218136cb90b932c4641bc705812e46185dca39de57c8c8fa64827cc918e30c539ba889fe21a37432c6385c97630c6984d94218658a2233a5e83f98a23c32c1bca784095e2e45640facf972478cb3152500fe4094e2bcc509308f1bcb9162799ce0c726c146778e718e15726c4d4af2c634ccf0af0c313e2bc6d9de12a1c44942ee5fcac9de57d9d5d453d6333c33c779a68897a06193a1fc2f6bf94f2bc13a618af23ce71de1631ec538a31470f6578ba8af19d28d5733cc50538931621654dc6995733c1c453ca398e578579fe14e2bc6949b8ac9352748f39cc53cc1354dc4d56331c2220fe578fa6789d11a13a3bcd304aa6a27433c9b07d3bc274d30cf234b906d85799e2c54914f26eb2867b3a13a1e65788d55c31c59455ca333d25314e92455d))))))))))
(br 114
(br 153
(br 127
(k 9 13 0x63847ab223cad95a2b6599ce1665182b4e724c52caf9592bc2b65659d3162b65990d30414757d9333a6eb2660aee182a3aba5789b97a1365e43755d0dd1822f5732fe3049faba564af95e6382f5752baa49d2060ae6ae96e2b251c4e4bd0af5cc575495ac0b72faaf857d9d5a45d5472bd4329ebba9617aac98e0ce2ee5e4c75745d89b89ba722eaa585f86e98eae98629e52ca4986bb8a498e0c35dc244c7182aeb1214e26da52fc6382b426c7b31cdb06d2c417e6d9ce1360fe63898b1239cbb57c30c186a595f2bc2ee668c136e53d69292564c329ca385f4ab18673a862ee57cae85e8ccaba6e8af9661862fc478618bf97e176478b35dd5b0ceaba60a6a061922ae9850ce985575950c34c461451d9d15f296c686198d6546555d5a4be8be96905987b162b48c129ccd2a431c12ac18e314431cb315916626c519bab494329e5243755d122334b10831a21a2588c162450c2e6c4a9218e9f9590a49372be5d8a30ac9465faee3d8598559ba30453c5e55d31c564bb39c1796255b13553c34aa7aba2c65d4ad8274dd575490ae96a2b44a83c93a122254c1564c32dd11)
(br 119
(k 7 11 0xba8ba99d354674c118d1ced7aea5f4644bead237a5d462cc8ad2ce97955c2b4d11226a8b90c7294578cb294468b73041829b832cc15bcab98633a0892bd8b15750cbc99a85861818e6095e2d2658a4a7e8585a4bc9aaa389f9cea28b498d2ae14e2f42d2c796e15e739491690cb5f43056f2f2aba16a7931)
(k 9 15 0x19a698bd1494dd0b01aa3051944c182ae8d51f6af9b6056860afa335590cd5744e4aea9e6da160d54643555f38c0de1492ae7488f34c564b59492ae9b8ae8a4a7e0bb9a69faaea7a165b95e29e1965aca79a624c7d81aa89a8e2921a6ab84d8c14454f2be4fcdb0a2a922c633abbaae09cab25acaf2921931ba898bd1592bd5713917a525774dc2725797717a32c2fa5dcbc8c1565572c6afa166381824e5592ae21a5e54f0ae9aa305473126d853caf3ec4dcab8ab06aad615f1ed1107b55d471862dce32fc3041bac98609b6888ab9aa1691b6888d4982c48de9952f2a186a4c114337539052d4309d1025d95a4e58d1761cca585d94b2baab939304244609aa2ac60a321a2a18b70c1119286449760c1464b30ad16669a22ac84fc60a8655c0f2658d509a97656856982ac8ac8abaee9c95d15d27227260a9e5c85a4479a762cbc8a799559d5d13926e5dc34a5ba9eaca220b74dcb3846537565751590c69755655f17953d430b4959634bb8304af2beba8df9675743125dcbcaba6354f55cc303f863cbb2bc1762a46095e9f8be9690c12bd4f50c64c574b93549ca8a15a15a615592f20a918631a2a4af2b46ead25d5311312f22bea38aeace2ce296af8a923c52c0bd4c4aca96af8ac94764c57d5d35423caf9822b20f95d42b57d1592d2afa962620bd4c5752a42ce674c115f354ad85e4cb5dc304dd575570af8a92fa375a51671962f2a78bc96755c30a4485498256c8f57415a698688cb0ed312598599a6af8479312a4a78608b3262374af52c15232c63a9e182538b31672d24d437460aba2a4af64d110478c1b2611ecf86585c8af34d8f59c5e4578224d31822e57d55c5f81966e8c14d4548b497734c3742b4d318e26a5f84983e8a922c5a47c8c123ccb0c12ce5a46e95ed797953d3944ce7)))
(br 159
(br 127
(k 9 14 0x1431a21462b4cf0a330425cb309795225cbb0cf0d12ecb70504b32dc5189c9366382c4b70ad16e978bb0b728628ccd18215d4e457c574a096eb0860a86678c995f16e6395e19a2c25b8c14ec15ea184b8c72cc5d8584d10b492e12e4e4c714e598bb2dce706d8bb5d466859ccf19ab28548af0cf26c3bc4d9762ce638b496e07d3bc548b728d5d04b89b87d19a5199e0a917ac4866a866d816536d9326c5198e2dd4f00cca334a518b7574cf1661672b45e9b615215a2a43d9b62dccd0a907f334bb07118926c4c4ef31ca70ad31a3125982be59ad2136ac98e19eb285d89b574b5055ad23625a4304dd0ab2b466aca0b51822d254a1aba8a186696606919a55aca5d4b08558ad5658d18d1591691f50d0b7334bb07d1623120fa7795634a176b196eae9a2888ac97b0579de31c16531cef3a4afad618e14f31ce96242ba678cd1731493a4c75d42eeac8b5a9215e2f55d15d5d4b70ab14637457cbb1821893b4146c5aba6785e8931de2ca4d98e15e2f49d96e9c8b289705699e578564af2dc6743ec33d4f16ab28b3ad22ceba8b72f45954950d23)
(br 119
(k 9 15 0x28218b2bcabaea16b2aebaa3e1462ae6753902bc7d6745851f35416e8f982ae83552323e33ab5aca12e16b42ca718d2dd430c09261263ec55d8b18d50ce70aeaeab287d95d2f43a45bad6aeb3aba9222e4d50aea1639ca70e73ec22235460aba19d31a6a9614f45d45b95a6895e1822d6635370d11ec4e8578634af3450b11a5283547d0d12dc76823c1f4d524c5e85b95ece85a4d527255c2f4579570af42d750ed6358b0634af2ae85a8666ab21823545dc9c838cb755c524d50ab444216355ab10b55d8d62c3ec88b0a30a634579d20b93a5650bd1693343345e9571572dc2bce76354353c2dc738c98cd1722bcd516b3042ee2eeae96e15e2dc55cd351c354e747c2d6528c71723046747d94f169574d516b28253ca199a85a8a05b0a31a6614712ca5e9a50bd6349e8888559827686a99a9884895728a12ec687134412666a162165d83e93a5b85851f1f6568e90fb0a72ec55855a4660826d470ad15d26cb714721638caf0e705747d13a4896e1391f4af2ac16c368888b72445794e0bb956c18932460acafe918933ec7192e6a8c996b27255c574538ad4442ace934d3b)
(br 133
(br 102
(k 7 11 0x8f8718d324ca70832ba0a72ce2ce4192619529ea0b1a1a2aeac28f9a62ea574538d32f4b70b712e1612ae8f9a62cc5383e8518ab4bc6a9c657826c2ea5749b1f45982a4a329cbd0b4829d8d5846056553c14e51ad65051f09b14e5841f44daba5042b428c9b0c129d4f2bccf03c93609317a4d86e94638d5d15a15aa084994e344c7)
(k 9 16 0x16a2c22d4c70c73ec1f66a85a95a738638569ce6889e8d12dc39c1ce2f5752dc4e45b98ea08b58d116b0b71824998e0791222b58d3025d417c56a721a24e4b71827382b54318d5841b6538c71aa1aa2b4d10b91752c2674912dd950c299d0a499d5d4b72b4639612dc5682d4b73a45a4d50c716a60a7a2ae0ad3446996e1a29b85998e1c6304a76356b0c71d213d31cc1024863a72569ce7d89c846982182748ab9a217f2440a74349111ace8e91826aaba57ab21c617a47d8d14e18d33cdb036d6129c58425d432720b3aae6995a739723021895a40c25eac23021ce24c56ac22f4a0972c6829c1849c94a5e8b0a3e39ca4b0a574b70b70a31d25945a4c29aa1ce6084d8b92dcbd0b0b022de4e4ac8ab89cb0ac0b7a2cad6860565654ad15719e093354e70bbaca718654d2ac2604605590d12c226d692dd0d1432ae1693546a4e9694548678b75bc55cb48c1604a08ab8679d22de6a8a19570ad604b708d3055906a84897a11a608d10bd2e5a505b9a6c089badeb0b1a21a1775fc698c49812dce90e74e4304478a3169312654b75842ee6cce319734c36661ce362d57574af53c0ae961344b702ba3e95e25c1cc1f497244b71390399225b94e6a9c6048ac26a82f5612b2634302ca9221d2ae858491086922caaae05f55c574e92bcb734c34c565650d32ba0911726995d15d345612dc2b45ca72122608b08912921612fe26d8d33aac8675591591f4af0912b2ae9aa73a760d518e15a31a5d4d539cb916b28225e16aaba765b81aab585aaae638c095d0b75aca099e28664c50cb717517564cae9aa7393616b33c2ea2b55731c674c129431c608b58cf18e3e864d7535a64455c645931915bd8d157604594b485b8748c15ad814f4b51655042cac68c095a31ab5a9e18235465c5959d55d5d2bd45))
(br 125
(k 8 13 0x1369d9aa8f94e25e0972954f16b25ea289714e4d8a51a51822951915d15d51c24ca70b313633abe34c17a17ac4936294a34ecbf09b14312e1223124b8ae9472b29d94526c4c4bb354609ce0b5b1234cafa62514c701fd5f1261aa698569812ba8c8a92fc19315950d0d2ba6a85648c9aa2747b15a73831a8c9aa34cbd13931c1b6ae88c8d33545acb28c6ac25686d8d33a51f2e436c2947395a024ce7465612462765644ed6157c16553c4dc63ab2918931b6b598218e4e46d946163564514c150c3452f0db3a4af)
(k 9 19 0x1492ae16eca8244d515216e56a823b455c574d528628676a8a28a16ea099a0c69aa5381a66a94eae8b38670d529cbf18d0916ccd28e905caba584b59416240e6a0829c4e922ae853b1a514d52dcb2a76091aae578c498e31251864c61cc1946c494e2d25742d639b060e631c5bd2364c48ca32dc15a2de6a98e19a0ea6a94e09d354c796e69816ec4ac22aeb2a86a785380d11cc4b853aba698ab5840e6698d12ccb725e3042ac29c0be5396e699aa088854aae16aa19a629e3b4db2b41da889432cc1661c4d30d335434c6d95a304a74c421a698bb0344b30d125d611612ecba96e15a15a3262a4d1515430b72b29c85fd41694b725c6884894e4e45da7623e5a834c6da76ae85754558c36ca2a9e2d234a34a4b853a964884894716e5aa6210d654a795d564d514f1622a42dcad0489aa15a6996a889361a215d2dcbb1661a2a184b84b8538c0ab22caa795aab8ac8b750c53c5b9594e4d30ad1622dc5eca18d3244d50d116118d3054f1aa1a23025646b2ea14e53d430fa29ea2868966568ababa8c86a95d182182574d109b1a61365b96a04358926d9315d2a4306ae96e06e956b2a86a7814eabb120bb1a65396750c1a6538b361c30a1bab2b126954f4c5112bc1daa2854aca15aac85d4d32ba6242ec2a413a53b02152a79a656aae2860b3634ae825ced28231a68ac631aac831cdb15d34d4f2dd610d14bc2c653c2dd5934d39024c2d4971f4448621592d5390b51e44e43caae2baa28362694ac8e6868a18539a64b886aba489aa1433b44655d0932b4c12e4e70970b75745286399a16e5c80fa6a85b95757456a765782d4bf16533c294b298e1a21226a93b14a1aa5c96eac85acaf18d2ca0d7b12ae93732a694b70b7355571d216e5a54353ce3)))))
(br 156
(br 115
(k 9 18 0x36c5dac634ca28ae8cf0af9a132c5b8dd1b634c5fa7628aca95955c14555c306658d558c971a631d4f0b3ac653c15f2d44355734c658858859962ec53c539a64b81431fc9732c7b18ebb8868d52962be53cd317604dac65650d31d5b15916331c4bcaf96a514b30bb18e609721022ee2ccb90b71ba3553b0d30d315a448564ad33d4f02dd77354b487d8a7a866085c98e11e0ad53c5392e698286be9452b25699e2cd0b0c10c12d424c13655ac6182c1860a86a7a225786985a87f16724c690a92eac08b9112342c2849b2a5682e4930b93b48f0b936d6304bb2a6154f08f089072234ad56457ca78b909d564b71692ae2ceae868cbcaea17556d9510d5a42a45695329ec2850c4595ab28b3abab1834cb52ae1e42dcc11a527559444c305a8ad25c5f81864495a5783887f31c15b2cc19556da75ecc995931cb70548b72b4bb05a95d3041432b2598ad58c5d45ed651675a54b30c5941122f65698608930d8756c2dd6307d574af9592ec2d430cac94f2b459cc116663a227f8a28b0986186ac82b54f2ba8887b0b3aba6084d9aa03e95a15a548b117a2e460a9e03e88f2b45e8b91aa3054f2f2578a785995e45826caf16732cb558c33a608ac996182d082ba29da12f2126459962f26d8bc96730ca90c4a9e36c5386095e8584b86d81fc7d684cb17e12e36c8f15e4daae02bc8f08f2aeb3986c38684beace11e57a9e14f16a6582ae4792e5e8d517d17a67af20d563c4d48f1872f27f8bc97d53c8b52c2d4568599722b608f61d670b90faae8b38cb5e432c33cad91e19ebca9e9a825c5c8c155d0b31c0b55a5571792ae21a59ca763c678ab84b84bb2a6150d0c713a15e5e8b523c2b4b915729c36cd50a732d4f34d13)
(br 127
(k 9 17 0xd792ea78a7abed3857cc492ecb96730e2be61d65019e33acebd8b196e2ca26a48c44acec397614630e2c69a95f0a35949708d152176678a759d4b09b1d269c7783b4a7b4eaf8d396e182378618b756430477aca1de5198e0c384daf633857cc4b3e5a48f0619d22b49756c57c3057b5642be9b81869a91e2a416a9a97b3a45694325d6304d8b909b15f5947d07d4d4e906909b1f4528e21de2c69a89b07d1c4ad31c1875e54f04ddab5655d17b594a19460cf5ec5388b06d25c3a43e9d22049b1de11629c528931c4c70a718647861ad20c291e618c72d416a4b84d98e29c29c8f30426c25c6395914e9a830c639362343e8b2af2bd8ef28651a962b258c5a8bb2dcbd0bca9632a5ad5917b5845645bac605caf2a5abe0b4af2a582b4c3a96585812b22d2304bd8a316eae9432f416e6395f15f0ef16e4d559135514574a316950d6f1455ec3345143bcc72d228cc317b1695e4a715f1835ecfb52d9d053a9650c5dd5928a2d4a0b1e18650c6084684a9821826e8cd181286504ac95abd82b5436c452c5dcad18261d690cf2f6a287d8b31363bca19462963bcaf98eb295e16e36c2bac38bd94e1c636d6716e5785b8c397e246b3ac62be61c5396716e14e609769d826a618b556c0b2aceacad62d4a785e4bb19aae85b8b2a6e2bc56c5792e618ac946bd829e4b99e36c28cbf0ef1b6146a194e14f28cb70a32862babc98609756c5b8bdab257cbb5bc15a5b8ac85ba86578162718db53c53c5b8b2a86564c31790feae83e8389865a92e32e34e1ba5b8c353c1864baee0c353d8726e51ac62f256429e4dad6051af2a7ade594565630cd2b2ae8a7abe63833c135604c719e568a50b12f429ccd5e417b0691625199e19e28ccd0ab30428cdb10d2f263afaa782eeb28a516556d792b218e2eebdaea5a4c30a717d33c4d8ba96530cb552d11)
(br 119
(k 8 16 0x2ba3b4574478a71dace830c5198f55d8b05794e2dd431571860fe53af20b7b3e5dcaf0bb95e172cf89aade638bb9aa2ac5b95e3ecbe8bb8b29726155d1da15e4daf62f62dc52c63aee4dc4dc28d7713531c2bcbd96e27ab4ade6185b8448cf30c42c619822d65caae063b6a3e83e99d574538ed0655572246098666ab2169182578ae82f4cb19ebe8c355c2dc574c304d4ad33c4baf2888c5825cb707d2f428ccf5f4cd53c2f65b99709707d17d50d7b14ebb8ae85b88b15e66853c9732c2bcc108915b22c22cc130d571570b72ee6182dd6933430cc12ec55c1fc9734d3b051ade16e0bead6574b993653ccf55c26cc7022d572dc608c72e461c55cc730c25c3045598e186ab8b4a9e57855c578cd5742bc12e71aaea7816ec3aae176b99860fa30cc75dd45)
(k 9 17 0x9a82eeab9862acd30b73ec26a6d8c32ee888618136ae8fa29c16b5949eac66189e98b0c1574668c35640fa578be9361c6668bc81f5af1a12f2cb95e27a5f49b19ab586689b0af5cd5d1811975cc4799130d4542c6040be97a528cd25d631a619663c38cc7aee6042c62c6d5871af6418a307110d254d32dc5395e28a15a32c5e8ac8569962b4de94a1a6acb6628658cc12bc1365687d05a8fa12e568d32bd455f414e698e317930d5d04d8fa2b45399aab8cd9890cd92eb38a5aee10d14b1a6b395ec78659260cb5e44d48f193694c797a0d2b4e4b8af18931e56442d7d65c28c69aee1825384d858a6a2f4c760429c5185e53525c6245e53531c574a94451353ccf1590888c794f2babd8c7853d7b5acaf33d1316e36c17226cc719a2ba6194f0ae84baae8995f16e2aea7844cc72de53cab99e5e8618db2ba2ae638b789e99555c55c63abaac8acaee0c2af62f6d599e186ab819ebdafa574e353caf42c05698631d6f42c30c8d0db15f48d63085ab25b85b98f53cfb4dc29ec482bd4f5ec53cfb02b4af19628c4782bcb1b125f8cf2a4639c62dc29e4ecc3030caf55c669c619a10d55caf176538b185aca50b995e5b8a355c5042945b8ceaae6185f4e953c970bb90d2e6ab94e6582eea28668c5a8aabad650460419611671857946beaaea799e0aba1a5c8af0ca8b497d6bc30d9d55cba830d57584b2a260f22cc5c87d3346442ea2cdaf15eb999d514c742d2f))))
(br 165
(br 127
(br 136
(k 9 14 0xab15a678bf9361de0cd28ca705688f22ce704daf61163354325c624b284daf66393530c2942cabd86397b4d4b115f31cc695a0ad634a519a3c8c6831c9b604b50c719e26233cb51772943bc679622b659cb2986335990d193615a594ef09b2cabd8b2a86b4af22ca5646685a824ac2c69750675bf6f42b55904ba8666ad210d26c778b48e2638deaf2688604375895943741826eaca335a50cd1a93045dcbd05199e15f6d4b398e6a431c31d7b585810639ce19a718db1b72ee59ccf2f2b4afaa78638be9de0ad3bd651990bd5d416ad4afa0c76657916328c2b5814d4584afb1a1bd594595810e34c4a961c19e3885a8bd31c4e8deaf212229e182bf97717764dd12f2c484e95910d245a50cf18925c624bf95e23c5dcbb053b12518c4b4a548244c099e19e36ca90db18e4d84d976af83e8deb4217b3165ddd109166437479ca711ec0b3a0d233a3e8678c118e48b1217abca6a19e1465e8c104a94663822ce714661cbb8bf89d31cc33bd5d)
(k 9 18 0x47cd385788999e2ca638e7057a1a61af61b634a1c4c317618626cc70af0af2ce618e744d5f06356530cef0a09452f239c122dfb3a624bc9862945e8cd19ebb83ecc31ce1f6b39825781121a2304679221b45a9792b43048f2bca71a71b61b6608578c15dc36c609ce4ba860cf2ca2f2b494e17abb8d28868b2a3ebd861c63a3ec4833ca72eea1982518578e70d12ec1a25d85a4a32ca638b48615b75945958707b10663986778558e30b4af614ec49860c3624a32a42ca539770c339c282bb8e72bd434bc4dc36c4dcc328c5dc2ac8b26e67815c9b8a1aee618e309b9866d851d5d17b4dca099e5784983048f2f430caf1363bcbb0b1838c712bc182389262be8f8bd1815e44d53730c57cdb1791c62fe5dc1bc61b4e17ac9a9e1223e88b09117a3055d2826792e18960447ca797917734e5d42ac53cbb97ac9af618947c312d399361c2f5776942f2c4afe1865fc91abe4d815a489862745589e95d15a274b10ab13628cbd3bc1825e8304bd26c488ce9730832c4930bd5253531ce9))
(br 119
(k 8 14 0x19d0bd15e32d752f250c2bc7d891981172bc8ed0e715614735523172ae8635372be0b2a2253aee2ee7385d4bf9aa694d4ade11e5e5772fe8885fcad3a4c70af19e2955730c1ec6186595a30431c5788b14e2ea619aa50ccd56415732ccf1464bc578579432ac2c255d8d18d5e4b4833d111d222260aba222179445692ae6356530a618bc85a4c744461432d7d31a748ac96950d2353c2f42b27483b5590b15e5111872f25eca7aaec693d18131a5e4ac96961411f196619413345e425e6383e979122d48bc99a618d49f6186a097abaa6209b31c3a43445e4ed55c34c2b4a305198e4d8cb51c55c55c9b29ec78ab8cb5dccf0c719e32d2f0bb17532ca19ce2ea558638769ce0cd5dd5730c5dc1aaa38f6182558e72bd45)
(br 115
(k 9 15 0x1964b8d50933045d48f9a631c15a2b6bd93616926ccb0d119e374b48ed50c50cc15142ae699435641962ae699723054f0bd0a96745c9890d32be50c16a6588f93655d752b41525ca5e11f26c13643575244d518298824c234ad0a295a54a5e55c1764c4a79452b4aca8625e3048f05a9572b2ba97b11612ea2996618126688c71571312c2409a628624cac9861a64695a2ea2e41264ba9e092ac8b3354af047935286558be84d8b33446755d0ad34cbcab26255d0c765ca193730e5fc9789bab226a57567179179352b39595dc2ee5e5430dd6249a845935152aea9e6183125aad216a31a9aaf218716a8685aaf2baa6288857865d5f0d623c5798631c262af84e91e53cd302bc8d166bd8c78458731725986191e11eababe1862bc47952608ba88f17511e33d6716953c19ebd84984c4b52d2d2aeaaf82a44dafe0a913a2f82f92626c2d25e47cb2e4b8b09891826748f57c4c46094e36a5e54f55ccb08f11a2be4d819ea7b1e57c614988b951c57d592bc23cac8ae97908f55d4715953cd33541166a8d10b532c1862f9931652bab38af9161a23126195e54862c5ed67574c68aeafa13a19eaeaea1812d5794d42cc25ccb14f116618af99e2ba5e443459979344af0b50c333c33d4f31c9b0c314e2a4c78204b51312c55f053a625785796616215630c8f15e568af96733cd344513)
(k 9 15 0xc297906998e1895e4a7063996a0aea0cb15d09b595a70b096546469b266384644d98e5846594e3122ca5a4a70c7584a3067b1a5a54306994e31c2cabc9a116566caf09b12637e578a30de37e31c8f0c733c69c4d8cf29d8955d4f051aae2ea186ab9a61aa8c94351426aa7812288a9eaf8a79572bc11abc9311791312f2cf8388af9595e4c355c32c50c671528884895a222a18569d232c5e4a1aae4b8669a618955c5a5432bc0e25698ea799e71855869a4626a34d4706182f4c35dcd328e24d570cb0d529c8883456168c5e4b5051996444ed0d519d3a4584ba98132c0af64c7b1aa0b5604b11755dc28c5399a88aba0c115eb38ad1262f497093136638af0c70bd5dca33a428a28ce932c2be7497704d9d263afe1c6c49931d22d2bc8bcafa4b8594bc92e2bab4ace066a324d57928c5e42eebca322ba9a98e88a9e6786a8c30b098218e17a51a6a2ca11e9a89a92e2f24d4b294631a5949b4444d463d4f2bc634a903557963c28d65074ababbaf667a6e8982be2caa79454bc6d95e057ac236d4f28e63825d670d52a64bcb398625e479470c314509b2c264d4f36cc701d55f354a747cfb))))
(br 171
(k 9 16 0x2b61a2196bb8334ad30ca503e8a5186334ad33c28c38ccb15b30cb719937a594c884baf219ec6844897674d506191e608604ad17613aae8698bb2a4578674a915b0cf2ec2f2679525698601c59d604c30c32a4ae8bb3043442b4c32ba1f4b939c34c1765284d8bc99a67aa628e6a867aca5f417d1464b8bb1a667aee1462f232c418c8ae61a25daee5b8688bb4bc3342dd790b7274c3054af213a34cc709d30c15230cd32fc186cd9652bc5b9b68f81168c8d32fc07d32c9708b30c578618ae97e1522b49715ebd89886eaf64d829e49982354304c31968c84b8cb34ce70db0dd1a61aa8c8c139cc744c11f32c638d526c2c4cf0ce96e66862cb9936608748cb1733043346a8fa5785b82bccb05d99316e658d53bc2942ec9b1732dc2dca333c2e4568c094a374c71f56b0b90c126c6e8e31a62b635456cb989731c5ccc13bc2c4548bc99a0d21d2bc94a0e95e47195e15e26c698b3b365cd5d33c354678c139c8b0609ce08f39ccb0af1365b8ad8c11674bcc706096e2fa658604cb2951f179056b5e5741f57928647caf33cb502dc2c68fafa4b8af32c12e6586596e2b66a8c13bc1a12e49715e604e704b95e39cc08cd34c5f42a5790e96041632b4a926c16f2b5793020749c64b82b5795bc2b4698e96057d2bc15ebeaba05193612e56b62604cd33d4f0668ad9162ee5d9de2ea4b8bb8bba5e2de6098e12e1ba25d950ce8cd25c5b85b9a6bb8638db1bab2a3e16e31cd7af634c5d96f071574548cd5dc106608710c12a5a105ccef2ba4bd7722432c9792e3e4af0d30bb0af34d590d34d42b46f15219134c644294af20c670ad0ad34cc716b18e32d730aeab232c9a8a525ccf30d0b)
(br 151
(k 8 12 0x7f8579f62d2644baaee5bc9706a8bb18219525cc358ce719633d430c73bc2dc7387d8b72ec304cb0b331c6785b82dc972cc15a304d12ec2eca3059ac628cc73fc25c524bb0c12bc25c7382b4e72bca9196152678c744c18e33d653bd7b05d96f19c065ace528c32eca7865ac618633c1965ed495ac6054f0cd33ab495e5b82bd6f047cfb196b381a56714132d6f2ec1b715ea7afa0c359c2facab222fad19411b72d25954f32d6325c0c35cd65064daf5243759d5ac12632daf322b1824d870935aca0861c9330d6731d0b)
(k 9 17 0x2de2bc6982c64b95a2745d9ce0972d44e8a90b52ec32658cc717b2ecb918603eafab18af09b15e568b3a8212e6182eca55bd0b04989b13a739a618e6da3e1ce0cd5dc34d470b75bcd116f50434cb79da30cef14919616e19e32657ace2ece7025cb72742dc5b97958cad96725cad0c995a2dcbb0c333431c5b9b68f8564af0579b62c6bb98f47c67ade07d3341f64b96f2b43bcbdb3aa38a7851cb79de1f6bd831cb705c976bd9ce36d1f17903ed1f1b64bac628e39c8f9632bc5d86199d0fa0a38f24d8c315e36cad182334c74657f3545ec29232d0b0d351ccf1810cb1a63554731c33aa38618a35dc354d302ad472bc15ec98c31465bade182c38b78bb996639de15e7fad60c995d5dcaf065ade4b9870bd92e1494d433cd331c858b796e3bd4f14f12e18e2ce2ceae9932bc4ba6a7f8498ff0d3179574cf51c19ebd8ad8bd8dd574c7030cb73ec1de619fe36d6f0a30b71aa7d8cb03755d4d4c319eb183e8578579a61b65d8cf0d32c66386792e2b6216b196e604ad0b50d55dc9d5d41462ec579aa2160b914a8596e658518859766d8ae885ac667854ca3aba1aa504fb03d96e146589fe0ad4d44d9b66382dcd51620972bd0b0b736c36cdd19e69b268f9d219359c18617285a9e1ba326a795eb182b54f34c30cbf9760d316516f32c73a16a799e3fc0d530c186bb99e176b798706098628cff25c698db0b30344ad0d134c6a86a996b18c325c26c61cc32ece70bb8be8bb15e658618a33fc6981864b8d55dc598dd18273ac61ce5a57b0bb1b65a4698b49feb796e8f82bcb717b0bb9a2b7854d6f5e4a792e39c2bd873bd43)))))))
(br 153
(br 102
(br 119
(br 131
(k 9 17 0x56c6196b2a6ba8488bab025e5951432b61796555315362d690b498154d390508b49696757150c3d4b8b1633a5e9796342f4c68c6b3ac081bd27cf366c85afa2de2f5390c0af20c109b30c798ed55c5eb160e797ecd8bd05fad613ec08bd4dc4fca388596b4dcaf2f2ce86a86aaf2a4842dcf18eb9aba05793ea382bc9f19d2e2524d50d354cf304fae21432bd8f09f5750b04dd7142c6a8cb2e62f4a496e2ba2f4b882bd5d2e22e2508bd34e18ea9a6e09f55ccf863adea4986baab20c0ad2a38c089f05e91a28e4f946ac95b05684f8b15d4f30f35754915b0bd57463427c509492e62bdbf564bb0b5aea1826342e69baeaac9392862ea142ac93956cc33fc33a305472b233667430cbd02c4f316eb589f18730d4906b59d196a398f5a427c63c63cb113e2e263d9b3cc5c4c30f319b30d6b55d752a615e2f463d571592e2a9b1a988ba84fae62a61531f49d0a95d42c4d35e42debc9862d2988858d6ab62b2619470d5186b583056b5742fc658c354ca115316219d3cd5b13e2a661861ab27a8ce9752e25645d461cba9e6c78c305d87a986c384d93a186698eeaeab584f8d318730d5352432c32cc31122162346a863ae627d59068b3ab482346aad22c54710b19d51cb58b999d3555d2bd4502fcf30fc5258f2161e6a38619fe17a5b8c7858a8e524ae95e1e642c216568a3a4a2d26a95e28e17eab851ae62f4c11730c1224c30f331e634d31572d2c3bd216942c5e9430bd09b5754714760451cf50bd31ea9815a29457b3615a6a86896279857a162a661aae07698730c58aea1746745e5752b5496f419b564ff0b151c6985185759d2bc2bd8f3027990b0b5a8a618574d50d5186ba830d9b30ecea92bd8ab81065895e0b12bca3ae6518ab9e615e4d8a4b0e2ae5f8418bf2e661cc327c54c2bd4712e2a62ae51c835e42aed28ab9475a5311492ae31ea9b862d6262578c12fc2c4d31475cc5ccc532d6d)
(br 146
(k 8 12 0x9b9812da18e5cd8d0342c0a9eae8b785eaea5c44dc50b0233a62c23d4b13726c6f46044dd9367455ca3b4250abaac8538dc8a388f26c53d8d6856d3041ea27c7f85798eb787a8af1ab2ea63abe143564b715f16ec38c78c3a8631c5b86598aa789f13a42c4763ca310b2be08e22d8f32c2748f17111e1595c54331e31ec591216d2b2af9ab14b6f4316a993e3d827c85b1660426d6d3045ccc388eabe5acc796eabad218d57cc095716b29e57d690d096d302a38a38af3cc2f4518b98892bcff04daae31a9b8a736c23c6285cca362cb75753f)
(k 9 15 0x31a31ecead25c4635790d6ad2b6856c7c9711966d831cac996af86a98619662cbc96eba8ba8a13044dc5b54713730c2b25396d159634b4947354304304892dc1266a8c35ec51c5bd7914265ad60b69595d4c69862ba5d4509961471ec27cad0cb24c1f2ba9864785a47c9862b262d4728c3e46196e2b25b45ad8d35416e27c186ae942ac85b8c35b4c155c2dc6345c4564b496eabb3a28e55c2ae4f8b7174cb19d05e569174aeaae798a28a38bc9e629e62cca8bc84f88aceaaeb48a12b46a455c6197a4d88955c23ca195e5b851c831475cc16cd18c757c4b9960a155c224509962bcf367432ca985c53155c50cbd6d4142798a189bb3a284bcaae28e284cb2b575032dad5a451d750791722ae44856dc9285710ceab25e42242dc9d122b497a1427355d3551d2722d65741829b8ceaba15e5d4c38c1514a1ade0c11e6ce83559d5646057f19d0bd574575815d4a1a7e0c726eba850982a98c3831463d795a53918214e2dc5c5870b75a54353c2d6608638bab4e14ebf96b3541822bc970b493f634a750c26c294c732d5f0ad0af0c714f22c6749d17463453d5d4e46542dd9d18d4e5870bd11233aae9713543166898f1435c462ca9adabaad22d22d2c685a4d516e187604ad5b4354bf98b5746746294331619d50d715d53f0c6ad25d4f917d17515d2845c450b1aac85a5435b42da578b1314c155d0b)))
(br 127
(k 9 14 0x2925a4c52be5b456c53d694942cd3916950c28eb48c108f222548bf09707f182b69b623451c30c479a2a184787f07736c2ea8894931c5795d31429211ec38b491626e9f8c1444b73cc2dc798ad07b17e16e7985088b2b4302a495d28c31422d4330d070f316d2be2d2a18a1ab2166a295e2da28630d452841dc224af574c110d15d2b257caf18d0c350cf54e456ca7ad28685cd5d1f4524b309d69451c2dd4f5b436c5babe0a7186ac8b727216b6d46d58d053ad6ce96d102b4a861952046098a889ba0bd0b68b72f55919d2ea508ceaba0c316eba8baadaa4a0e2b617e29e61ada0bd4e4186b886397abaab2929da0a730e92847abe13e53cafa2219723c518ae93f2d22be56cb49ea2bd250af13f2b63b8ba942798574b6aee0a35b458cc3a9e62d691661692da4b88f2c661c4dcbbaeaada2254811eb68bd15e17aae853ad29291a0af29c15ea3ad215963c7a9492c62be9f82948f17228c52c9f2bd770b31472ee578889162d29f82e51158c2b27984f95a524518b95d49750ce3)
(br 131
(k 9 16 0xcead211a17432d3951418e5650b0c72ac5ac284af1920a12bd591431435a48f30c2da6586484dab26188d27c27c27d671561432bc5649f30c152b38ac942639ba0ac84daa613644c5aa8e37a4e44e5590791025aaee479562b229d3f0a2902102ac826c791020ea479560ab42ca38c6578344448c923c11eb59592bcc334cf503f8a918a5584f96e13a234096bb8aeb0626c9f07f07f27c4e84e91a5595332c0a32aebb8cb16d136a993e2ee2b255d8d17723450c9b1392ba6291e222524b717b16e58cb697e619da2a4bb99d654c098b0c5afa9c9490694af5c4a4ab215e2862a42a4f559c59ccb0ad52545111272284314c10af3024e4a957419630c8b0a933a444af14315d27c27c658892a4574c53056d017cad1426387c85258f058936a383aab24588d2bc14731e458ab50c8f17e1362bc50c5d27cd509f14918a2a43056d2fc13a8898f1ea524ab08d18a116b699611a2ba32c2fca9292bb96e2b228a52467d590c52feae87aada4f8458b7152b78bf30ced0a1aea2b231c5faae0b698a478a193e2da3f8ac8c3187182bb96e16d5a4ae9528883145491e1865d49f3d41164f8bf09730413eba8fe659a205598f17c2da9887f26c59cb74fc16e62c5f0cb1432f2bb8feb785b8c309b1872fab3868ab20ab63cc3aa67a82b57718616a4da9247830ca90cb2344449c9025f8bc96d07c96e2fa5a54759c634be96d1122355717528a408478c5574ac844881524af34cf3)
(k 9 14 0x55cd315f19338c5fa6e09c9f29ba1626e09c95e9ba265b8569570dd32c16d4fc6eaae32d0b0a29572b2859aa3b427c0cb5d49f232a38c338cc716907f1310772958708b2dc4ea9e09d1da5496f5d43f8c551cc3aee2ee2da2da3158753c14aa78832dc85aae0c521629e54a621422b4a52bc18a1524946a8c52bc2bc6a98724ad286e8d55b42a463cd130469a8e5f8508ce95e1a68889704531e6045757f51c0c5674af1774456718d18a6945dc6aadaab94904d94f42c5b4b48b49822165dd9d0b3b665dd7555c15a6e82b5750ad63c929a6578694c393a13a5642757727c574b1444325492dc302b896915e0af574b494f5dc1a51cc57857906ba98a1595d4b4b3a634a297130254af614230255c7a8a12a462ada2dc2b26a8bf42cc74fc5746050b11d2220b88d15d5111671a54458d2baac85647c98b55c9314f0db5643755d6044fd492dc2dc2dd3f02857527ecbaee111292bb94f31413f17d5742cc74dcf3))))
(br 131
(br 122
(k 8 16 0xab50c5b54716f1de32c44aa615617aa385d4e717563cc49772a6b6854cbd6342bc569bab4831a5bc499aa11a6281bc892f424ca90bd8f20bd5bc8916f3bc5498612e2bc5d956b493a14e18139d631360ab87389351ca9952ba873861d5324d8109b2ac524c323c2f47980ee2548f1bcc306184b1bcab5bc2ac28e15aa48de29249b022ae51d692bcb50a916a69cb39770b55bcc3176186548810912342ec2ce5f5a72a4e70b791e5595a15a07395256afad884e8ea95a3023022a4e708f15e55823c9330cb55d431ab78b7825c8b2b45c8f22441265ad692b22b2c69766aa8a2ea2ac63c1ce30d632bdad18f0ef54cab859c9d5641532aec78de24cb563411e8588893530c17539c42d5723c2d239abc9ad18b5d48f1676355363c30c2ea49b16778635572bc54c5bcc3156ac97a15909d2b2b798624c2a4ab37539)
(k 9 15 0xb395ea28569451570c7b1a17eae9265c8a485255d2ac524b744c604176a29264e427e55947192ae93630209d2ac2ad6b51455caca72156282b3aba1455bcaea8e08d2444e45dcb185dad6a295927425448aba5b95e748235990468af5749115d122c08244ad0b5575451591262ee57a722de6085256f0a2939374af3e4c30c7b1a182ae9390d52bc2ad812bd5742ca98604af2babb8911aa4e8ae84e95e4e49b111056a22b794915d2bcc30c1060a22524c30a92bd6d09cab21d2374568d559c59cb504d93a1364a84e8e92bcb683a4af3742d45795ac086e8910b695e5a8618af5754902fcb95e457996a28629752ae5144884a826cbf2a427e56b0260a62798514274b912205cacea29572c654825d4530c31413abb8952e42e5631a716a61aba1522fa16758cbd4e42cebaada29228e549571852ce58c5f5572b69ca2617215a2e5390ad13a54a8ac791e12a5245e84b9815a42ce5a8d50913146885a97aae8ba8b6ac62ce5a5472ba548bd8bb1756045495d5145042fa4e8ad17aab82e49d15aa295d0569021565eab29c95e11a31a5149d16a2a4634245450d99765a85e85aada54a62060ac62622ceb6952ba82ed8d5642b4b6a8a5c85a8950b52bc73457ac6aea7e7386095d04997215e1572e657a7211a6085e85cb16489ce13924c9b0bc98b574b793930d590f918161c5245c8cb1bf15963caf3cc1264d84988d16257a8e05793a5c8c116215e548b689d2443a4478af2f2244ad1532ba2bd8b39c2bc39ca48a4aa6c3986a28be8c691a1865e8b68bea8e54ca94c4ef))
(br 119
(k 7 11 0x564618c68bd3d43d5752ba28e3542a43549d5d5450a7986608a78a18c52b229e2b2ab96d30c2741262fa4493a5e85e96d2a4f55a42da7aa7e16908f564b69ce05eaea665593025b5573052505ea625e9570f92bcc089297608f55c6a92e32c17d2b5572ea13e92813e7c98a79952b48ab8ab9530ab9aa2ae799224b8659522ae1d26d8f34fd5d0af2d639c25d435151d)
(br 115
(br 159
(k 8 13 0x5b8e90a93cc3166255d28a65415a5495d5d43a479b0216e3542dcc7a4a26279ad28e85698d4442cebab022dc5a8d50b7574574e955c53d25054a8a152b4a862ba88812aae9d22ba5d4c53ccaf02ec5b4a950c2d25485796aab95a34a50ca29aa152799ea16a2ae3cc16d25d7105b96755c2ed43564c10c122254b1a23a2a430459ca92b45e89d5d43542745d8a950c5d4f35144942d5110970acace62cc116729e74aae2ce29e59c9d1a50bd1d24eb165b853d5b2ee59cf3574b9)
(br 167
(k 9 15 0x2e5570b925412a2e2ab9855654b0ada4a1892e4b698226a2e24c58d2da1f256c9896aabb022ae5b4625812a41f25a8628be91e2d54b0c330431a6a89284895a15a38262d252754b18d0c7b1a5f4973042f463c5696a2fa5b4c16043d45689131a34a8e8c11ed5b4a955c08f2bd4b0a9296e097d36ac0852d7d4746359511d2fad2854adaab82628e98d2a427463d1d52cf36242faa58a950d6914b14b5dcb4825cad2a412ea5982a285a42d2c48489aa4b8bc8bc89d62462ab6ab81842dc913022ee2455725c2aebb985224e90e917711e59c2dce944c3ccc30c50b73a462425c54b9a02f88f7349d254b6aae5c9821862d24485ecbe9812ae4882dc9505f274614275a92b65f48f2e4c115e92aba05ab1a5f45eab211e3a55d02757915ac6995062972be94505e89d564b385c8bd5f5851632ce09d3a434ed2b0a6a577574970bd15a18d3d4d50bd25c614ae98ab48bc9570bd2dc61474912ad8ae9690ad15213aae972172c28c28bb9676346155d05bb0ab4847969172bea2660817ab4b1a5f43024783156955c9d3e539)
(k 9 14 0xaeb621e6604bba9627d4b44cc5a963ccaf047a262e4c111d1722bc9763c47438d6d2a6548acb3e113172cf8af575750be95e2b2baa861111e6b48c4a621454e4f916914b272bba862cc1aa7a9131771e6574af11115e28ac095d1774e48f6bc3d432c32caeaea898af1251255741b45b4c6982296aea222622a4ad8c112e2faaeaea4782bc5a8c16042bd5d0f527cf367c2b2c094b1594e4564156aca72578ba8c0823d2552c2a4cb5a4564b198d2ee9c9ea14b2864e4b915ea28605110182568bd23d4b16d2a575166304c38608fe5685b8d50d523c9d05c8fe3664797a19661d7d0f92bd3944d8f59c4c418a548cba962ed690bd1f29c8b6aba1755dc25c5485f4c14e5132623025dcc5a3a11d4c45f4aca722249d37a2fa9c86a8d16348ead21d24c49c96a5782f2bba262e4618c5a3aaeb5e1312a45dc52d712da5d4c107c96a2ea5b531047ada2a698982c085c91d2265b43145b430d7923d7706d84e9864748f56c224af5759f16d0c55a42b22c6302b3b1a11eba9822b217abba721772a56d2e43e42456914b3045e53944c2b65a825ca591eb48b49794e4f51910bea7252c890c5a9617a9cad21ea474f92bd8f55c1aa8e8c51571aa898628c68c69126a9ea15eae8a19862223a43a5852e44442224bb0a0c315e92943222b49220b957418ab493155c445891690b923a172899962da3d45f531444474b75d45dcb6a8654823c4999615a258408934442dc8888e874a263f88888895744c2cd6323c9105f481126ba96d31a5c85b8b4959302929862223a44c423c8ead2a587c96e2d2a195e1af23c74aba5a852cba8c2b02ac88ead223a55d6d2ba11d5d42868e9636342a56d16711e58d5d2e452c74957286618c2911027d7d2ba88a962daaba266085687c95e0ed6357702a4c117abe95d1eab182f4af18256c2e42345e95ebbab2181304c34e55f)))
(k 8 16 0x1e60e35d43d5570b59562ea4fade8995f08993e4d87989296b2ae4d838c6daae2ba88a265f8748b71452ba798e32bc074aee024cb9634c09825a4305313cd570aeaee3cc3d5692620574b93cd571d260b1217755c658bb8c31ba7a8f34e41ba5b9c63ecc753c17230451d6f12e16725d5716b22251c5dd570af59d5d0af222549e62ce15eab9b638c24c6d8a4ad68581824f86484f9ea444a4ade349265c8bb95e444a48324af0c92e5815742e47a92e798a49562ea0c55749107a91e3ec9d1111e6609b60578ea799752d63d43cd1107a9e6b39250579e66d95238c2ae5d4f51570ae95ea48578a90c95dcf53cd0b31c159292578234af0ee2e5813a41f257aae222086abaab9112e45d4ae8a1a8a2ba2ae8694315759c1848f2743e4b52bcf32dd3f)))))
(br 131
(br 122
(k 9 15 0x5c93a156568ab8859535bc6797a0f32045b8798cf136c799a3165643343343358b61c31c2a4cd5e55308f316ab8a98b299a6294e1430db23d65047aca2c8bd0b915b6141465c9de2de55c8f15e07126d5f0ad14623c892742ca9e84499a2ca3348d0a315e6e85654531a2ce9a95a13a33456af2314791790f95d4ab95b0dc8bcaaec685e55b6142a651aeab78ab95e17928659d8d57ca28b4a7a549862ca18d23448a7a11a5485648d0b491a4886d8b72a42348933423c2a4cd2743344a8a92b42a6625672ca19155c2aec7848abeb3b0215358cb31635e413ab49531462445a4605a52f25955762c30a4e889564bd49413a31c0951e4ad5142b4912e43165947559134a386c498524434a4e98e0d6aea4ead25e8c29baa085948d15222423c578bb99e408408a18558cd54c5e55b5d448c678c315624c3625e4bd204154488cd23456aca31ea2b9a409630ab54ca2867ab606f1c45a5892541262b65b8498b7254510af2049d0e713a9f85b8b292a2b64eabe30a366b485ba8a34eb291a11a2dc5d4813345d4b284792205923c57902102224670b498116444844aea204b28de2ce5a4c08478af5d41bd651c4bd6b42f42ac5795719e15633d532be918b78c3aee62cb29671875149f82f29197a30c5e4cf55c5bc678c357c6f08913f57cb714308f19ea98c7a8a49b1a30e2ce58cad8c59675a46058d63c62d5f0d692a6045a58731abb8a9b2a2ce56cb495f6242042bcf31263166784a84991a618b484a88123c5dccf15e55861c6f123244498812f5654f4b5)
(k 9 14 0x24c9e8ad3a431457cad39c39cbd05a98530d3d2fa7482caa09225e87396557463c928af9866d9720c33a4af1a915f604ae9ba030ca91025e4ae9e617933c619debb99a2fa17a27415739cbd2bd25047823495157274e92e45942bc9d091234c509d37413a5c8488af39cbd5742b416f62cef2f41a54947397a0e72f55d3147395f17b3bcb791a1365e8ab95f2de56982051ade2ac1d4c7304dd0bf15d57c2ae5e8ab98a7785a4c55bc9d30c1de6182bc1a45e9dec59671baae8234ef17a9299aac8ab857861aae2ae2bcb53a417a5e5572b258c17a4f4b50c55a55b05384096a30d572c65782d5630a92ceae99e738ad9592ba504dd44c18b3bc7398212612639c9d1ba7487495e334136498e719a2bc2ce579f231e12a2ce558f92bc738579620952bc2bc912dce92d427415e4eaba054afa116409e636ccd5e4095574e909d2e45685785795226cdd50430e77859d595bc5e4336c6874b2a644bcade0dd1dcbc99e159334ef55c13a6e8e92bc1dec3877aae4984e85495a2bce730d45))
(br 119
(k 9 18 0xc32bc6583ecb90d50634ab9aaae8ad2e42b4ae98a48848caf2f45747d98224a2e49d063b521435edbf15d0cf071304bd169275570c097b2ae246ae9221ce2baab9822f655c6293aaf83145e8e20bd2249d0bd1bd55cc15bcc312518b574bb99aac8b08c28e9316ae95f177316614bcb4e2b2c799705e46291157450d6129ca9b262d26345e55d0489da3ec9709765c1862bc9d04893a6283f8229aa568575233b45c87dabe584478c52864897b09d5a45c98231632e50c5b2f232e3f99a53ade2be5bcbd81727d8c10913156b15d65c64cc599723c2be1852bac5ad6314912f6d394e14e3b46342ac5e91e3a462ababb8e74fc18ab089f82ba448955a4694c69f29289289297605b494a705d8ceb598218276b160bd4944958d2fa3b5910c318aad86a8bd18abcaae9d85a48f0912d211e518ba9852d262891af2b78e715f15f244b48a325c0a3604c32be24625cb4b16c38af8316c696923c614c529c3147694125c50ce74fc322564ed2f211e2ea488618cd28ca705e8cd595b118b0c350d7b06197a31466ad2bb86284899e56c33d7931c5a4224488d51522e53d0ad0dea4a5e85e9dac584499a1b630cac892acaa18c52f2ab9ea14e0c15a44fcaf50c574588ab9827489a95d09d2bc6798a0915a4608c70f92d273860b021f25bcb5860ad231667aae6186a8ad1692f4f50b59525746299aa7945)
(br 159
(k 9 14 0x59cab88f31615e2f4b70d515e0b52bcbd5644ec2a4bd2e42ea5b97a3b4911521225685a49e96e2b4b53d42fc4799a06a9c6488af0e933c5c9f612225c2bca715931cdb0ab9d23ec2d62d4e92dcae95e1c65e95d32a5ac7c8e92bd5753c16a2e4e304b95e15eab82d4ae95e5b9d2ac85b8e90d517a1852dce92bc3a4b94ec316ab82b4e3146538b733431aa783788f1592ae2cc8b2825b8299570cf1125e8ad27a3596e14f2dc2dc9515e4796a27a15a6285a9666385b84e85b96a478c70cd18e2dcb318a539ea8582fc5b8e60b55ac6e8cd0b56546155d2bc2baab9361da11e19a8896a26c2d4b95dc6045bc6790b1265b8c710d31a3345dc1725b967634ca86798e57aaea78308fb086aae3ceb389724c59c769772ae61c571571fc314b3ab60b919ac387d92e8584e8a916a23c1bc234e92442745650d06f0b6ae97213a6696e9d8a196708d0cd23c4a8449ba5b8a90b3830883254b72d42545c8a931c175334cf314f53cc29c574b518f16e868ad10d564d509b5741225685691a7486a8ad177574c50e318d2b4bd53c494a08ae8c129c55c2dc435595ecb18acace35a635611852eeae84eb02a782984998e0ab14c771662a44096a5c86289b0d515a1e617aab9362dc9d1523042cc4d8b72d42cc24a5991a05b9c6eba1a2ba27426c5991a2ba769d22ca29e615592b45643b98a0b70b51527685698a86814cad2cd950c296eb492230a167244bda826340e31bd7b2cea788694e086b0a4895731aae8b52e53b05a94e2cc4f4274b32e45482ccb72f42dc2d43b481152599572b4594baa8615a3b4c53d4e7)
(br 115
(br 167
(k 9 14 0x55c3d4548b917ad08244beaeeaf85e8c31eab4823c4d8c316eb49b630e56c3d5692d412206b59cb708d2d24797a578c295d15211e2ba538b91a16145e92251417a27453b4215a6d8be84f8a7574c544c18559cad18523c748a730cc101a50d11e17a23cb91da5485695d15d56d572a456cc730a1ea1ea54ad2628378ad18a172314cb15b1725141125ead231c8f14518e2b62bd573a49d05e8e242cad9694342f462b0a5683a8811722b6314bd0c53b48f06395a1025c8c53a4911850b08caab22eeae9692450d3543a45386d95a314488b9304970deace27465561157604584b3b1a2be2c46084798a31a5ead213aa282ae6293a304122274af2d45eafa7c8408348912f42e4f30ad3a430a5696a0f26a830a4895a1722b4c105c95a5485497ad0807a4797a2c424cac9aa12231cb90ad3043544895e418a595d14b5f45757b57c34abb82c65c98e2c664c915f41e45aaf234a15ebead22863cd7b1350692b211e5cafa0b3b665c86395eaeaae1222bd85314cf)
(k 8 14 0x1ea11e5e8898af2b23d4bb93e15e3b49706292514e579f22d22bc1ea5387a9da4b889ab60c53d4f963c44c44d8f3043b4bc836657ae613617a57a4a3b5590f514ebb9630f52c66185aa8a678798b71652faab9450f92b2b487caee02bd3b2a66cd872d444c1ac4495eae83d5590599221f257a76928ed6bc2bc55d592ee51450476ac61722ca30ec29225a4a28515750298b73e4af2d453857aae31a2d57944d8f1251862ba578d0a7a614c32ea36630d5d1221865745595eb194504095a2c62bcb518a1225e9ea0b92d4685411862c62c6ae8a68999eb387c9690b319e504619722f2c08928c50b31125e855cbda4a5f4c685dcb55745dca72e45ec5d4aeaee17a67860ad22eaad986ac86655d1794d4be8c38aeaeed08635595a45a55b1353e42f661d2518660a762ea17924ac6b661795dc5eb0e0f92d2c3b5a2ee61d3d0bd1874f55b1791775d4ed3d55f))
(k 9 14 0x15d2bd590af2d44a891136b58d2aba31e0832d5773346186685a8cd30c768c6af27a9e658ca28bc8b51d21c61c6bb99a1c6334af0d51822b4628b518b335590469d2334c30af1862ba74a8a2d658cbb8c31912d414e6a8479352f41995ad8d0c796b23d3d2d58b05c8790790b92048d17ac6af231a668b298a7aa1617252c2e57b0c33ec3a45183a58f2dc2dcfb05b9d21d251a160b4af62f65aa1a0f22a45c8dd6045a4c08c0b1a574a291a302669e65782dce30c09c68997a0d091e338ab1e62bc514c683cd8508d216c696a0cd3cd6f1690f359c479225b8244634b523c4f8a303bade8585ed0b2dd770234bcb1a5a8c68b52b46e8c519a5388586eb0a2de15a33513634973d45740a96255d2e42bd592fa16ac083c8af26c66821a578b59592fa669c618a2e4669e617217d4d44695d244e902057908f0d55a4bc91ac68c519a0816349a97a7aa16ab8748dd1865ac17a375773d410623cbd1d21ba2d63758d17a7a99e05e99e374f50dd182ab9b63ec1722a5571823d4f331d4f))))))))))))))))))
(vacT 4)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro c e0 e1 e2 e3 e4 e5 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2, e3, e4, e5]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

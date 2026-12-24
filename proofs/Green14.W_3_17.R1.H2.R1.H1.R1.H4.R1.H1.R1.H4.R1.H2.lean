import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2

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
theorem closedAll :
    ClosedP 2 [(277, true), (278, false), (141, true)] (rootT 2) ∧
    ClosedP 2 [(276, true), (277, false), (278, false), (120, true)] (rootT 2) ∧
    ClosedP 2 [(275, true), (276, false), (277, false), (278, false), (141, true)] (rootT 2) ∧
    ClosedP 2 [(274, true), (275, false), (276, false), (277, false), (278, false), (120, true)] (rootT 2) :=
  ⟨(pb 1
(up (k 0 0 0x0))
(brp 277
(brp 278
(vacF 278)
(brp 141
(up (br 161
(br 131
(br 117
(k 8 15 0x27a1335f4caa422426196502d47d13aca861b0e152bc9331daba87a93309d6543d49e89d30d6916f0cf89727d470b30a728e2eac193eaf89994e57c5189f12e5e8564b094eb9899a92594ff0bb98358414ec6abe1a558587179594b70d79fe54c1654e56f13929cba85eac2af986668b48af9332827f8b18afada5242f49cac20bd50569195594b72a60d792eb79870a4a423349c9692daaf8c195e619ba2ca63c61c25453986af85d5cb51c30c2f4648c35bd5334c30e7b8a0b7e2eaa39970c50518de5e8c396e2656f062a82ca86293915230466af213e2a633455c9f63431aaf8afade9c8c7a8a7683d4a994915f55c69d655bcc31530ceb3eaf8a995f16f3fc9fae617554cafb0e0cd57d5729cdb)
(br 109
(k 8 11 0x1fe68862c27c87514b19da1575bc28a5944f47cc30d10abade6192e2de19eb18b78b39562824b823d6361d8f1635d4c6969316564c316d1654e4272c6aea30eb49eaaf9762ca5b45b4c30a29a2504b28c34745145e53915f23e13a5d56f30c62ca28c3344f534c63462cd10ca9792e5591572ce33ec3a8a30e345633dc62c772dec396f214564a2a3eca8cab3e3fcdd61d6f18758461d1f16f15f2a68faea16f6c4891427ab1a17547c23ed3adeca986146316a29571fe2aecf82858d2c230e8f986bc8514ac851ac2c5811e8faea618ba9fe2beb19a223e4e45d5612da55c122af84f99b55ca9b1a19113eab95351457d633b4cd)
(k 9 17 0x12128a16e324cd0b39fe0d12f55f15e2de57d490bd06f31a68aae788b78b6abe5642a62725d55f3345d56f3d42b25b4a299a8f831a5d55918b33eb6abe61c3359b55ced0ab9e27487f91f27223e2dc29cff33447c304ff139182af92e046a4216eb4abe5d85bcb29fe66cab85bcff59caf374c30608c3634ba9450ff3261feb78156b9b2611626c8530416ab9a7217558c5dca98b98a155d452a42cc116619775c5570a993617a47cc35d55f0bb94614654d750b36357315918d47cb9956668618afb1e55cbb3b4304f91aa2d218628230d8d58c2f468873577186ba857af2ac85e57529215717a768c3564cd1594f473417a28ced15f26c5eca70c52d4cd1a22ae618c98c3173186b1a82b69e207f986669ba678ac85645655f30c2eabb843ada10a6785655f30ccd3c419e2bd7718654d4511d3e42be618549211868e8af085334dd0cd9694ccbc85e45dcd130e2596e2de31ebcaa62ce5b45ed6919f5bc5bd5328a5f4ba96f2da15eb4a665e45b4b48bdab26885d54713959c51caf2d42de63cb5595772ac62c5e4c7aa64ccc39261870dd3165dabe2be2beab98747c57867d7d2a6b79867a9a615e2b247ca296f1693065bcaf09333c106bb9766a82b25b9aa648ac8bb19e344cd023ea28cd5dcb728e0af514cf374f7)))
(br 127
(br 123
(k 8 17 0xb48648c12d2bb85ed592ea17f25c5cd3d58c1265799b0bb95e4188f92eb49660cb6345c53d2ea1415cd6d17f1692f2a5b3a524cf18934a53cce96d2ca548b6982b49390b69824e466b1a0cd594b681b4cd634594b797f4e54119b29e0cd6c41a265a9ebb965514634b496d4ccdd058cb70588fe16624cb75cca49a214a25c3045dcb32dccd0b72f4514525750d16745e834a4d99b53c568b52f21415ccb3594cf3942ee58ccb38629219692b5e17f5244ccbd25c70c366bb98332e5bc9759417533541054b662c6669935dcc18c1adeb984196553ceb020dbf5a45d4b4a4a5e4998b88c9afa5b54f14b0549922bc20cb33d4a48bf94f47c5a4d7ade3d8b48c919a304998a29691693045fc973449f0b90f12ea1822da54ad2688a71734945a5330a323e2d228ccb53d890c9a4a336a782b454a9eb4aca1a209d2726e99615e594cd04a96558cb309d1733345d56d16d5a4b9504db)
(br 117
(k 9 18 0x17516f5b4b096563cc9863d6f5cc5a57b1a91652daafb062da5a4bd8b2adea78324af16f32c2cd330675af1f657865ae6c186687f18f2e6998694fb60c79c2222f5b34cd5f0a795f71c65818cfb6bd6f0c90c960c6285e99a4b96e16525caf97316506f0b8b1e4bac6928b99da3765cc4baf235e17b63c97326a782bc514951364289703196e25ca93eccf0dd0e53042be299731466784cd5f15f1662f5650c694a888b6961266515733342f2c197332ca75dc28ab68c99832f65dc6584b98f2dd590975bcb98c785fd8f18f18f17abf99e13d2da8897f35eb792e32c28a5bae6b185b84cc9c96ec68be96d5bc58c1b688a662e25e4b68598db4cd8f19d5bc9757c25c0c357c62ade5b82dd6f0db4e47f1426cc2c47b1720f64d8db18a4b8a316f2f6618b790e17a57ca78c52dccf306b28c695f17d4e4bd96f17f09cafa5c55f2de5b51115928ab98af9960db5143ecbfaf610eb78b798d57c2f67d95f4fd6516532657d4f29da71711756245d45cd452f2bb85bd7319a19236c830870c529c2bcb70c95bcfb1770fb5bc970fb2de618de8fb0cd5dd795940b75cd772e21b31db5dcb79f62c692979595691632f2a485f57917151458ca2866b1a5bcc9aca2cab4a9e33a30cd68baaee6246758d0a122232d791795243ecbc866ac62ee9c93f2deb28be8b2b1a33ecead2afb2e1ca2de5b59916f16219ab09492eeba9932f626618a374af18219e888bf96f32660ccb5a547)
(br 109
(k 8 12 0x5253f19a2b2488a331a2ca9c94507b186728669334cc538c31792da608a79255958d06e8c15fc3054f51453cb7b26634f51593122daa7b1e524f114f14f594bc9ca4b830c972eaa0971624ba98d63c33449497595631651a5326a296f1af6354f0c6a825945957557c0f525d5f07a92ea7860acab48af82de6e99a4fd6529d9700cea294e6e84882f53f1fcc68624d15a4634b305e94a2a4578b330cf10594bd1fcbc9ca03f986d88b4af2494156264378fe2725a52521cc159c19e788ba9ca3045bd930ceabe998b68b68c13449994f5a547)
(k 9 15 0x28a1735145bd652c234ab68a2ad26e982059c671452dc2cca7374cd1632be7885b8b89610b75b425d4516529cdd16f59c788b29d26080a79e24b9a2cb833a528b32965bc549a2b3ad2618524d11825bc4b84b8a795f16512632e8f98318b5bc975a45a431ab4a22595670b4b1a37a2c64b8b099abe8ceace5146f4a2aca6e9867283f8b196617117a5a8f11751775145185e8b54e413ccd2cc514bb85d54111a067205772d4a53b427cbb83f96d17728cbd1a21775c5453046341e22bcb364c4e452c2f5392deb39473041392ccb514605ea723b853cbd634c15dc5dc5c4c1514e918d14614e668b28c10b29525c54f514dd01522cc224af59c2ad473c4609a2b49960ab0a36756519d4e42ac65c8b0af2cd8d029c8b6354f171514618156c98458bd5bd7517552caf97a584b894517131a459821021825ea72053a965a94527251858d711635d45156d2a42962f46b4cfa3eba9731970bd2dc2f457cb35dd8d17731e5cd45334ed04d8871712c614f5947d97a2c6ac97925d8d0b292a5dd4528e748c794f2be2b25e425cbc93f09764d6569c14931652d652e6d389fabe538c996f2f253c504ba8bab125956305d545595690b71161864babecb8b98a30ee23c3365194e25c1fc62ca31415947b0ed5d45642dd650c9acaa597309757c9b029ccd0cd1dc694a596f326a7979594ab5dc62c5d57717564cbc97b2dea39ca1262f4a485e55f15f25ca48bca9e12e17aafad2cb8b99972de53c4fd5f29c0bea583383bae612a14caf1591a553ca12ac1568f92e2b25cca7362504bc99324a284971592bcb993607b2bc539632cc53c47457855946635630b5146ac96d1632da565690af14653996bb8ba94916d5a5473c4cf))))
(br 143
(k 8 15 0x12e5ccc98334599ba438374872ec32451432d4f2d2a785da8a5b4a09ba2b2504d50d15cc50455ca2ae616a34497334b730ebb86e8564a799649b3616e4f864cb796e2bd830bb0304bca963dd8d2ea5a45f4f15645f4bc876aea3dc54c484ba93e1755e45e55719567c4fcab9da53851ca761c14631ecf9a15d43dd8d5042dc34d5730d6d3341e22443c4af5a4668549931e23265bc335874856d1932deca82e4e519ab28b7829d4b0b764c788609ee528608539ca2d27b9721e257c5a5932bc504af8b6ac2594be9793358d53c1eeba8cc8768c35d43345b8bb14f3dc61a4216678ada31a15e688634be9a27b8c305dabe5bad21862a4b4aca7a8a58b29792e219abeaae157152cd8ab15734ea5afe5cc2faa796d61c2faa7b2616e2dac3b1e0bc94ec9aa633661d69514db)
(br 123
(k 9 19 0x5a57317359c5b5870634af59c2bd4514561daf0b919633a0c93ed653acab8b29ea2ae3d4324325573acb78b09573349f1731aa1366e8cd0fb5bc35458cac8cd09b514d11696c4514abb2a1d612e7196a17358d411f6d795e2ca32c2d2514cb106d78c696931639632d6f1af5ec6e5931b35949716f3ecc3a9ebb81bab29575142e61f652d7f2bc55d8b0ccaaecfab20a532c6686e98d196578b298d55d4f0a5aae28ab985283ed650a35cc312654a555c6333619b5d4cb0ba8fb3265cc632ddd719d5a4b69795149289299a0af494eb0f10a5b1a296b2936a7892aea0eb594579f6d98b083acc6ae6b18b699b53c5859d0788de1363354b55da10cdb1a17329653caf344514b686599d635790af1d6334baa4a2e62bcfb5657705dccd1d6b285cdb30cb685632de35e2dacdaae19d0e55957709cafe3c57317955d5969ccf025d7f1450835a54f0972e6b799611e5bcbb07590e5983d4d519a1925993e1f62eabf843b361d6366bbae62eecb83ad732ee3ed9f0ca97f5cd570c95bc3c54f33d530eb2da2dab78b994917d1a2b78b892533d630b9ac6b38b38cf0c693ebfab22de33d650cf1596bc59455c29d655142965e4ca95eac843adabf8538a58a294ebfb162fe58455d7367c55d8702bd59195515bf0579ea15e6693eb38bc8b38c48d29d55f5692e27a8b895918d584374c6ad2ab861cf52ae64d6d1a532615a3756931ab2a9ecd84f8438cfb26bf8cf0f55bc2e6bf8c999f61c61d6f3ac2ca4b85959366cc3a9ea99b60cd95e242ce8ab899b3a5dccd0bb95eb4ab213306792ea495730e669695b42b25b4cd0ac99233425c4fafe5e8b48bab265eccf0cf32c52465ade19535eb495e16f1bd573aca7864cbd8d79775d5590b361c5d4c3ada14f3540b527cc938c53ccd9952f22d4cb14f3741baa79b63623545b5750d2aea2a59d345693d547)
(br 103
(br 163
(k 7 13 0xe5075b1e7892108e82f4cd63d611a51af5bcc986bccb18f2f5530e59b363d5f3ac2a6664a90769d63b56f2c25a8589773c466b1eb687284d9e266caf2ee1ca25ceb1f6c783accfb1e65ab20d29d6b685859b565495d453c31e78ada31ebaaf60f12bc2b22ee698bb9daba834d7916a332928ed5b4cd1752f28e87ad9519f31e65cbd9a62b23b439416a4b99acab5e1995b4564b68ed5d55f3ad5709e8bd9411960b55e557222b69d653d69)
(br 159
(k 8 13 0x494ac9571571da698af5dc5dc5dd5952c64cd98694b702bda55c46956d25c0b9515a518d334a5acac784b98f0dd17733469b4aaba9e2ea5643b42bd773355f0af94e65c55c8f16d2b22aea28ab8b732a2ae9299ac586984f9453b45b52521c0e569d650b8b2e2dd8f0d299b5c466d8d2d25b55753c494344a7aae29caf36c30418aa79720e3564af19716515ebba8a7d8ab85856f16f5942eab29520f6b9829cd294e768fb16d53c438965ccd316509b15e7d8a71613b5b35dc165494479a63b42dc26d975cc70d4f05496f5dcfb63c5d476834abb9f6c68bb8c49da63d6d57ceb)
(k 9 18 0x65d691975e45643c56918d3ad772de0d9ad25bd775b458c5c59701a54746692e5ed975c5450bc8c9ab24bb1a28a63458da5326b68a29931592c25b57b1395e4b70b896d694ca8ac9392da3b2cdb1a31a6c4b6a8a28a6354b04ba8a3ac69b26bbb1e35a163334b49ca2965a4b7b4a2965bc36c5b9775a58d18d0d3a96d88c7b4a5a436ccb98f64c2dac796e0579c6d9852db163d775156506c4cd5941d6bbad2888a294f0b515e53c970af3c405796aca92525c634d7a9e6685a85ed4f316499a60f1242618695712caa785a8b4a9e578584a58c7b1aac96533415e31a6bccd0ed34d7118d2eaac82b257b2a53d7b1bd595450b915224a18d53c92b42668d09e2b6b360ad0972daba97209753ce515e14b2bcf119b34c53cbc8cdaea63c53c63cb50b8b36928d2af24b853c976bc12528c4b0af3165e46352ccd5dc30c294f11773342d4494376bbaf266ada19a2c6df866a4a1b3635795655f0ed02dced304b908f2c68e85d91d16d3c5250d09995b462c1a64f90e76892ac6668475252ca5e4af0cd87c8595a566cacb16668668f14742cac5a8a1a61a68e8f10cd5148715e538694788bc96d2d2528d799b2bc6946bd8d3349718919b2feb88b298d2f2c7a96038b36b88684d7b36c798b34d4f36c1dae48528bb9422bc548bbb4ed2847833942788a9ade1da4d83aa3daee1991bf5c5771773c5b316f18d2d26c4cba4a28a5d4c69da5e5535cc16d72da553cce9791d36458f1915bc63d7b0f5b9ebf9971796cc5dc6354f1772b26355312563c31e5ab2a30daf25c754b997b31e1af63cdb0669950b73b57732e1da136929af63dcb17317329d530ed30cd30ac96d2de2da788c6961334664b6aca2daba8142dd9cb5b4335596743c42145099a8eaf217718627c674f10c318d5dda556463cba869d716356d3b55f3ad57)))
(k 7 11 0xf523aaf972ab8771422f457cf50f50c797207732a259eae59a6bb81b3694b557c5dd8f2bc59c1da7aabec18ac96529eab9592e65bc61d612cac78634b08d9aea594cd2b2af8c598f2bcdb0a797563c63d652e62cab7863dcb16f0a734dbb1576cc14ed9ae60d3595975dc595831590b6b0e4c8c38b7ada5a855d8729c63464439466b3aac86cd575b53357ceb))))))
(br 105
(br 135
(br 117
(k 8 12 0x10766c14ecd99f57c2caa995b16557d870db65c61cb78b79b630c5bb5e1b32dd77032eaeb66ad8ada822b6c396eae8a74fc2dd490b6aca63cbba82af8bb8c79871876dc8718729d5314108395f6fd7316565ca99b659863c871115dc27cc4ade026cb121d872ae4985048757c28a648bf15d14555c9e97229e609b60b1192ae860a4a679d205a8b294e9f853a92504cf14f30c5759b2e6ab96f2be4e45bc5bd87504a79b618721c539573022aeb6aa614133d7731419a66d491492b25b55f1a753c5a5771953022de55d6d2ee14ea7aa61535bc2babbab616e41c5399757c3b54f4e456c5cc33d7755c21c29d872ae18f24cabb4e5dd5351579)
(br 162
(k 9 17 0x1410b73b58f0bc8ed2bac5aae23e55c7c8cf1c63b51f16632c6787691e1da3b99a3662ae7694126c37416ab28574e955ccf21c3b44d93e19e2827495e132224748a78669cab28d9a3e27a274af0af3e476956bb82cd3311f0cd17265cd3ae62bab28ae82cd331a27c95eb38bc8ed3360b966d5d09f16711ecd9a2ab88f95715727ecd8cdace2ae2dd8b1a764d4f36c23ecd94f18b33665c67aae61863c6eb16524578a488f30c1723b4b75e42bd67066d671f241ccb8c0b5e6187caf2498e916d1075e4a785db1615d2e43825c8912b4e90b910730d6711317220e61b2e1f24fcaf36c41c55ca718f69cbb8728e31da09339476b4e1c63b5770cd55d791a518f504769d267ad61362a4ae87699a076af21367496724d8109b0ed5dc29ccd1868f8568dd186335490d3874b1e4d8c359460461c83af210ec78c39665dc1f2bc8cf55c29c31cbb84d99e768c31b63751f09d31a5749e8c797712630299855a3e2ae1dcbb0ed33c9b3a5b30ad9da23ec998f1755dc30cdd5b553)
(k 9 14 0xb3a7a3949c94904a8913544989f09e95627e5dc9f19e7484e93936caf0b4a822a69e9495b40729aa234395774fc33c49a721ca54c3a5771869e84986791a16abb9c6ac9721f210eb39266e9650f95243e55715d3028f82aeae95f2ee3029c9d2139604b49f2578b483a4af5749c8728c1604910768dd30cbb93615d47cc086d86d982748e30bd3e4b6972a785b8db34e32c32d7704f8cf16a7485ac872be31623cc30c736ce55243b4b48b2abaa082d4a0857a9e5dcad8cf2d6b2aba748bd0c0a9e6e8bb9c69c83b46d8c311eb785e87691e62d774f42dc618db29eaba2605594e2dc59a9216e56c2accf50459c2ac5baee2ee5ac6956553c1665b9a22be53a7e0b31673169f8bbab64f8a08cba924fc5dd5b13f55ccf38c16ea78b2a9254c2dd772da6e81b6bea9255cbb8bbaca2ea59462a822922fa36c9097960462c909795954f13f1aa292ba9415b4f916715b1612ba5b51f5046054f0599675645e98f0c1152c085988711e166558e68c533c5baee9c8634e6ab221c63caf9415b45cc6787710e0ee55aee11e2da538b32dd3f3b4cd)))
(br 131
(br 120
(k 7 13 0xc68bd1335b47ab1e3342c5572cecd8cd8b162c5a4b6b6616d5bd5351c5bc604ab8e096d5bc264a0b1ea3aee2ee1ea5e8cd16d2c4a9ad630254c366a3ada17a7a8cd57c56c1aa57ab22b2c596d1d62c4a996b24c2baa39490b4aee4f4a49ea1695bc2dea39412b6bba260cd0e624489a8e266c7ab207aaeeb791f54c564564a3aba5795614e2ba5b49c949334cf1672b62ce5bd532722b2af85ad3d55ca08548d115a3a42f48f524c3)
(br 122
(k 9 16 0x59c5a45a45958118133ab6b662d2c5abe2d6345592dc33465cb586cd8718d5ad5f5b412129d6b1a2ac82a4c784eabe595255a4db0b58b4821cab0875a48f63d530c318f5b5570ab565331792ea6542b57d068aea5f4cd0b3a662de16acab0a16a64c474a92fabc85a8b70b52bd6b0beaee68ad22a630ab4b0217d1a2b48ba99a605711531790b526c34254aee15610ebb8b73348faea0b79565a854a66b4adaa385684fd6b30e31ebc8598bcb0e6055f18113361cab993193302a991e9082dd6b05a8c35aca9b5e1525b465423d533343345a93abcaeaa4855cad94708f30d694f42ae1762a65a8b49534cc68b1e264689b62666198732e2dc2645b8b3986df85b8c36bd6b0b385a85a99a2ed8f2ac5baee4786a84ccb39795dcab12628e5b81f25ba8e31e4985b9aab58479865785a8d50ce9673165a459d8d0f96056b2dc172b585956b29c28cb49a26da7e15614e6d8b705daee234335531772dcd11771652dca996a1b663c49b0e2ae54cc347d4518f0bcace08d2bc5ccb3b1eacaee31ead8ac8bc82ad3313d2ee5a89996f32e2d2d990e47b1ea982b692b0230c2dcbb8db5e4c595957d39)
(k 9 15 0x14709d2e42cea2ae618f59c3355311d4fca0aca0c7b1651d1d19a087334a3ada2f233ad285cb2e5ccb3866adaa2aae1660a723c6a899514514d152451cab849a8a15213663cbb8871732bd4523a11a21468933334272668b2a8ac58d61860932bc2bc990549322fc66ad610a68857986a2ace2824cc908b099a4e4c537428e5a899b0228e0af16aa38cf0d5525131532e655cb28ac95360419eacaee5c84c95715f5249f94147431c4a8b596a61aba2ba0c35745dd33565390c78c78b395e1028faee558604c9b1e3268f92631eb5847d930b117919b4cc93604604c995615615657abaa384c941181282132b585f91f574b936c172ae8ae8de6782d49309515a478cf15e3362cea9a3e61a8a7496d66cad9932a61c151d6f0b78b32a6a38be98a5e8ab85a86f5bc16a428cb0c52bd4715313324a4cc92adaa9b3a24a6297ac785896f0ca9815bd533245bc1fc704cb8c099f31ed995ea3aee3866cca98c78baa8ea0abe2f62d256db332e64cb78bc95d05997aa08b502590a32ca757c2ba29cbc8d62cd7715f0c64796e33656cc98d995e13aa98b724c2fc2f55f30c2925953d2825256f66c57d97165292c989e949141302afb0e30e2decda7e1495bd8f1412bea382d2a3b1e6bc624b686297ab78b7b2e57d530b915328c23c6295226466d5d0c529cbcaae0cdabaa495713954ca285846055d1321663159566d3f0e91721665e8c55057336ceb)))
(br 143
(br 121
(k 9 16 0x2fa66aae56c5743443364f9652d4cd0fb2ba578b095d2da19a4d8b95dc0b75b5571875943b5593d53f09f9692bc668bf03b58d334789692ba3b86719b1ba538ae8c69773345ed692dd4f0b6aaea98c68bc9770b157454d7512e6685e58d2ea5a45badaa0864d691af2d261cc984e8cf2bd5d19d2f62bac585dd5d2da5cab20ba936768ba96a1575e4c3ada16abe82424baee6899a19a2eab48b4afa1525a45aada7aa8e16e2ee2aec592e19b25c25c2c49b15ebbafa066c972da3a8b996e54bb61722a42e47319e27c2dc5c92e0a91692b66898725c4f9362ce10a5a95e2e25b453d650a7995122bbace19559caf29d93046982193304ad0c12c44e864cc13b4264748a91625786789715e648748c124412e648bb965374f50cf12e12a634c111a182b69720c1095375570cf53cb38b3ab661b020cf62c55d732ce2ee2f6b39ba1ba59d930adb2662d4730e16212a64aee4b8c39773269f8c999e0a764cc126c12e3052115e1824e92230e2fa56cb6aae34eb39860b70e6b16c996725c2dc5e464c9d25c5398215e6796d2e55d1770d8aee2eac58c39775e4beaae5945f45757953c1dc5bae616e5dcc097d2e667d5b05691226c33c5309719e7684d89f0c12fcd15ec2faad97309761c204be8b71da25c2144f88f3457719315d1532fa688d0986cc86daca2bd677045e46185dcc13b428e678b72d56d33545)
(k 8 15 0x2a6316186748af56425c274608972d2618638b933c30cb70cf0dd57caf53c2f624d4704daf65ccc597733c12ebb96e2bc1ba19ecbaa661a8a18b16e29c574b997933c31e9fada0a76ccc599f504cd19b28e578609861ca484564c115360428e55c9f16d1ba31a9f94e2ae2429f96e669690b285b4a74fccd0cd304b49220c796e9f8ae98233cb697216957c5a5472bd4f0a70a73745b5470d12a618ea58c35a451c316ba86aadaac8a7ae214e19a2dcc7a9eb28a7ad29f9ea14e14e5b851851c4b29cf50a70a7354a09652e451caf0a716714b2b44cace539862fc5b830c8916e214cd19b2bcdd16715e5981dcc319a2dcc1053ca7334b9853b1614e3b49115e6785c8f51ba34569514db))
(br 159
(br 103
(k 9 16 0x2d41c63b95e1772bcfb0d517253838cb505dcaf38cfb1da29c910fb26c2cab68ad16d55c3155d18b2f42b42f44e4594a9374fb2ba18d2ba9c9d215d3ccc52bc5dcab8b58b2aee7d99326d4f18b18b2ea7d8e915716b2e6524fb14e4d83b8c5a9e65c2cca706eb2e17237464aee7d84296a57a8a1c60e34945a84b9da3582a44449108f2245683590a6d8498855b4a70b7aba595812e6316b69a729c5b830247879acaa7b2e16523d7770423cbb871a4a0d621421c8f1c6538539dace8538a290e2ee5796616121c16aab9e62ba604b287753c3b577314cd0cb8c716e51c2d2c597355d2518b18a3c4514c79492ae5dce953c24c2cc639b651c5ba821262924796a29e55c13eab9592ba53d8b29c33abb8488bd62cb28c098f24c16ec7a9e15d3a418cbb966579c68e86cd5b2be336bb87182fc4d97a2c54112a0bd2fc51c9b12a92819aad99b4948f08f3b43b43e4589ca162668cd91e1da25466c8f304a76740d22ea4999a3025cc24d8916f51c5845cc9b63d251730870e25388f50455c55ca90932f4ed07715e0c621c3587724cb531455cb2866d25574a08b10c70eea79d22de1815ed4714763c2bc4faee3c6af85942f56d65c2ba579111752bab282f591085595815dc5dd9b08763c5dcc0a8e18e26cbb8a75edb30d999b15f2bacb89321c6386855f29d733eceb)
(br 99
(k 9 16 0xab85a9655749e95933e10eb6823cf35dc69cb583048506090a2ba498c53cd65079aba5b5571672dc5ea9e26c10232423c930c95dcf30e32dc3a4b39b6302b586d84e864d5d2ce369e638c266798574e936c5587193e2fab22cc2dcdd05b9ba13a2b42dcdd0dd64c851a527a1676344f5935741d2428429bac08da1ba548b3514af0b595f5942662bd6708723c2e4690b51922a459c5b95ab28b298a798579aa0f32beb38c527c09129d6516529e27c8f0b914514f594a914f5a453d3959c21cc536cf50b2b0e292b58a7aae2bc0b753cbbaca524ab866cb597e254594b91772ca152b598a23c870a289d3a4574c52bcf30af3740974cca78d14844285a4ba91e3145b8b32a4314b53d405f23c5dcb32dc51c9338d1d0bd0e90b923c9d04fb7e4943ecbd3042544796e1722f4e51451495c4b28b2ada336b995f19d16539479aee16a5b57508e945324728b90b92746e87d97ab485c55b2c25ccb294f2da60858853c29d5766cb99b628e4f8a38b32dc644b094f2e6bb8494a79d223cf313309f3ec76abec090a6fd5730e314a788f0cd90e55cada8e0c551c9308f27c27d7705a49312521cc5092ab65dc8f3cc5948e8b2b025b55f079ab657c2cd7b2e60772cc47aee5b9520f305895730a5aa8e10e1665baee16e5955f6cc6cc61cf356c177314f32beb9824cf329e16a595731975dcaf8ba9812ee21d471471d24fb36ae85dced1652e6ae8c0abe11e2cc5755f2dc66cdb4e4eb)
(br 91
(k 9 15 0x13314e515b307cb66594539ea10e33425c7314e8e82f8870d13d453aee11d0d1514e30b49a27a95e29204390a5399a0b25c8af14f1571695146b3d4254c7945091126122a4a3a2d65dcaf99729e7a82ee57a8a17a2e54f16b2ee2eea79ea28a8e8d671b161ea1ea17639ad655d5928a2b27a95f28e55d8b145157474870bd1ea366b295753c474274184cd3e4b095e29e17a25c730b517c175474d117a578bb855cc6b6633a645775ac51cab97713957c5dd6962c6cc2da5489118d2d45a5455ad4f3d4e30a3ad634ac38c98a2b6665c870d7a8e65caf0c6ad62cacba9e33a16f32ea79ea2c28885496f32eb2aee7991e15d4742e54519a0d523a39839aca21cf515923a2d657ca39eac581dc5e9721da7aaee59817a718d12bc69cbb8c0ad632661d6553c302578d78579572e56b2e615eb28ae993172bba8a1e61f25956b28e266af8999975dccd0a79e61f276c614c8a9e37e3e58b5ac514b4aee28a5d4d796951c2bc5a58b2eeaf9eab38c79772be1595dc594b698157db335e31e36628ead9731c35ec6b05fa6650419a9991e3b55f04091d57ca394e15d0af77db314e266478d9af6366b99975dd9d17715b63c65c38d771851975dced24a2be56c9903f86632e2a45b0bf32e438770e6a384755f0f55dca76cc2cab984f96557cdb2cceb)
(k 8 14 0x11d15f2d25858166ca296d3160f918117a2156d32ac796229255d873ac66b6609b51c51c5bcaf97366c66d573ac9f0718af2aea2871ab247493018138d451814749351d6b0ab95e15eb38ab82e5d32665bc8715710a3165794ea7813a7c9721812bd675142de51cb9b0e31251c4faae18a539d61492ca5758714f2da266ce98b55c2143e58b29c214c5a8e8e9b60de27c524d98e999d24c888b299d28a19d24ccd5ac87066d9d754674f91333345ac3e45accd21cc513eab82b643b0e4b8b786684995e19b3348729eb5ace0a2ad610ea7862aae2dab39262d65ecb3ab617b25d6f69c2aec396f2f65645ac5b5572ce2cebda8a2d630eb697b2ce11ac099a1595ecaf51cf3))))
(br 163
(br 103
(k 9 17 0x2da2f65051d5a40a93147d842936759595d450513177226ae862c75a4a2ee5c428c4d88f5d4b69da5bc3b57b3345141627187194e3355d16f2babc8b495f1695ecba9452baa08aca4a5782ee66aea5b45b59d16162d752de5ecb4a822ea5a8668eb49418ab4a9e0972de759f60a7ad2334a2a821e253d790c5a9e1e2bc8de14f3c525056af22cc6296a57b1e0c53ac668b6a9e29e378a793d6c453d6b03599231459aba021cb72a4eb04d9d6609f60e3166668eb4945ec514aea9e1c63e4a711d0e3574668a795abc85394529eb58ae88e9e214666a4a5787185e8dd0b71c6ae8cd1795b54f0eb18b38c66d6b0479c6a788e96e2f25843054f3e4a7078a3a53c2a4788f333469464d4f3ad250bd9451532f67598215a488ae8bd2e44745eceb2a4fb24d8118b053b1616a67c2fc47b161f253ada6681dc2d48f14e66aee26c4941accd2bc29c2d45399a31e4389b15ea28bc96d14e8e82ba5c89b5e40a3136bc8de5f8929d219a16d66d2531416f66caf97b674c8865d9117b57d7929ceb55c0e35754f0f929c564b513d1410bd27c1222f6d4b3665cc9962ae8ba96a758539750e50d516e48aba2ea122b796a8982ea5e9d61d65ed5d1e2b689082d4429d617a7196117b35474aba8e85855d18b0b3316b69791a519f1d6b6ade0d55b57b29c5747996a19b2f6ce98b0b15e45a86756d2f6a09af5d4cd5242ea5b427cb69da2d4cd1720e50a3334a719b1612da13eae92236227d773b43942cc72aba5a8aead28983a453aee2c466cb797b16a0c89522d5751b35ed773ec3ec9f0c10b92d5793ad11)
(k 9 17 0x5ac575af2ee5ec65cbd9af3ac59cb30609776bc44c971871f67593e15e3a47d9670c123d9f071a3a1756146e95b2d27a82ba16eb4a3a5b42dcb165c6d89f14e75abe15d61cc985744f9d6bd9210c992e136608a98b12e46e84f827493192749530db126629d615d6c4659612d6bbb022ba0c928a374e9604af1810c989759c25cc55a433637567514f553c62cc08c0b0a2bcad87987d972b487999a26c0f33745ecabab63e4cd2d2b68275811692f45a56d0e9182ae856c79b026687ca9215d6147c86bd815a4af53c574b49af06d98235e59cf90b586f6bcaf17915eb484cab6c08ad9960f967c5e4cf8cead666c5ac3cd7962daf19f10e3664dab6ab8b684987c9b6578cd136c7a8a1822be2c2c58438f95ac31e1cdb356ce31813c45e4639692da584db08719a6ea3a0f95e466c9709916a598574b498116ad9ab60f166c9f03956121c55cdd62c56c61cb596662c6f18f0cd3743756b2dc3e42ccbd3161f2ab8af36d130c095356d852b65146ccb6aae54c2da2f5b30fb54d6963c5a42c4888494c51613ecbd0abb7a614b4b1ed9b0e2d2b78b698731e2f2ad93e16f2be5b46596216930aaf8b095f1815a463d6d61c3156f2f46943056d16d2de58858abe2be6382d5692ba5bd6127c09917ab68e921c5b4928a713eceaaecd87d81ddc366d7b0d9ab61b32c45e8e593ec38b485896d0c09665e8fb6cc54c9f63c72cb6ade5ec6f0575571575b5b329230ead8604645572343a4629626757b0a7af65b56f3cc5f45257b07daf66bc2aebdabe18557cad95917955c61cb4ac25b58f6ccb796e2da0e23a4428309251325e8b795f2bd9b15355cdb3acbf))
(br 167
(br 99
(k 9 16 0xcb9a70f554c13261abe28ab583a66db3654c970db1a72a66e8a2ad6c984e4f51c63cd770ad1573cc2e565304366186a48f536d5f65cb38a99b361c61c5a438ceb57cb3b362b632e67ad633633c21cb3aa618133cb3ad6c984f8f30b297a67aee4784b86d9531812ca60ace3ac61d5b0b72ce3cd7718133c6b0bb8db1fc374931c616b1bc6d8a494b30c3026196e2b64f8a499e2d6ab8798cf5dc8f18115361cbb95709759c6b6bc0b5182b897d2ee3225dd4555c55caf0e50c1192ae8ed0af374182bb8bbb2656c27caf9773ac36c559ba4e85795a272574126a9977274374af6158115d16a15e36c2151d15a1a91e4dd5141775151d2be60aca15a0872455d15f2ba4e8ae96a2e25f4b5a8aa49d228a18d5dccba9661c2d6428af8dd0c91ba6795ec086187593e2ca6797a1b35ec19ebdb360cf5156b30ea49f60da2741827982e4759e6d389f0db57ca9857879acabb8a49572ca494cf5742ae798eb14b0db25cf517730255ccf5a436c75a4217d604578f54e4c5)
(k 9 15 0x2962963b93908ead20fb634bb8cd4e487169066aee64d4b2724b85ad77514614ac8a5ae215e5dc4bad22d2b697a2d211e2bd3928a5b8a996b19b614af8db85e8af2be4687cb162c4b731a9c94513957cae96d2e22ba63d8914554d9715d0bcab257425d7124cb6b4e11a28a6e8cd17a15eaeaeec08bb8e50db3346246dcd8b661b6c984399236244d8f07d8db25da718b1bf336c9862b4e5387487499234eac87499363d7752c334b70bcad669cc78bca3a3625ad770cb92e6d83a58f2bc69cbbb1634e0da36c2151d15ebc8e964d4559457439425d451e228ac08bb99b5741c6a2b4a74869463d7b5e4cd8694bd96b5e5af1ac14ecd853b66312694d9aee177575452f663d8b066d71514515770768c699aa285dd456cd8f18f474b691e2d25943355d3155715d2de30a23a34ab6af65bc34ac2b0217b326336af879b1653abadb8b296f0dd2da3358119b0b764c66d6f57467cc5993515a70f117b484c086686691e5b474a8a34e66c62462abe16274aba2f630212aae9455e4b796ecb82f2d399b5745ac3a5715143156d55d49))
(k 8 12 0x4d9250ad18a5a8c58c52f2538af12516a29cb918b2f261829c92b168e8618eb09f1868e87591d2d45c4af86698f6542d461ad6b688e8b70a73342be65db30cd66ceb15f38d5d5245648e8b69d62d618aca94b14923c3acbbaf266aa62ba1e22d4af1361e22d5956fc495530a70e94959b0ed0a9494a991e08f3b4aeaee758788c098b4951d0b915d1ca7498b30d3d053aee0b52fc334a762c5ccbd9776fcc783345e4f929d9d03b8930ad2bcb50ad3b5af19d1752da5dced0ed0ed19abbaf20d2af27596a17738d6b0cd30c8f0c33a545)))))))
(br 175
(br 117
(br 163
(k 9 17 0x17932c32c5887b17f314a70c927c5b4c099d16d30228265b4a284b70a08f916d23a5747c865a825b82fea4a3a23a5788e9967f83746696e19a8385b98e17b19aa48cb3fc336cc6d8db8b6b1e32c578c085fd5d2827f8639f610ec387e10e198bc98116d31e6045a4af21dc316d36c2fc9f66cb316d09f604ba97b03797e32c19a3047b29c1965f8af27d830574b519633a3ec9f09f3b45b54160c15e4faf6639062da6057f16a5b42dc5b5971815fd9119b53cc71661b321ccb0b736c36c6585bb064f831cdd19a32c15766cc736ca70c086cd8113ebf85fcc2b36a798e578b697519b0c118e3359d18136c66cb32f46445a5812bc3242eacd98e5b414e4699a889fe33a63c32cab86619d574142ce957222b686d8b15e431d8566c674ae88eafe11d63c32d8133ac28668c70b732d6d6cc574ce8ceb0a5f4bf8608d2b3ab6b065fa661e732c336598e799629d8119b5bcab9690cd93e32d5d0ceaba2d2b697f0bd22232d75076b6669d810d9b025d58f2de2da61460414ebc97f2c55d111302cc865ad214eb78196bc95d2157566ccf1812da19ac798318f306575691b317916a3b4ad99e60d7530e5b8304cf16a3c46d8be8b4a3a6485c9ca10a26ccd15d1cb61c6d8264db13ecd96633233a66cbe9873062c55d0ae96d33a60b02508d38c0a9e2645a98a5fa2615d21c1ea5a98e0ab96a6393e09f31ca70bf96a5785e91d0e5604b685aaba2ba5899e0b33740f66158105e8f6b685b4cfb3a2da604fb27cc718118129e29e63aba0f617a1ecb1196b68192c0aba1f65e56d214cf2a433410e58aba17a63c10e50854996c08b6aae678358cb0c090a574cd27c33a6795e46833ab69522f60ed614b6b661f6c1b020a931d7507daea55cb519d19730232ebc9856cc1dab698160d5d2dce3)
(br 159
(k 8 16 0x2ee362c392f10e2f46090e3246682198e4bc5bb2e16e16e9794156c1826e8cd32e0b65b94e28237ec38b2b2e6d833a6bdb32dc628838b796e6d85bd5d2fc65c65d9b0c732e6d827d5d2bc41cbf1890639b6ce87f98a5390608765c65cc708729c574cb8a723a504b713e197604b69b6598c08a72ee33c639f6b98c29bf2da37eb98cf05ccb33124755d30e166b6b2ee180cd18a53aba7f8bf05e8314cd574ff31c1da538c917716d574c727c1412bae09af2ee11a5dd9d1ccb70c514e2fd8760c0cb88f33ca08cbabad9854b0663807108565c5b0fb1edb311e6798329c122ae93915208f5dcb6a8219e5389c95d2d4b738c66c2822fc8736c2e6ab93e17e1b65e8c10ba99d3fccd0ff314a70db16a27cc895e0b4b02c88a919a574b68b996a37660cad97327cc70b698d16d604a12225cc3042fce5085374102b684daba668af09b14e1acbd060aba2ba6e942ce8cb83349f36cb317334e2d4c52dd33)
(br 160
(k 8 15 0x5b431cff0b71831fe63aee0973346584b8b743c54c58cb733d8f0548c6a722ee788d4abace86358f18f374b72bc33c14a33d7730ece8a709c8cd674b196e3065b4c72f43c46958733216f2dc33ac394e33c5ecc7306aea9202feb198e18e4385a55b25d2f6cc334c38ad9963742cccd1c629db35dcb196d29e5b8b19b62f20ad96236c5bb66599633fd650bb99a32c678335331665b8db042a662a46695b31d730c30b99726d85bcdb14e2c65b8b30db30cbd0bd3145245085759d1425482dc851522ca50a726e8b48548c316d2dd830e1ae6152ce8f399f5d467d3929c67d5b1632e659416a628a95b56f32d07)
(k 9 15 0x1811215951d0bd1213748eb0a302ce85f4c0b823c4704cd0b760c8999a54c3c4c367460430d9d3942d4c09d2c38be867a3a1e22d56d0e96045f4e5042b3a1632da5ba2266af21862fec382c44f9c630d570b122630c4f8db29cbc99e628c396630c61d8943cce96e31c33cc49a9594624cb65cdb33630cc497329c334c48d796ec18d99730c3302cb87281c4a75fcb30c48d7962cb8c758c60466b06d88cb8538c36ccbd8d2b06ce9fe2fe2c6cb98916361c18e598bf9865cd9b0c32f6ce8668c393e3245fcc319d2dd8341d5d0729c75ecae84bcc35bc3747294e2f660cc70b196e366538c761cfb52432e56c97066b025ecc695d2dc66ca70c72f633cc315d1812f26259731e61cd383759716569cc392e1b632e618a499e63ac60c765c5b463965604c396931a5755315d0b519e30d812ba728cd15d2c65496931cbb8bd8bdaf2538b198d2ba5b9c618930c5f8574af3da508e915e69d810c0b2e302bbbc62da17a1b6ae8c3604c6862ad2e38bb9961815b4b49ea638658c31b63142fe6ed813fca71a915d0ddabac09791815b5972ee142c38d698963cb74cd4f0644ed1f6ba99d0a72eeb08538c0a0e5dd79066af2b28c78599331f6c885d4ed31abf8beae637e336998fb6755917f0c6afeac9970c1ab25dd9d1775e55d0cd065b9a33c32cc51075e4ed199594186136334528c515276aea20ebcb3aad8998d3ac63122c63ed7d0ed17d335794447a82b23b59b38c7a9536346358f53d39))))
(br 113
(br 103
(k 9 14 0x3025954f0c35d429c5c9772da29661858c5dd59244af1590a930c2bc588c09521525ca9e16e8e98eae8604ce95d2c60a1634aea9e63a720bcaae58d4b0d993f474b1913296c7865c578976954714752cabb1e08e992a5acab48316a5aae51ca785655732c4741aac2989245495749c96a2b255c161604a518114b0c7604bd98d2d252b0a1daae96553c2d22bac097551c5ec2455d52419d29c5b0a916a25ccb04ba9e478c352d133945dcb585dd5d0c795ec68a4adaa78a0861492a8e2d2bc82bd5d4fd810b489753c5a4b697551d8f4740af53d8116d2b2a498619d31a5b55955cf114917a2846745249f9575b45b59918f594564b295716b4fd8d12533a51c76aba428ae853897174bb8b68b6a92ab8aea8e6a824a428a716a3b45b23c282ba8bbaca18113e639775b453c5b4a7b424fc5b4a793e14f31cb90c92ae445771ec664c89752f224ac08b2b3a09f604bb8b5b32b695a5488897718149457457577674604ab8aea7e67c5e46ab32b6815e59a7e52d8d13f5d46345dcc6aae1994fcc098d5b48f464cd)
(k 9 15 0x60414abeb4a1bac68d29693d42455d15d04f9eab496a181294618873944e4634b493e0b55a4f515e2ba15d2f4e51811675a53930c710c4861afa19b5b49f1bab48b299a2fa9c86184b93eae952058cfb65c295af2ceb48bd92e0a5394508b49526e8d98d9a7260577169272ad96e302cfb3e4699a302394970cd55c25d690910dd3355d0dd2a41c4f10b492e55cb50d29813d410e54b3e14a052b42b690e152cf99a16a8e83755d02a4f5694aead22d2294ad8e519ac0a9e6386d8668dd1666395ea3836cb923a2da0cd1b63d9ea1ea36d9f23a5dcc70c72bc4740e260caf23a1835dc60caf3d4c71830bd9bb5dc5dd8331c5758b0ad2bccd27c0ae9a25793e1726a85aaee3165ac2d6b496d2a4634b696a7a818f2d2d9b4a574b50a498f2d4579768e96e9f83353f29e55c5249f85e4a0aee3b87a98116953d672bc3c45dcaf0af3348719b30615e3629face19aab93e09f96aba85aad229e9c86054f1727296e0cd2445f5391415d419aa785dcaf52d8d0f90cd374bbb3e2ea29e9c96a2965dd570f50b58ed334c0ada4753f29c16a2cea7ad20a94fca0aea023da510e528b753c524c339452c9f8bba8253ccd163175604c68ba8674cd5057718153c302a7afa9c98e9782d4604ab94944c3165e45e55d5dc5656718e578ae9492d22ce2babb95e17932c64b02a793e1772bc18ca710e08d6841573b48d0a9445771772cead93e6684b831aacace12eab95e2ec196528b93946681da6692e2ec5987f09723c1ba4b95e12e4f89faae548374af0b4a9e58ca931cdb0e50aea9658463b0a37425c6e8b385092e1ca6e8b1966a58b4a721ca166c28971baa4b020910972fa72981192c29695945a55730d0f))
(br 125
(k 9 18 0x1824f87fae61828f98e2ec18611f30cc129c57851c60539304b70614b296d2a42a430d7b2caae85983da8e594a58c3304186ce861b02595393fc2954b1492741fd812726188b1360fe47c8309b0f6272528af4cc1864e4a554d4f14f28e0a5604a92428e98e6e8b184e4ff0a0ae62e4c72cc58cbb0b954c60429663a3e6185742cd3929e1528e97314f54c1c45953930cc7374cf05b98e474d51332721734fc678489472cc618678c30d099e4fd812ca5cd3931c3fc5f81fe21cb315d4cd3f31c6196a1762bc61815e6484d97ac093919e2a64f88f89cb026187f8cf27e1fe9caca133136162599fe1064f8cf0b198352c1fc6047153cc3574c7304e902a66390ea782e5632dc2dd5908f8504b75cc47ca4966688a583d83d8831fd630ba90a9982e6a096528e42939165524b331c524b28bd2ecff07f8b196e17663a922c6b2860d4b29215d52463ac62965058b47c30a5845255d2ca5a49c9fec085e94918109e14b614c70c75751f53c5255930ce5)
(br 127
(br 114
(k 9 17 0xb299e2ca6254926613f13f2dccf5ccc18ad85dcbd4cc8f8bb9332cac198e4d8998a50b130ea381fc5ad810aa334ae96218d2146693929410a529361365249931c292c397a2ca56c9995916b4fc292594ad98e18e8fa825b862ccd352b9aba2baba9692ca29c15d2f6b9b5262c21563504ac8ce82dd0f2f632e3f8c7575490cd17a444c099d0acb3a5955d4e42ba458cd51ccf2cc31c5885993f2662baa5863a925e8a4b1e2b63064ccaea7e30e5e54b185525110a4ac68f88fa821662262cccf306335652ec29451cb315d3046789998e2924b8a094e2e612e2cc2cd3366c53c4ccb30b3525891735042e65c8bd29c7f0971723025689f94eb2817e4389731229d5d28223eba853afa21e2445385cad2b29526d8c386798314eae94f06eafa5a4ad8a595b674aea720c18c097a58cbcb0aa58c2a8230e53ca0ab6b28604dd03a47f3745b8599af31c3123d8d48e267aba181484bdab6352b282cc43cbd29c1c42f4e91324b85998e0a9694b7615490a709125c6044d98e35260460d5b2c6b28d084b83f94ec28ae96e18970d7d1812fa176ae98e2b6b2a9218eb48c696f0bb0b562d5d2d25d54147cc3)
(br 118
(k 8 14 0x2720f530699aee504679731332dc9b0bb9ea51c47c2dccd50408b47cf10ae8a0aea8fa8e14723c5ec2dd41214bb99a23e6388f95d28e5ccb50bb9e210a5a8a908f3345b45bb1e34e5ed814fccf05a99e9c9661774fc6249f8678cd4e4bd0b750427ebb9892727a9760fe484a78c70f12423345a8aca9633614ea5aba468b1b1218e33aaeaee2b63124699b06395d60d7715b2cd390b30fe2ec52cb1853ae61725996a1662ea5296331d4132c1d22cc6e8acb3a5e8ad9ea23e1365aa3e6383351f29c47c771671a747c9cb0234e5089c9ea14e65a962c257461d810678dd604ada7218947c7a98ea78a78a11ea99833cb5196196668a1504c3)
(br 116
(k 8 13 0x4fc2664d8bd166638b298632c1721865988731c2e4bb06298e5881ba6595e1962c641a9e4446153f1ba998628b92cc5dcb131c9d1650999365cc264b331c2f4c317732cb557418653c5dc61acaa5861565099a9eacb1a13617630e33c951726396730cc1a96ae85d85757318c6145cd5d4cd3f13309b0bd2cc65abaa39822ee56c4cc6599214732c32d492cc5f8c314b15d51ca494127e6d88e99d051d8129259aba6344fca0ae6185524c333cf106796630c30cc38acaba4ccbd030cad332ba8d79073826b58d1ad5f4186c69a533a1b62ec67aea5f4bd60460458d7718e6584ccdb17631a678b39965f58f05d8c72b65985996a18eb18638d28b556cc359539)
(k 9 15 0x4e4b296d2a40b7166c08cb1895b4a957430c53ccb27453c2cca923a5b453c4cca96042cd492cc61af6d48b19332f6c0859996186a7828ec0966282b19332a453c65adaae82859d2ba0a1166beb02142b28ce8beb0254a72638c68638b0a725ad812da15b14e599834fc2f6604b32d2166b6a8e53c2fc2842847b36c6286055d2da59a662ba30e4e459d5d6049985091f53cb69862d230c99813663b0232d4729e8e982186186c68d893f2725985044599e2ca61af61b632ca78a4986878574b198320c14e344a5199504214cf08557422cb72725985089d30cc7061942694a09390af5753333430c2d24e86049f9492cca918d4e4c70a78b9b3618e6198918527eb2a422fa0c54cc5d8c327453ca3952b48998284c730d390839863025d44856d31a27e99b36594cd36cf50a49362d250417a99a7e524bb13f28e524469660a741cad8c11492ccb4996296296ce94930c32c10eb18bb95e282538a09492ec4d8c62da51c5dd7333a9f8baa3e32d5d2b216d47c634ba97b5cc5cccb0af58d41030ad99896c55d33a5b549058b3a2f5392cc19a20eaea922f4658aeb0233aa59866785e8af0b32d24e8b49333042d25e8b99822d2304b319e3f82cd4712e1666149f94e14f65d891ec5a4a794b14b524c309715a5b4668a550452cc48c4aba0999734fd8916951d6d14f296618b68ad504a936cf1))))
(br 131
(k 8 13 0xc090e26cd999a362375815745b4ae99a18232d572d23367886796a898b799f60c18e2ed853545a9ea34a6e8538c097d3d45b4dd334ae85a9d20acb3a6196d0c30b59593549b57433aae8c295d16d294c333cf152411f17533aae9da17a78ada1632d4548b1aba5c83a55d05b4b9aea7696a0c56a4b684fb1a58c5d4c33c431e788dd5a51323aa085b87a8c599a16f14e66ae66da7e0cb5642ba678db3a4674bb878ac62ee5cc564cb2c6768dd334374c08bd0678db2f4658639d2ac9862ca2c630cc70639722f58d1532a413e6385b96a658638549b61b65b8604ed175564c333430cdd3d539)
(k 9 20 0x2e67699a5a41dac087283959734ec08634cb9823f8cb95e4d84b825cbc9ca5a85aad216a1423a58d2d260996a785ecae9ca2ba5aa9209b3b4166489ca2ba3b4cd0ba9da1ca6596a33a3e56951c1661665dd1327c1772dccd2b244ca79ca0bca26226ae89c9135dc9f29e7485b8b1a9e6e84849c9ba35452444c292b194129e4b8de29e528a5ace163524b714956456557394c303b56d13f5dc9b09c9da2e69f94113f18e0ed4e4b9aee3025fcc79a718ea59495645cc29d5907699a5bb160bb8b99da3753f334a0ada59847c272d99361da598c95dd530a58a499a29263d412cd63157157564634a50c6aae788529ba29634e58d1f2ae7682ba769695046eada618a5859443a962ca2baa492e3162cca7394604604ae97a768c7aa61daa0a2667a1e2c612e29c669130624a525d630c50c083a5855259714e618b498554c2b24e4f50ad152444658b914ab48aeada634d29ad5a4609a10c5362c28e96053331c58c59c604609d2998334c6b2e31ccf2bc09733d5322630c9997e057b2e44c6399e30c9996ea789994906696565c33c61866b2ea48c705988f61c63aa655c19e16565c659864b8c752d630b2b0e30ea48a492e187334a495d2d25b95714954d130c696959c5b863a9630aa4ab20af0cb1b31fcc316530289b2e1ac3340a165cd392e12e438cf93e1d2638b760459c575972bc12ec08c732d3353d0f0a70aeb66a09591690ba99a2a54117f2ae5a453ab26186695952431c668f554c18e18e72a963341ca10e60b66ae9812d23025a55353c684b795d5cd1f0669335b44cc27c9995eac8574b4b36a7859833aae90a5f85a4cf23c3345f92e19e4f86794e1ba5786696e89a8e19a1aad98538b718e64466a6614e4ccaf05b8c719e66878966b6832eb684fb02998358c70c729c788af5ccf54fcdb))))))
(br 98
(br 117
(br 156
(k 8 14 0x65cb095b334c70caae65dcb717336c0f53cc66cdb0971e654d7731c578bf53c584b48c2aee5e8cd53cce9651655741bf574b0b2a32ec78ce876ababbae61734fcaeade6785fc9317e13f5cc5f96e2c65bc17ebf876adea99b615b2fcc341c6cc5dd7319719760c44c6cccf30616eb9aeead85b97758463cb78c092e067b024994e1852f57754c36cbba9e87832a5943b58125c6543b59743c654bf56c56c12e5955b50432ced5dc32aad9655bc594bc85e87699e19ed78b756c5fac62ca1da638b2b2ea997d031d631636057d53d2f)
(br 159
(k 9 17 0xb715e3cc5a5831210f35ecb2ae60dd2bcb998266c7f84e9b616ebba661813043045faae799730f31b32eeb9aca2b23682bcd293a595830db0db3cc5b8cd8cb9952eeb999e48aba2da0b72bc3cccf0ee15e33c9357433cb7ad25a85a5331775cc4cd831811735b453d69181594c1055cf366c182b2ae616ec1aba2780ae982274dd61c60d0f06e8b68b1575832eeb996e23c518979472fc2dc6094e13366cd9866d615ccdb1cc28c5a4ff03b93221d5d2ca21e574b29264bc2fcf316516961433ab4b025242bd750ff0bf51cbbaba648ab90705b4992fc5190e23c5384cd7f13355ca785faca2cab988331cdb008e2fd5d66cf315b16532eae95715d5dd7333ca90af060caf575690f30bf2e6ae99e1733cc499775b4598a73c426661d6d18153cb28b99572ee2e6b2aba1da332ab94116d524ac8c18cd8f336660d7f2ee306b9aba16e22c304a72e6505656746545fd5d0b2abab98bb850b1e332ab8adacab68c18c39b359460d7308d1835956d6052508f10e2c46d8a09331e61e6b9879aca08f2d4b12dc28e5894e1463367999e2ca32a60c6ccccacab98998f31fe2dc2cac3a5e33c471971835ccbd906638cd8abadabbaea0d997b5d5490d9aea16a29da5594366ca85bb1e484bbae61472deca8a3b0e32acd9775743cc29d492ca19b106799265cd81584cd)
(br 160
(k 8 14 0x2da2922da6cd473343fd730cd0a396a67aa60b763c1f225c669965a866a9219ab9ac620e5dc6795318f4bc5b5472a4334b7aca1651775d5630ba965334ada1e2f25d56f28ecc8f691d0c7ab661cbb8bda8ece86151d2ea67428e579736549d0bb99625e2ea4397ab68b699d13a4882a4bd08e99d2a4cb2cad2825c5bd7332c63cb9947474b296ab4831c5958756c5956306857b3fc56cb51fea48cb5fc326bd99e19d5ecaf51c32c2e6659653fd770cf1a92e65b4b19771967f9655bc5fc30e7fae6594b78b995e838a48a48db61d0f57461c28eba8a752451cae99d17a5dc51cbbb1e5cccf1071fe53c9794710716d51cb10b119e2ea5e83fd735757732cf1)
(br 164
(k 9 15 0xdf9e654c6945e8cd8cdb12ae85859b3342da66835e5ab2a35e5cd795d45cc2d5b3186336c4abaab99e0c712e4cc624bfb0ead85187d93330661d7f16516514660d8765c2cac3b1eb182443749d19a5b8625871873745892e0fb60cc38c2ae630ecd8cd8cd5eca718f07997357499b36cbade1a55b4c38bd9870c730e13a53b36ae8be9873c45f4b299aa79fe1932a656c674d2ade59521061b3a242b099a16a20c19a5b8c761c26c5b4b11b9162ca9870b696a6392e3ed750972ae17ebe9873c52f15316f5e46dd950b753c2b6ca8b1af21fea78a794ecb8c498f0a72daca85a8c31b6beaae15730c2dcff0c336c5d466aa629d871872ae1890972c59733629c5d421d8961cff5750f15d2f62f6c08979e22b64bd756ccce8bf19e564ab96f067abab685ecff19eba86cc5756d1992d4acafe1536cccbaea55c2cc5759319abd98e16a2ba66ac2cd83ccbf8d997f64c3fc5fb06ae8be95d55cb78ad825d7909757431cfb6cd756bc33c7992f07b25e6386d88999e14f36c28c5a99e3d8d79e612f5d47d96e248ba8b50a9574798e22420692748e88ea42ae8b526432ca78ae96ab0b4a2ea574a7829cf30b52646d97e19a574a796f2dc5845857518e978b68748d6aea6755d183584ff61d47)
(k 9 16 0x10e2fc0cf1b4a90c0b4a90816ec0982668f10b7b7e6945f4374b69a56249292e2fa6384cd7d5dc5e49289798f5b5575a4335610c2b4a5b45b5695645f4668d2a421815f56959469c624ff0ff5dd5d53c242d28ba99a07f9962dc5f865925335b36045bc18e4b8af196bf8bf97e32a584b50af08b41c4bcb51fe16a678bf5e432e998b561c694cd98f0b08c16947aafa2c2caa9e0c719e548970cf5bc4885b9267dad20c097b66d852d216913a4bb3a0c719ed9aea33a2ea7683b5853042f290a3a33a29eb493a2d45dcf16942ea5a8c09822ee78afa242664cd56432ed49592ee1b36bc2fed9b36658c19b30cb5dc32d9b2bc09d6a4ca9595fcbb8bfad2e0818e89b3656432d7769466cbbaf633631ca785897b0b311d324bd1967f85a5931c354cbd99e2fc53ccd8cdaf65787f8cf1f66fc226678af0933fd9b1692fc25c24ccf05992e638af0a115e5fb5ed98638499fec3b021870b55fcbf19b33c2bd972f6ababa19e5d45b84b85d42a5a515d5bcb4b3acd996054c99ad25759d2a47897a19ebc9251f6574c3863839b4a5098218e3742a66d942336679521525e8589e224a53c998978cf18e494a13342a657425d4f2decd98310665b022d231ca7866a5e7a80cd16a60b323e41b6cd9875745e97e09309728d9b33d575b547)))))
(br 109
(br 102
(k 9 19 0x43c594609fe31e55ccf52c29eb08b5aba33a58429d735953f0ae96b2aece87f90f13f19e63aea0c716e40ac2a484fd752d6594b0a821795642265659d5744956b1492ae31d752c253c574ac982a38c39fe43c1467ca8eb59672c6336ae8a3ab228e28e7c86e986ab9650c0a8e41c8797354c342c09932baa78a78c99fe43d3314718763cb586056114e495651612d6b9a7e32a6742c2a38c75d45d5871492cad2a82b6858cc0a9229eb08baab229e3fc2e651a3e31d5d46429e31e29d4b33c838b193330e2baa78c3a96504ff1650c7524b98a5aa6063aeab6a8255c5b4ae97d53d1f0a7a7229ea581a2ba9f2a482dcf95050f16d1751735b4b0ad62fe10eb99575742daa7ab211e1524389729e4942cca70875cd654fdb316509facacc849464d4f594a39536045957d14f2cabc89f9655d418eba8972f227eb2833d752f20f95d56d17532614e9faca2dac086e1653fc2ea7ca1e4fc5accf5bc90a922ea32cb694f175595410518c137453d3f16352c3fca79531828f85187716e12228ccf0cf31cf357597)
(k 9 15 0x4e4898ae9653fcdd14f47c10e6185a57d2ca5754f1fea5812e8996743c538a5aae21e5b8bf1410bf58d0706ea3a2967aa7e2922425a453a967f97617653c4954b14f03d9723028ea7e41c1732826585196953cff3755d11304ca927f840ad24b84b93f0f55a575029c41a9e9f89f0a133c3fc971330fa25d692443d43db1251c66ca393e17eab9534cc53d2512550444c3fd6d14727e27ea489faca7a8a594158d750679130cf2e54f1471734cc65832d6523e5cc7d0dd29c1ec4f907264ff574a907695d2a44e85754f2fe59d1314f244302a79732ce528839ea1723d53f4e42fe54cb99631532cac38438a49473fd6b16b2d212eb296d53cf516116d3d4ed484c709c9da3020f96056d063afa9c86396d5a4a52ca10633c3022d88331c5b831cf35955d08faba30a6b5812fa5a45756d2ca48831c31cb953c59487a96b1853cab94720e47c5baba17d0c29dad2a9e5b4a55640cb5745ad5751ca796917d4e5130a39894cc17d1ed4f5a464d611690a15b53f2b21814fc3163da8e47c65aba2d23025cd5d52c2ba9f9472964f9653fc51c33d4b059d8130a32d692e629ebe8284a95b455c4fc25d5731cb9aba998d1474c1))
(br 121
(k 9 17 0x5a428e88853c6d3d4a482daaeb69a254833c1ecaf1c427c8707fa8e4fcb30172c0ab67f8d50d54fcab93a126292578a10499aa3b4870ed6042fd571812754f0ab949344a9574354a786054f33d3907fa7e53c2667f8bf04fd81254b75a427e51d8129eb0851cb30bf2a56d14f4e423ebd8af51c51d332967f851cff5b4189604bf0552dcb6a9eae8574ff0cd9572e62aea5aba1472a45cd5d5b4cf272768678c707fa7e302a3863a9eae91f19d2f229ed297d55c22c57455d4b31c2ba63b4aac85f457a9e9c8254c70c715d53cac916b29d22e609f2bc8988fa9eae84fd732b22baaba3a2d25656514f28eb68a7a726a834ab697e33c1a4528aba966384696e27e14e8f84fc67a3aababa6898215d15d27eb9952222a59570b714905b936ab83fd3f14f27e33d5711d29ea4aba499111472fa5d51f031c5badaba9ea688b9a720c707f8bbae65653f28e578ac9135242bd5717e47d5d14f4e4e92d42f6b69590ff524ab87a8b6a929f8a4a3e13e28e2ee9f96e14b3fc5cd2f07aaee9f8978ff524ab98eba85f8c70bf09f2cd3f0498bf98e7fae618e17e9faae16e2fd1f574604b08458a4af655d650cc9a55ec6059f0cf55c99ada29e9c85ecb316e2ae28d3f10e1fe57860a3e16155c9c99e2665faba6e80ee0a323d472cc439fe1221662443ca7e2ba4fca78ae93e608ab94a5b8b09592ba5b428ebb8a09fe598504548913fc10e418a34bc4787a93ead8b695d53c5b4a794a16153d5731c4fc574ad8b08aeadaa09595cca98aea9e51cab85dcba8d2b023b8b352ccf3b4cd17b0d114a2ba564cd1470b555d6d2fc08751c24541334a482baa397e524d13fc2cca70ff30c3045746a8cd2ccaf15728e177574ac9470a152c29d493fc6185bd4729255d6d0a4b4a5a4ab8624a3a9247c2bd5757455cae91f3b54f15d1412f20ee47d5d2b2bb8bbada13e2eeba8a4adaab85f94b51ccd33cf1)
(br 125
(k 7 17 0x1590a59feb995308f96ab188f986678bb0b195333c2a667a9e6384ccaf0a388fa8eb4965282524a9167182ae8a084086916eae93a7f8b49212ba1fe2caae8cf58ca9a9e2a69c98e30c5b452d1d2ecdd0c33542449c8172a38ab11f29253c5e9fe2a64f85984fa7e1492cccf2442bd39574c709728e15e33c3065793e14b3fd6531cc115d14729229215627caf5742a64fab2639392d4e9)
(br 127
(k 9 17 0xb697e1492fc4dafe292468a386192eb485f8a3ad2578ae947030c975fd492cc52c27eae96d5a4a0853a925d8499730b192e30cb5828d6b2e653a9233630cbbab218930c51a9e2ba16a5747115b326ce8b68b6ad2928aeaea1635d4ae99aa088f85a84f15e1fc9296628d47065aee30c5e4b79772eac4a9667804916e5a4810b3292196b9829b021965247d0cb21c99574c70c713f4cca094f01ec55b1217a33c518cb1c44c8fa21eb6aba2d229c31c99604a914b13227eb69652d209931c28ccb27e03b8a71a4c098ea5aba1690bf2d2c0a8e2baa7a66608c080c36059d524a7ada5044cc468c118624c31ccb146ae8638a315d0a752581102b0852ca718653ca0830463b3aaeaca669ba19a5d434a6056d161614bea9e06e8c760c23e604c7624604bb11f33c18931cc132c334b9867b02bba96ae85dc6185399619a67832ca7b4a63a96ac8a7999177564c4867b0a0a356467aea0cd5b467b020f11525e860c33d8924d81574302c498f17ab0a7e1ea2da574c18a347c1565989f0a5946788cd0b32d42ccc732c11f66cb322667a8e19a0a596a19e52ccd5d4788d3abab987896d0cd574352ae96d2d4122ae8cd31d1f05996a19e2ccf132d413b429653c1325189f1c425c5190e638bb0c709751c5d9662822b2cc985047c9315e6380fa5598eb2aba32cb5025cbb17e0d223a0a62fe248d21e4495812ac1a4a308320e1ed9730a624525a5302244438ee28c990419661ec4b97214641c3d897172244c093e63aba4e8be82c65cc7d33c5d8c35742f6aea8218618667ab217728e6055d2b2659e208f96a4fc99aba08f84fb0263aba0c716aae94b32d470266c098eaea9e18e695590c70c72d565304e9)
(k 8 13 0x5199aa38a396a7680a929660b0276a9e1825d424460aba7484b865cab9862c258d75163574ed3345dca0a2623e57478863ced093136b59774fc334c4a92b699e22614f16a304ab5dc44ccf3a433c33cb699a53c19a679866e89785b4bb99a1391f51333c594a79aa19e6e98e878748dd10f2de63c2fe6193e1d23753908755c748dd19a9997ea993f09c8ab13e5dc619d23b456cf1504a38788a3ad257428eaea820438fe14625c9f09f04faee899e22c25aa8e16a2daaea822ee27d393b454ca39ba65828c2d5130b515d17358ca9504ed1d22da2dea09e22c62c6748b18f15743c55914137454c32d633b53933d07))))))
(br 140
(br 162
(br 127
(k 9 14 0x17714e4287bafe59c59c2cec696a2a42d55d17931a60a3e08531c60860860aba2a51f67433cada920911766882647b1a22e64f95d18660833659ace53ca59633345ad3f0d118e2d66694164cdb042a3e1a210a4bb3a05fad6ce96328c146146b990a2ee4b9662c653cb996b2d24e8ae8604bf2756729eb48beaba60cb985995d15d6757709d15d2a5410a92ee5ccc38b4a9e2eeaeace1322fa53cb38f2618a785756767453c2a5412b56531c5ac32c345672922ceb98b3ada0a911aae9495ad9d0c31671aca48b39a218650468a3e1863445196656859d9b177574468aea824299a0c0aba56cb58bbae659859aca0ceaee428368db0a72cd6516b1622d6468b5aca578b2986b38578c19622dacd8a7b1e34e5fcc394f59457468aee2ca61a3e609ba29e60cbb87daca4299d15e1421423e8af5f4136be857aba146ce93a648ae96a16531ea795b2e66786097f29e6585e55b29215b2cd5d19353c166b98cb17552563334166b183347d166b982ee59932ad94f374eb)
(br 143
(k 8 12 0x1630b35cc5cc5996316360cdd2dc3345286eaee1bab4aa630e6ccb49730a529cb3574b90c73d431eb996e2f257b2631659c1bab3b361baa58b3ad2618304302a78c359d690cf94f29c29ca5182c9aa66d8a797333c0b70b716730d6960c30d5304b94a2c66aaee729f6166244b48c09ba15a6340da4d85bb16ae8dd06eaba25c67986608c095d0a53dcc99b63266a8354c117d28e5dcdd2bc2944d864c9b15e6a84b9772dc354bf0d1304618166ae9a2648cf2d4f3)
(br 123
(k 9 15 0x2ae2ae4d9262ee1575e4c1166428bb9576742cd4902bd670c797f2da4f98258da10a7ada0fa5783e9722d618f59cb32a615eb1857ae6669f21a20da296604ad3056936c2e454d570cf166a48a78d10b73042b4db0ae9366797e33c598b90b317e33d9d0cf5d4568ab973304cd24c19a478bc94a2cc5fcb932c156334674a532c5b8b999ebb9ca1622ae63c3456d2945b4bf0c927c574b907d11a574af09f18f13e5dcb3334e31770c7aeeb184f85099e1f63825097917933419e608c919aceafea987997917917ea98575730a12d46699eab8798cf0db63cbb8679772fe66cc3850b1ea9a9e758674a516e2ae63cd78d985f9363ad7f19e1eabb8bf9472ae57833d7f5cc2d65f8aea8e16ebb8b999ec58d631616e38855ca51922c44eb3a0cd1922495e18e4c83f8a39732ee58cb59652bc62d4f2147d0528fe153342654d490aa786697e0b738cb18429e61652144c8fa28e2d6bb9733363595eb3851caf06d95eb38b999e0af59cbf2ccdd)
(k 9 16 0xc58ae8fa5e412e12ea98c797e33ab9af211a33a3e8664ac982508b9af2ae9d63743443541f59d04b96ab68bb959335790d79775655d0e518d3356b38c3245082a666ceb284b48c096559cdb1f61f6bb859cdb1822d26a8a49a2798478479d61ca1b4eb15e60af2302568d50af374604b28af0fa15a479e61932b42dc479826d8518609e6c58334ae8db3046a9421533acfb33d4f0cd1621c6728528af37406a95d5e5570a92ae6e982604f30af1ca6d82cce309f0dd2bc72b020fb604a10509c66585a53316736ca79ea2da35ebbaae6386e96d1b619a19a394c5b3a1ca388cb0db2b432c6d982c08718aeb3a508b49810f35746756b2bc3045a8af0cd2da5ac6755d38d5733d47063b360a716666a922845a4af16b31eb983556b29e31cf505a85f99a31d47157066b022f6b4a8e578cf87a8bf62d8318b0bf302a396714e2bc35e5d862d6d2d4b75ac1ea55c5789f19d33c975dce30e317733cfb0ac98e0bab5e19d5757360cb70ceae6bb86758f0e35dccf3ad3f))))
(br 114
(k 9 15 0x1472c618d1412f4ae8b996eb18aea8e7b85e94713f2dce30c3a965048f8c7a7e31663d4736c51c5dc5dd755045d5491470a0aee979c627e296bb8678bf51c2eea38bb96e2ba2cccf3dd590a391e33c29c29cb74fc8f9b66685251f1414bcc304b96e12e574bd11f1932c65b967316b285e849b1a2c62c6c69332dc564a49560c12ac5baba668a38b49814bca515916363d8d34ab08b7a922c614a635932a6c0817e569725f5690b391f17e6186197254d5d0c68c72e56536c19a6d99e2661725f8a98a531c17d604b2ad2619f6a7855cc70bf98136c978ab96f0db6045f5690db574bf51c524c69650b08cd5d4b594f14f5952f05ab165dca48bbab22ba1666058b584316aeaf22c2a585a8c9abab796951ccf44c3dc2de54d7318f58ca78a7acaa082656f1b618e2dd4f19ea486755318633d57056583183524ab8c1ae65b8b98c19412dcc717333c30e5baee9f82922925fb2aad8a498158467557061b3a655532ca0ba9652cd63292a08b09692ca3ed4f4bceb)
(br 102
(br 174
(k 8 12 0x1820b747cbb8bb841a8e5785b97e18151ca9a9e6e8584dd33c33c33c6d8cb18619e524c69661162cc1964596223e448a928c1860f66493a2a4c7374ff036a8e29619e53d1f08f9225cc2cca32669f86798e6d89f83459d2f4598638a599e8f8a5863a7eb982d4b332cff3b42966784f85784bafe6384f97eb68db604abaf22fea48af1af15ebb83d8a32ae5dd8b0af2eebd99ea382fcc5a8e5ac17ec599e296bba7e71854c5dcce8b79b6a09ee29ea482d4b333a33a2cd4929e7f867aae1fe2dc4d8cf17e1771733fc67b3a16e16e4f85b98ec18fa33636ca10cdae65dcb34fceb)
(k 9 15 0x2d63dc718eb5ec44d572d69f91f2e661c5ec9face58c38c1ba5f8c751c7b82fccd89351ccf55c55c1b67f89785997e718f75ad4914754d6d03ad3f2e6ad833d470e328e5f8f755c2fd535c43fc734b9ae2675410eb0584e328ccaa8e0ad1613fcdd0f91bace8e319d3ad490db1330f736d5314f3e4dd2f21eec38e30dd4cc33a56ccf3b54715b2ae584b594f4fc30e8f8c3ac223e5856b13f30e1fe3427b8e35ad9d5256d13f0ff1c6ad863dad53c36c316b89c653d590e31b6a5875811aa394b6b4e3585256043dc584eb1b61ba38c3fc326c7a9e6d98352c3ac5dca78679eea5ab20933aca58a599e4cd571932da31e5b4ff1613ac33c6d863d613fd71031e5faaeb69c61fe0e33b4cf1d61aa11f33a5396766cdb0e3345594fc5e463d6302cd6363cce97323eb68b1a9631e1c63dc224db2f41f2478b332c18e6d8f725e2e2316d79feb982f4ed1f28fac2a0b1a1fe0f91713b5611c65ad3f16159cb18a58c194b3fc8fab60913443fd77066cc75c4345774fd5913f0aca9667aae1b61934ccf725e3ad531772961b652c75ae65ac3acc785b8558b763c63cdb3dcb98599771af2e6759feb18b6a3e07cada7b8bf9d65dc3dcc719ea9a820f90b74fcdb1fe0c73dccf16b2b633cab84ba7e718979411832ae61cb787b92f54d9d18715b4bcb30b198e2dc5a8a092e25e55cc30b32b655ca9b0ed79d61223dd1f52575))
(br 174
(k 9 15 0x2d2a78639691652f4ff07f8b952c27d4714f54cc114f050a9e54ca3982167067942a79473048f9690c12ccb90b99493fc1fe33d111736742e4618cf55c2e51f304226173674ff2142cc910ad8cf52456c67ae63e98e1fe0539fea583e8b151d110b319ea4851d1355c62c5c85caee5651f2d4d13cc1d311f3cc6795e26d4f14b29e30238b024c952bd8265416340b3604a7952b482fc59af6428b796328253c6054728c21428d771f59d19d2eeb68675772cac08c0932bbb52408f628cc91772dc66c1f5772646f4265a95046a459d81292c493a638c098318118eb3977336bd8c0946302b48519816a5471a91d3136c0a9e4fcc13fc23e163524a783ea9659cc73fcc337429e30c15229e2a5813742a59d0dd5cc2826e9967f98e2ae1772da548b931ccf062d1333c55cc30cf47c1662e4cf31c1669f82ee67a8e31619eb6a828f9fe5a9da0b327e33c52419ecd8c5972ab96aac825c678dd16aa3a2616a619c63062c617f58cc91835bcff2ae18154cbba66182302648fb0549922d54919b5e54f05fafe1665dc2cd5b19d5fcff2dea086d87f9920a10a14ccdb31c5ccb71731732dd7719b14638ccf0374b731c6086757719d1424f8bf325834fceb)
(k 9 16 0x9793f16d0a4a263fcf334425c5242b54b3cccf16d27e2da564f335418e2de65ada7596f2962ccad97732c196a5a5e25e67833d4b47cab85ccff18e1773d4e34fced02c65aa822a6688aba7e0daa4ada1661d63dcc91491573acc719e38c1eeb69b63e87b87f8c71862e43fcc93cc7a95a23e4fcab94b3b4a90a912f1da658d52757517d0a9b0a30cdd0c3a8e53c53ceb0dd4fc53c998a9933386a39b6b68c28be93f3ad590ab9d60db63c3e51f1a210ab096f0f90db585812fa0f95b57953c1d63dd335643cc63d6104fb1e1eeac9b6a5b1a3020c98bd53cdb14f3754b594c10cb02e5532966d8a394b2666e8a795728e33aa59a25487994f0b3a9e6e8b90a79331865e8a593f38c1c61b4abada6885dc9fa663fc59d4f374a931c1ee36c30cff52c38d3f2ec1baa782fcdd4fceb0ad1a21a25b86d9722fc7186d97614f2f46185e9c6344c70e31b653ccf0b93ac9103d5ad0688ab99ea5b1a05f9a231c67aaeb69e628e296635571571ea9f9c60cb4cc9f9d65a85b4a79fe16d2a66894b0dd0dd5b54f3cc2da55c53cdd3447b98e2da6588891f33c564b69aa2960f752d590b598f634be96d53c4cc63c6057d35a6954f51c9f9b61ba4ccab82757953ceb30569)))))
(br 182
(br 91
(br 162
(k 9 15 0x7c9b60a970455d671f66885c9d661cbe9a5524524a90c272591382342a48d118f23ea090a186c09ba1c65a8484bb1210f531d9305c9b6638f51766e8c796533ca905c9b6141374cf334316b99a217b332b599330ea491f2423ec30c66a8254b826e85acc30a92d6b294136c14131c5d9ba3d4810852ae688c08b5b42382c9a92f695a11f3cc67957107335652e655c508fb3ac34e63c9f2d629eb28669f22ca619b6054b1e30ca10c3604ab8dca3e1f6b29ba10a18b21573344c10618b11e4308bb0f51a2524c763cbb19a31ec396b3069095a1fe2824c8569a215a7a841cc30c74bca09da1ea6683426ea821da978cd1f22e9520b485d3d4e30c7196768cd19e344b50eb31e1d66059151cb48c0b0e5cc61cb394f2d2c7b5a62ccb9a132632671ad61963dc344e363c5a4a4b06978c7866b5a1965495d0dd1d634eaeae6345412143e43747c8b5abac08548a15f4375690dd1421427cb7247c3e4aeae62d66845ad792fa63d57305c517930230ea4836d8b2d2c7827ec58c31793e56b2ee1c6c7aae19e36c3b4665771866694147c63cb49772d661d670d13ed750c1061ab65cc83933292d292f61c4fc67aba30eab8ab8aba925f99a38c524718bb19a1e6ab8ab9822ae7b8669ea68831e9f95728e2828f89fad62d66799a16528230ccd2b44cc689826d8b28bf31e3fc62d2f3069fa0eb987ba5e0f9334cf1b7386524ff13f1493fcbb8a4a5ec38308d11652146097eb584bc7fb0e6181fec7850a7ebba661495aca39670c347cfb1d12eeae8724cd2d23443355d18b11f64c594c5b0e31eb48758439feae875a0e54a826eb3a14f33453cc71990bb5a419ece91f5742e683a922ae304b98f50852e459cc5922689ee25e2d27b86196a718a491f3ec1f61767b92213630cb50590f20b24889b2ee66836cb98ba234c13e4d5)
(br 102
(k 9 14 0x1931872ee10a444b2af2d2863cbba66438d51870ab30e30ee1aea5746cc6cc8719162d810b599921cc5afa978cb1ea63c19ebca2226625ebcb0216a47867875a5e5986792f62da551c366a38cf1ee36c61cb78bf3cc1ee5fa66ab87f86e9e636ca7aca2c4619573ac67507175181584f907c8eb5f4ba8b08ba9f2d297321e6d87c9d61626e9ad11a21e4856561c3d04696523e53c549ba3e4ab0cf11f3e4d50abb3264cb798717929e55ceb3025d45d4d54bd490b99333ac6d98b0ed0dd3fc524f30ca9f26d86e8a70f323c5f9d6438c09650bb9ba30e2b6999d636c56cac9da1b61e699aaece85acdb1da8f96748423ce191f31616714928e479e615b674b3b0628cc5b0e18e08f3445dced3cc53cc59b64b88f98b11f56d733d43d462c5dc873b479887897b0e10eb99d609f1d6a396b0769336b58f0eb4bc5cd776943745399524ab28d52cd3f0c78d547c0f27cac22c2674bd05699d3e5650bd58c5cc62c33a7597ab084bd6332c3e51f5d43cc2c2c79471b95acdb1873ad490798eb4fcb78ff0bd08717a9fb3a33a65859a920cf3b42ccf30cf1666d82cd9d3751f57541)
(k 9 15 0x36c55cd11771b616938c2e4719b66397a3545d84bcb7a8230eab8c718756c1a2638cf1b618e344678f355d3f0f513f38d4912f27e524a38654b9b3a5e4c3aae3eceb0679e629e7188e85dc27cc72847d9d62ee7197a1d66245bcb985dceb6748fa8234aa78c4b2643b3a62cc2989504d29fe6e87f8b98c75dc3fd411892e4504c19890cf5dceb1a553c2348f98676aba1d61c67a87d94f0cb1c67597a11129e719571ea68863d3f18f5042f54736cb9a5ece91f16363d4107587db66e28438d29d6cea8e2262ee31e8ea66ab87f8a09d6ae8d28daa3ea785d91f5049e99556c6cd4f0d155c6ed5d624dd5a4a91070ff053ae644c50aba67828ead92f2843b57917531e2ea3ed73292679d613f3d4575570cf2eaa49a228229263c524cf2ae1d69f96718f3ed7538c2ac9799315b38c898c335455c4bcd51ea17932ceb16731630c5f83268e8eb63cbd14f14f4bca3899aae658c793f3d4e35a4b515715737459cdb1576341d6928fb5a417ab49a22de33d5d0dd34a18f69463da1366b48b48eb64c152b48355692f4aba661bac08bcabaa7823a5a4a92ba2e659cd13cc1668e8d131c6a87699e3161b35751d1b3266a79b62661baae8a717e24a3746d82f58d2ba9994223c2145e95d2cceb4fc1d68885e4ce98b2fce1aae47c37460cbe8474dd694eb1132d66db0223a2f22cc4ccfb3ac6887b8fb3546dad2a39822f61b363d690931062ad93064d8f375870c9b1e624bba662d638c38ccf0b592f29e5bda51766884ccbd29e5ccc39d60eb1863ed6f21e47c0c361d6b4bc5acc3a9e6ea9219d0b598930e61b7a6854955c3cc67833ced0674f5292d29e60f52ce79aae6883051d1ea266a79b629e2c24cca79ba306638cf3ac2ec31d4f0a78ed2d6639ea12e5c863d4f3ace34fd21)))
(br 63
(br 110
(k 9 16 0x18936d870bd23e1b54126611f6254f1472821c6ce91f0a9a66b3838c5facea790a23e19e429f605f5474cd9d6942ce1b651ceb71460436ceb62420e7593f0409d6a384fceb26c67b3a53c66c525891f659c8f8d98bbb2659d9d3fd5d0fb3acb598751c998a3a7e2d61ee998fb4741f6b08a3ab67f88fa9e27a6187f8fb1851672f4550ff1b43fcd11860c31f63691f53c196b38b31673447d90ab48ad8b4a8e55ca7b4a2ce21e53d330fb2ae9e87fa7ec681815fc5fd9d51c9f9d653c69c5dcc3859b36336b3a8e3369987d96753cff186ae9821d60cea92528991426384c98615a3b4618fb2ec19e29252976176658bf0bb166176ce9a23ac21c0ff184392ac23e284ad2ce4086748f90219354d492942947d967344644cc8b2b024c98e42821e598fb33c5d81fe63ace3ec9905d8504c728471847d4125e51cb321417631c853ec10a10acd98e2fc658bb59c1f64d8504cf3fc7a95ae2851cbf11f2ec2ed0719e15d2143e9411332821fe7d8979c6528504db21c4cca08cd9653eca995619b38ca08fb33cc7674a90999d63ec1f6368758db1da54b721622ca694ccb7264cae9fe17e31c5d8b29b6b58878c3a3e59cc30b39fe3ed9f04ccab2cc4c8b29536742ccb11861fe4bcfb26cc15143367b87b8fb0f747d4f14f55c17334a61cf74747a85698612f2cc7d99d3ad4905f8db3ac5ac9798e33c5d86d9829f8508cd9671f652859ced1f6c8897b0e1523dc5d8ae9d6ce8c307d94a0a1294f709b2a43ecbb0bb21e6195a1f63ac3acf318636cc151521)
(br 109
(k 9 14 0x214488a984c97551431d3f4840a7ad242863aea5751d0ba1f4a911f28a08508f3acc715d0c75d4b91532ec43c8f9865488f82ccba952a28f1242529da17955c1264447d10a1fe4fcf52ec2ba19e549722944884b841952599ee0ff1ee1fe678fa3d444c2ccff17e428990bf29221451ca4966529e2688718509d60c3524a986387f8b79d6ceaba28e5749face27e64d1f2a418e67466cc7ace2cea98b3a8e47ca95a427eb58a4b0e27e31d330c355ca983aca153c4fd1f484524142a996b3dc5ac69d5343c3dc9e95d59c59c3fd9d4fc33d5716709face284ae98d62459c9953c215470a994a3fd1f3c4bd07f8d228a398870bf13e23c4fcb33ac1cc488b90a10a99424f84f9327589a27e1723ad530638d647c344b366cb28ba05ccb29472cd253ad3d1531574fc2d29996b51c302a397357463cb388f17ea7a3a1331845149908fb0e69c47d472ae59d4f1453dc3dd5728e47c184b198e368a394f1714cc90a3a508b98a298159c8f9720651631ac1b48f55cd129425c30263d452a687887aae2ce9f830d4547c47d470b315355c33ea29965cc8fa0e054ace47cb931ced14f13f28ece87884cd8d32cc087f8c35a432d5d59c11d1d67b8ff4cc54d471654fca10759473dc4fd0f1fe5991f2f4c1)
(k 9 17 0x51c51cb50cd9b351d4508f96a5bc5fcf1182a983665aaee3266083054f28ecd831cab58cb99fe2fe63c5052f1535dc3c460a8e2ee3fc3dcc797725e336a396610a514b7878a4a28e7693305bcbf51d5d285c106097e0788a92f42fcb1182a9a0e31e51cf718628e7f8a0a5ece8468c302a545234a3982182768978f70ff13ea388317e58af275834aa094f33a51ca117eae854d4118617766d5d5d4a91892ba908a989f9f6302a387b8cda8e4fd5d0378fb2854f0f719b5dca3af2608504a78bf2f4b11752e41522d4970b328abb8ce97331ca38bc94127e2f2a389f875a8eceaea0eeab8152c0966152bc97315d674aba0e768326639522ea5a8bc876ae62fc7d98279851c2a6a39626585aa9255c166525890c098f2cd25182f2866ca4af25086046042d52551ca115b28254ca78a9a8e658428b5186a48c497a27e142a39822eeb9b821734fcad8b5a9254cabb3a7899e07f98e54859d570c75cd450cb19e908a9851ccb2e67f88399e30c59cc730420e43ca39962fc33cc30cb0d9a7e5259d1491662ce65b1e196b99fe7885e9492e629453ccf3dc7c814731e7b8a49fe598a98ff0b351c7b996788514ff1874fca997610a484c73d44fca381fe428f50ff3dca39662ba88b8229228e17eab96a14a3fcf714725e33cc11ea28e88af215d51c9f88eaae0f54fc54d2f28e28e4fd4908b186ab98e2ae788a39452ae7bb3a798a38b51760a7a9251cf331cb98f73ecd109f87a96a55c7b8bf3cc59c879860fb18e2bad3a9e10f504a2aee1a718ea786cd8f21ebb8eb4fc292bcaae678a783d4852c25d4b51452266885a833c63a9ecd87586896a87b2617a14f2e47698ec0855d9b1ee16316744cd117a8786759b2ce638fb0c730c59cbf2a443c56cc31f62fcbb4bce3)))
(br 84
(br 110
(br 96
(k 7 13 0x7d8c79b92cab391f059ad2574c73fca7850863ab6142ae9d60873cc6d94f334605654fc36c79aae15d53c1d699ad2a988e88e9b644d3d19b07db1e55c8fad22d2285a50ff1d64cc5991366deb2d21f653da511d0b33fd7d17d59d81049b022666595723e66a8e0a798e7d8f310f36c47ccd19d17e166638a11f6758b3849b360fb29ecda3e19947d2f14f32c36ca117323ebb8a78539f636d653fd45)
(k 9 15 0x42a66342a78fb0c71671c931cff0a10cf43c659362ec2ec31ca99b67aa8a16525ea49530a71a29f825c439b6a28a299e668a498536a19b514a7b42908898f51fe1ea508599210a9942c099a14f66c2854151421c898f50db33453cff28ab383d5450a99b62d66799a5051f067ad218ea29f6f68638bf10f1d610a17e47d0f196a28a295714547c215490a990ac098ef69322c6282c794f19629e8f8f5087a923ad5d15d55c57447d4f2aee48ae87fa92cc8ad831cff4fc3ad53187524a7b021955247d8c59ea3ac36d5d2a60cf3ec3d463a3e59d4f4858919530e5745a54f1ea1fea49571492ba29e9fa422ba32e9f94f605872ce51cab88fa9e0bf3ac505a1312ae8d08a39575a48eb4a23e1a27f9ea071a8ecd8cda9e2fea991d60410e5d8cf12f2fc336719931421eab398e0a131d4118f07db22cf9930bf18e16687b02a9a8a25e54c3dc26cc753c36c524a99ee2a65d9ea1663eceb1531954fca7a3a9090a0bb10a7a9490f510a654688fb282b487a8ff6f43eca78ed60427ec0947181266a994133424c17e6daa62a6438b5866aa62a67d99e18e2ae668f612633d2f0cb13f20eb98d0a3ea0a8a568598eb28a28a658524b31492faa297e23e18166ca995d21c574a49812a65998e14514f6859b10f18ec08f9694997145aca9899ad25043ec326a493f4844fc2ee999412954506da7e514f50bf19e898a385957d0c3aca5096751464d4116b524c09fe63818e515932ce7f87fa26ae8998678c38fb21c18e7d936a28b494147450513113574bb05eade4fc5a52f0285472925e9fe052a8a7f86da7e4bcc71530d2a66be8a39c65f9d6302a4af627ea29661165fad60c75ad21149654604a9a6630e484d107fa66146678d112464c47d8750447c65429d6b26630ea09b6282654cf2b41627f841c7d33d5d3359d))
(br 113
(k 9 16 0x5944f8db0f3162a3823d690970eb3ed7f0eb2b6336478fb0fb5a43eca295d5dd4f02b6ae97a60467d9d51cbf0b48b4b36a78bf59c0eb66d9d29e5dd5714f191282a38ab87d8f6bb8930cfa8e60cbb93e29e6da7e638588ae9452f65385e49765c25cfb1793420c362d3d18b2f2674b5a8aab84b87d96b0d9a421f62854566d4f31c2fc1d65f96217b3aca29f62eab48692c476842a8a1d6ce82c59d55c6cc8899d19d5ec2cc7db022fe2855731d9b51c53c55c55cce92e3ed451690fb3168884baae016cbd5d4eb28a19166ccd05ead27db3aa3aee19a1f6bb869c5fb823ed4f0cea8e2cabb9d69f99e19a16311cc710e14e4786393e2ce31c67c524c7302a782f5471a153d690cd1953ac654cf16753d5766c33cfb0b51632ae5e8b18ceb0255c8899a18b2f5692fd2f0a70fb31c4b8cd8f314f51c8f0638f3162a397e1413349f0830abb36a78fb4bcf70ae95733c888679770cf2927593f16b2eea78a79722ae33676977514851860c32d633c1dab3a5ec091114f28ab2833c8899a30d4931d0f)
(br 109
(k 9 17 0x49455c7b9a2282514ab95a142444ab8a099e7684fdbd24269469d5d092b1e54d6916959cbd0bf2f23dc50454d4729e4fd250759ee2fc336a394f17355ccf0bf4fca10ff1ee4fd670d99652ae5e48715359c3ad0714f20e3acf743c29c285570a73fc32e7fa7e2ae5f8aba1e1fe4fd670b395766c51475aa65050715329e31ea09eef290a05b29c23c66a0e1e233497097047ad25e89299a7b8335492c651c51d692ae678cb9572ce312838a79893dd0f1ee4ba9e19eab93f28430e7f8f7494494b195341c3dcf90f759c65c65d071533dc63ca9ace19eaba1e3785689297a41cb397e1d655c336539873fc55c759672fc15d0f0b79472aecd8aea3a50507053d9361c378a39561574f4a394f156cd9413dc8573c6047b8999425e45e450b4a59c4cd571674f421e99aa606595a33a5ead22c6ba8cd50417a7b87587baea4fc5d4cf0c341ccd0bd2ea2b4f15243043fc5ad0719e6688515a20e4fca79ea10f2b42aecd98276a8adc8684c299353c878b999e29e608c08c09eaa38b9a7e10f54c61c66d331452ba5a5b32a6a786058751c18250447a9e4fd931871472846054f1ea2ca9fad61333046793f5cdc11490f754c19e668d0a8a4cd570a999e5a5471332e63353f14727e7685f8a293f13351ca13059d15310f1fea28b4a9e33a6054716b4fd6731c514a485f86792e19eab8b5ace9f85f953282a384b8a7a665bc12ea48b4a9ecb8a713f59ca39fe28e504525530669425254f2ca0cf524a9ae614eab9ee15a2fc478478833342a611e50441a7e51c1b4aea9e66899982508a3860a8a2d69f81bcf55a56731cf3061a921933b461ace0c366cb5aae1da30d53153574193305452ba182b4a9e15d6cc29ca7aca19153d6b4fc574366a99a1063aeaae99a3c454c61ad22a6a2a8233619a79883833666b025d4f930a5a55351d1f)
(br 117
(k 9 17 0x21e28e7f85a8c34bc0bf2a64f8929fe30c97ba65087f8ca94f4bc8f0c0a9e504998ad93328254d69133182a287fa8e2de48410aa7b02182a294229e3fc5dcbfa8eaeb8220e0a13364fa8e2ba7f85d4aea8e3fd410ad95741cc325ece8a38878bf1829789784ba8e43c9310f25e61851cc13fd7913324a31e9f94922213326c2665f9e613f31ecc851d336052522225ea484bc4f98e30d7514928e30e58d2f21e12f61c3fd734fcb374c63c6655b2a65744cc3fd5d0a71eea785dca112629d3f304a48a7949445c10c08c09b95d45d4cb2ca37aa49fe1b95d507053aea2ea6589f3dc2a6136a3b023d454d8f2aee2851c9f1fe9284d92543c26c26d250c13ccbf5e44fc1daa39330c3514a0ab60bf51c51c196a39027f879ade14224d3f57429cb794752417ea3883b1e67c41d6f0bf31c25c5f9ee4bd5307ba8e2a663831d472fc4fcf325e30d57674cd0baa8e1bb66cc1604c48d2b26a78a7ac618953cc31712a66255d15d5cc56cab94f2a6322605470a9a8ec7a4a12f1daba94550454c19b28ea78ed604ae942332604b797b28ab28928a2a822a664c4ba9ec785dd5d282b98ae9474442ba5e8cd525c1145042a8e53c5d54563c53c1f2608cd24aa3b022ea2a65f9450c143d57036a8ab28b88cb95762466d755257915d05fab69f95311d0a99252f42f4ed5d4474bf51c2eeb98cda8e30c6455355c182bc9415142ba509931e22f2504ae99aa4b3a31e28e1472d2c797a2ea3e4304a1604b2aa60bab36a9a9225e142a798613f24d733eccf)
(k 9 16 0xff0c9a8a638f70ff4fc59c6688994f31c304a718633d5715b16755c6792633a1ee599930a797364ccf52429c6681d4cd0ff28e4fca788f1b4c73d41fe638bf0d298ea78cf44413e8990f0ab94941ca79862fc524f31ee0cb56cb985a4cb2c6a093f29e51c41d493fc1635250f2de55c66c5f8f753c2d2a38ce9735049f879aae2aea7a3a04ba825dd5b0cea822f55d15d4fc47c50a9e2d667cb1850af6312879735245ece18509e6a39fe679e209fa422ceba87d9530fb5757315d1752a67ab3a638aea2218614e79aae0a76746182e63d98e598c10b385c92e23c5298e0baa8a7f8bb87a9fea396633a12eba8c31828f9e60c354d07334242a78b9aba30253cb9aa60c34f5570f31fe18e1e6ab8ff2bab994f4fc47c6748f88f8cd1a15cd7557447c6194f3c54114f0ba9e66699b15d2cc33666aa619a2d51351c47cc9866d1f30260843d072a6cf9812f664ccd9913168f8cd88528441c30d0f55dc508395a304c5ae63325cc322a9b0263c335575d54533ced)))))
(br 77
(br 110
(k 8 12 0x5d8bf13f31c971d631d651265f58151cff21e28e7b96628e2ae7b83fd3331cae94218634a6395d53c51c978a389998e7f8638a74fcfb1d63dc2fd0718e3592f141292678498f71573cc61b1625e1413dccf21e5084fc9797e43c4fccf13315d51ca09ee5999a0f72cc3acbf13f0cf43c2a67da5e5d87d8ad0ad2cc2cc9921e524ff15321c408a5061264a131c33c3ec7b97630c568c32a65290a598fb0879664c9492946a899186574a131c790b325e0a13dc878cf2b443ce2b1619e19e3442155d3dc9f827e408d65f8ae8bf41d9d3343fc5085f8429652ba7f8b59ee5985aca79332ba5082157306d594b331c674598cb34460431c694ff594fb3054507b8b59874bc674c899ea282d6979ee1eeab90716b33c87a920cd3cc75a7e53c4bc53cc70b5a9253cf73ed21)
(k 9 15 0x8885f96a1472345f8c125c34e678bf16aab8574c9ae655cf703dd492fc2cd470f755c55d2f3343fc3fd770cb53c53cbf0bb9fe29d3f2ae1493fcbb94f15727cf715b19319aceaba5cd412b215b65c21eaeaee9f88790754c30d5709753c366879932a60cfaa6ba99a4fcab866ae653d4933cf10a2843a8e66829e4b9a255c47d0730c0973fcd12ec3d454d071f66382a6c797723e8394f107182a388f98e386ab97332c15610f12ebaa8255ca799a1072b45ccc719a1a247cb9957334688c76657551418e335454842aed28a3a0e5ccc10a0aa621ead94f2ae7899e7685fd0717e3fc54cc18974bc10e4b8214a12fd4706d14a215a51f63023b57310f64c27e55d73574c10a113f304f114f2425743045752167433aae9413c448454cc13ecbd1211755e4b933c4fc4bd530bf51c4fcab8abaa6282978c7a9e25ec38c798330ea383cd872e625ea9966e988385f9e62e6304cf14f18261d2f13344419e9fa4ae0867861cf34fca98678bd97f70cc38c3a7e24a4ccae9411332ba509872fd4714117e2eac3a5ece853dc30b933c55ca986099e87897b0e1420cb2052509794a21e41cc395725e4090a28e294c10d2a8e1164cd57444bf5e4cd3ac0cd30c16b5fcc31692aea99e2292678f909131d071f605ecaea8e64c6198725c4fa3e12e61c5748fa8e15b12e5a969182ab88f9e25f85757303ec851b5a51e22ee55c22c97334cf3cc17e5dd57049b66a798331e19353cb48c3aae9789786954514128a668bfaba67ad634a2aea28182d2b6660d5d0f961c12ed99835a5473dcd5))
(br 120
(k 8 15 0x5bc2d4ff09f1fe226a398214741c196a088fa8e5999a0ff32cbb10721e16aa395d2b250451d0721e5989294e668a38ff2f42cc8784394719623cff13f19651c9f304eb0b793d282525070659d68798619a27e27e7a94914732c32ca494e7f855819d7733e55c9f0a728e7f89f9492ed0714113d3fca794914943c41d5730c524f3051c5d93e6685e9493fc27c2cd5328e7a87f94732cf73441167a84f99a09f24c27d592d6618bf91f27e598bb0c343c2aca38559ea7b88f9e66a827ac198619aa393f38c3fc83832cb9ac65bc2acadad2a085cd3d1776748faba19d302ae8e30a71c15dd734fc4fc60875b3aac82850f19d41c8faa61c64f41829e9d614261aae2ae47d4f0b31c619aab8bd0b347c30459b02a386cca786e50f30d890cd5cc294a79471fe558bd8bdb3655d9d524cf)
(br 102
(k 9 18 0x598665472fc1eaad8bf25c524f70c59212f2444bf55c2ba3dca795617e53c2fd6b3cc28a7f9861661472ccf30aeb16634ff58419e55ca38a51465f8b34fc61ca0a5e17e3051f3cc51d071572662d62bad09331a2a282c467ad6a49413dc52421cd2a8e1ee146524cf17eb58b59861826884b8bf0b329c61b0e2ba186a4a66166a09fece82ccd123e3325245ed5d1474ccff18153c87a226e823ea394541c2ba504a3b3a30430d6114128e20ea297332cff11f141674ab853ae641ccf05cccf0cf21cb30cf27c2cc8892e2d42ccc10971fe5588f986799da2b6514a994705faba8882ae619822fc5383cd4749428a878b9a7e3dc6042fd8f51cb305fa8e1827b8b34cdd315d29e1812cc27cbf4cc3fca99411812b65753f4944cd117046e42846792563c304a7aca1472844193315b495810a39b930428e60b0eab8998598528f32fd47445790a29590c356cff0bf33c978bcaa63026642eeae9256945e420467abacd98751c5754109f17f186838ad9fe4fc304a298151d33674eb0b5b3a061b3aa494f33c2925c45eb022c233d5d0ad97e675990ce96627cf751c18b58451cca95d2d629c24541674bf4fc29c5aca09112fc635611110ca97eab8c0ac2cda5e157584494c30c34450f38c29e4bc514a793f14527e9790a09f96697855c6d17a67b1a14e3325fa8e2ae1414bd0f0b333d7738c196a2a0e059ad651ccf11f25c126599472fcf30184bf166799f20a39532ad0703c99e245a11412bac982f45d93e33d7714928ecc8b58cb18d332499473e44ccc13dcd5)
(k 9 14 0x2ec1727599e7d8c32945c9c63d4678d10793b4674a52ecb11fe294cb19e332688b93dc0792e4558cf17e4b8898f90ba186b583c9265d9aa0bb0bb2e4618cf3542ec7a9a2488428ce8c317e6e8b93ad450c30a79865e864d3328a6584294f1622e4cf0c3087986718cb19e1c6688f507fa7e769761533ac5e8799a215d29e658b31a21d6214bf1766e8a48cea8a679ee9085e459ad257425c2e65990a12e574930b097eab8f534419e19690ac22bac49da0bf5a452455d6933c2b467a8a19eae82f50f30ce30e317633cae82155d2e420e5c8659eeb48678f330cd52d42ba6947f88395d33c5d93e33611f5750708f97232ccf22c19b51cff15328e4b96608528e08e1f67b8771b4a10a110a4784f8f921e0bd3dc66c4fa8e50820ea2b3613ea38a2a1ebc9961532ae22c770a151c1424582854727ccb2fc5cc838f721e599d604f99623d07047a0e6781cc4bc9717951d571fe28e679e60cf55cf73442f2ab851c558d295d3cc7d97e28a5d8508fb1e65a4ae99e5c8c33542fc7b9130b317e7588398610e3261a2d29811a50f76045ac87326cca8a199514970b3a8aae81ccb310e25d3f0bf0d2987214574970c2abab4966167574cb51cff374c1)))))))
(br 91
(br 210
(br 125
(k 8 14 0x584d998b30e59433cc0ad61c6c78718f31814cd770aeaee5854f2b2888394bf0c71d63054f6046042d4bdaea5acc599e29e5648ea9211d1d6b496163d470459e617247433ceb51d6f04f56b58c19275b06504181292514dd5ac998c7b66a78ac8b0ac653c3442f4e5504604b28cf13353d4502cccf51499ae6bb823ace88eb165845a54f2f42746e8a918214f304bd0b79d653ce5604474ac94f525473dc2ee181524a29bab58266bba8a5257304f4a29927589e8a0aee728395491732caa29ba1655258f58c5a4759411ca374998584c90852f4678594e5374394d15256f1490c32666e8ed04996f374c10c79a71a730d630c35eceb08d282126619770dd63cb29caa79fe1fe5d43745785db3aa298127228a9e94105e8b4ad68e94551c2eea3ac218732e594c316531a2ca5493930271a9e075b06a4ade16b0dd5a5455cd2f)
(br 188
(k 9 15 0x5d4b087689299a475b90cd6742d4ac99e334f32d61a73dcb5ade2de36d070689b6878c38689e67f810a3d55b2d655c354f733471a5ea4841d5b21e4bd391832ca3dc19628cff19e3cc192334ff3ac7182e638d636bc7f83556333cf75dc30e75875875996bb85acb9b4e6d8b99da878718b98e335e36cf70c59bf33c564b5b5e7986786a8b999ed78e35dc16b3e4db19e2c628d7743d57064ac63b436658ceb334688b19931da6785dcb49633dc6083dd573e4d51af38d2f51414a2d6355693dc4cc3dccb09738c79aee34e5dceb1110eb15d444c9165292728cb161334ff072b021e6ab9653045945954515d302c68595412ee3cccd0a2aee504ed0d51c68e99e2fa32c6887699e0bf3ac658f519e668c99ee0f5634d50b515271a5ea78758af0a28b5a921aab499d11d19ac0b5e2d26043ad4953cab9ee1873cc0db3dc79906c9ade2821136746bc4ba8a46838c7b9aa22255d775742264d84db5e66864c899d670c6d8e34743b451956678169274eb169474c91a2149222758a33345dc5a5832de6582d51d19a678759613b42a4e34bc52413a75b3a2d2be8aba8a0bdab2759131572e55d0c115719d3ac852221d6b09251aa394cd1571b63ad1d2fd47)
(br 89
(k 9 17 0x998b0a820d15cd4563c3343454533c59458d410729a22c6574b59ba2d666a922d6292b1a8a2e60e5674e08cb51573574394a28639455ad591872d6575390b9a8a99839565196a0aee1ca3122354914959430c75a7a2d6595450a49caa08b29730c75ac394a2865a727689ca4a28a304729a227ac3865a821d699aeead9fe0eb3fc0cf5249999a14558cf7145292504eb63c3343d4c71ee3ad7741c28a7f8395595dc3941da548e5149334cf1b33ac14163ced1731d6494a08d1266bb9871652827283d9892ca6e9fead8cb865d49165504ff068a923b45153306e91a9e8b29692ea5854163c5cc172728688ed24a548c10ed3ad3d2660cd366659655057758d0f16505ecf71c6394335815ac484b9ac2a489e8e327232e618ba9a20a94e43669c9736044e5613b42ca72875a725a54156c38c65866aca13d5dcdbab6017a76b5ead8c33ac678e31ee61d3958c60462cb9ac60cd67438d8b0ff0a73dd73595454bc266ac8f331e5a4266584aeb262b2674b0b6662d7714130eb28538d48db8eb0eb272cbaee23ad9aba0e9b0eb2a920dfb127f92f0ff63c3ac66aeeb0ae61d63121d6b29b31492cad39e635e37ec38b996565c5eda73fd5b0e3068a3a608688639ba7f8428932b638cf50b29fe7283d449965292798cf20e2926d87997e66ad69f85143b57b30ec084754928a1cac2ad6292292b59455f425eb5aea1e618e898c99873ad611813161e633c5f88e9d6bd8928669da4cd775643ac67875a9219e8887593e1455ecbf5741eab5897b261d671d7b13363c584cb855b226bd775a547)
(br 80
(k 9 16 0x28a2b22ca0cf12ab989f575451453d42f4aea9e2ea514ae949474f71392ca4f4ae8a78a79330e67b97a2ba6a8b28ae965355450f30aca7a4fca294f1bc5749917313d58d2515730cc136c147574a78ae96a2ba9c9212f423a5a8b1a72504aeab651c1fd3313353c9797a6588e84691d574c113d15d2b259458cb29520615749d1734e4bd16316f57458d4f28e609b614f5742eeae94f484474574a92b26049d12511d574a79820fa13d60d5d514c93ac2ba474c91aa4e41751f4c91aa2342b223aa48c25e8bb95729e33d5d4844f431cbb97a574a90f517d2ea29e475651f4c68bb897aea4e44e54f2f41d62bccf5743d53d2d4e31a918930229c758b798630aa7a9216b3053d030d3d6043823e8c34e4a7aca13914e2657d15730c56d3329e0a48fa2656b1861fe61d5b15b2729994f6040bb33a704548fab58b58c1264304c329eb2a8a2ee29c618898b2a9e1c15dceb1f433c3dd7728e2d6594c1a1e2ee9f94f14f30d45574dd027d5915d5dcc0a7e2fa1d62e55d51c13e6d8304b95745aa7a13f4844fd5d5d42a54106da4230410ac09912a45cd5d514ed)
(br 71
(k 9 14 0x56d970ada6620ec9b1e1c627e2c27694164c6ccada66bb84fd592b6c185f96f0bf2ee6dd3f5ac226ad96b0e55dcb78728bf5a5471b3071b1e5faae1fe1453443455b3cc27eb295717713f60d5b3ac44cc99b62b6604619773958712f2d618231a5a4970bb92ea2a9e1e6b786d8e30ac96a5a499947394bf04cc619ca36cbf55c3944ccf70ff30c514db2ca1653dca39e655d871131ee3fc36cc343d8b0bb8a397d3d59314763c63d8b53cc1ad219d17753cb7b262de5dd8b1772dec1ab2306b28c58638bf564a38c79d753c53d0f0bf19a17e7290f52439427e6dacac3ad62ca5a97717a718719961c6678b49a216a5dcf90be9653fc32d770c338ce51493cc61c61c43d6560c25c5958763c43cc38cb5dceb56dc114f2260f564d6b0a48c14745a54158c618484cd0cd53d6b4fca39ea292514b4b3a23a514b48cd24c5dcb4a22688a491133cf31630b79965a96f29e0faa2afa2d29e8c39251868e99231e5dcc113d29224aac86498756d830ab9756555b2c6a489094953c53d591772c6a28b0a82669d628a29eb5831cbd0eb32d5b14706590644c79aee30d5918f2422c66585eb024456109314544d573b414960ceb1fe292618c18c356452461a9e1b66041eea094f32c8889ea92b1861aae728b58a2ac656c3021eeb4b1e28a56d772fa17d60431cf55ad4f0658bd56c6345a4c753c5dc6054f186b0a5e09763c30d6b55c5145145498e2bc2bc5a4b59ea55cb51813954738daf)
(br 62
(br 215
(k 9 16 0x1fead96f11d4fc44d5d1692deac872897a722b6a0aee2ea2ee668719ca48438c8e9135a5470d12b256c27e57ad2a288986e9d62266d86a9060f7564b18b4a7e2422d2a2a9e584e30e52d2a08b4a9e1ba9cac61b6418528a7a421062ecb51527197a29e272322a2ac65644e443c831c6ad8504a7ac629e71ac265833475ac22c6ba8718e523aac8ad871ab2a286e8d1025c852d4e308eab651cb094f1ba7585c9cab4926c785dd391594fc4e430e63ceb4fc4f43ad394bd5b071ac218eac96951c30c7985e8e538d4f0eb15e2e4768cd0a7ad65a4dd5142b6a39450972c6a7996c089793d0c0ab6a294f13d16b0e353d4714f56c28e7194f4fd690bba8a5a44e9390cd29e90851c7b93f38cb5564f50c59771cd6045ad9d514c497d2ea1c63ccc594f33aae838d475a4334a3ac20b099a7987998e1893cceb0e336d3f0b18c33ac3cc574b53445a4db1ca31230ce34f55716927e1ca1fe9fac21834fc655772b2ae89f97705aa7a79aae4bc1baca96930215b604ae9592d2e2831c669a23ad9d0e09a933a7b83dd77564d55143ac2eeae9ba394574d54e5730b78a0aea306b197332c655610aeb2630e19e89ab65cc09f574c916a2b666b064d8b09860b19961f24d9ee28a679aa1927982f4cb0f9334db075aba21e4d8b1a9e3fc619ca1fe1955d4669e62bad88908e56744847294f1eac485cc618a5394428b519ab08394cf35432a4752119a6d9a2121584674b0b0211d4845ac79952c48b98c59fe18631279a9e186a29631453555d37549)
(k 9 16 0x2d255c514cf053c719ba7ba5e1c63cd470e34fc63d070838e3266c79471573cc5a43dd7714f3fcb78a7aae41dd70a789b3dd2f25c41c35428ca2933374f71b61fe1ba5dd4f3cc5dc9793f55d870db9632ee9787f92f5bca386d9932ee28a3943dd693754f0e34fc83028d7712f0cf514dd3dc6d81baa28db63d071e61ca5a4ff0dd0ff5853f5cc2927b841a9e2ba7f8ed0b2a8a292ae8ab9da67828cf73542e44d82e6679367f8c339458ce78dd28a10641d6b076b1eb0841a9e6da1e1592babb8bdaae326b78cb97712563cb792f56c23a56479ade1e61e6ac9b32ba44c99aee19e19a394ff0cd3cd5b0acaee575832ac71877266bb98b17765c4cd8f19713f63c4ccc78cf5dd5b19327e2927985253f4cd6f2d60ba9da5055b2d6584a2a5e2f6abbae2ba2cabd8b2b062f625ec598f55c51c7f8514b09c69793f5adc31610ad99a19a515650c95842ee64aba758618ff39441cd513f36c0f35f4baa922eeae9610529fe729a22c215d3fc64d1d5242ee9faca2ba9c8b287f92f5acab8c1abaa29bac385158f19e0c78cf515773dc5742ba6ea8a1ba999fe1d6b78ae8f31650cd5acc1a8a3125acc7ac20e51d6b28758a7585774fc3fc7ba5e19e5143ccb5a7e4bd575cd9d))
(k 9 16 0x1771775cc31e4f4a0aeeb58b5b0e2824cca28c19453756b2c25945757761c2827686ea6614961c515af0e563cd156c1af60d492661e668ade7f863c63c61cd13fd5b0ff08312619a898aca66c7ad62e64e4a085e8af4cd77075a924cd6f41c44c8e96f0ed56c9c852a822d6345454bc17e514e315b2d6799130d399e2b2a28a2ad60a733d7725eb986bdb31c644d49266ab85cc23a4cd6b2aed99b633c23a608c09593061a24d99a7985cc5a4ac9ea6887699e35e28a688a2aba3b45393337429c689ca7f86cc99bbe29c3fd730b99e667aee35e16560d8718329c5dcd98aeb0637e6ccbbaca266c7ae618760c565a725e306c797e75860caf17b3ac25d7738d3f18716b4ccd981e6688ed266e3876a0e29d930bbb0ec18c198725c60cb597b70c20c7581cceb60c30e574eb1b6898494f9282798908acaba2baa28e538daf0c119a266564c19d62b6a297ea3851c33cdb2de8394f0cf4fc3b52f0e502bd4533c669ba22255ced43c1b67297e051933524dd0ed126678498b994f28cc18668dd4cce53fc474b28a7866a925156b0a31cf24d8f0a35dca38c396b0cd524ae88e94928aab94737463c5dd471772ae51cdd4cc2c6132518aca667f8b90a3a6655ca799a7284194f28e514db3dc266668c38515af55c3454f14f5dcf70bf29ea385148eaae2d25954f0975dc3fc8e8cd5bccf3cc5dc51ca2b5e23a5153f2ae31e25c5282bdaf12ebb8b58e54fd4f04b84a9452bcb533c6bc1a27b86e95e4fc834bc25e7285296a5f9c61da0cd33d07066a7e53c1769fa8a19a8794736c53c4bd1323a30c186979ea31e55cbb38c19a679e62b209b2666aa8a1aa2e46ea9e16953cac8c0a8a5283746aa8a574548b547420c20d492663cccd0a3ade1ba38d2f0549c628d4f3d4f70f716336c17a2aec69c62e431a529b626d4f0db29e33ccd14f30ce51658b)))))))
(br 189
(br 114
(k 9 13 0x7d9ba18158d7d17d38c5dc4bd61282c6819e4991f26c26c2cc52a3e7d8e3514bb96347c47d4f08312e718498e32fc5dc7d94f31c878a094f28e0c153d5d1732caac85751f302a29ee5c8a4859a8209b51451cb30b35dc2926883e8a4966a0ac631e24c6356353c51c8794f4ccf7334292a78e330c4bcbb93f28e0bf51c43d772cc51d7905fab62ee7b8a498f51c5250f1954fdd912f12f5bc5250f04c9492cd3f1111875247da8edf851c97a9216628e4bd9d2925e8b1aca5cd3d0719f6292618dfaf2a78618c0ac65e4b9aae758a08a316b29e9087d8a294947cb3ac61412fc731212c659cc30bbb3a9985954128a52469d5d2ee32e5256b13f4ccb314916b594595412f211f514a7859a66c98b194f2b22925cd4517528aa0b6e2fa282b2a722ee2cd4128a8f94f13959c69d790a2ace524bbb3aae8a48a4ac66a5491635dd5d1494cc9c9590b59332ccaca7e12f5ccb3830d75594575495141f76434247d63574ad9652b22cea296614547c2f5810b3444991a92ba47ca295927eb9830eb19462f23ed731791cc6f4cd594c094511f30eae9852cd4914f2b2187574b7a92618c38fb0b32f4888d49452b2b9a66df8b196917d31a4e5612ca059afaa49652eeae89c8889865255911f31a2deb29491492e647d5d5045cd3f62cff)
(br 117
(k 9 13 0xd798726d3d1c65cc2bac19732ae38cbf14e30e19219267a7a5cd832ee4bc5dd4f5f4ae8dd575492bca4973515bf18128a19eba95d55c1ee33d7731e55ce30a295d32471a7ad78fa56cf3655655052f15d32acb98712f27e564a4b1e30e669654fc9787f92f5143342f56515d525416fc2b69793f4f4192878ada721fea2866a8214127aada5e4fd771c317e504ae8aead261d472cc0b5634574c123a28a504979470a95d4ed33c3022ba8e9755244bd571571634bc3b54f5145d4c3861d1d5a54732443c2b6978a4ade2baa79470e46bcc897355c504a494729ec399abc8445692ba53c2d2a3b1e0cf3dca7aee0a4ac6df9773fc18f302a3ad25952f0c327ab79f62ea5e8a71f65e45a8bbaba1f65ccbc94f304574ed33c2c638cbd18263853cb2a4230e30ea494f2ee30ea3aba2ca4f451d5d30455c4c8979f630c5d4ed15d0ed5e4ceb0e2ba5e54f514c91651da2ca7d94113918d5154f16f29e43d5d374a1)
(br 110
(k 9 16 0x4e4ae9fe0ff504a394f0a960453c302549feae8548c0b3a302a48be9813d48f973302b49570c08a9326b38c0a92b5854993132605657a42144e8a10a79366a8a91652655d10708fad2594ff0fb08fad2594ff2a48151414a574ff3021fe61cbb8b9a5ea282858153c56c2854f3d53931c3d45acaf14953c5255728e0f511d6754713a0c4b165489d53d691af0c089d524ff5745a45ac484790f9275810a78af59c53d816dc6bcc68db8af594850cf0cf67459d6b2e619e2fca797326c35e5cc8533a7fabaa29ee1e6266584ae8c697d0af5744da9ec08ce864c7d92a1f6c08d10b99feae93613619d5a4b9a663445f54f1af5ac4bcfb2bc23e798e6a2863859d453cd131570f34fc3027b8979f6326604509fea287da8e2d2a7a3a29e0a153c87b0215e4bca7a8a55cc330451488888aba28a7a8a2a920a2ace56dc1594634be9652ba8f830c5254131a4e5650b2ae6645451990c312e5ad4528e58c1fea2ab6292a78a2aca0fa9cafa3b228a1667fb3a4e48889c94729e60aba1c858ca79ee44c644ae9492c2594f3186ab8b29390c6ac2a08b396520e30c5945f91f3cd450648b31ee41c3cd775155d62ccd)
(k 9 16 0x5245153f2ba27eb38bba8e2baa79570a3afa15aa49753168f9575143d4a4a3a23e53c33d5727ec689fa7a222524ab87fa3eae96a2b253c166ae91f12ea29ee2ae6345dc889732ae28aa3aba5f427c61a7a474c11490c1574a28a28a0a3e23ea48558bf51c5256f18d53c390a4a8e3d42fd1f62c514a49594fc17747d4517953c2fd470f54fd5733451430ccd0a2a5e12e3ecae8cd58cc99831471415dc3054f0c994f2bd690ab58cb990628a0c160d5d19a2ba304a3b262c62d2a797333c58cc192f28e4b92616363cb994918f53d330c110a30a5dc9719e3164bca394f5a419eb9ade519ee14f165334334c697905095e26d9d514f71f67c9aa169514a487d96b35e6ccbb98e17e29e578f30af60cc786749e95e63c5a4a29af53c28ac7a82bb9ee0cf25d570cf18e18e15d70ccf2bc2d290825cf55145a55d53c2e4bf51c35e59d9331612e6cc20caf2ce15ed785adaf53cc74fce30a78fb2b24f43ed453043fcc79595ccb18f3304305130931824b8a3024d1323e3ec910a72825296a678609861362a45a99215229e608428429eaa28a28a2aba5644e42cd4558c28d4f33c33d3d2ae6385282954f2ae33cc714f4fce30f52fa5743d4aeb021eab986797a2ba888a3867843c7b2cc79aee1e646867a5e30c47d410e433c878a79413fc1068f9e6c586789b18e30d57334ed))))
(br 196
(k 9 16 0xc7a0e1af4bc4bd7732c6bce30d78eb4bcc71130ed3accf0bd1133746a8ed43c30cd78cf0cf3b44947699615d5a4dd0639bac39fe1832d62d6c39fe0b359d770ff5bc23ab48d79690e53b4ff20e75b021feae875ade0dd2d218131ce53fc3fc604e53ad8709786eb06758e515d0cf3b46e8d13fd0f56c5dc59cc78c5b32b49810eb2ee62d5d1caaba7a2ae5dcad85759d60c5dcabae61870dd60cc7ab62d2b99616042e6768b09a22ea31ab0969394604b09ba302b2859d811770e8b06c3b3a0d1306ceb5e62d5d3fc1aa38c5aad21c6b28c09651d6aea3a9f84fd1d1934e45a5872de2d2cc9631731731f662d8f5d43fc3ecbc98b31a5cd633942f45a847cff2c672ac21774fc7f8c998b2de8f91d2c6aea820a91631632a4eb2f43ac9d06a8e313f3cd1d22618b3526e9fe3061633fc654a9374eb5742f4718cf0eb0991526e87f86e9d6c387f962aeb022de55cb18be9952ba37463d633ac3acff02856b1526e9730bd18ec385d8552ba688b51873551d48443c2c6c792f3ac5bc61db133217aba82b648b52ae86e8cbabab185e8cf15d1326e8b196f30d813fce552416116164cc1282c68618c9963584718a0b6230e5f45f4c39bab28be96135e23ea0b1a72835ec2a9223a604475935945858d4841525bc7258f11f64d852ca31e5ac63c879af64cd98f563447cc796f1c932648860b023d57d0549ca3745f59362c30430a608a93741826e98e1b6658cf04b96a718c79aa8ead20dd182618eb18b2c664cd79fe1a233c608dd1d61a23757d3cc3cd690d99e6c38be98b17d64cd79875dd5d0a097a0b49eac29816b461c488529961b71cb69cc9ac6c0830ab19ba64cb4b1ebe84eb2a19360464cf516b63c5a5b36342f2e88659726555d4e54f)
(br 174
(k 9 16 0x2f2292b59571830c1b3aa28e09672c69e85ead615b2cc688eb16b375493fcb794f1450933fc33a4d9e61fe59a7e27ea3859cff15b43c5ac87a9237eab96f17747c47d471490c30c31826688faee475a111f6a434edd8609255dd810c11da64d7953d7d03cc3cceb524b128a0dd62ca295b2ae618d0a1e3fd3d10f5145153f13f52428ab1a3ec1847c8793f60c53cf365417a2bcff0ff4f41eea48ff514ab91f5ac5ad1d067af235a44ca78f60eb51438d4f226588719aa1573ac598649c68ea8e1111113ad3d0759134f59d28a19ea3879a9e1ca51ca7a3ebbb5e19e0cf51c60451cb32ee9f9573ac2ca32c5c8d9a7e4cd7713f62cc09fe28e8e8775b11932fad09ad366654b288891f51d4f0b296b704595790419333665e43dd8b2bcb591f16b2b6b2b3a0e55e4e099d1b6c0a8ab483fcb5a1e5bc1d6bb85ca1e3427f833d7721ec0a7a4742d687a662d6ab8759070eb43d390ab9071af1af1636fd772bcf706bc9b5ac7286588316632a4d8e55dc768bb9d68783dd7747c2cc6681ecc7394678cb0933444f4ed1771c136232460aca6e9fe10f594db5140e5594ff0689e6165374728f33fd770a119d142c18254f3146bb8d99771e636cb33ad3f5cc1f66bc5993f5dcb78bb8dd1da36d070ed1ca374ff0a90fb3547187f8fb3167285d4ff21e62ccd16b36d651130b31ee6687ba3a5e85986bc7f8cf5dd7332c5bcb191318b3fc1feb191323a5985995b1ba66a921da2e6a2827459ad67fa3e1ee33428ab996b0b2b0e669fe0f73347f866a7e0c59ba3b4ff0cd4fc8fbce6ed7767541)
(br 164
(k 8 14 0x16316f1d6cc82f563163295851656546f5792fa11d0a0ade2de6e8eb2b64fd65664cd08e96b2aebe8beb2a1875ac5ac8eb2656c5f56f6145bc5cd630e50cd33a758b59b6c3aca908ab98729e1c164c64db70db19ac383dc6d99a64d995ac1936bd6b1575cc60d635e4326bc8ce8e519d334326ce9ba3546db0e0dd43cad94f5f4166c39b70eb5e45e5935cd655143246a87f9ca32a61c3ad572d60e55ad9316b5bd7d0e36543d4d51b633c970d11ea36ca90a299ec9826d45186728394ff5bcad18b1fe3acbd1630ad9fe2d6678345633dce50f73d461c4fcc723e6d8898ff3cc25e5bd7910f30c998abb0e7599aba8999871c52dea785e5950f92de21eadafa63d572e658d81)
(br 162
(br 192
(k 7 11 0x1331f61cf5dc5dd3330e30661ab60beb825dd5b316a786097731cfb18e7f9ba1b66686d87cb067b86686d98e76863861b5e71824cf717732c6d81267db066184998b38ce559c44c6d8beae638c61aae2f21caa78c30dd61c704eb17929e718a79b63ed65)
(br 156
(k 7 11 0x4cd773dcaf25e18760cff2b61675cc3dd8f5aca787f9791775cd6317d0cb1d637a6eb1e5cc63d9d0e314f3746a9eab48978cf1f643c30c3354107bb3218f43cf95ac3fcfb10f2a4dd0771ee19a30d2f19633ce515b3ac2ce978cf38d65)
(k 9 15 0xff1d618e3aca107b1d636cf50eb1a21d6678db2bc3fcc196728e29e43d7732c1266e8ed1631fe728b99b68f84199d38c31e60daf08eb226a5952e6322c394101c6d7ad660d672c61c6305571633ad790f907b8ff664609ba1825ac579b62c65ccc19d631a71aca30e5e4182bcace5ac5e5731b514f6b4b991f33ab485e4eb1b638d6564c850beb064bc1d638db355c2f2c898b306ba85d4c3a8e63d5b08faea60d631b310f27ec18db14f1c35058f1633fd65059d7732c29e758679f238c728db5943ac1a27f98e7a8838ff47d9303fcf517563c5a51f58c62d4f17556c5dca7afa3225f5577249717329e56c6656b30e2b65cd930898e355cb98b98f55ac32a1eade95a4756307face47ca796b64c55cc996b675790ff1f66e9873ac3accb0cb394678c897d38c5f4c39b60fa3ec7c8f51872e61f6c19d61726746e9ca1f671b6e1ba1ca678a79d629e5ace316b36d93594504bb8c71861a232c679ca3d43b4be8c738c3b4728cf36c58cb98ab99d56c475653ad7507d9ba2e6758419c62e638c1f6b29ba498bc8b28dd7644bd9d31e4f4cb14f16a7a86e8db47c4bc22c374d116a4287f9ea1ba8f8b90f91ea3ad0764c63c4f4f53821bab98fb3162fa8f832d5b675c95a4a915b0af5ac1eab587f8e556cad19d55c59cab9821931ee306c3ace1ee2e6678429d6ab8bb9951770a360dd558d7917317d18b3dc7face2ceb58b5a9e332b1b1a17747c56cf518f18356d7319931eb583dcff15e16b36c619773d425eb9a3eb38678f71b6226759630eb31647ca311f30d575d423e6d84fc879b60fa679f2141187704810853627c8c11526e80b95e5633e441c20d775cc58cb59667b89b11e2cc5387d3165e4cf14f32c1261f4f9175106bb9ee30c53c8f9b6728598b9b3a1d9214ba8c15e4eb594cd)))
(k 9 15 0x10f156c9a9ec8879b0e60cb9853d5714f1cac0a5e19530253d3f56c604c7879a9e5dcc183742fac99ca38c5f58153c75a5e1113021526058f53d3311d27e5f44fd8f2d62d699aae1521528e8549ea12f23a548bc9821525aa2633a33a8eb2639264d7708e95235a5f59353c6141c699a3a53c474fb605475a45a4c08d9b0e5ac19e33a72872a1ec0875ade3061d660c79a4a2c66887aad6b4ab61653043b43058d5f451c3dd8f1e65ad690c09d672aae9e8c5838d8b2fa2eed69951b363d6918b59c3d56b0d78e34bcb396f1131d6678b28eb1da879253065adaf30e302c898516b5a45ac92aca7f94f56c07aaeaca8928979dac094f56c654a78c59c6b4a7e1851ad63d4f1af5d42d27fa7a595634e40878ff5959956cba96f14723ab48c6864ce55bc9c8c696532a3266cdad18d63c63d1d5a54f1ad12563cbc8b4b2a19a5a58d0f71b30ff5bd7318b43d7517527217215a31c6e83b9867f9ca1c6394b508798b3946d8dd3356558d41)))))))
(br 84
(br 203
(br 103
(br 142
(k 8 15 0x2f423d8534ab494553c62cb191e498f32a65cd250b2b02514ba9422cc504a7af20c728459aba29c12655cf32ea6887554128a654458a71452d2a78a099a116484a29f66e84945a99625451cc48bc90a2e64d8fa29228e9285aa8a28a6182eecda8e4fc3dd73574a113f2ae51ca99732f253854c9fa4a5e48f06052f5145a5473eceb1690495732a630d691f45d45a59d316a08a395329ebc8c98a094f2aeb191e1ee52c9e95b2a64fca39661795cc5ccb317332c5e5575742ba51c61b0262424a9fae253cba979284f1)
(br 162
(k 8 13 0x14e07d1652e4bc99d16516b674b88568a35e5213342d65a4ad0ad595bd08519227266aba71830d9d27a10e58d5d09b23ec58898ff684b28c5b3abb9530ff5957909b55ca4aba16519d2cd5d0cb316b49914f416cc98e3179179594b5a1e56b7a7286185085caf26693d08512a08566cbb8bbae6508a48ce8e3324668b91f55d05c99a6748f0a115e2ca9e99d2e67d9d61652d6598b49a20ff5944289c9712854119153c3fc878711420ff2cd39574282b29691655ac10a7f947142aeb3a1c638a7b50f1b10b2ad6575396f4296b296910ace86c57133a574c0a0e3e8574ff29e8f81c4b31c654cfb374714ad9532ba1422eab1887ad656ca9b1e18e0c75050721e66c87966284e698b0a341d77059aee9f92f10754d7307188f186d78c095d2ea508568b987f29621e428fabcaae2e618653d7118f2eeb18322bbac6ba95d47ced)
(k 9 15 0x1812ea282b29463dce3146a397314b3cc5cd390f34fc67476a82ae883aa631e31eb287baee2d6a49531074e42ea24a8799a2ea8385c9495754110715336d3d58c55c5ac76a0e47cc30a3a4a2e628ed7aba2a67687691e186ada7a27e51d5d15d5945755328461466cb4a8e2baa4af227a2a6a39f619a2eaa49531da3022a678a7a0cd5ccd78fb28e54d5d65415b574e30bcb366cd4715b27e798aeb2627eb98a395d54d770bba7a54ca4ac67587696b2ca10f2cd5d061ab62bab9861ade2ba1f630259aee595634f4336ae8adad20cd302ae9755cc3025cd5d5953f1652ee2eece8ceae656c37ab28bc99a19a3b5750cb2e65953d06c5657355d58d4115b061ade5ed6b066aca614ba8d103ba1eb58baaf2b1861b022c62c6d799b16b3ccd985399a2c6c0abaa48504bbad260464c64cb917733433ac5a822eec0870cb366d5d51cff072b024e4b48b5aca35eba8b98c0aca728b99da0fa395392f27f8604ed41d5d0b5ade25eba9630b7aea669810cd871ad687aba41d49087a925cc36c594e31dab18b49392ba6745950f20eada820ed604b495d54c6145dd5d2ca2cac7a962d627a32a2d4b35a4675790ed6046f45fcbb98b162888bb9962d6a49790e319a3b5815754744c32ab2847ded604172d28c2b02654604374d89a53956573430233652d2134a5bd65334768a4879438d95172c58929896045917918132ab48b2b4a342694bc995302cd8889952f2604a4b5e3e8c499b14b68427e24abb98566cd0b022f6eb8d0b86111684c09496bc5dcb2b4a508d78cd2968f871871b0222cfb5754f)))
(br 109
(k 9 17 0x2a619d67c758cea26bf8594a10a12e2a29af6843e875b0a3046eaba11d23d6953c5fca7aae1d619b5c54f2ae1d6ba8a78a7a6638d690a79e638d65165142b9a7e10627ecf82e5850a3aba54d812e20f5624ae8b95a461cc897d5154f59c53ca98c30a79535a4618374b4a9ea29ea8f98e2e60cd53cf316630c644b296714b0a110ecda9e29619655a8e47cc72bc19aa491d22622630c31d1f51431d6306191f5145155327e28a30d3d3044fca49572c62ba0a11bd45047a7ab7aa629212ea2b1e089afecd95351ceb41c31c5ad9b11d4fcc48b48b327e59d65266191594c08aeb125e4b897d1a52ca5f56953c59ca78c32fa5ac5749f9691695cc4848f8ae90aa7b360a308505d29cdd31c728c98a7a7e6683798230d6551461cc497f1635bcb98c28669ba14a638478c741d6b15d16f5f48e8aeb12a78334639ba2de4b85e56329e758d99732ba9facaa486e9132ce2baba93323a33a23a998cda9e34569099b36b5a8e19d2ba142a29ba2d2688b915d15d374cd0539652e46186692e72a827f8c49530bca9e31254d67153575692ae23a11d66c6254f0f914f4758f5a4575530a7b0237e53cc7a3a2ba47492ad258d6552c594374b29ea0dd2bab2a9e07d1bab285397a7587599a19aa9829e648bd48454d810c917aaea3aa4863c5396f2d68e852c495635a4f50b7aba7584758f2d6574af15d2c67fa7a1fe1535a45cd5d16953d1d1691422fe5996518f5d4bcac6a09ee0f93365acaf07f8fe1fe28ab598f2bc38cb1913186ab8ae15e15ea28ce14928a3f83f9d658d07163066acaa494b0669fea08b19493ac19623cff1632663783795ea79ee1631632feb28de2ca16558cc58a116637b4e1cd2faa794566c58cab837a8ac7866d4518952462caeaca1f2999ba1a714664d4f0d9a9e6198f0c0aca2cac7ac6a592e27e165515672962ca59c5c46056769d4f1890dd595631132c6182b294f1655056b31d0f)
(br 113
(k 7 11 0x14f15e14f2c46447daee162498a294f5042cea78fb0b4a9e4783d48f29ebb8f628e0cd4fd7708f27e5a457a9e44cf30b4ad66198e14e25c63a1e16b66c66d672ca55c59cab847186b4866ad627eb296720caf1f629e2ca57a961452bc15ea2aae19244ca714b30d0f14b06257d5a452d6553c52d573dd2f)
(br 117
(k 9 16 0x14f09756ca2859a9217229d653fc0ff3cc619664fd5b3ccbb9530b151c979660ff2cd0721c3fc3fca39072cc2cd0f25c2de51c9f87faeeae95729e29e6195329c28a524a79fe2b69795323c21c20c930498ba7f94f0ff1ec21c8f31ccd0f31865e42e64cc31d4725e3cca98fa4d809e3d88718628e4198e2bcfb15315b3fc87830d6312f55cae8aea8e53caf056cb19067f8b29e654c1bc9f9260de3fcc329e639421fe54c31cf3146478ad85dcb2a7eae82bd4513f0af2229eaba057514ad8a2a7ab2821565524ff16330c2ca4f43dc37ababfaa61fe5dcad89343c27aa9a5e09f9263784995313f41c8709325c5a4a995d1fc97819a8891d574ff15d2bd472ccc91470ff31c27e2ba7f92f2f42f4af15d32466b3a1572a6539330bd0c92bd4f0f328eae8a78bd2a61331c4a79266394209351c2b62c6b9a8a5a4674c0aba312a4860885594ff0f754c979660c751c22c605475744fca2aca1fea782ccf754c54d2f3ecdd037a0e55c0ee31c2cd5d56c5e4ada8a2c65bd493fc6bc64cff0ff5e54f17f18e049b5ec98aeb067fa8e2a63fc3fd6f29e43cc31b330654c55cc34bccb)
(k 9 20 0x15e2b6a48ae8a728253c4754712f1fe87828eaea2628e7fa0e6582baa791d31c5742baa394f44433463a927f87f94f47cf30c712e7d8b18a793d2927f9ee18e5a45a45a53d18e7f8a4a0e25e54cf73d451c2ba7fb0228ea782bd6947415d304569392bc266579fe6683254f0a5ad2296608f51493fc3fcd12cc53c599412721362cd5d334f7010ea79ee41c3d452a3ea98504668c4a9e14a9f8aea0e55aee23aa388e841aee15ab2852a820b3ad2a28bbaba081515652922ee0fab2ab62ba594b4a822ba504a4ac6de84193315d23a4983e93628c47c50a82838ae8b8a8a2bac08b889cb023022baa2b3abb8598a71f61f5650d2ad24f4a29712ca8e86f55d33a595412145a4a08a7a72575893fcc711d22653c20e5595d0ab23ea7aee28a34218958d490bba8aad96715b2c69c8598b2b7a6053d57464cb191f146a78b48b2ac6142a2863aba335413fc24c32a7a8cd3dc574a2a3e32a9794f54c0af17731d5d2ce326a79413fd4732cdd04b9fe145334ab8a295347d0714f14551c27e4e5771675c5772ea6446bc930b38b35dcf51776048fa8a2eea78aeb1228a47d413fc2ad530ff1770ff5d5452ba504a999a1452c67f9670c1a8a20ea994147cab90f0fb53cc331c57450430cc0aba7f8a714f282574c73cced15d2922a6668669722a623e23eb3a5e30aa78608625632ea5bcb292e181574a094961425c2b4775a461c28a598599364bab615d29e59d8529cff30c0cd2fa574998b3a7abb95626614b27a4b96730d8309724c44c302a2ace5dd2f02aca79723355304cd4f10f334ab5dcf732ce5)))))
(br 189
(br 113
(k 8 15 0xce9d62e46699f3164fc37463a9e1790eb53c488cd2fc7a9ee14f31c930cd18e5782fceb19a1d63ecb398e2bc12663a9e4fa8e2d62f25746143ed6b31d4f31e3364f46bcce9792d6a2aae2c64e457557282316a28aea9e3ed771450fb53c75a7e28a058b3a5e49715766c214499f67587d8ab91125d7704707115a4b95ea399e13f334167514b495d53c8985295e6385c8cd3dc2baa78bb9575149f83ed4f51ccf3cc29e56c53d672ae6385143b431d5d53d9b34e29eb590f33cc3)
(br 114
(k 7 12 0x1f614f3ecbf0bf2ba2ba53d8114923ea28a49332f4344a094a5f9ba1660772fc3395629c5199a15b60453d1115b594a48770bd185524a730cff0cd028cbd3fc9797e28e53c525652ae53858cad96f25c5395730ceb0ae8f7334a78c313f28253ca494514f2925382cc51973524f70a496624c3368fb26a39fe16528e33451ced5e430cbc9932e6ce9d62b629c2de53a922b6bb94f44ccf)
(br 110
(k 9 16 0x5049f98e53c8f9070c394129e7583d8509263dc1ec5599a29e9c98e1665f8fb4bc29c67459c6747a9815a4ae9662acf70ae8f72fece85796647c5a56714f3ecc70f707b3acbf51c15d51d8115b514a790f1812fa574b299a183166a2ace26633a2bac085f83d99aa4866a82599ee04caba594b32e628e498c19732c65186155d2bc0cd5759d0cd5245957329ca79d616b19d56c675694ccb2899aba2ca28aaeae61333062928f946b18a794528289847569282b197317d56c204b5ace2fa7684294a265450a2992b288f855aca5cd5d145524b315b29e5c423a9994f5a4a48cdaba2bab28b49392ba3354124cc73fc0ae95b16951cc119a599fe28e1fe3ad4929e7b8514a7aba1696040ff29d6728e2ba8fa8a2ca9f8aeaae53cc1056ad653cae8b29824e4cd2bc1fe2ba66a3e28a3020e6a29fe29453ccd59c61c7b96709951c51c6f2ccbf3cc574146a499d1470bf8b1b16a4947575bd15d2c656cb294715d53d812727f89c94f2942c6a08b4a9e8e815d5ccff2cc505635144f42cab598e53d1302b49cacaa08525655aca781f49cb3a3cd5d334cf)
(k 9 13 0x29ebe83041b4c75f5451490850cf47ca4a8a0ff5d431d45186ce95a23e5144454f2e655c27c67a92ae8ab863a928e83fcb317d28a166ae97e3dc51425c7d1491265998e668598ae9493fc2cc8f9e60da4f4bf1492ba3024754711d11d574bba820d3abaa4ac61475754f11d4f4cf3c423ea28c99ea5f44bd732e255d45145504c719d5742821ea2e6ba8ad986a295d3fc2cc1fead95725c4fcad95d2ae53cc70c727cf33344f447cad9732d6a28322baac62c6a2a8251c0f36bcb9a8aab82aebca8a19115aa2b0228ad287db2aa7851caba7a35ece8ce9852f2cd8ce98b2c6a08639575cd5d33ced07f8639361fe5fb3a0ff25e5f8929e621e33a5f87fa0e29cc3083186639421873fc3ccf70ff41c5383ccbf51d7913928a18e9f86755d51ca486086312630d630c319d4bc9faca598b184da9e55d5b2ae574378ae8ab92e5387b89f8ff29d7317ece82caa2963504a78b1aee55daf1492e655d9b0f351d5d0a3977574618ae9dace9420adb4e63c971493dc63d4f1631e65cc3354955c17e70cf351d790a7ac62bad98932e67d99e0ed4bc6185ccaf28e17a2bca792e41c3b43e98e4d892842af25f82fcf727e53ca39f628a4bc30e7f92f52415e8e8444ff0932bd5d057b66378ae9e62fe3fc5fab6a385949798e5dc675474fcb30c3a92292ad8336a3b02ae8bcaae4fc3b460433d775753d0a39775754f063a5e2baa385e54725c31d4f14f0975e4cf514a1324eb))))
(br 142
(k 7 11 0x4bc282789fe41c28230c55d2f3accb1490ff3ac7a98e14919b574bd15d5046753f182157344609e61793dc5054b2b6574a7852d5d55cf133c27ac0ad6284c98a51562de678f3524a099d5045dcb30fa59cca86754161c1eea59f634aa7ad26e8705690b9aae2d261c59d5d3fc5a455c59aba7ba962ba55c6743056716664cb9aca9f85ad694f458c58d6929e575410c985ad9d284ae97a2d653cdd524db)
(br 122
(k 7 11 0x374db3c4d107d2d44e8689babe9950a782f5814bce31b6375650bd15b17a41d495d461cb398b1fe1c63454b14b6746ead22a63fc838a596559cdb2f452ce30c8ab636ced063aca6e94f4e41533dd81036d3952cff20e1a21b6344f72b6b485ad6955d3d)
(br 117
(k 8 16 0xa48b19870ee7f84b8b343cab8b294f21e53841c5ccc73b4524a996627a574bf13d0ceb02ae94f30443ac637afe5bc971532c66393f0c755c106638f712ea784887b2fca10b9b0253ca72f42de3dd5317f574a789e8c2aba538a7850aba58cc713d55cb936c0c753c2f55b2c65dc3b461aae979c60a154c7b841ca9986b784f99d63c30d4f15b2c657464d4f2824f4ff13327a30d5710715d29e7f87fa7abb853cbd1635f4ce9794bccb1411412921413ed6317756cbd0bca7254c5e5633b49f87696553c5fcb799d2822a653d7714f14f66d4919b4fd5d0b7aba34e12f69cbb92ead9534f4142ae8d79954f465476b3a5e55733c2ca5059d1810f314936c7d5742c66d8a994e2ba7685ea825081b6aeb3aca854d81061cff6055b15b27eca8a095d5dc524a0ac659857450b5ea7858cff27e53c2f52f3ecdd)
(br 137
(k 7 13 0x679634bcbb96729e55ce31492ca504db17720e31c5058b16b59d851492ca504a59692aece843d6b2a652cab8b4a8253cdd14917714b394b2afe604dd3fc43d6f14921e33a6e8db61c0cb52c52cc09ba7face2ee2726ea0e55c19659cff1e638c638bb8c733c6ea9eae8a599d29e55ca0863d415d4ed15b25e55c31cb48604ff574ab9ba2ae6d841d5d067ab6878aeaae7685bda70c31b6c38b4aee18636d573953d)
(k 9 16 0x8399e0cb3955d14b19e7182825257f30e879672ae2923b51f15d2fa3b50730c6e82e58718e282838a99413dcab8aeace6d852492aea292c29cd107282768dd2fa528678ae95738c59cdb1ba5785a5ed2ca1e22ca728c2981177694e316537492b9a0d298632c688db1bab493912f16936c36cf10c30c336ce50db1e66eb02be8b2b2a1815f4ed0e51812223ec7899e3b418e688c13cc5a447d8536c31d950304dd3cc4444999e1810f333c48b36654db2bc2ae444f31c618e3ccdb067b0a76972aea9e1493445a4ce9ca2929e8b1847c599e258ccf0b1a9268aba15d33ced13d1ca2ceae9b62fa14b06db1ea7afab486ea822ea2ea72a921ca56ca49394f4a51491ba67439453cdd33ab281eea4ade59c59c2fe6793f29c6e8f752c5e4b28d2ade5fc47d93031ccf30aa4b361bac3879acea78a48b2b4a31619ebc98552d63575d119d1c3222c584e4e51393755b15d4f418b47d5d31ea08ce8bb8bb97a4455d0971ee3755d62d1f11f59c1babb99663d4b072a96375650b5b6619e394c31b617d344f31baa48788be9ca3b4594dd0bf987524c59675745746d8e5067a92688ed18f185594615493754b15d505636f426688830d5d39452c7354f36c9e8ae9733b4b90768d794b27eae93d33c0c73ed4b2922e25254f15b0c70cb52d6715b4f42cd4929e2feb1aba6e84e57d2ca18b4fd5d1cd2ba6754b2924f42faa7864d672c6ae9ba6d85954b0dd2d2a797516729eae99d0c315d33c2fcdd52436c56cc30c352464d5d4f4e5604ff)))))))
(br 77
(br 189
(br 103
(k 8 17 0x28e53c63ca39ee5590f14e2726ea7e524ff23a1563ed4531c78878a0e2823b4cd0509f62fcf70514fb31c728cd51cb30142a793931cff20e21eab92f30c51c6194615e29c5f8a395d25c5755709706f15d25d5714e1f61f662da516970d473042ca55da512e60469455dd71576bd5d3dc23ead84b9af55c565491af53c564a797e7882f22c8ae9421f49717709751d910bf28ea09af334f31770bf35e97856d3927a1caa4a1e302524c784baeea7876a0e898051a7edf9fe69cc71453dc56423a7894565425ea29815e425ebc8ed334aeaae63d73)
(br 117
(k 7 9 0x63b263d83d9b34bc27c2ba4f97e18e97b063261ee35e61cc732697861cc71eec192617e30463863ab6126a39ba59851ca79bac98c393f5cc5145185254727e06321457a8a59973324ff0aea8e4bc97324538f70c915d1baa397e0f70f72aebc8a12fc3dc9f334f3)
(k 9 18 0xa2a665584b8d28a3aba728a38729d228e25ca798210a25cb3374344f1059a3e2e6266504b594f284a29822745147d0a093a11660aba07d56d391412859d0a39822d65a4b2a8a1322fe5dcab28eae89989914a9c8574a098721421547272499666e85acb49651422d24e9ba4e4f509f8aea9253d8918947c47c599495042cc1f4bd5dc675653945145ac99947165504a7b262c2514ac94129e28aa4b4a14f514b59251492b29985dd4f3958105f55b5145fcc3a922eea78c38c3926a38d286c5416753314915b166a0ae6ae8c089313e0acaee56cb0b025e84fcbd2b624d654e4e931cff02b27897eb58878d992f1410f16bc5fb4e36683ab6292cb85e8f50e51e225d4961c32e638cb92e2bac3a9e7f95730c3fc3021aaaea8e5f88e9770a3b6628e5dcaca665ac518bb93360c594a095d5ccff0c48d9aee292a3a66a78c39971bf53cc318327cc73ec2925987f85289319a5f8504a50f61febb98e0b9a667f8cd29e559ca057a8e558a2a5e29e1565cd9d1427f8515330ff24cbf12f28e6685ad491655142fe1564bad2a386046054917f5145fd733fd5d2ccdd0ab08519d36660d5d0933346759351c3052f354f70574773fc47c5dc8f9871a74fd5b0cd01996a304d10c918b304ff51c2ca6091f4bc9716b28e7b8ab8a788fa8e0b54fcaeaae12e7b9aa1ee53c5751f19216935547304514ae957059abaa394f1ee6e84b95716b3dc6748f8b351c2baa38979666e99a5784bcc38a73fca795730c13f2b6ab8ac92e2d655ca79ee19d51455ca78cd574aca8e6a8ab8444b518255da513d3c447c47c524b551c524b99ee35e25d575742ae4457916647c10aa2b3a494cd3442cc51cf7147334dd2fcf3)))
(br 117
(k 7 13 0x60d5d3fc55c60d5d27c53c2d2c9a5e61c639fe2fd5b2e61fe0ff56cb318ebb831d5b25ec18a7861d3f2ccf337421c53853c4f95724c43860d871da9798e0a5374979572fd5305390f1ee5e8a997e2ba52464c24d8356c64d4f2a6639ca09f54c55d8f0ff60ca787faee30654d2f32c2262ee79ab653c30422db355c5dd931770f319724d3f5cc34ea78b495d65c3b453d8f5dc5755754ccf)
(k 9 15 0xc795e6796b17920cf70f731d930cb4cc18e7d8cf54c3c4f72ee5acab9690af33cd515d2fc3dcdd1692ba689e60f731c2f2a98f732c799ea2a609cb2e57467aa63cd4f14f47c12ea798718e9790f0574f319ea78a9a0eab98619e07292e678af14b31c2bc658c764cc3a9e25e0ed0e93044f4e55dccf16b30c394bb96b31d0f0609e6ab83b5530d50d555cc31ba1d25ac6e98e18267a0e898304dd0af0c3a7e1baab97e7982caa798229e788a789314a1e2b9aae678c70f50c13a50714b0f355cb48504f129e6789098e1ba658a794909331eab860c935742ba5fad66a9ee8e856d3928217a3029faba2ea14f2c55d5243dcbba9604b99e33e5a8c156ca7890ac219647cc0aba0cb5742cc8fab6196a798e7689085aad23b467479aba296296ae93f3040ce9eea5ad223ea78674bca964fd5d033c9511a32e61c91574bea92789a22ee2d656c2ee78aba29609752d5d304cf04e8bd14f2225aaba18d2ca5754b2662669f982639d20a7981574c70a796952c18e3dd4b302b08b4ab633a594c398157429e63863aca9f9822ee61ca796b1850c15955b18b2ca18e3e99d5753937456c3045f9662e6524524b334411f56d870a712ea4847c4bb0ea584b8c698165c2b6d2b0ea798611325cb985e4ad92e17925d5d69c438b594f29c4f4a093f175524aeb2e2d6296b98c9a9e7b99e1410694dd19e5ea92b58c0ae6183574b08a48c19332f56b1615cd3f09eb02302a48604e92f417a5aaca3028fab619375c56da723e67c2c2a49812ea5cc5cc74ab65948fb0e33a444ad9735dd4b0bea925ac5f58114b2b6b293318164c64d1f53cc7394ff)))
(br 103
(k 9 20 0x21e1613345a8f12bacd8af15d282879662824fce31dc336898f327c1c64f8b33ec518748a11e247c5985999a0fb14c8f95e28cc995614158c63cff27e47c31a31a31a49ac61c651b1e44cc9a9e2d256cb2a5e0748a6b18749d63ecc99131460ce8b6579c6bb8a48a08b1a927f92f14956c1feb29594fda725c1a5604ac9455fc5cc7f87f8f35256f1494bc8f8594ac9fe9f830ab5b6e71c1e6d28aeb36a491f53c19d1667fb363369f91f15653c7daee5387497921e2fc2ba9e866cd7aba5e4eb0af524a785758b18f5e4cea8a71831e4b8a7b362bce328c15957466c974f45256b29e514c30d7876b3a75ae627a2d4bc83a450a7a758cd2923362fd4f19d23e1ba1f4cd514f355c1b353cab9262ba292ac8b2a8a15d24d575cc284574a79261734bca79410c0b1a35e66ad6bc869c6bd2f24d8b0ab3ed630b9aba2ba515570a153c5ac2bd4f52418153d791425f9e628208519ab196b5245255902bd6b0d11f6b190aa29667b82cd450ed2d4574c1030cc13a4304ed4f433a524619ba1827699a0b19fea48ae8b58ab9869eab27883c4b9aba37476a728387594f0675792142bcdd66c3fcab23e1ca3c4574574cd11f302c99fe0be19abb8ce9fe7b8668f116b1bcaf2cc336ae85249739453cf111d29e5a85095711d6742f4933ac16c22c970de12e374930cea8ab595e718ac866aba5ac2fce18a7b36336758af38ca31791492fc5154119d30255dc3066a8ac88c0878a3eb48fb3cd47)
(k 9 17 0x428a48ce9ba1652ba6e86ea925048533428a7f8cd3042ba514a49fe28a9787f93e6882ee4bccd1452ba7f853d2f55c182ae94f3dc574514c09a5305473742e433455d451eaa38a781f54516953d2f14547c9314728a23ebbad66a82ee3b9473fc6048f95d25c5dc28266aba51466a8e28a56c6692e7f8a716b097304335472bc50460860aba7b9ba28a334978a394916a2ba428ad95d25c51cc105755b25ccd3fc28aa49ee68828ebba3e14759cae96b2bcd52ccf30c119a19aa791305a90a2ae15d6751f30456c5acc1335450cd05299a28a334b306d1a25245e5332ac674a33fc2cd130ff3ece51d20852d67b8608ab95d2d628eb395e44c514cd29e799aa28a30216b59ca3a8a2ccf309984ea9e344599e6668a78669ee5291315b29e1ee156604e51a4604a79820ab574b28b29666684e93931a334a50b3aca29e1675a4adb82c08aea92302c88594aeb4acea8a7f9ba5f8528990514bf3fc3fc5fa8e598a705994f1f66095e29e3fc2cd471812fc51ca72f41472f4ff0a13cc3dc498ae84ba8a4fca084ba8e2fcff0ff0889653fc9717e799661662ca51c931471eca705dd3956c2b659a821072cd612b255ca7824cb351c214a727ccd3ac29c55ceb03795e15eb589f41c0cd3cd2f12f29e25eab9d65f84bceb43c0973ac838a73347a8a79493c428419aac9ea768e90cd0f517f0c159d65302a294f06696f59541066aba515493740cd574c0a725645656518b504595450c196f2b61bab292e29c1665384c8bd25d85524e53fcc30a28515672ae15ebb8c0a9e7b9e609719b24c3cccd2bc15e25c9353c0b324c5a95e1263747999a3acbf0689ee3366693ea38c30a094f29255cc343ce3))))))))))))
(vacT 141)))
(vacT 277))),
(pb 1
(up (k 0 0 0x0))
(brp 276
(brp 277
(vacF 277)
(brp 278
(vacF 278)
(brp 120
(up (br 154
(br 156
(k 9 15 0x68cbd5dc61c4e8ad8ceace769fe58c3acde85dd5f1574eca507b8e76f4abac619307d5bcb1867ace275bd1e51b937a929b518a52a9ebe84e818ead9fe1feb18c7a9ede8a794ac281425fdcd24a2763ad9d6241c113b62dcd13b187705890c39674ed9d2f44e8ce99919e588fa1ce2ce9d9630bea9e7598a3122766280e25e8704bd1ca34858912c485a8b166459c3acc56847d0bd1d662c6282c4ff1f45dc62cc38fa33eb39732f69db3ae8aba3d42ce55c55c28460b72e6afa704da8ed35a694142aeb4203885d187254c1162ae9916743b4ceaeaa28b98c5aee16abf9751a32f417abab4a0c516f2c65eb1663cbfb4218ada856d771da0b7b9a2ee5bc7d2f45287693adeb2205fc6974459da12f42f49d16f2be336b38264eb5cc5bd7f30455c6856f18357cbf98a2de13aae85e8a51f45bcc196715d5fcbb91a61b1643d0b2eeab95b18b64cc1837ab79572f591072aeec795f0ae98220e4e90f5cc30434d0759d3308387108b2ea4897a2342f49513220e4e83fc3518a609dace8998879a32d637a5ad7f29e59c266bb975674bd61559)
(br 171
(br 174
(k 9 15 0x346bb95915962cbe8df8cea7a182e094f10762d81034d8164cc38928c133a3145dcbf66448cc3b1218236c62cd318ad0ada1ce3bd5b0bd8c567448cb38fa20ec58d999b19967436636d236242f460b42b68e08c08f31f4604342cdb122eec3adaa7848c839321cd664e91a111a6086ad7f316ba98105eda162da50b98c1366356918f31dc19e48da118262b3aac95e20e48cd0839ac4ab662c6059d1f4494c08c0ae2694be98953c10b56c5d52362467467507182c086485099d1dd9908d1751f466c6095f2f5a11252ea674685893156d041ce96646958b2ea60418a838c11d948d9d0bdace0c15ed8b1cd3a45d4c5175675a1564c30608c57049e8c384ea9e18a6255b1991e6c59751f4304629bf0c0b4261cad8f30d0b025dd751f59d033acc9811f4c919930262cb519d2f45d4c09890a915e31da1314494ce88f18a60ada3025d467460b1612a2f4e91732f662cc098aac9d63b216d5dc2ee4d8af304618f37358b33a33a61cd2af65f5a11c15c40b9b2666d6d714d081e646982ceb02177674c08734735ab62d7d17719d41d7f6c545)
(br 182
(k 8 16 0x18683932495810c3b12494494d30a53042fc714c90d314260932142314f6834c6798a3d42c6629869287a8509824cb32368c48dcac6193624af1931d615e98b8a20ec38758c59c639d250878e315e648c31712b6678bf0c531c4f9d607b196409ce928928a52622e86589962599029ceb0a139c294758714714c46199e18e62b02344c12d428c718cb0838c918a98ad62d6528346624b51329897a3447687183446589919b2ee51b465ad0f0cead6b398620e4c44c4f361c48c48d812ee0fac881145298ad0a4a0bd0cb2d462a1e18f6e418ac0b360c9675910e76852512561ceb5d40a94c41328396a0ed34cc3b26685c50688d18d119e5ab223727685ab02685750d18d12d63e88d6740a10638ba5ab8ac0876b7211ace83b4618d166c66c6891a5f5a130545)
(k 9 17 0xb1b4a56c0c36c40c5a1e47db166da30c3087aee6245bc8fb36d198f6446245090f61d311b1372625635d43222ee5d58b694bf9a15640b89d23054f24a528f89e538218269472b6a645810e6b12264929ea0da052a926e4e68fa1cac89d20758cf0d341dcd1b5b11cd305455f46049d8f509884c8c13958107aae2346ec9c95dc5dd6f2e22d660981565a52f461c20e5acc305090f5ac4f8e7038a1e61a6207d6c45285192234638853b0e264eb2f575051aea3dc729b130e68545087aea18636c30cc11cab58ac872ad64c805dccb43cc34c5751775c5b106c44c9d6bab0e061982aca661d62eeba875b029293a2e234a6c4f513b1d6305810c32d6988665070a54cc274304e50916956b0c1345590b10c330468a8a46b3a262182ac9710da9317b5810c08c94c4b882f49d1a666413acc97f304728608eb605596741f4a1991083b3a3ace6ab21d649563083b3a32275b02ba86c57536a694152dab0203eaea285cd645453b40ce96719ecf963316d885eb4a7a89885ab623cc0bd34c33a69a62b584c9863b45aa0e1a54ec759310989ca27476b3a608588fa96a33a694c7982685256045dc769811a31da302b5b3a19d3b5995653d)))
(br 153
(k 8 14 0xc309b18660a1e3dc1ce14259c62a9e3323ad475b43ac14a18a75ada5b4a113a234c10c13b54f296c08758cb33a5cc18b2ccff0be99356d4f06298b53ceb39d5d4941823ad4f2be159304759de3dc1b6b69fea18758314e7182a78739862947f9e6342674ac8bd3a4075b0264c3d461b3231e59c59c3459d5bc6758164553286b68c28c9ada0e96f5913020c35bc31599302ce8c7b4aac8c2861cd13fc2f4f519330e6656d0d36042dece8e95645b4ceafaa4851ceb0c5a8ec09590d13fd5d0bb96f0eb63cbf9962e65b467476b2211ab88b9aba688be846ada574d351507)
(br 135
(k 8 13 0x1312c6b1a62d18e768c6756730d4b2da56431e5dc63d6d2dea48639592eeb1ad62dea7859c4c45f4cf5ac7d11aa28bb9751755fd5d1590c36741dac2ac6181674b8a8a5f46046744c581514cc97b5b4c115f0674c95dc2c4de9fe332b686783fccf18632cb518ac0aba30e5cc6c55f0be97530c1d6c09895754b58c2ee39d6d16d3ad530cb2fa1635b5811771ce1ce75abaa7a4a0ba9a2b785d559033aaca92b7986b596702f6a48b6996b7986af8325750c333a59cc314a315751756656d0eb0c32d6baab21865d430ce702f56d5d4cf605531530c905eb3a618af1a2ac85d4c39862a675ada2da674b98b99ce1a21a2c39862b26046656d32457cbb97332d3b5743567381f57d16b5b43044d9753b4cf1a12e2644675592ea68815e559a22d55d51507)
(k 9 17 0xfa382c096d0d11361a6345250b6aee6585ec578c948cf30a341d3b0d10b30af33c6d86856d345250d0ace16659d9b16d68cce97f32cff0bf96a17733657ad632c6749da0eac87996b1a314f0c329e5186d50c4c8d888f8d8ac6e6831cb515e65ac639ccf18ea78a79863e9d20fa2ce5a9e60ef5dcc39675ac734c15f447cb3860b0e0c153c5a8d130ea18a1b3a5fc2d4c3aea5ad6d0d305a89b32d750cf2eea19da12a362ce97102de59da161d9d0af30ec99e62deb5aba1862b630e0e92ea67ad63e8b598759d7d0cf1a61a6c385a8d35ad6d0f7046b426456d34439a66da134a5cc3825aafa5b42da60b0208d12a2bc54846982cd8c0ae61a6345876755d031d930d15ec3456f22c36ac09711a10b7b36c0ada6084c8d16442e263863982c386785b49134431cb55d4ed41d450688ac99e2b21852fad88eb5dccb03a5b15c4c0ace7f8574624cf1a27f8be95d0b515ec0ace7982bea1b0e1d21bd5c474b62575773bc36261c6755d1892baa78ce8ceb02b79e6638565432ba7b875862434666dbd604d0a9e0ef67429e3e9ce18a305813ad5d1813d5250ef1fe2d457cbf9a32ce0bd3a58730c3ad250c099d3ac32cff2b2ae8142659255dc495812b2514ed5d54b)))))
(br 182
(br 171
(br 186
(k 9 15 0x64462cce8d0af2688a998f0d1b42bba42a295d0e31e619a688669aa16ac48c49b9169312d98c7b4e1d634c918639c6af8484e31e61e668aeec38bb8cc8c5312759da19957c695591a16255d1992ee35414acc8d17243559108599a355b91316241a12f4ae8d13543cd7731246ccf5ac0d34758f11d57c7383ad235dd254fc33cc397911f1a666ccd0cd54c6aad619abcb320bcb22684dc9422a6b58669da5e8c597934460444d99071d9b664e69a50b511f225d12f2668d299b6855d18b18e3cc5742d6ccb16bb9312f2718c8868b4219e3bc336758e70eb31cc52eecc84fcbbb72c58dcaf292a8e0e72d45686197a17a0ef2f4c333433c6253134231eb38569c63ba714d099a6e5791911ab62418f715913a238abc871b72346c497a0c338d2161c1ce618669070e73acbd3b42a61de39d7707bb66cd82b577685994940af294ad0a51775fd3f17717716a9299e1a3334bba0e24a335693454313119d0cf66c61833d9d355230e730e1da355995dc19e19e76a4661d890d5262d289189198e2467985082b587674146c3a86bb832cbd15a989c633a186b58bc861ad6d29870cf68c26241d6b66c675530659ce30e48c39d3126d8f17923e262d198762436a1dae6b3672474587061b0e3459d1876257743c3362bae39b717970d990e1b32c08cd8ed73454c2e6d398f48cbb98772448cc399b6d4565a519d0ce9ab5dcd299b04f9e636abbb1ec38508c5b4a6745dc89575d133549)
(br 162
(k 9 15 0x678fa152768638f707d2bc3cd3f2d432ca113f15e152718c9294152295a12f268816738cc70af1ee6596a15252827e90b0264868468507714d12641865acae8529d10af684d11f42648d0c398634432c79ad61a2175791a15745299ace82b6e098f2e2c09714fc5c58f32666cbbb6a10767461cbcab62f2bbafa08924263c4859d7446757d2e2c88ce93f17918f53c6187396ae0b722c612163d4f14f5c4216f0af23b5a11911436842959d3442f2a982a4e763c1a261d931ee529a10810be986698e71da28e63ca99a2838738c3a8e1a639d8f090864ae2c3a169fb8a56833c228d38f711a4c85f5935e45ab82173336c08b999b704d28cd88d6855d0ed0ed2ce5e5c515d704715a10ed6d4284b55c468428611a3358b6841322944d5e5a533a689822d6132d284c831c9929c4484c95a1a661b223225a8c98a10a166d5d19d187322694c9b823222d651da5685790a113f64431cb52f22f2284079284af14631c5d8c91f45ab4ab88c795d1c10a7ba22d58f33620e2d62d5935c5a517133abca9206d11a64cd095b27e12651ccf64423433d9308d43da5063d916859d344d5)
(br 174
(k 9 17 0x30e46cbd1a319b5c5250e8bca608b989f94761c69d8b1475a433ca997164c16ab494718a1822fdd31e613b5a58b66dc5061ded1d31712b66abeae88c38c3bea1aaadb9a066ab66abba2ce794c0866de5285b319a4ecef1aa334a10cf6fc11a6691d47c2a4c515f5e5dd0a3977795c109fa46564b5b9a608508ad95318b147285777445dccd8c50eb0c73349d9423365dcb5b162ee64979774284f2ae292b3209f982bb8704c10c9bba715795a439a929c5182c08608cfb02af860866a7e3143351f5cc5dc2365e8d509b1e631cc99c12f6609421822769298a18eb3b360afbea1477d59b39a19a2fc79879a76e29823ba39a2f631477bba60a4ac5b42342342bc8ef8c5b665e4769871c43143cc6299a1422fc2fd1317733428466ab60cd5dc469e6a38c38c553c33ce085eb169e82fd8b0cd70432c778a117ebc85a98a9d9820c50c55c59313f2d2c58bd8b49a119a2763354762c2857913b64cc10a49932eee88e2af20509e66ad3f20e64d7161c664bc9711a1332e8ab66a8b88bb9871420bf61cc9ae22eed0b822ee6fc6fcd9ae2326d09c55e4684bcaf662c0c751ce733653c27c31d47334744d0a7630cc5495a515b2d20c315e918d5a0e18744d93091b663b4eb524305a11a10afa662d27999347448cc5850982758878a112314f684af3153f0c50d50d51a67ba462be61c5ead60fa304db068a0e4fc4fcf70d9b367785a8c52fc2fcf324d3b62464c30c66ad21771422e879a161762a47d08599a3cc8d0bf0f31dcd507590b1dcbd0e98e99e61e6918ee578c984f99a3acc54fc1f45e8df8cdab62b6b48579e6305e50f29692f43345d2fc66c3550f123196838668d0976304f70d9936578608c51072f4bf0bf3cc930a90bb2b6668ad9aa19a26cc10e7342628f29d85487d0eb18917e8997a334186508cd354334895259d)
(br 210
(br 146
(k 8 15 0x48c18f234c109f13230e56cd511a18654861942126724cd0699861d630ce71aa6285a88e9aa31466982368678c915b314314cd0c5674714dcb0e40b821d137ebb9b90df96a724648cd98abe8df8dca7eb58e48ed14727662b42073d8b2f6d0a76276cd84ecef19eb5831cd099a2bc6851d51dc317d0eb51c9d87189b146bbab60811346284ecc51425e46d2fc27c50d775dca39231b666c2d4e713f17b316dc93e7586688d13f27c50cd51ce4d8c388d09b334314e71aa578bb8608cd16a3149f0609ee3bcd54ec3545a86a8b53051d63d9916b3ea64cbb96934263c16a234f51a1474684c7b164799d1a128e1ce2bd8f2eea184899a186629a21d63a2ce8668d9942f2abe39c284db3425ac6a8c1246e08685c15dc0d34fc305a1246e0a9e5e419a1ce759234fc6198a15e27eaf8d0b361ce64c2bda163c33d2318f5dd4308d0c737e354cd0e31eabb8c78c118e56c5f82fce7314eb51d71)
(br 106
(k 8 16 0x4497630c519922fc348348c7264e48518bf0bf2655b18a14e0ef224c31365e44c98217e26cb503d46d61c4685acbb15e3e8c39470a1304a706095b4ecb59860489362849f2d42eef29a15e416ac995b4cd990a38cf21114f6453f18f48c0fae0ad23483898f1425a4c1099684284ceaf22763429f8bca8ead85acc7a0e1b624d3f18f48c7455b182c397a0a195e678ac89199e38233d6b0af63d930c9a8651ca3147326b48c98c318246862a1e688798146fa8f351cc7a622d683814ee899a918724f71de39cb5b2630e2f2335231d14fc224488a14c41f461d8f1c1392b5b263a268b3aa48518a71a21de2ee5393f13e19e1a49b15e1de4485d9923e83498a1a2334c105790f3444496a1e432261dbf0a1b1e51d770f515e9f90f0d1ab25ad930d16848d18f2b6224c986d89f4fc4fc5a95b2f26087054f0c74cda128571)
(k 9 14 0xfa3157106199aa484cc7d2f42f467ad61717e45ace2bc2bc8ed044ae23a2a49693441dad083e99d2f21ce15e5ab9227c528c91863e99d30ee8a9208d27ece8c98e350c43cc99a162c715793441ce5a8c530e0fa3159d18f30e6746288d345c11c1075969246658e487389d93e3f8ed41c41d870e74fdc52f47106d0e71c618e5096a16a98813f2a47d07d66476992ce8c38a10e70d37055b0a5674bd1470a5674d10c896a15230e36b823b441c21630c93684346e0b264fc5e4c72f423a9f8a50a348c56593345c526413231ee696b6845ed790685c9123342f097a27e68454b725a42d65f5e1342bcbfa29e678ed09f31d3f14f47c3b59d0b5314bc85382f57705e94ec38c21ce294ed0a530c2957916aa1ae211a19e1b6528da31430ccd0639ce33cb514f0c31c4508d093228e3429dad62865a97a12353c14aa78c318729e5ea862865a85aa8eb885eaf2e088e85ac8d14a734c30508da31446b0e0a12d646af2142314468a9045224ed06d2641424f96acc83348f13d326c597918a18aa788e9770c32e22484499aa185e51317733547344c1)))
(br 102
(k 9 16 0x1a136a488c101746106915a3e979714928184c10d26742e97ae084fc5694f17718e28657867a7e9289296ae09023420c73dc5d2861e69f86e412440891675a101a69db3a4f869aa630dc52b47c4e09a10c56e5251a1089704c13442ee27c5f912276528e88c3912a49a217617713e448a12fced0c32fe5298710b5dc5a58f34430c294439a2d195a0a1775796742e227e30c7986194727d8716a568df8a398e27e798b482b553276d1852ad6ce86d8c318e3cc2b4858bac39a2f686884f9da30c7344eca19a227eb58a194e5e4769360930891267b9a279827ca747cc10af17104fa4642c50c9f9b61dea3b0e5e46094e10f4ec7794329231cc309b1e642c27d5b0a15c4b535426c6d8919ee3bc30c27c4d99b3bc578bf04db1e31e66c9f3dd3b07184f9ee2bc5fa7633d7718e0b59b66a86aae227c35464c9f63c5cca189f0f718e9186792313e71aee9f87783dca11641de62b722ee5e4c751d25664112d085fda3664be8a7b22402644245a13a207d32466491177204ad0568815a4c509115ae4b3a04fcce8c22d4c911f224ad7141a21a2e4868ad2ce899842d3f2b46742b5a13446854f7b409b18e998c2344768b57145d4842769087d56b1925f4284ed524685790ed5c41331a14fd210c316acc9923324881b43914a3254907d142675710c32e22e2e086d88392330d491e4ad064864a421e4ad03e95ab8b8a036af2e091f1e605e49b4ecc306d29d993044ec715710315470b563c9f1644fca398e33663c66dc513f5c5c149581)
(br 90
(k 9 17 0xe23046a8c4979714c88569893726887146ad7d18f645b30714bd1a2d9b122faad831d891910bd1a239d89063b666ad7d7146cccd92349431e3cca3b2231ec49aac3814a5eb1234429436afa60b8207a8bd1a2c48ad0c3b3664cc4afa31251cd50a517a60b82da8658369421321d658ccf1ce618c50678fa264cb2a4132798cb31c68b1231238c314e709fa36678f3050b12658ba01f4cb13f314a9079b0e196d190273827aad8aca7e2a6565312d27398e32459c3dc9fa761ce8e8649692bcd10c73b4ad0528d11b4468990e70af24c6791227c132639426083264ed871424d87388e89b11a608af34442c6098e2264ed5b2e26a87a87a94333c5f4619ce1ce33c6195e1ce1963dd7716b4fd1d0f71962ee718a39ce9d819248cc75dc5ddb31872b6a385089d98a26c33d435f443d530c919ec78c10c539250d713ad2566427e3683242e9521872a42b53f0c3b3e66cc998e38b8a13139c6589889f8da7193205498a38c67a7ec4831ce715e36663d3f494132738cf30432c152568a398e738798638a92b4e319e34619639d3b26631c19e79a7ec4851cc7ba25f431e9f94733c5adf5494264324738da60b320c39ce314678c90c730e609734fc3ad475c414f6247b89981c4c151c7b860b0ee2b825e8cf93f1ee38a0c9715312b4196918cf20e4fc15265a62c4a92c084fce32b60cd9ee4fd813923b4c38c3afa27e3b4997143cc6188e8c3714ad0e49b51c448c7d0a20c539c2a4508f533c26c8e9a2368638e726431c23c1c5430713cc5099e5283b4cb0bb8ee3b4cc99e3826891218e2256962521)
(br 54
(br 258
(k 9 14 0x14a1867b4990911c92b64c9760a320ec486453f264bd1920a3624c509d8c313b12330c9934c628c913b27e6d843c7b97a6895a0f52645184c94a3243465d8779866da66738739865e4c7061a925e436cf534c64c9f992344ad030ce7192344ad3142845683cc4cc9b36c638cf1a2529821773d46387a84fcf531c688d32b45085298214262a4acc8c48c10348fac48698712b4bd19231464431659d912b459da10ad5e4d10d1305c50c3a112f4624d11892112f4ad182da81a2c4b6a305990474bd5e41c624c6397a345890d9987064388c38725eb8a17ac48449893d4ad1c5312608d0a4ae0ad21250c7284e70c333c2362364d8c7624bd11b18a494a50c70bf20e8d93230e264294f33241222ece70b19c62fa51d991234fcc713f32447c3bc8fb3211f31c9b17a30e31c6253f2362463cb825c4db0bd13329e488c318b0c759cbc91f1c14c4990c313e3c87789898e47cc9099494d32b40ad715c11c5382928528c726415a1c8618cf0c7494a5192265990ad1425e431c9917926cbd30581)
(k 9 16 0x1ee3e95a355a1187644c485f431d892f46485d8c517a6d8bb1cec387a98e1ee648648c49ea6988d8d330cad030b0e1923e9aa1aa295257042fe2b45fdb331e624adb421257059134441c67873a4a24a6984c89f09f8c7704e705d8c7704db11b2e2618226474991eae092513130cd32b427e38c758f361c0f5264ad34c30d71324167264d3018eb3931264d32c64fcad0cf46cbd056869b26e2833ce6b3ec4a92c085e8488248711225e86895217a2ce488f3152618ad9420cf1b65e8c32958909f90723e5e93232431283867a36628998e319230c27c9991d186698b39c10bd6d4c89a256a4213b132c49671f5324344c509898628456c68a760c339c1ce689a6df84f90b23a23a6886989897631ce716927656c989861471eada932c38648c709893f0a87390b1e630dd3131645332b45ac61868856cbb0c73245f0a759c5f8c321e0ad146688c34ed8715b264b89aa0c32342b6489aa2ce2b66a9321ea548bf14329430ce089fa862a67a95a18650875861a4620e3bd3b13b27cc549599))
(k 7 14 0x674c50d53226741f5892f43152509297332263da11a1624ce9a20bb23431c538bb15e2b629d8731e56c689762bc913541a25d86a95e2849908d2a41332ec5791228e2a46aa4a264c90a3857a762a5253121745098a1a252b3233a2d21c4988a4b3a5e8a5026cd315e325c115b2a42f4a52642d25e8c4a622946798a49581))))))))
(br 141
(br 163
(k 9 15 0xbd0c1234eb060b3ea195f18360460d9b3ac286608eb5ecb49961966282b6598c132c2ce65ad26885a48511d2f4688cd16932cdb05a4db1c4314eb2665e86db4621436ccb1e617a314eb0a513e719520992bc928a1214db14a3cc6286d9a23f86a88e8af6042f23349f2ce658668719665f453d672f42cc75a926997e2d21692cc2cd130d55a499a26b386a8999667a8558d52bc574cd0ff314cb09997a5f4668578cf9ea5f44fcc78af334ab0f524cd30b304948d2be598a932c5f8c51a675a0e14f0cb3fc2ea599693d4d10cb16624a4699a26615ab489996916963cc10ba8992f58536c36c469aa7b8509e51265f46646e59f0c52f2574eb0a99d6b78be855a862ea71af62ea38cbead265835492ade19b282bd97d6f4342e28a79aa5bda50bb941334758af4fc304bc8629aab486b57928623a3b4669696e4798a1aeebab1e0c5aea5e8c50518f3284c10c15f471467d75334334608214c167c67c7598a92b021e666c18166c2a541215c50cd3554933c1820a32d422cc133c33c5197a16916a679660a133cb398a7f85d4cf0a370c33d9f3342ccbf05499e30433cc53cc19a578f534c574bd8f31ea6a8cf93f169182b3856afa3424fccd36d1f)
(br 159
(k 8 12 0x6d94f1fe18153d212f61b63fc38d4f3068785ccff17e718cf234ff1a331433cd35ac644d996b1e567c3fc6db06af838d5f07199e7588799e598eb3fc698e195f1226db4e5394929e6d8a78e32fc36cd31d6136af863c2854f2fcae82fd4f1d6a49e61265d8b33445a46d97a15a344624b330429cc509f282669fec382342c9a21a26289b15f3ac5f8d51a6838624db1e63226241a66a8ff6e42fd1d5ac17e2bce31feaface1aa0a0a1e564b333c156ae8a72cc7997333c6882f47a967344679767f83fcb314333ceb0bd23e69815ec78c499d2f4cf38d77)
(br 158
(k 7 11 0x182182bb8cb1a21ea5bc579b623a6785a8ad99b49456ad22d2bb9a22d26d8659d616a63cbb99e7f854d53336b78d52cc64c2925a96667867b1619ea1865ace2ce2babb95311363cd341c1d6a99595bc575770ed63cc39423361b63fc6e59b5bc1fea0b1e2ba54d7715b61cb314962c30cae8af59d0f)
(br 161
(k 8 12 0xa797a2ccf519f29e668af36c33431eb19932f65a54f33caf85ecb78f72e667aee2be53ceb2c65eda70a764c2e666d7f29e7b82cdb9326b38528ad0b533cb385ecf730657cd15a430c29ec7857ad25cccf060ad234a5a82ad4f5eccb0d15d41d6ba96f335773fca7ad264c36ccd1823146a8cb0bb8bb982659693fc29cd30bdaee182b499e8f829ca99d62ec292ba866837ace524d115e61824c379862bcd511f2a62a6c7861d6719aaf9a616915f2d4c99fe14957cbb9863465e4b799a2f25dd7b33d07)
(k 9 13 0x3d4669670b4986879770db06d9ea7b8558976acc31b62a67b9961b63dc32c6dabec08a995f2fc15f28466b020ad19a6d9ea5dcff023cbd36c1851bd304a136cf70a11ee5f86d996c7a9e1a65dc2accb13e59c59cbf1b95fc1a675843996c7a0e1fe2d633634ab7b4e5f4cf0ff61c7b85bcdbb1211f69d750cf17a7b838ca71ee5686db0e0f7284d561431e2d6679ee0669ee67ade0f736cb5b0e34a66cd38c7b0ea786d85399e8fb2619a5f8669862be658558c334d9d16f2be23ccf0c799a30ec99aa2ba57c54d8f18f18f674bfad61a6355872cc64c678679aa5f434c4d9872be66af21fe091354cd1962ba69a3e83a920afaee5785cd5f2b629ccb1bd5245258716918f17732d790cf3154f0e3156326ce833c5997a2be658c98a79962925e99d29da70499c619a75853cbd36c1666db1ec38d08dc9fe3ca2b4bd0cf2a6c7856ccb0cb57467b3a29e57aee8782a667b3a2bac28668ae91ebb8ce8d15a42a42c6658af3446697714abc8bf9530c79a15fd6316361c3356f0ceababb9667b8688ad862abe5e4cb0c31feb78d385ab1e57ccf0d114930d8709f1aa196628d119e2be5242be5eb3a2bc1bcbf96f2ee65986878c1977169674b183156363c5a5734945ac698cf0eb5dc32c67963163314ff64d071750cf57433c34d495d4c394f64cad9770b5193306d0aba668326548c53fc658d35ec3fd6947d41)))))
(br 162
(br 161
(k 8 11 0x4ccc39ce0c79635c4b799ea789f8568b898731e6a8c7982a79de2ee5bc684bbace53c39d3f0f73225f4ce99e30e53c569de9089d8bb8b8b0e33d6b2d46696316334c58c2d65a95e6786786a8e758cd163cb486456f54c2cc5d8b518216f34cc30b31265acd507b96618f2d46a95e678674f527626634c5db1e1695dc6795e68ace838c98b50e758c58c29c739a67687385498233c5ecb7aee5f47059353c34c648db163355870a78a516a305c15a51f)
(br 181
(k 8 15 0x21ea994e10b36d6770461d710d351c36cf72ba15e5ccd1069b42344bcaee1935cc36cb88ae99ec098e18e18e9f96729e18e898f70c795e5cc9da1e6a8638638c143c26218667a1e18ec9ace19f43cc986898234cba8ef5dca38504bb8d533c5dc60b427b996059c67952639fe51c33c675773dc5dc61ca4a1628e5dc639672bd3f3cc18e608608de9525d464cc70c15ec1c4ba8c12bc2d4599ee1b963d6333c2a65488d34c574a48c10d3182658b883eb3a4283dd530c1575c51c95d4cd02359d19d265c113b18b2ee5ed9d0af63c66d7f684305711bd34a67cbd963182342baaf26881324ed7930e675c134218f68571046b3a1ead08234f531ebc8af34461d4935507)
(br 131
(k 9 17 0x45941205531e45c5633b4bc8af32c668504e70c7aa6539a62765c410ad097963c59d9b2ee54cd11711ce126ae8b89da29c32cb50b8b42bc866dc12f22ce1fe738b3b1e5cd71344c10cb31e5f424c658d69ce568f69913442bac0859d9b2fad09824c81a6c09ad322a993f1b328266c356a0ae215e28269b1eb386cc3458f59d877142e2141685670af2c62c64db1e30e9d88f98f54c933540679a215232d331b35e55b1415cd8f1bf31eb7856c6ab1e2b6beb0e0c39325e55b2822b668aee0cd1871822bcff1aabbaba31e4ec18660aee5f42042b5792820d3504678feaf2548bc8bca825dcd16cc1026986995233c668d50cd1691f4569a257ace0998a55dc6acc9af2d9834d691936f47b898adec7aa6ce89d8ce91f5bca39812e618b5c49d97d0e70e719e59b1e1ce9886aaf2b1863d63524504355871870d339c8f19d3226e46a9c15e433c698d098218e6aa3ead88797711f336645932c61eea381a252b8a2f2605475bc34c34c609d6356878d59ee322c0963326c7aa619d504316a0b661a6df8dc9c15e4152a09794c4aeaced3810aa0ace694be9811672a65e433473859caf33c4d96a1964c8a90b313210a13254ace063b82598d096959c685791c4d17141ee4687d068ace54cae99a08d59ca993231e342469522959d1631633b46183dcc3ace33ab496334428e3cca98fe30c4d99a568618e70c333c51cbb8ce9c55e55d0e719e548c799d167684b49a20e761c2fd5d2f2b8982bf876867a421ce33c769772a6548152a09a630c10f39cd19023b4cb2b46a87699a1ab2decd8ed30ea48ce8f8ad2322b38dd8569a3675a118f19d54d7934575)
(k 8 12 0x2d228259d41684685a315a6e45aa82b48768b548454d7907396a30ca095265866ccb5240adaeece9960c768567018ed096656c67996bc9a2ba85e490ace684ed2822d259d871aa62dad0c397959cd129261d6728215eae8cf0d10d54fc608b395a738649ee187484a48b49673442646088d574ff1212921f4242bc93211a2643e8cd57433434ca92baa0a3ece863adec3a8e132ae8c7a9e578b79475d42bd1f11f11f574a7854ace608468cf1367b85744da3e4ec504e198759d3f5fc2bc53cc719e18e126c39671672bcff0a498e4ec7f8568b512663ce715e9f8166b3a7e0cd2b44d9a609134c6096729c2f6ae9790d553c5c4ae97959caf0ad182738244d304b9aa244b30b339c538af61d1f64cf3))))
(br 144
(k 9 15 0x1bd5ac69d230eb64d4929e4ec23e3ad4f1de19e64cb492eb193316934c5d4eb39c1922765ead27b8858d30bb15f15f61d3f13f14f61d231875a41a62bcc917530d773bc26653cd31a22a653c529b60db2bcc93dcad0ac8bb98753c5dd753bc15e6d868a4617b30e9da9e1ea344a799e29eb78698cf0cf294baaee7b8c99870db5a429eb49a61debb8cf47ca30c908505990a73865a3e0af196428ad3ddc90c90ad3dc7389197715f3bc9f9a2cc87396a2465bcbb873ace57c39d3f15f3bc64d1f5d49950c23e3dd431770cd47c19230e688cd5acb98bbade7fa921873fc61c7b8c35bc6987b95e15d3dcbf0cd0f736c57a3e39d3b1a72e61c1624624ff1731426391f61cac856da32663456911d11f3345ad3b15eb3861c705770b56256b2e6a4a7e7986756719d63c6656f2fe0fa6cc2d417ac3b12e08c4a3e2142a952294c988516a32630ede8c397a07130cb5625790714fab3643cc3af2ba8e08618af9a6bc95a2d610216b66cc3b7a5e819634c492f48d0eb21454cad67426611a5dd872a6112b7b3a66a9207990b344c484f9d634d5b1895ac4cc345bf564324738b51a21a2b585996b3355f4fc2d45783bc2bce73d4d11921a21892d458caf9673442ee6883896a5e9ea6782b4998d11327a8344f55d4d30bb93367cbd8be8cf58c624b1869abec3867ade16333cb515f30eba9860d32f41166198a758618891921de3ac6790a2f25bc99987674cd50d07)
(br 135
(br 146
(k 8 11 0x1ce16730c3fc73873986508738c33141922d25dd6730c62996a78d28de8d298f31264ccb58c3fc334af18f2ce658468cd15f29456b8214ac2ad20c315e688af859d5f344cb0b56157550458c2b5690d2b5661cb1abe18b5cc2d4e75742d2af8c0aba618ad977177574a99d69e8c38cf16b31cff31e18a73ab618e2ec644db1ce2e664419ed684fae2c0883b1e66abe2b639ceb18b18a18a2ee7585dcaf3359d066ae65086284699ac08629ceae85785798a1ce36ca153d3f)
(k 9 18 0x5799e504638675415dc9d8bba6609dababb9ee13131d630568cd59c31d9d2c6988af98f5a4bb844cbb59c24c39d633acbd1772c62ccb39a216ac285e8cd1326255d1410c4b1e3dc63ad6392bb8c7afe5cc5dd6f524ad8cd96b0b7b36bbab2ba819ec48cd21636c639774fc6954f14f58ca99822b6276bb8cf0cb4ccb1899aa653c19a2bcc70a71ee1de6395615e5d858d3105f8a72f4cd33c66433457b4a6da7e0a997a099684c2abe18618ab19a219aaea8256cac85e82be5ea822bec385f8cf5ac5ad994c41f55d077b325742445097a66a7eba9aa0e7664b48b1866ad2604738b1a7a3ad532b619a4f55d0e727aac858ccf2262c635458ccf05496616363c58da731434e6297a18a6aa267385749b0e7136b19960cf58caf1ab13e58c5d4356af99617a2ea62ac6739d61521962beba860ccb0bd34432dad2e2b1b561535d4b48b59a15759d1672ee57824d692ba61c24d7509b2fe5dc5d56726661cae9da73986a082f4eb04f9d631c9315f2b209b57c2cc2c62e936126539d62ba5798a344e71312ac31c578cd5ad3f36e5a45a5a535654d77179356af8a09db39e1a2c497963c574c797734e2ba345892d6cc97f032c6a857b3aaeaee1a2c797f64c1bb57d5d6040c51e41aa6292626d5d0eb56d8708f9775746aaf61aa3442ecad857abac184f9d6346176ad95d5cc354930b9abe574b34fc32456ccb17f34e314e71e52f268830ec198639d890cb15f30cd558d3b0389a5704ba8c396b15f2d6e28c090a988738ba99e8f87145d4cf2f4574ba96a38a214619a22a666af20b5112234cb09116a16a9899e16a57430eb196f19b575792ea68858ccf2ea52b1217532c648cc9a22f26695a1412f2ba8d1abe1c95d4678d15ac5acbf95f604186b59534cc5d58719b5ec30e6197719e186a9ade05d2a45ac549792de5e86886199a324895759d52507))
(br 153
(br 131
(k 9 18 0x34218727c658c796aad8b89c12f218f34d6718f2ceb1b7a1aa674c39636941922d219aceace16732d993025f84d8ef1822f4eb1bd1d643875936b48b3ac618a13639d316641dec9b0232210e2fc3dc9f156b499ac785e99930233608534434c81674c98649eade810e758649ea428c882ac8163ccd17730ccb5bc5bcc09995fd5302f57f66c64c64d770d5986b3a82ae86f45a95d62433a669250ff64d832d619ab387386299d0c76242ed8f3fc3fd6b56c62c2f4c1b3a19ac78322c195d674b49ceaca7e3265ecb49630b79861867f8ab3d431eb1ae627e5ecb19872ee27eb39cea183446987bafe2d25ccc16fc304738cb0bd34d7d08b35431e664cb1ce34d6716917a1ee4fc5a4c12babf8b49aa66839c65aba1ce7f8f519a1a632d674943d4cc8cdb025cd6b51c63c2e69f98f624ce83555d2e637ace981332df86a8c71a22de574b99962ee73b262de6acc08c4b323326a8bd9a6cd831e458d3674cd1bf0e764c34c850cb1a65ac63cc99a2ce8b797f2d6668d58c782cd3f5ac5ad472de469aad287f8664d29a211a3826fda53556b16b33a66b0e0bd6746f4ad16a33434d895f549)
(k 9 16 0x6095f0d52fc4fc29caf9aa51cef1fe050b02608478c134cf71530f751caf87b9772fc51cef32d6b1a527e64cc38a390a167326c793f2be0cb63caf90a27e0bd284d569434ac7aee738738c3810a98b3273839ccb5a55f1875dc2d273a9e0a71a2073354b318a7386a97616939cdb4fd0b0c99a236cff1eea182a67b864cf753c53cc732c2ba9f87baa651d811fe2ce28431e9fab657464d4f14f50c2a6c28a195366454a623ac53cc339c39d493cc18261c32c7aaa619954d6739c5a45bd533bc7b8778c99fe1b6758758ef0db3dccb06d8ef33436cbf18a35465b1e14230a11a2d456ad218e75b82306b39ea16959cd98ab30eb4869ab63adc10689863acc51815c40da568b396ac28b49850c9b0ac08d12e2608b38c5574e753c2fc27cae95f2ee6684f98e17e6a8c38c3b1e302af9262ee0db574f70b59fe57cbb98e3bc31ceb5cc56c3fd831871feaf9773d43fcd98d9a9e16aae85f8d1182c183fd5d286bb8a1b1e1a31ec3fd43169322604f557c1895a4b89fe60cc798a73a7e14262cb38738ae9fe5985285fd812bad08528cd6f4c11730ef1e6c08c59ce34a604f515d2d67fa7e0ff664d295d5dc714575bb39e3025757f17f54ceb51d25))
(br 159
(br 146
(k 9 15 0x638cc8deaf66f57b38a5ad911b9322cf8918dc9a639d750e71b634d812c6b385ccf750c614c18ceb121cec7850b3e3fcf30f33ac3ac698f341c604c498e20e31e798c7b2673b0e1fe33cbd8638eb0c73cc3264d9cee9833c3b9fe41c5d4e73157313b1fe17b3cc75a8e1d75c4a3851d733cc4756b31c2d4ce8ce93e27662a0e1662d426ca1024cb31362d4eb1fe629ced2ab637262433231439d8504da7668b1209b41c738b3049a0e39cc563c614e0b06ad977286b48d1834d810c39de918bab22cf833e8e8e719f27d8130a624334bab226381ad604b333c0f6c09ce41c604e32d439ed09710c3b025dce18e9b0a644c70499a648c3925d9fe36c3d4604cd15e719071d316a73b3ed28774c499134a688669851852d5c509199e2fc698db18e3bc1ece70e71eaa18598d9b2283b82b4abe2ce286c883acc88c7685c119f6243d45096761431c738dc8f530ec187a9c730eb88638f55dc31454a761d667c39d430a15ec68439d713158f6945fcc482d58918a304e70f51cebb83fc59d3b624625913445fc628799cec79855a418f6fcb5b8233ec48c298f0ff314e70e730e685716054f1772e2332d698134619e312684d10b5324234cc8b53426082d5893421fec198ab48694cc9a15a4c099a19d2ee648a106791a608a3850a7624ccd0af09b39c0812d4e724cc48a109b1e64698a758af9ab0b49e65dc73b3a18233462b0231667426cc55cd9f0a10fa2be628cd0b50af902628355a518a57ca139c27c0fa5798a354668a167457cd98b8b5a326d096b19d5dd7331d5d)
(br 131
(k 9 15 0x13b13b2cc9f058d0b1e64587ab261eab38a48b398e18e5785a4c72cc2f61648d18e5d9fe0bf1895a4ab15e2d2164ae8b52ec798bd9691871895a4f32cd3b3441025a8459d624426c8b16adf824c8b3ac2c65aa7616ab38ee1a53b4c3af627659d7f0af96a136c385aaba468205bd13b2d4c385a91634611679963505690598b495e2d53b0ce8b20ad5a4182b491a2d24296602c956b488d2d4ff0b32f629c2ccb52d2166499ea689ce19111ab595d2d214e61c5d9410af15f2ed6b14130e5acb33d457c51c5599d504c9967063abec388f8c295e5246f4bd5ad311990bf0bf2d417e48956e18ac96b5ec2d424d415a413660d695753b35434460462c5ad931522ea62a8233a694c09321a15d4b59912d25ecbd0dfabec3a620599322be324a71412b50b05eaea2ceb5a8e16767cbd8a0ad2366c39ce7a95d0d385e9ce3cd4104997a4c8dfaba759a60b31561567fb3a1a63ac850b32927982d5ad1733b4b58f62d22cc5f85f8af3cc5cc1fcf331c4d8b99833ac5ccc1abe4f8698528ab13e688a711f19d5a4baaba2ba638b542c5a4574c715d2be5385386496ac384d85a91a29d6b354cd)
(k 9 14 0x34e34c694f70ff0cd3bc69a4658c47415e42b3217aae8ce8c569436d1f1895ccc7069b4a34a6382f4c742dc31771a211d26cd35ec31c7f8689ee5a8c48859a22d4a08ceaba18e334d1873873b4e574a4b0e1cea08ee15b2d442cd10b5199312cfaba6785a8d10cd61d690675231564d8b388f17e2bcd30f71671ee1ee5eb3e216bd99e1422fc388d309b14942dc115d4f442c42d2309134ccf31c14e6391f1ee6d8c984daf62f6698cd06997a2fc5592209129ca395e1932ac0c23e8cd48c64cd331cef5acd51871a71ee538d129e0ab33cb50b529e75856439cd12d61cea7b4abd8c385ea9e2ee68ad2073b7a68cb49a22be1ce5a96961c7685a5a131e39c17acfb126454f2b41de34a3dcd307bb4a7188f9b6cf839c5dcd16957b0f71595fcbdaea29e758b526439c4742bc9134429c5a85a9eeb585ab0e0e763c34a738f72d54f0ef1673bc6d94929c14e669eeb58538f715e116779a20da34429cc38f76954f16acf853ce72461de678919eebd8c38c4a9e1ea68ad26aa862b22ba2eed298739ca7b2661cc186aad6262c4a920ee6ac9194f34ac0866ae60c519a469a35fcba8c3b120c56255d2d4366c4862852a3ed18c4a86a783158916a2fe5697515d6754105f97f4ec739a2b48d196b17559c59cc714130eb48c3863d6b694bf8e0b2631cb4a9e34619a47c7f88598e2fd6b19353d4970c15d59caf19d1da1eea78a7b12508304f717e2f810a5fa3a0be5a89b14f18a564ae95e738699a716b3dc504e718759c504b5a8e3351f30e39c2d51d07b99ab98ff5749304b97e51c56d1f2b20bf47d4f0d129e7385a4b3a9e29e5a94128e5795a1912baac9412ce15d47461d8915d30e85b0214f2ba5651d39cb998ecf86754118f61c7f8ba8ff51ca486386aa8eb583dc63ad634476ab2286326b38679ee18a15ea199339c63a9ebd8678598a907b314c70b52fc284e73acf3)))
(k 8 14 0x608b38d5a8e61cb98bba7653d2511f354149234cd136838a48494b30a9524ff2824745245099a53c0b5605251873054731ccd983326625670668799822f53b5bc3fc6253b5dca985aa820b5504acafe1a14954f0f351d690a38cf17a658469822f4a3996182928f30ef3551d1250fe34ca099a5644746154154c1a22ce659fe9e8b58cb16b15651d07312a48d0993312a7b3e13213b41cbd1592d42f4d50509aa3048d0d396b20e33a685774ecbf93615e3ccbfa9e1253022f54709b3549d8a39828e8678598cf32c494d13fd7b))))))))
(br 174
(br 142
(br 146
(k 8 13 0x26e30a62cbfa7e738a9050a7ec087b8a94ec26c51cc10d15fc39caf0a7996354f70e731c51c66ccb3fd7b0d10d539c61ad22cc6094b1fe6243047fb0a6587397930a6386ccbe94739cc499e3021792d4e738d5f0b33dc55ccf1852fc57a8e0c13dd870f75bcaf855c2d29d9573dd8b0cf18e342abab62d657c57d736153f0be97e32c5f4b8aaea78378a38599824e8c48bd8b3304950b31aa4c8c58b3344e734c2eea38e70b119ac080e94fcb160473b0a1834fc4fd85312508614a153c2ee1922bc558b14fce90c2b02684a15cc2ee9d953061ca1334bb8d51932c5575e41629f94709fb025089f85dad29d8e70bb0a919aee8c31625d55762cef)
(br 230
(k 9 15 0xc180e25eb4212a60ab61a235433c33c8f92a60b160c397ad0af223e55c304a15fc604ab88f95736c5fce71571573045e4f368435e5e5a132c46c79b7a5483cd1f61446c6a9475e45e4e964c3428f8cf0e70e73ac5144a99ebcaae5ac5f455c2f467b26bca9e157302d08c0b26342be86aaf25ad5b1a12f223e6085e5571ce2cc55d1f56d8902a44a99e12a6093f55c3dc9fa7613f5ac35460aae5e8304e939c2ae7985d85faae748c09821e6c4a3ec58a393f0c13cc64cd511f28e748bb9815acc4b0a6985fc23e6057f4fc39c56d3f0c74dd933cc27e1451751f64c4cd373a430e182c0a7eb5862c62d1f0e753cbf98219368464c12a60b16a299e19e5fd3f030e8f982d08684beb82c4869af2adaae85817a38aae0eb2b6ab93214f55d890685772d6c585dd8956c23ed0ae619e56d7911f614d509f98b2ee685932fa1bd64d8113305e9d6c98cf5e464cbbae60e764c64d3f6145cc5ead61a162cc38d0ae65fc2e6c98cdafecc85dceb34233d790955f5573a4ef)
(k 9 15 0x3249d17a748b48adae25fccc98246c32c4691f0ea3442f47ba36c48bf8c597f664d284e8bd6240a136cc15f557060cc39aad082f4e97943a43a5e51aacc9810cf0997946ab12328778b3a360d53bc8dae62fa30eb39732e219ebd879b166655717d0e72aec58684d559cadb122fad6ae6d09692fac398114f2162e6b897d18e5dce93bd9307157b684be871593605670b3a362ce2d4f316735589063b2642c6257d1876942aec391b5ec5f44c9521aa30e604be9d2624ef56c19346c711576244c8d89893cd7f8542641b6abb123cc5f4b89d2f28fa0f764c61c285a1354684ec84a8d32f6d88c99aa7986054746c2642c5b11aafe87f9c537a51cbe9623565eb26326193685870cf30ed297d55cfe9d20bd15f2faab9d22ae8d83acf323636219617a699d6ab8135a556c99794342ab91f0679e69baea1aa0af12a6cd57684de9fd3cac4af21a62f634cc110b08f9de648c10296d9b62c99a65ece90e76245ed1b077874a36648c30db3040c15cd3f15e1823a51f1ce698608afa361de46ce91215fc4cc7bad6162694a5953282ba88fb126593a0658cf3a43a56b2c4c4828451ce91e667869a3e1fe1fea38f723e658c98f3093624e73048d14723e0b334cbd8bda9657d7514b2d6c48c10739de1af26664cef4fc4fc85873af6a08638bfa6627ea0b4a61c5fc9fabe1bd2bec09b1342a59d21b638c5eccf19b60438d5f0e317e69a365e8366ba8eaaee698baa161a55d45d51f1755ccef0d31756945d54b2e65eda70d32e68d86997b1deb58ba96b23eaf8c981eeb5ae6136c998924c46c7397a1893cc3dd6b47c6d35585)))
(br 102
(br 175
(k 9 15 0x2ae6c446c14b3accb14741d751070b899e2b283bfa6a80f24d89d9571f5a1050a76cca723057911b18735460cc39994e430e8391b2ae5c446c6a9076c42eecc98717930ee29ad4e47d182e08182cc8bbafe604c5b62149664bc8759828d855cc141c5fc6658b0d596f4eccf98b13b664abaf2332bea72f287f8c58bca761d68d91e2722722857941c4e4296ba8d98ed2c69caf2658468698ef27c0eb22ca133c5e4b130432d49314564919a10b33029f9761d6c38d341c67c998b15ac56444d0f2663ac21ea59335dd1b0e58998f261d7727667d3911316b4ecac93335423ebb84793b4e41febf9965ac6aa822b262c4fcc0a0e32c4cc83ad62d66a91b22c1d64f8d51073046596b05d11f30441ccb1aa1262051355c27eab8eb46c1d6c5830d074ec7f876aee9c97e2ee2961ab48cd09d30eb60d7774452cbb8e88e8ab29cb662ee89874d3f1d14e59f1e1107196fab02bab3a19b1833366b48b1c12f2e29a117e5d58118b55c685730c90c748c7f98b67441cc082d27791618683b161de3fd794ed25)
(br 133
(k 9 14 0x798678fa31456c33cf318a41c3156b304c396b13b5bcc194f68461d732fe342bb8b4b5a9c82ee5cda11732aeb88fa664d5137169062ab660827cc13cd570cf5f45f57755c9d8abae62ae2ee779961de4dcc14e418aac8bb945276bea0e34e55c4ecab9591f4d52eabc89f8ab98b302798ba8ba8cf3cc838ba2b63145f4f30c0ab25dcad97d41c41c55c509e6bc89b93f5fc2ccab8a118a47d6b3042ee2fa9db7a2c62fa9d8e9ab2382c5977664276bcb5a2e6ba8b18e0aee5f41e6b9b0e2faa7841d3b13b61cb98b9850b0eabaf20cf3cd8b68539061d7368455c5acb99776855b1a117e3cd8b2ea34236cacaf26ab9a2ee4ec5dc4cd3708b2d69f91f30414e2eead97528d570a71570c72847d11228a1deab89719ead89f93722c5148997e27e2257535443cbb97f13b28aad8b597e5d48f8bfa82658564b5a8a2b24cd370ab97f2de60d591776853927628a5653f0cf47c33c5e8998aca7230ea293f284c741c514156638af17e9f815e62902136b58d096b2742724fd5928464a0e2ee4ecc394108b514aba3e0b113f284c715733d373cd9d)
(k 9 15 0x1253ac3ac5f87f9868d8c10eb11e55d7d2d652ca99a70b351c9c94f46c2c4c133c46c6789da7e11b2cc9d859a927f8a498131ca78b39472bc2fc618af05894263aae2828f9e61412b659ca79752fe7f90f32c11a9f867aae46c564a38838f34fc3ac204cf196a4862cf350575061d3b29e798678d155cc117331658ca78a3aae4ed2569451c7986091b1aa15e7999e2ce17759c4958b4fc5f8cf29e5e4f715708111a504689e68f8ce94917a1592ee17e9db3a33abc98219e23e609073142d6448ce91a112ba86a10717728a9f8a0a3ece9aa2d615726d3b495a50f315728a5bc60446d7d53c53cabaee59ccf0494d115726c5fa76514a79ee2a62725257728a5f4274bbb028382fc9d2ae46c838c089faee0d15dd3b304504d547dc134c5dcbc85dd6b2b613e2d65e8ba2a65aca0afece85dcbfa9651c48cad8ee8c35dd492f2ba92360cad89f91f5cc674cc95b5dc6758726ece91f2b25cca4aea1757345048f8bf2ee5d59d62cbc8b98ceb0e0fa67461aee2ea6758b030d5b19e3eaf2ab9aa15747cbf9821a318e5dc61d8b5d4564c093b3142f24d8a293b17f16b09ac59365e5cd0abab6bb8c53043329d8c197507d5dc1f573734665490618fabc9aa2b25ac918ac93f0c32a6a285ccbb1869db461426385f82f47d142ad9755dc34c6186797727630d5913748c5149993f3fdcf6750717d2ea27635ebf873daf5cd990d19776858b0ac9b35ccb48c5ade61c186acaee1bf1866cd59282bfb3a1574eccd8d69b354c3fd775e45a462d7330e12354d7f0ada46282ceaee5ac5fc2eebfb3ad68b996b079316bb8bbb0ed089d8795e5c14e46ccc18ff0af14b2ae28ec0afe17ebc8d78a12f2b9aee14755c51d812ea2aebbb162ae18ac08c0b16a78ab9832d627e4dd730c116922d8b19d16b28e458bf6045ccce9795dd3b494ef)))
(br 162
(br 133
(k 8 13 0x1d241c2fc41cc716318e738748cb43d7719d0b19731759347c61c67433cab64c83818ecea92b5a7e1cea78685791732fa7293f0ce98e34264b0e0955f4cd8638db61c31d7333a60aae18330e0de264ab2d6bb8bb96f17734261d575ec1635f5770c9ac6c38c38608ac9aa83ade32630ed082d5935f5575e45bcc38a361c9c8f316f41cab0c119e4e45a88f9e6ab8b78be9a155c5f469a0ebdb162fa30e62d5753c19d5bcb5a0e2d6c38b597d17b64d571572d66c4ceaeeb995e1a12b6ab833e638b796b2bc5ad871872fcd50ac96b15e6a9a6838be95753d1318717b5ac33cb98d0b16675571a159c33c5acd0b0ee68af0af62cc388b1f44484591ace9aa2a433c5acaf2d433c4e4748fabea0e33a5acbb95743c1cd6855753cc3)
(k 9 15 0x51c7398216b694c59aaab8ab8ab99e7984a8e73a428e898588c139c9f8cf15ec984a8b11829c84d8e70e71b344d671ee5bc9fb3a08d3cc0c136d5717d316316d28c5b3a2fa675871af1af254ceb26799368f8674d51520da12a6a811f5dcb4b16674b59492e64a91ad2a0e019ed0aae3e99608b2c6688cf15e12a60a0e12a6741b47d3cc20e1fe1fece98213b1ce83986688d2aaec0b826f579305e50739829e8d09794e43dc5dcb5a0e47d9d32c674838838f30953fc5dd9d1d66099e38212abc839cabb429e88f96b0f7057ad6838e723ed0b3a6a91a2765ac1664695e20e6186a9131869e8d09410af10215ed98c95dc382b79a15ad9d1073acd316b1931ce3dd7f0f75dc182bf8bca72a783667595b39c284cf55c6749d856dc12921fe5ad9d316bb8ce8dfb4a1a5525af3165e55716b33abfa0e19341cce8c98e75fc64c69cc1977674bf9e61bf2fa5dcf333aaba3e4daf619e19d1f4d10ab952648b1050ad62c48d0a10bc9a155c5099326c27eb595e6a83624a8618cf1f4b10af12a2c4d506533a2240face92a649d207fb3a4a8234af0c391617730cc708d2e6579426a8ce9528385e45a59d2c450a720e7254bf97314212ace82bc9db1630ece9732343a43424d99d55d1f03fc6d25425450b3a12a268ab8694d089a6750723579304ef))
(br 172
(br 189
(k 9 16 0x83a7633ea58c98ecafaa493d1ab11b0c51af64c41d9b305790629822fe9e8a59a31936bccd9d2deb0208fba23a4d39751ab355af0c11ed0bf94b28e60bd2c0b362fe5ad692fa296ba8859e61868d9392d439c648e51d24e833c9c91b1563a2ba89a6288d9391d24a838855354324604e90c92649c853d132926a8da1ce2ea33674868d9b46c53d39169355b31671fe39c53c9b1072bcab2f428ec0a01173296e88d597a20e4e4e714747cc1715850305850dd975614ab95e2ae75a8e4e437eab9074ec19331c2bc75aae11a8384ab0a7487a4ecc22614d50d9aae51d750629475d5d152430a304b314262c74a7ad280e25eb8a77433ce937a0c10e933c6a86a9e6c992a20e3aa715577f452c2344eca335633d57236628af87399b51d750a78ff1af34a73a7233639d4708da8ec08d2a3e1e6b983551f52d850e91a515f0f317eabb8ac5818e6085799eab8f721eb98cf8feb164ec2bdd537ab3859caf9823b5854f5a1)
(br 133
(k 9 15 0xce8c998b55c62c1824c8751342d46a8599324e8c294f41cbbb325f55762c55d792fe4a84e826adece839ad0b1634264d7933a1aab485ab7a3e8304cf1a62e662cc99851166a91a26e246ab8ab8ce8fa51864d9d1165f416a9b88b674c2a722aea789a6789c98529eb481ce60b32182c29bd1572724fcc9b3abf993272738cb1a633c22c5a9d21166088f88b067a4660c698dece91a6285fcc297966c3a44e5852e6cc9a11752725fc5fd3f6cc5bc3157f0c51e60fa648d5107265571772ae3ccb78d9afe60d3f674771772761074e56f0b1b0a326614674f35dc66d7f31633a5fd694fc5dd4f2acaf1370df95e20e326738ce99931d7f55c33a638578d299d31d575bc5bd4f0a4ade2d64e4b7a6e55caf8aba9e99a262924dc798799823a45245bd9d41c4dd750879372eece93b13704e9828390f5cd3916f13943d7f19f17d694734bf8285cd2eec58c50c14f59918b5e4284b3860b160f362d7918ad08ba8ba93a3159d55cc3)
(br 119
(k 9 15 0x6586597634cbd10732455cb497e29e4fcab1570c54e428c5d4c719621e5bd3948c5bcab99e1421492e6b793322c08b3559d1564e8c705daee5bc18eceaaeba89995734d0730c28c998c72962fa2f250aae19d23ecf9574ecc10c32ae18213e5f9d21826586591a20e3049508389d32c639422ae1a6838e9074b0aba8698cb149272ba8a99d20d32ead2a0ece850985316674bc9825e832ca11072ae6188394e28c6098a75867433a55a7e27e39cc141c275750a5aea6589985e98e28ce91850bd5fcc5a727f834d3919209910f1f4c93a4264ba9a219630aa48a335425430c5f0f25f4c11420d341c658ab855d9d1f4d50cb2aebc84c8c908b1326a84c9a24785e88d2ae6086486a8d3306839d211a5093601348f1d25e9321aa3a8bc93948cb48c9a0e5e8d10e91aa648fa30439cc50ab0571d21a4bd05717729e5594735453ce72541463e9426380d548d0f0cb3ad750e95fcab8c152c28e4fc5dd6b354ab85fd3f3a455cc147caf)
(br 175
(k 9 14 0x1750a5aea628c58c57749e81829ebba7f43046cc9c98b182eebcacc86048fa3610f3aaa588793f28e8d876a0eba819669da11a11ce46b66748ba999354133604b4a36296bf982c2874874b02083b36f28feb42bc83ace92fe1075e5810c1684c50664c162cbfa7a26646c6048f8e72fe608274c141c304728c517f2d4e909d13f0e751db35d43a4609070c146c66d752f43323056b16946cba9aac2b8a3160c162c18a60af2ab8336748d55251b060b4ec286154927ab583058b3065cd391792e6bab4a46cd11963543f8973fc9d26646d132f4648899a617a0bd32c5993a758a116627c538e73ac7f899a26608df8d50eb2364d8e707191b6bd7711b47c5e45fdbf306a588f9a65786a82cdd127430ae8942033d4b7547453f614bd0990c328443c6493a355d95d427630d070c33fc3accf0eb33e5a4999ce31cc51751d2a593327e5a51b1d62d6638c11670bd62c62a7215e31c43d1335432c9c8d539c7443a2619136ec62ce9889b765cc4fda371421e618d31bb3ad9b0c31d631dbf41c8b08989fa0e1428d97a0993047505d35414231dd30a10c73ada70c727c9c98a09b1a6315070cb3ac4e51b26647c9d2fd9d)
(k 9 16 0x2ae6a88d2bc618bf8c28af2fe2fe5a55739c55c55ce72fd1307d18639ccf0c705a88d18654d5733c3049c9ce0cf3045fcb9a723a5370d58e75fcc5a7e75861473ac630a47c6154760c47d6b2de30aa7835467b0a47d732f20cf1cebc83ccd51d6186678e762d570799aa2f2ab96b13f075b66abaeaa49008b7a7e2f2ab89b872cc99bf5cd572ea60c30433d375bdd1675a50a7aae2bc1854e460a9e29eab9ce3dc5dc3ad5715753cbf0618af2721862bd4955cb394705e95ea799e08d2bc674c59d69f8674af2ae8f8ce8991a355cba8f351c30d071075dc7b89f862aae53ce70a30d555d1f27467451cce932179264350bb94f2d6c283dc8391f614710d50e26293a14f4e427c5fa362266a91f1ce1ce8392a5e8608bd1da9e84c8bd017ac5aae9e89daf260827cc131427e4f4c10c3276629d218653cb993b17352464d853546d04d9850eb68d9307599e41c41ce762c29283ae6073a7ac585eb0a27ab99795dc2de898af0f74ec45b3a47c8d694d3)))))
(br 192
(br 52
(br 96
(k 9 16 0x1d24e87f97a1d2469231da18e2cc9b83bd4f26e6189b94744c11aa795e0db274599fe2685f46396714b32c41ce73fc54c5f4930bfa8e8d9d613339c28e9998e29e57c39d471fea5839c8b4dd130eb4ecc514b17f1fe9f8d999b2d6ab8c9a9e1d63145ad574ec0c555d4b062b2642d4f5f4072ab6aba7652c9f867862ab69b8798dfafaa78508a5b7ebfb12e683ad930d9aa657cb5b8a33669c11b2859b33e2be33652d4708b3fda7774774a9b262ce2f689ad6e08bf9a72be5ac3bc858d3abefab622ee27e838698a393357cbda36e8b0a2464ec1d6a39232d6bd90b4f47113a4fc9d22c3bc75123234bd848cef31222c312dfa967f89b8ef13f3fd9315f2f6b38a10a5832d4b2349b9fe578af94b0934fc9b8ff31454c9e88da96618e993d1371893fcafa9629699a260b5b9a6981de919a6468e50d99e65acab95f36c55cc51da9db3a0e73ac17e6d8e9196284ef13b57c1fe678459de1473acd32341ce7584f8cf3fcc503ac9d08b235e55ed25)
(k 9 15 0x7f274eb32c57c6389d8eb3bc858c33a472828e759891f43bd2506252526c7492a6781541d2e68da494950af2263aca385f9321d26584c9e61d25182cd3b4949d34cb1052caf9964e84e93d7d43123e879b0ae68ba99d39ade88d185236368e8b4e74d8927657c41c798d8a36afbea20ee883cc1aba61b5dd6146743fd896f457c19ea593f2765ed9d794035265857049e9da19e9295215e4ecaf8afb0a19e6f57b14f1865f467a1618533c75852ccf62457cc29b630abd85f9a68d87587f98e18e618c28ff33d071c135e296704a3afe0ef2163e9750deb9ac4ab659c1663fc75a962ce9db3a14b675690bdb3a2d685a7a1d251c28ed994b46cb58a395f5d58532cbd08dbba2d67147f9471476b49d8758aba76be9d21c53b47f97d11b3ba5f45d6240cf62c4f97f2fa7489d93727ec4864d7d53dcd0c31fe1ce7583ad3f28e67a4a0ba1d646c4eca79960ff4fc9da0ec481fec4a0e2ea79b9a0ff1861935c4be84ea8e758b5a76e09d229626ea986cd3f14b624ff276ce83669f9373aca78ff2761fe3165787599ea3a4ade8f297d38a0bd7147109dad63fcbe9e56241d6a593f13f3fc9d96b67429e4edc533a6f47957d495690ff1da0da44c7f8af93f29e76b8a38ab583fc898eb714714b39d2a3832cff0ed54c5d45d51b51dd1614c5))
(br 42
(k 9 14 0x4c962798e915749441cc50e93241ce43d571693dc55cc10ed41ccb0cb166304db0679e619e7483cce91a68d8d08679e619e8db122464c8c1947342928a38db2466089286593219d2ce65aae1ce608304e73cc304e90e741d3b2bc2a687859c9ba1e678c7043ccb5d4e717f19957c57d3741c56cbd89195b1b6928c117d19e324769e61a1494e90ed1b633d1b53c21ebda7a20e2c657c6997b39c18256d573bc0fe65a1e9d98614733c2cc679621d2494609ce30c0cf3cc39a54996a58c526e1969d8838cb0e52c54962452c41ce70b32544d9625dcb112a2744d9ce30c2cc8d3a446ce51470cb52ccf5ec2d28d8e91820e92ea2ee51d1b6ccc38c16143a43a54b1852968d93367446c749753144eca3a4aaf8659750b13a4929de7f887846cff182728749ce2be17a7489b1823ccdb15718543cb48395572ea3fd230ff15f2ea879472cc52c99852d1b3fcc10a115242cafa0e658608e90b31573040dac49e641ca910717f4dd0b31c41c1fe54cc7186748e68ad94b6ac182ab95b17f3cc1f44e8793a5c12a617f57ca9b0a182b49ce628658e92ea2ae31c57a8e2be4f4a3a0e2ae39d4f34d13)
(br 32
(k 9 15 0x11a9284a8790798f2469a6079234cb05991a7486183a4db18a578d318e0f722c3e87598e65817ccb1d62cc32cc51d22366193a09d615072f4734ce8710699363bc950953142663ac459d267418a75aea4e9921b618557ceb0bf34c33ac29c55ec734ceb12071325cd7358937a56c758face838b0a5e83acc903e9d6614bd5d43acba8ba33a469962f237ace83ac9d61434c6d19d4f457cc49da838315cd33a30cc290b1bd1476157b0ce9dac488d3cc3ad252a42be8d80d41663ac8d0face996735890c533a7983e91b1e6ba89d8548e711a618c513b196698ff49413606d6149d1cd27a3ebba09f0976146d0ca6283ac930eb51c32cff234e92c42f4468b58f320e3dc2346295e5ec2344a8ed0957346293d15eab84e8698e7235254ec2ae778e70bd27683986061aae63869a8e19634d071471da1da4cca5b3a2ae625cd27a28ec29ce898738b49e51c5614928a5b3abd87295219d32cee9ad0e73148d0752ce0eace8194a979432c8d0e73142352557c1b6929333bc39c254db624ff02545d0e21d59d1793bc468a38ce98b624d30469ce2c4c505dcff1ce18a9bb3a1a6315cd0929ce3fc9baf22a65dd851ded986fde527613a13a3888d6745fc51d1b6155f13b2ae28ebc8a5937276f28468629ce928598e933a9e8a39776157b3acc1)
(k 8 16 0x326bb9d2342c482a5233cc51c648db46c51c33d231b692852d0f20e4dc734928b48d099e342adafa324494db0cb48d4f10f4f4c309189720e1525783ccaf0e72a4b51232c4cb0e90839d2579922ae3cc325070ab9968798619620e1627492539c39cf33153b10f18e10f24c495471895f4cf0e92c443cc90524a799648d8919236c2f46299e4d8798cf1ce29237e56d3f19e53da10cb48dcd33a36d8912551c0cb3cd2314f5f4324a398ae09521d2494d585fca3a0e1ce928879d2de843cbfa0e4956317719e51d1b5ec1a32ee9d94741c14932cce8cf5dc41d475d41962bc61a7633c6d9473a4929de15e3a433ca3a36306838674cf2e65fd7557ceb10f1ca1e61d63a4b48b4a0e629ce2fe2d23ac91aae21eb38b493b1ce1cea4abe27a4ed070eb21ea7852c629cea399617a3a4799b631239c858bf98a29e5ec28e7598a42ccb20e16b5ece931d13))))
(br 62
(br 232
(k 9 16 0x48c6a8bbb423128d871a720c9685251571b62f6d09e61ab495710839ce4942ae918678c71672eeab8abb9ad08e70f324ab8a9e27a73573123189236b18c4aee18abaa92674c312339a504a48af83457717733d9d17517533ad098a8d84fc6788fb9a7051b33ac48c9b425d5cd0e76249e8624d15242ee6889fb3ece8c497b33d070bd9965cc1a2c4a922f62c4292bd8cb2a59d173292629e60c71965e99d0bd0c497a5ed9d33d390c518b27ab98cb31215e6d81665899627e629ce929fe0d143c738c71491e63546387f99639c6d862a8e59825ce718e0ff67433a9c9ce599732aed08798d514917515e9b99d0cb1755250f55c55d3948c43c31263aae51c1863ccd13fc23c26cd50639aaab82ccc712e799cead8524bd18e5cc6589306f2bc15e91aae51c55c1962d55f1e642c930afa929194735442cc495f0d095e378315333fca39ce83a262be5d4525890990db2928d8de88db4228d9d15f06da36c49a155c8386ccbd889abece8b18a499d3fd891cd33a0e29eb426597a1c62361fe7999e29e382af9712ea2b65bcafb3a2ea778ba99d5eccb17551cb104cabe6c49297508b34220e46c79af61495eca96745dc32cb9a4a19d32d5717728e30c5dcb99832bcc5a0e7799217f6c49c9572ea157735891cd5cc39ca78b8aae5cd2518923637abaa923061ce898495a162d9d314eb17b17b2ee6a9b10cb1891a2cc8c909b18a177735892f66b4d29aa332d8a0e39a314cc9e607b893354690611fe5e9994e43bc37ae08eb624d8a4a2f638aab832c61c992f53903897ac4833ebba7217a26cd1aaee68f31574f492b421460cf95e688c3192838bb98932c2ee83857af66a8b7864aee5ed570c31732ee65a7216f624b99770c95ec629e62f6484758a30f732c2b6658618af18a79aae132315390c5495a16753b)
(k 9 17 0xbc97f1a532647cf3079a8e5dcc4a361776ad3924a1076ac9e831265a1e39c83a920e95249c8c1a4a0f339d8912319e39dab53cc30b1a921162ec23483a9248443d9d46c32cf32a4d113a2d415232c8f854b3a679620e51a213667a3641c2a49c94b32cbd0e70af0bba9665b3a19d52d1f1791d2674bd1790678b146c58c6391668a0e08b2a4f362443d751d25f5495ec1496245ea0e13f26683883b26ce883aea28c4fc588c93a4162cea721ce32d253bc38241cbd11f3a466c66d3f312ce8678e92fa3cd49067a9653ca399629e4fc5fce915b32c4fcad96341ce7314ff10b139266c4874af62821ce48c6d96b43c196bd8b117a314ff0c4a82838bd8bd3123153767419631c9b90762417f56c59969314549ce19d1471ce62a66d2883a165edab0314c764c6596b2362ee3126396f2f67985ac858bbaf6688c741d4944c2ee53d890ad947315070c198a928738ef2f62f6a0844cbd162c48a089f98a2965bd891415ed8b0c70cb18e778679a12a42c45eaf615e5ecc95dd9d18b18b2f4a785e8cb5dc0f630c3498a675a518b26e0cb51c9f9375fcbc89fb3ad98f285e86da9ee08bbb3ac484953f29e4e42f46292533ac48c4952738236e092551d7b6ac19620e5eb12312bb832c67b12be819ec49e63128d86256f29e51cbb996548749073bc3cc366bab5a312cd8c49751d2be98aa49d616b29e17a3945aca95dcb796732c6d89f830c8d41c41ca31212f226cb1996688839772d65e436d63354524ce9791921693dc87822d9d2ce839963a49285ad0705789f26cf71ce6a8658d533a1ee6887b99279af610f3a439d3920e858306749921b65e85d9a20b12bc18324657af215e5ed9d2f4d50bda9e2f621e1fcceb26bb891ade1922c4eb32c1aa2de5dd3943c41d7b30cef0af1760bcb0e8398621e5eccb1e615b2fa878b4a7e20e4e5632f6738d18f31390d220e549ce2c4eb3153b))
(k 8 13 0x69874a8e10f32d230509967686c5475f43041942f6625ab614bd0494e74fc5fd530e751cc518306d97a2e891af62465c4c18d9aa662b3ac58be96718a354798619d20d997d6c4c493a9282bcb4b0a14248c928c29dac49716ac236c298947d4f1851852fad585f45f5ab39d8923eb184e48d8e9614e68ef5dca38b31d259ccb0a3996bd8778cb1d241c3052539c46c2fa9289fa0e16341d8939c6598a0db1964e8bd8cb2345ecbd09fae262852cbd0db1964e86885e99e32c8d079a7e62b12ce8bd98529630a0cf46d4b6242d2bda8e3126288d8c4b26a7a3e7f83152535a167087ab624c67cbdace6287f93906291a79bca04998a2846d495c10df96f306146bbb160b131420eb58ff2f45ac43c75aee4eab6e6b123825dc3663cd69282c59832f6123234142918be72c37e67dcb5ac3064696724d890b7af660c34d771f55adb11b13b59d1c11c118a6c5255f53b)))))))
(br 162
(br 161
(br 190
(k 9 18 0x32caf1e62f25a4eb06b475aeeb188e8bc8d89ca618759791e65a8ed55c55c2f2aba16b399e0950d7a16b18e51a611d254c155c5c4548e532c7a8658f54bd4f0a90f319617533d5715e30ea596326661d672ae264c32d46f4369692c4394599312d234cad1670c31daab9820fa1525a833cc12541524b8c12b433cd30ad3954f39c186ac8b487aadea78146a4ade29cc3ad61ce08930ebb8c130c2947586199e305790c38c11a6bba9eab9de2ee2ee678539961867385e45bccf18257ace7f8bb8cf3dc2ae6d85783ccb11ce29e559a614a5d8559a329e3b4cb1871da64aee0bbaf2b19872cc1c10e256af20db2b4648cb53c5aad215753c1c4b50e6aea7699e8f84a855826c99266738b12b4b584e4b116a1a6568ba9da1a65599a0a11e6142bb89b1c12c4cd1322945a82ee779a65682bcad2de54986079aae698e73041eab1855caf1a65ec62cc8ac66181d2588fa3041f4b508118266af20d367c6757b19d5bcb1ad60a32a42a55708b304ed33d07)
(br 186
(k 7 10 0x186698c3192c39b64c9a654d0730c20e69b4654859da11670396f4a9322688dc9a11072a654af20c92d461c2b269a0e619a16c4c38c7a0ed8a9220ee69a20c3aa6372c7b7a19d345a15e4711b133a20e2f2ab868b1e19d39a68aee2ee1dea9b0e14941d6b774cd0ff1772ae6789f8eb39c2ec3ac61861976644cd05db6a2ae0fa5db9a67a0e76854d9d0bdb36bc85c4bbaae1dece8e72f2c3863d79077aa6c3b225ad1d)
(br 184
(k 8 17 0xd099347c41ca794b63c142754e7196c88c39770d541cf519179454c41d7952413f342c891ad68458813d5676b41e4d5179754754ab986d08a7b1e1bd30453d3f2d26d85e4cb1866b4ff0e329429ec78d1b2631e342d6b0e30ec8bda326356b3845ad2e2b8218623e609ad1330f75dc6f4c12d265826c73b7a14e5785dcef29e619a6da8978ef1331a2838ff3340c136d1f1fe1827385dca99d639c5d86099e30d073b4214356d89912b430453c5dcc3b227947d69413359c39c8fb0ee0b5a0c32b4d28d5362bc8294c306791a0d46c49514a2d4c113316761c36c618cb53cad6d51d0d88d53d441d8732216a182618b39a23b4e70c3b5ab986bcc3b7a2f658d9163c1872b4c316a1ead1858d8f2e6b58ed6d53d)
(k 9 17 0x68864cc3b825fcd19916b430c5dca99a2ce8d08d10408a51a2bb8c3aa6ce96b2342d434283986344b5a7a1b570468cb985cd530ff4ec8fb225fc47d836b46b5a50c3aa6204bb8bb953344b5b3a6686583055710759d8f15324c344a51673fc20ebdad60b318233c548559a2b38bdaaed08bb9310db2945ecbbb42186061a0e5dda12bc7face5a45a47baee3fc838e758c20e1cebbb423fd6717769c61c6456f54c61d831871075bca595363dbd2b43365acc7a7208141cbbb620d16c4c11632d610b63c6097755da11aa1673061b322d532d6182c78a57a448468b42ce81b4c133ad283e93908d16231e20ec38d09429c8ee12636c1ee5096333c528b1214342509aa11f1b4428a1085344c10c3a3e41cab774cd07599e1761a26185d8a9aae67a0e17634c568c139c7f8a98a9aae2eeb18334cf34d1f3b454c382e6aee3823ada50a56743acb3b7a15a15a674d11aa15a52b420ff0ff294ab64c15e58ce71633fcb31632ce18f5bd531a555ccf475790c1193474475a51073b4de8ea89f88e857a7e4f49910a1ce569bd0ed41cd11cac889e9915a423a4f45ddcd344b58ed1a538a6f4734ad052dbd2b42b4ab9daea91d5e43552168435e5dcb49a55ac5ac990b39bd34a67c77083b2652cab182395790608bb11d34c9517752472a662fe20e0ab266e8982b98d79a55ac20e55af223e346bf9675a419aa48645bd3aa724c995a15ab49a55dcd167559))))
(br 133
(br 158
(k 7 11 0x4e45dc5f4c74bc18eb195b31e4fd0715b2ce20e69cbb8d097d59d6317d2e6ab9860b89c65f438d634bc5a5391a10d0aceb886ab1e1a6bea0e18215b5f4f4b020e0986beb426455761c18e979870d08c10fa2d4cf0b13bdc15f433c31cc10cf39469b02ab89786797131d676bce68f559d7134a1af34ac0a921522ceb8b422e2ac8728608e5604a48c094ece8539875a53f05790a3025a85798215e698579d215e34ccb1491bd5c4d541d6b)
(br 142
(k 7 14 0x1a68f830433d592b65dce764c09f31d6761c34d6f1712b22b2ce95b4fc564b796727e12e39c7f13e47c5dace2bc704c09594fc4ccef16f28267b267485056730e2825e51f2de2829faea2ee302382b3a7eb58b4a9e1775ccb395b342342ce86859d5d42d57d15b30c5d431d3f15eb58305c1069b6a66c6d5875c436ab8b4aa786a8beab63bc12e658bb39c30ca518712e294c70cd14a2c4548a71752d4cf5e557)
(br 102
(k 8 15 0x56c644cead2322b3864aea5f425e41c9c96b18215b34c6a8c155c295070a15adcd5e455c4bc61c34c53af22d557069aaea795abe859d2f17d41c30461d7d55c2156b6046d7042ce6756932230e2ae14f2aed0a726c5cd056a9e578266b395a53cb585aaaebe84293925e10a83841cd332d69704ba90218638a122ce8ad6040d5285cd0d0b562bcc3b3abc8ad967044b3aee9910a15e4e08ad5f521057ad616714eb594f23e658bb94f4e430c505670a75aca7a5e15e1c15f4c316b29c382be97753c162618569820f253af2ab9ca35a32261cc59730891072ae56afa0ad5f4c170571)
(br 86
(k 9 15 0x30ec596318713307ab26a09a117161dc159cad8b8a92097ace988549491dc6842a459cabb42d5855c83b56d8af21635e4ab898a9e2f2ad98b28c16a53cd8aae4e4979ca2de4bc61db129ec790710762c41d871a731e362cdaee3165e5a155c5e5930cda9e68c1c6abb0e16ac9ab6e0afa0c761cd88c397764c41d6306050716f64dc154cad8d581122a4c341ca79a61072a5630528a955c979cabeb22053cd3097ac655dab1461864e4a792f39471061d5b14f3055725e1a68395215b61c61c608d7852aee41cad98618232c69a9eabb82be8c98304c3856dc153d575f497b02e68a995b2922c65dc47d5b0b39864c5b11b1342735875f57512f04bcf57043d4c359c58d4929e0af2d453d2f6442b65dce916f0e753c56d8f4e456cb782959358cc7a0e08126230d0759c18eb386aac638d2f5e41072bd79322ac858cbc8998a498669a0e394524e910f1b159c41d6f29ee0838d631ca53d2f1634e57d171179524564a9890ab62c656ce517d362a48e22822d461838b621cabcace0bc8c74c5670c79a68397b1675dc3953f2de2f2ad86590754ca95d5bd0c31075f4186c382a57d1e69994159c3ccb388392f21e5bcc31a1505750c70d341c41c254f559c59d7310f0c359d770c30e55dd6f5e430e5dd792ce2f2b78a09875d5530cb063d075e4d315331c61d751070c91a6bb8bb97b5e49f8bc98253841ca918252456c1c4a5394c355c5bc59cbb93f17752472a660d325434c41caf484204e5095305795659d)
(k 8 13 0x684394394c12ceb588383946198219e0c3304e568452aae31e19e43d6b14aa98678c10c11ca61acebc8204cf1a632c5acc114a167254d516b395690ab849ad6909491ca294394b5982ac86782aee0986748608b58c10c153c8b1074cc53822c53982182a7860a7214a182728c91c422ce9734950738e531c6085299e5a85acd599e61cb199e2c6659576c4712d438c644cf19621e31c738b89492d66796aba8b5839a6456333d2f0cf196ab8579e6648619571ce162658cf4e430c6787347116b2a439ad0aae19d2a48932c704bb8b1b4653c6194a14a9c9ca16328caf5ac55d4f2941c153caf2c4cf0a7962658579921965a8678394ad94aab9311490af16a72aee06d2950730ce91f57d)))))
(br 119
(br 142
(k 7 11 0xbc82b55b3445e54134e5dc5c4d11865694f0cb14e2fa6182bc5295a5d4d15e5570890cd5a56b15b2b22d6b49711691215d5791a138a694b8975159675573541eebc8c30a70a754c5a4c361c2d2a9ad61861a230d730f72ea3acc9af21a22ee518c31d6c3aae0cb5dc32d6919355d4f4bc604ab99d1815ac4cca7b221571f46d2c44a837ae0ab65686794abc9592ea0ad6442a8be9530c355dc107d0cf295a55c4e9)
(br 158
(k 6 9 0x548579aa2d62d25ac60b3a4c4a70d32b62d6b495922c2b65bd7b5ad0717b10f182d1aee182bf85dda32d6ab87487495a2e26ab0e618d1)
(br 102
(k 9 17 0x12f14941c392b41748d050b429c811ad09a208d3458f30579107182c08bb8c79832824bc684c7aeebc8618a71a2a98df9532ee4cc61830d0718268ab210734569674186c08ad97f23eb49916b46e4978d52ee30d571a156c326dcaa6bc8cf9755642f246b222ea3058115915360430d5318220e52af22a6ba8dc9735ac5ac484c31a2bb9410e45dc186abaf21575e4c9ad62aec091a20e1cabb8815a59d15b17319d235696b5b305acc0a921a2acb3a5c4d6b4a186524305a55f413b5e45057f6841575e58b2fe2f2c3aa635a61c8383e8ad15341c134c15e58f1b90c1684b499d5dc1aabc88397954cbbb2212f6b45dd9d6046c4c09a50d5684ce9695ac54d71056c61cc341ca795a30414e978728ad8c16acc3986ab860ad6beb820d341c6095330e13920ec3858b2610a608bfb4aad82bc538c328430ca51af2c42c48155c5ac5cd072726941a2cf8ceb26694c156441c23448885674186ad872af25acc1604061aee8392f6745e539182be81ee9c9962d6ce8b58d13045e4c39534bc5acd506593b2a64f87f8812c4618a395e83ad21964bc54c564a997768cc31572b654c61b0e18735ea49313161aa72ad633aa084084094a2c5795d5dd)
(k 9 17 0xc9a0e5ed6b153304b7af22f214a0a55dda12d66185297b345570951823946a8839a2b482ae6a9861aa688578b593325417cd13055909520e39a62cbc9c130456ca796b0c312ae69d2be8618564c3354354d11570bb9922c4cb0a51625185259d31683832cb14e41165d4cf1ca1ab16b6f456d87704b119274afa0b15f5ad1f46d45659118b23eb48a9864d7f5642a683ade2fe1ca9c883b4ead84bcd15a57917f1335cc9730e55c608abb421fe1d2acaee2ee63ca9890ab283841c559a252af218f56cbb95964430c60ca992f5e4685776041a2838a9a5eb4b3a17f11e47d692e2645ad1491755640e556d931472ee83830d0730ea98a9afe17f28ead86895b28e83aeabc87485e5872b283ae21875e4bf991316b4855cbb94e4cc322ab8c117741c68d5b30c186aba9e3aab4afa3225cc5f4ba99156dad0c793f0c35fd5910727eba85e461aa65057701fe65aea41cd126650461ab62b21b11a34857730c18683841cc35dc344c10c32957955c196728ba90734569675b30b886a8e925e304565075e4be84bd1f5a5bd01a2aca0edeb221a21211a2ad96961c99979282ce8a082e697a3eb49916b57b1e914f316296bfb4204db1e69c54c619a15fc684a9b26bcab60812d2d0b22065a8e3e91f32254cadb5a37a0a135aa995741d7115b0d15a4a9b3a20e30e5fcc312f1770e741c322bcab661aae1ce99873a9e25e674c997f5a57d704ad))))
(br 189
(br 70
(k 8 14 0xfa4743044bcb18c8ab22fe1a2c8ad22ce16764d071d9079354304d14bd7134e684c78e51c62b263cd15fd792b5bd0b31820c1765793222e2c093915911f5c45644bd69068a5eb8b7a568305570c1565dd0abae215753cb59672b260a3ada847c599670c3ace64c38c7aafedaad20658d15a4ad1aa4e5910b3a5ec0b5a1bd4bcb58344b8b6a695590c396a182564c32d6345693029e820e33c60b1ebc89d9a20ff1aa41c684dc98233d7959c3043dc7f8cf06aace345070cf55d795ac5dc684979a263c2ce688d51eea096b5a59d)
(k 9 17 0x5dc61d5715731ebc9410d15a432c3fc659d20b4a5e758e095a6388f9ca2c62aec39ce16353cb599ebe8794e09d23227a8659a75e43959339c39d7f16917939d2f0cb1752f25a4c89aa7b8b494917956447d5b3cc1aa638a498632c5e4e741cad07397756c56c344e75e59d6f41ee56830e6395a2ea5f51f17d30e83ab61072b5636b42d67f89c9ce1ce97873aae0cb15a738609e68f829222c58cab9025699630455ccf41ced0618d506aad667863b0e0a12c6659da8383b52f3ac2fac38569da7385a9ee9e88f8b31923446188f9962f26383cc5c4c134431ccb17919232ce93fc4f4ce9912f27b82b6bc8be97558cad2ae16a658598cb25e33aab9a22f22eab18bcaae2aeac94f354e717117d53c3446a87b962bc8ba99d504cf4742e28384f4990619ce29e67861dc52ea675071f57d04a93d304ce8ceaea604714ceaf28e8644bfb7a2f25d4f31750b32b64fc609e6ce84757915b0b3aea638af0c74fcf31821829785d86589325c31d3f1863055739c67499899ac637a6883fcd130d070e73947195a0851325d444cad27a978bc87f96631c67867ace47cf3061ace28433d790cf47d570618ab9670faba8daac62ce4f4c133c524b196734a68428c2157f19ebc85685690ac89a2839da548b583cd752822ea39d7911f20e1ca73b260579a2bb857af21695e53b17511f5a541674674c30675075a49c9910c3604ba82bcf3505ad09f1575dc998999ce20e5bcab9862ae3cc9ca9ebe95a27e15a738cf055c55d7726cf32ea8f9da02bd072c46a8ab986b585dc61a0e644b8b0e34476a7a1475e46a8bc97529e748b48b4b3a5e4ac94f3cc2e2a798b33a1d633d7955c5e56b474d3))
(k 9 17 0x5ac326de85dcc795e838c9b9a56855ddd0791b12042b4b10838da60b9a668e68cf0cd3ac55d932b65ad1d1671ad56c14ea38a789963c2b5c555c2e656d1d3a451c9e8cd41cce861ddd11d71433460b9a182cead6c08a996f19d55c6847691d37abc8769bd33ab38e68a39cd33ac08ed5dd91063a2623a6b42b59d0cd344b59e615a9c8408af27a23463ccd0cd5ac68a0eb482bcad27a1133056b11f15e5acf30b483cd672bc3d55309330cad0a70c0ad661a7a8385697955d710cd1622ae608a7830d5b2ce1cea79e613256c15e4caf20f31ceada9e30439cc355c1564c84d96216f5dcc30af39d072b57d0c31a218f1592f2abb3a20eb591a13d214ce9570719a246a3a0c10e74f495192be823e60aae7688f96b04295630c5c4ac9aa838538c155c292344f31591a22ee40a0e11211a6888155d9d335a50bead61e65ac3b43acbf5d54714733c30c5f8474cf29c29e8e98e19e5786d94744c75aae0aba3a2ce2e655d1d11d2c4bf11a28e579e61e667a7e11e13f2b4f31aa14164cba94f3a43b456a721825f4568538bc91a33c33c53856afaa7a3a08f304ed55ce70cb1aa1e655c5e4b116612e65862d6b29e60a3a0d15d43049faae4e4ad3dc39c2825689919a6a8ed0c3ace1361626683359d1dab3af22f261d7d1935c4a785d4d5af2ac9e62f22faa7825d79504e911d19e326a997d2ee51c1793b4ce9915dc5e5750a715aac85e51d15eb8866867a3abe9e6aba3e0bcb1eab8acaa62aeb98345792825dcc7ace19f5e56b0588d159c9fad2162be8c88a0ae215e31e45af22b231ea994e3442ce579862ea1ceac8b38bcaae30c235595dc564bcb1e1a2b4847d7931ea9b3a5c4a39753023ccc7ace5dc6055b19358ca98b3986d687985dcaf30c5e4619c139c5e5695f4ad0b594e31e29ca99560b13cc10a9f956458bc89b15729ccf05d49111a23e569566885accf0cf5645f8af30ccd41db3)))))
(br 158
(br 180
(br 161
(k 8 14 0xce8be8bd2aec58ce8ff5dc51c28e659770d162cff6f43fc3fc73b7ab1833abb98639cab8674ff1571770c155caf1ce1962b4ff6fcd119d0d541d6b5649d8a088b2b22ac495710a391a4a99e04a99e3897a11232ce72d411b32c850675712fa67a4a58814630e5a97a38822ccf2241fe39cbd274589861872d4b58588ff0b13bd2532428cce839d4b1a155d250558b89ee5dcff0ff51d1b34413a618d1282754665b51ed13a754b19bd68455c55d8b2de57cb597b30e5dca0b3a05790a68b5a6a9ea13f0c355da31c52aec39410bd5ad31)
(k 9 16 0x10f08d9a21eeb5ab209298e9f892a1e61c3d50756c3dcbfa9621e1ce16a678b59860cf46cd156459c495770f53dc474c79cea58678f31d639c6c4e318232c3d4d151c8d0bd41cac97759c565af1872b26158b16b2cc2bc5e89d0d156489b3a0d5107305b133a15a324bea5e113675572d6988618929c635465a3a10715943c7f9961b1346494cb39c4c42b261a0e1ea564e7354494979c61662d6504bd1633444fc9796a11d16b4c4cb304cf2345dc739392aecf891a0e7a87aa260e73d53b0d12d6ac8a59574745f483861871b0eab96b4c47f1071a355c55d6b0d89863446c4d1aae50492bca2ae1b6928355872c64fc24a9f966839ea11355c75a3a25e1a318261aae1ce355870d5504b5a624dabe06197755d310c91472741865049d2f4f515b0c5a4aab89fb0e27eb58abaee2d655d47474564182aca7e11d5ad470bd4e4272618d109d494474538c31a260aaed28565071ee2d64c54727213133ab59254fd7b16b029660a3a4ece74941862f46898261c2b492b2210230c689251caceaae1ea5653957cd317d1a31575ad5914b3fc55cf50c0a4a17a6194117b3453b1571873551d0c390755c16213a56aae52d252722b24ec8e9aa17a27256ca58bbaae2aec09ea27e52cff1a32d6ac864a4a38d5710f30cb59412be5653b09797a354588ad4759d1f455c17d57d9f28e3362fab5aae7a89f9472967f84fcf507aa4aa585f4f50d09ead1aaebb8d18c0a4a344b59412be56d3b18706bd9349461aae1936756b47434455cd78c15ad5923c20e5fd5f05e97f57ca59860c168c30c6ab0eab897a8233a55d6b4c4ef1772be0af56415edf9ea1223426042f57d182d898633a302c782bcc799e34c83b161ea475c15ad572822be18139c30c29cd341d5725ec38ab8ab9ea03eab257883b1e60435422cbd3d4ab89899d12253ad617f39c1c655d6b2bc8e8f52d43545ac599ea68a7e37a186c08979414c455d5943d0b))
(br 172
(k 8 14 0x679a51368d833acfaee58c4fda50dea7e6957b50c2e66086796733a31e33abf863ace60b32ab833aafade7796f0eb57c41d4367c6898116f1de39c68af623617a46ca1b4a345630bda869f8ce81426099d6644e59117b0a15dc5dd916945ec77b0261aae2be4fc4e57b13f50c51c9fa362be694182d2af6605572d5a310710726c2624d8c155c30d3913f0ad199305570665a355d9d1a50bd6742d5994e55f0e719d3048d9a60659fe2faaba3620e39d7b067a0e3fd631714fd433b430c27431cd51422165a86458f1ea18e322e1b3ad287999f0af1a531ce91a50c72bcc10cf2d5814fc292de85dc83b228d8d2b0a0f727e608639d2c0af62161a6305810c998f674ef2be182bd9a11a51a56746ab22ab8c88c8b72734394c2b8a30ade8c795730ad2855cbd099615a14e56b)
(br 184
(k 8 12 0x67456ca58a1a367a86741aa9f9eaafb1608d943764286d6a4a7a97d58c1871736b473a865f5632be0e70d13fd4318f1433fd5f52d1d16318749483abe36a6756b17b3545ecd68b558d3f0db05bd8b57cff10757ca197b62cf522635ab1ba20c298f2d610aceabe9f95305aac61ce5fd5f52d1d6c417b1f476aee2863ac2927598f5ed6301f53f3bc32cd5ac67f81ceadaf62365ad6344c27e286a59a216752cb78a587bac6c7a8231ec389fad68e84290728610aa5856d7b17b674a1a363822f6469aa7ab7a0ed24aad94b0d1bca31eda96b2fab189f9de2f619d56d2513f5acd311b15b4fc46d4b0bea4a5acdeaf6e086756b42d81)
(k 9 16 0x2be19e43d7b0ce8e75ec778bfabea5850c52c33d57494b50af0b53d430c58ccf55c910b530e5ecce9c10bba8642d670bb873b0ea1ac630aafa3a16752c286a5abe056abe978e9286b1a6233a59ca1b3e62d5729658c59c8d8638cf55cb51bf1ce286b390f05a92f57ca1ac698818258cb552cb596f061baa07b9a6c593a2d4152254b533d57475b101fea19ea6c450d1d58c494608a9187664664b53ca15b61c9298b0b512f58c4cb3217ad89eaab816a304d8ac6afa62d28aba72be82362d4c38dea822bed8841cc31d2355631b15ad852447aa922b64fcb396f0ad9532ce83a362fa262b592509d2fa60aae15b24a9f96316b33a12e41c9884d96b3049917d27661839c993b41da5485493a2552555da50b19da52c52d251930c1977674899da23a23a698699ea9288d986ad8236598e933aa4ad61a35dc4958f0cdb3ab58d192519b386b59a56846946756b0d2b3a76bba1da1a535ebbb4251c4c58f0e55adb519d0619a6685251c919d775b10c119eb5afaabaf61a52e65f5873460d341c608d28e53a56b0a3aae1a567c2467fa9255d6b4fc1d2b58c35bc17d5dc55d6f30d0f15752c2c4608274d2aaebb8abae62d61d2a3ade929de16a4bc1af5f4c120e20e30458d8f2ee2ee56c8387196abeb0e06998e6085e8c741c7787a99eb5aae30e02f51d31d5b0e320e7a9635ac1e6b58f555d3f42d81))))
(br 142
(br 160
(k 9 15 0x6395a2d466a7e1eebc8af863d690b8af69f98b53c5c45c5932d61ce5a48da4aad89285ea3618f4957139abf85a4adbca734c5b1215f1ce3d5330cb1ce4ec7a92558cb7892ad2bcb4a2be0748d99e6bdb263ccbd856b12cfb7a6c53f0748ada363cc6a831d5b5ad3f6945dc3a53f32659c2ee4dc7397a312de99356d33064cc4ab659dbd2861d631d5f1bd5ec1ceafb62a58335250d306990a589e62be5283bc8935434c6a858baa4a810abd9e65686a97a0f71fe57d7746d690d28ef2a659caf86955f6641aaafad299af2ce8bf8d50694ef3543bccb5ac39cf3063b262d6d285a4ef354c48d8afe13a568b89672d656c2b5691d557c23c74b4a928738b115a13a0b335439cad152de82fc9d6955b3cd3f1251d23543cc5ccb7a4a6995f1d56245ec6a86aabe24a6993aa586a857cd52bc57ccb1520cb6c4de95a2be1a6a38bb94718f57cbd99e3127b97a8db0a30a19e19ec297357c2e6aface18b5a41ce5aa860e733aa19521770a959d9d1676157b0a90d561492b1207fa8631e6cccb6746256724a18e1965fce71fe33d8557d4b15f0d54fc7b87b8ff494bcac6065a8e3fd853160cf1fe65af20a73fd730bb99652ca193f6745ecf746d75)
(br 172
(k 9 18 0x52dbd1913322b4664c14cc6d4de8e20d56445cc1cebd9772e2f2a8634e5dca38f746c2863e9e6c88bd97313f3168d86a8c897aa1b6a0e96d4c5aae9983322f4e918b355337342aeb989bb160f34fc1a69f97b2d26a831d3f3a5910a750d6b05e84c9a2bd88d94311f31eb5a7e23eb797d2ae11b2f5690355434fc8d81b6a1aae2869f82f47d355b55c54f6942f61aa2f438d7b1ab1a2c98d5ae2998c582bc679d2345931aaabb4a484c0af21574dca593f0cc93f32646c5dd9f24219a664d2aae68a860604c74fcf30f33329b839cbba7e5bcd30e926e34da513f34a0c74fd0b55c334d28ad066d712e6ab85eade749de19a46ccc9a52d2af8779790e757c3056703b8ab5c53f1fe0cb63c7faeea1a661a618e9985f9571de4853702fd0b3cc3cc6f45a5a542cbf98e2ee34a639de9f85a53f57c2eecf92150d6b6740538c735479ad2304bfa7e2f62d2b5874afe2fe64cf317f52c6f51b0d54841d246cb5a7e0d55ad696954f0c0ad652cb1b9a34a27eb59322d6618d28bd8d346c4fc77874af6c98b486ab4a4dc2fc6f58f54d6b4cc5ac3bc4e9a564c908bda36bcb0a28e55c5e851da1372342a189bb7a908cca6231650c18e19ea1937485792e2193342bc93f345b509fa1627e778bcabe30c67cbca861575e4d16744fc4dd7961575)
(k 9 17 0x2ae69856992548b399d14355cad8ada8e18b7f4cea965e8a5b0a3123ba362362af97a2bec2855c3fc73abed88cf2a54b30c33ca39995e43ba9f89f97a28cc2ad60674c5a4a77a664ec15a69462d6b03dd8b34c62c355a53bd250b519a695794ec0f74ed6b0590e748474ca997a61979052b3234c4aa4a1ee99b3a5d5570b59c633c33c6a88da665d4b58bcaaeaf87b853858af233d1b32634a29d5705694e15a29d852d6ba9a6179614162bcaea14eab8614bd15a355333bd470ceae633aaf9850ef1a6a3831ce30ef33a166644c719d3dcd505f9c636d1b07b9aa46d851e614e60ad61c636cad97331663d6b3126a88db3a2365acc11e63163341626a8c115ace96755d330c8b0e07b9aa46c7d694d696a1a55cc6942559d34c39c674c38c71ce698738d35ed5b059b0a38c192674bab2211ec29de0c72b4166d298b2d42ccc133a73abe92a7e1e633a2be73aae1e6c28b38c70cf55c09d3045a8ad2eaaf897af6738ab9a66182f639d9d17f6149b0c59ee39c5f55734c39c304718cf18ec2abe92a96193754b883885aa4a24a6082ae69b361a6c988dabe3bcad70424a24a6981b4d3305c168470455c2b6ab9311a162dd53ca56b120e2881704ad5e42f697864cc5b628d86c4bd13f2b5890ff1ea15a2c460b1e1ea52a4a12f236c4b625ac5acc49965e8b118929411a2a8a50da60848873b12224d508f93634cad0c59a63bd256f424a7387798f1ce57c859aa1ce3cc8d96b34c36c2b4d31821ce3dcb39aac493ac2846c644d52f41aa1aa5e9ea0ef55c57d1b1f5c118907ab826aae21366086c5890d31ee3551b61461435462cb51921a660b820e757c698bf0d331daf495a553d69)))
(br 146
(k 9 18 0x334b88668c59ea2c63d458cd299abc86694b1ea58c4fc5cd635c5996b45dc1eaadae20f55c57b6746f5890ce8a57443fdbd29e0d329e57cad0b552c2f6ce93a7ab0a0ceabee88eb1bd1bd3b563062d4b2c6569ea2ce1ea3fd5f0c71a618ad29432beb199aba85ccd28bab1e68855c50d772c6d2b321772b6e09991b30bba7e505a507ab4aa19a2de87f9432cd3f2821cea989197752c559a212a5c4429627a87f8f503bcd155d3b294276de8ff0cf8c4a962e29f8c299f57c2553b2ee6a9ea0ab9d64ecc92949d0c118a4ec6154b604354618a518a1811574ec659ce296648db04a9713d4d52747d077877a9643c97aa627eb598f0bbaae54d3b055d812ee2ce2ce41d8b322afa7e266a98aba86b88778ff13f077aae2bce0a861ee19677a96bb81530a55dcbb3bc578bf55d3b1572766285dcef20e27e7fabe408a18cb15e2867784897711a7a83d54b2aec5857d3f3fc3bc468d318a06993e30c590c526d574ecd13359d0b19773326f4cd1ea29e1de7a8b194f31e69981614ad01f41ec9d7044ab02302528615331962bdbd0d33d438231edea9e0e7274eb09d16a0d3254ad3d4c0a961fe3dc7385a9621573bcc913a08a254ad0f50b518acc92216a1b64e86d2943ac58d990dadea86162664665e51c16053b5f56903143bc62aa6408956741dd33405dcf71fea1bba2a67799a102569ea34a5eced665751756241a63b22bed09bd204c595a031c6d9020ad9ce3dcd51071de618c71b4ad0e72d4f55e450c50c17f5dda157ddd0f70b11b631c7187f98b43c63c9da0eaf82c9a60cf182af9debc99a01b4993d4ba95ac4b5a04ecb31562ee2687d1de3159d3344aad2018e778d35d4ad16a7a8738a99693bc69b7a06a9eade94f2758501773fd436f5631992eeab81a64eb0a2954f5f539)
(br 186
(br 118
(k 9 15 0x2fe50cb3875b0abb8628bbabe21ea596744c1cd6ac738cd5e4334c5063b9ab9ac633a2c6629792d644c43cc31793ad7b17b58dbd1cd18a1fe2265dd5b6f46f5636242c675a8617b21e3ad770abb122a5130f33143fd43107286b194a1d61d6628ff10f30c528389af11f0a96bdcd05491f295b51af14a6f4c51cd14a314a1625810ab8cf5dc5dd3f2c610f1fed99812c66288f9a666a9217a28633aaf99a2862b430db50c497a30dcd083a8636aaf99a0c49d6242738cd734c50b999a39d7958c1966755b2ce17915a5e8cb58c6755f3fd3904299e2ae73875a7e47c47c1775258523e2d652db5157296bcaf633a9c93726c1e6678c715739c4e50723e19e39d3f0a12fe27c618c29ce14732caba92296bc97d5ecc513f0cf0cda36a395731441d370e54e5a50c32fe2e67388faee17746c6591f6144fc9cb4610768c9f93967439c39d4b0a59ceceaf2af855c7f87fa3e39c30c9f8eb2ae8396b6742ee5387fb463361ca2f43cda35dccf05e99e838618629d67396b6d42ae6789f8c19d6344ff1391a28385e9ce37aa4875a42e68cd8759ce47c46cff15741d7950d59)
(br 102
(br 210
(k 7 13 0x2d641c2fa675b12f2186a1891ad6ce868b9a5e55918739a5e5470bcb3298aae18a5e4afa822b63466a8c31314bc79b0e2d4564d12f2ab883869aae15955ccf5ac34d6352419e3fc8fa865e40ff5dd5f50451c838d195750c34d1f083ad64d8879570813ac5298aa4a362be52457cd10f310b34442cd51ca5a5590d52164bcbb86657725e2922f4b89aa6786a9ca19d62c35485b22b4ad615b52435498aaec38af9495053f)
(br 98
(k 8 14 0x1592c616b56d3f2ae137564a095315b4fcab8c32845888135a186a48a4b0e2924e56b081504ef0aca1668bba2722d45a56b362302c38b8a822d2674d10cc840b3acf8d114b6b434559302bc88388390298abe2a607999e5a859d9930cc3a960cead6cca7e2f235a3cc815042362954110f5a49f8b4aae688ce93f0cb5057114b2a627e7983bcad19e186344f355c19ed38a0a7e16b3cd4730e55d1b0a096b2c6588c332d490811992c6bca72d98b494918b46c41c68d1b56432d631871fe33cb3a9617133c32cef0b5345570ef058d79665074e543)
(br 42
(k 8 14 0x5e959262272c8860498bbacc86a8a5a621316c454d6b1dd5e5492821426196b2825e4bd1796653909caee236ac8cca9612f665631b1332ab8d191b36258c186d8aaea4a8616a1aa8795742c28655c7d16a294859a20eb2ae4e8a0902344d373441c678af23e0c31495ac685791a2ab9691794e4ef098b3218746c6c55752447c8395730e51c97af2a1856d392a650455d4342c068539262508cc9a120452cd15e5dd57cf51070a71a2ab91f05e8d143cab8344cb0cb5e4a08679aa1d697a964dc5e53957c26eab9710a721e16b2aebb986a48538bb95725e61a961575dc32d4b34466539139504ef1992e2344aba1606910a1865059911b524eb2d205eab2524c31595e5571b114b2ae3b9412d6b8814aacaae5a4d150d9d)
(k 9 17 0xb4a7e19d5dcaca722ee58d531bd5045e5571531a230c564ef0b59de2a6c3a7223e33a778674ef6c54908faa621e55c9c89c9867792f5e42a62f2b1a7255caca161d3524bc90b505b30505d92ee605ad0eaaee2f2ac9816755f16b2c6346a486456330eb486743aef0b6a1a2d0b46ac8bbb6239a6f4d6af22eea0a860f351c46c9f99e27e564b196927213933d5341c4fcf70c9a82564b1a3e18614eb5aae2b233a61cb5a7250452d1f12f21e55c9caf20e54bc52ccb20e9893f272678e5098b46618b536261c2f461c8150466419e459412044e44e5072f472af228236cd126c504da8d1a621a22c57934d5f15f061d0757d3916b0d7aee8dab22625654b18711f1eea5ad218757c5ad5919d5a53f11f0bb9864bd0758c067b326c4b568c54c588c35e45258755d431490bb16231c57a7e1aa5dd0f1b54e450cc5a9656430b3a4c42aeb5a922ae54cacb9a11243ca5b622be52cac95768ca7097aae059284a715b4e5790979395acbc8bca964585dd4b14325e9f9a215952c5aca98c3a96a48a5ad213a2b24c45789d28448861d4922557050b9a2ee61d9d2f29c98633e4c452577504ef0a9a26143735771135e45ad590c72f241d6315b2be56450c6055b16962d6b0cead2688afb0e5053f0c3979302ad85e54158ca995943c62c61d432f25655742ddd))))
(br 94
(br 230
(k 9 13 0x87a3621e52d1310b28637a63d8b10f5e56313f2d67a842cc4a263123ac7faee31e42ca198958c1dec3b3a625772c65282f2c4ac615b2c6c49433fc284699a521689b7a1a333c6199633d6b6bd890c35e454c32d572d677858d7942d81059b123661a65998964c326c4af228e61cc9a8612f5e4ab8bca867186bcabb12be9eaa484898f0a9a26c38c594122617d282a198958c5dcc4ab65e4286b1ad6de8bc96b16b50c42cb58c59de2fea18b796b62441d870c75e5531a3312312bc83d8cf1deb5ab67aa722d628ebc89c96f2961b343c675575e443cd1061a1e4e4295575acef04589f977345b315730cb59a62d66f441c6f57d68c5f436ad19ab62cc7890afe33e66d796e45acbcb3aa18ce851b1621ead84598a34c3c2d1a862d6c286150f286bc977695590cb14630c61aee19663a16b58d18cb58d492b20e321e77ad60cf5ad0b5246455b0ef5653f1790c50c568db30bb9c669aae0e30bb8e287a9230e1c6ab883ad62d6b1a7ec48b58c78508e35dcc4aae2aeb1a862b655c39c36cbcaae2b61b6ab99631e36cd56245645e461aae7786595734c55d4352d31)
(br 214
(k 7 13 0x1874e42a62a6c3a9233aa0bb218b50452587614910d128231430c2ce6c43d1892d491113505852f22b6316312c39a32f2a48a3ad20db31eb1a823eb7a0b558ccea8652da31a21a5724c49b152457c50ca4a361855a4ad95f4fca5b0e5e4163685790a11862d5d91a1050bb27757961c1de5097916761d854e41a68394b2c61de36ca595f2c69ca827a8be90f15b61c58c71b6213f42cb510f5e581)
(br 222
(k 9 15 0x262be98f1635a43fc524c313f4c55b0c3286a9898898939312ad8bea9259c3d55361c50cb1844d87524ac9a21630d55653f26e54c645470ff1636242d58112f20e8995952431cac90728e1894bd4916750d311852ce2b63ea72b586755326220e4c567131189614a49ea3fa3d56350462c6bca5ac659c9f9470c8ad214b30d6750c3ad5318f1132c61394bcb79eaa98b4a8e13743ca9ab228e3bc6cca9b1e26232c63d595ec5ecc7a5e2dea1a96bc818ec198f2d2a58a5a861b55dc50d4b26e2869fab254c2deb89c512f6cc286a9b1e286ac887aee2b6bea92d18ac8618ce93f5a5430ef4dca98bba8e1ea54c2163eb222ce5e5854e46bc858c311b54c43da518b1fe44d2f17b5dc21e978e94dc33e43db55f549043d2f524ac8b3a861aaa3a62b58bc82d66cd31342316b3854af2fe8fa2d254cb3913674674a49793d418367c4e49fb667a869aee2f68986c5692ce989a56154183439c4e4b49ea2940e752d0f28e988c49fe346564292ad94b16950c5e5593fcd115b1a254cb48a9a264c5871530a1a8eb48d12b22a61aa54c87ab2bc8b3a260a9062a965650f286bca6253850807aac887a62bc821e988ef52db11c46c4911793164896709168cbca725241fe48a862160fea185094361c52d792945ec778bba864dd591894c4610ce9632f29c8ad91b21ea489782498a2a443d892862ee77a9621e2de292bb93768c41d435647d30c5e46251314a3d454931504ad)
(k 9 16 0x27252c5dcbf9670e720e59cab8afab264543272618a3b0e2b66d4624e498161d4905fc7492f2862c650c30d677f5b11fd6842bed1b6aa5a620f518930252a9250c9c8e2a62b58091605b11873023e98621e2a60c754ca55dd411535e4177525d12867f843c5dd5f5042eec3aae16b614bcb020a557d4b1874e5130a59862ae4e55f09c94b30db313727ed2852c33d5730c529a11d6a186cd4b1d53b2cd82bea5b426a877aa62aea1af21fe34a57d3713f5dc5dccda9227ea1877aa6b5ab21210bca425ad5950c36268cbca86ab85dd690cf2d2b5a7e3721432be618d15654b0e303098e508cf95f2eec39794e411f6cd5314b33eaf93f504f50cf1de38c2f618625e1ca33d775ed6b063ad619e30d772de85a921aa3a45ac6d8d21aa488ea932afa1e2be0d199324c719de18e166284d557c354d306abbabdad615b1dcbf93219e57d414fc5ac5dc57c41d7730d5750c2ae4bd5f0c7b6666c60cc7a5e1a613e36644ccb57ce75e443c68cbc8d19df6cd793fd7943c73b42284285d11c55f043cd51d23885dc7132cef1a62a4c3071da11e1362d99d157d410bb96f2ae6198750d4b4c59d))))
(br 86
(k 9 17 0xbb873883a92312524a19fede8674738f50e721e98a9618a55cde8488c5a4620ec0ac61c67a843d574c54930c57d5f1b631c1ee4d9aa34c61a962962ae859b30619b352d5f14b2ae9885fc68b42a1ab218628698b3e2ae4c4cf8ff2943ea4847754956498b02262564f5067d390afbba40871a927ab5a2722a6a48a483555952c565472d2578738f56043127aac61ea528ac8c1a9634ea49811ea2c6c487aaa66189c9490ef2f6ac8aca8e2c6c49fe29242cbd8a58a4ac6c48d9a8e50d316f5790a1ab22ae2861caaf8d3152a5a621693d4c59636b463cad8c5aa658c3fd596f462457d590204e752c549494c427232ca197d097afa629ce324f515927e2b6565490525632d2564e72a662858caca7e8584fce750dbd2d42928396915b08b326ac8326ceab2b49fe226564a534457c7795717718e39d691492c627239cab92f3d489139286157674565bd21ea485648b2ae5f450caf9a67aa0e15f50c9b83d57b4e44856f29643caba4613718e55cdb1a20ee7294a20e56cac89baa6246a59576040e73fd4b0af9ca624a4a1e98986d182f6a481debb989525bd56c4fd692be1854e455cd9856dbd6254944c1aa54d492860d55a53f1492be50d1b18b52c5c46d54955c31ca98bb9534846b55f1dd615393d455c56c55c57cd3674a90a95f41a639cab952408afb0a988625490f5312a995f60587089967674b19cd0625493161febcac633a58d696f42bec294915f2cece8b382a5672a6899490d7a9262d636f4910b191f163525bd29427267d8531658c14b1634fcc518e738af94b32c32cdb15f2c67190233ab89493d462463d6314b2a4395690e32d22a59d4c541)
(k 9 14 0x33a4c4a482d2d19396d41fd775994c44c4629590f555d492d46045645654968c2b6a49874c5cd14312f52452ca4ab233a39256cdea92c38aca7221e61d31098ab65649c8aca861af3d557734c302d5994c5b10bb2f63149198b0bda62314bba1e2f68d99e2166d82a489b9a604e5524a19395ac2962d61cec3a926286654b187525fd0b5362565d93222b26245654327218629256d0f4c5cd0a5986196738db1a67a875859ca48a498ade8fa30a504a48c52440e74fca591b3146d8a08b52ee658b11872d25e422d49354f50b517d315816b45642b2738eb314564bf1ce7a9811d6296988ff32c44c7a9a62f22ae564b4a623942a669871204349ce29444cd53144c444ca49aa6494e0a5af22a5310e5564990c91964c44dcab94621e564e510b0a33245892f159354355775242b29f95b13155d69041d433d5535ac2ee43c6a841d6b46d491371de2a43bd3113139557062b663bd5307aaae4c40509de395a355d591072ee8da861fe50c3fd311fe6c4cb57c5dc355872ae778778eb4bc9b8729cea5872a72618294de8f55c42966290218aa486aa622a5416749d)))))
(br 190
(br 156
(k 9 16 0x59c3ad5739c57da318553c50c9989d0c719e5a87659130aa78a7b4a5e8628e717a768838c487fa86a58bb93b17705e4bd5dcff276ceabe2c64ec2c6618a19d644d79266ab855c9b2be17a07d33ce542d4f0abac653cc529461463d790659fe41c39c9b21634c18f41d43315632d62261861da2f4ff50c58cc559c294644b4a162ce62d8961433c58d4331e3e8c7af2067a163e985734bd10b2de31ec298a18f5e4d29857a430ab796975463c5a4a527672a9ede86755f1771631d95dd5f55c2be5ea9e30e33a09b58c755770cf2ee508c15e4a7aae858664d0abe34c2f2322f2863c79a16e6b662662663bc76b66ce8e68bbb3a698c585299933af2abeab81f50b1a63caafa9e2a82ee7786bd0b5cd572be216a78102ce9de276a7830c85b3225e42da108134d570d09021995dc9db3a342072cc942afaf2ee813b5e55710b58d993141ee3fda12f21ee2ee57c57c579672d29da0e16b5dcef0bbabe7f86188399e20e858f71feb18721991570cf58dcd1341fe2c68395730ecc8799422ce22c6458f2f47d099969392bb833d770f330c76876a76abb3a2a8c78bd0cf55d4f058d07664c550ccd067cef5dc5ed6f0c720e20eceabe2de5ecaf865a867f8f71072ee57c5a9ce1a315aea872b6a2ae1cebb85ea0ea183046689d1cadf87f8e750d9d1993566d43fc83a8620e0cf97adfabece936286d282cca1b222eeb3af634c336678759ce629da02acd341c87aee1de6d82f45dccd63cff17757c5ccbb841d4333ac88abb1621eb398530c186778284cd41d0b0838c15cc41d910eb57c50c50d915dc3bc34d7718ac28af8c559ce74cc63c394196c789d6457b0ad0cf2f4d31de1ceaf87398a12a394c28c28e539d0b1b50e530a5ddc90ed785a553d59)
(br 164
(k 9 14 0x34a4c4c0841cb5a661ca185725bd5bca58d2aae6743cc3952f0b7a5e37a3956b7145ad070e555c7351b6047115f37a2d62d6bdb3a0909164cd9d3bc6f4cc8ce9ca858de99d3145d11b1cd30aad839af08c2c02b79211071fe99ad617756ca7841c998d3a36adb7a55c4ccde8351993b4a5794162f69e1099996295a51e12f41c43e8e697916aadb7a0db1c46993a7a8bb95b1990ed6f56f0f3332a5a620cf48456d072de12133c33d2f5ac704da8679071ca52aae0ed16a9085a8c552c61c3e8ed55cf302d4a116237a548fa274769962be56cb585bceb326382ada9e0da394deb9a8db02c48a59570bcaae7a8af8ada1e988b78ed2aeac8d995b1af1c5314ceab22b298a661435dc38283ab62b22f634d4f46d2f312564565791595c5712f65e4c48bdab2a797752c41c9791b286b7b7a2b210723650c50d4b5645ec8dab630a7156f6f4335577245bcaf8ff0f51a6bb93b19d1c91c55902d489704cd4844cc56c61d5f4bcce8908f32dec48c38ed19d4cd0715b46c53ce50619c119a36870452a9e72aaec095a13131cbb8579ce37abc837abcaee618bf80a5704d9ab65ddbd64d4f0de831ca30c544cbbad6878879a553c61ade16f29ed280faa796b5edbd187244186b78a394f5ed5915f1075ac51cc3a9ec0a362b206d564c316b036b0e61b022f27642944ebca14a0fae098b1a56bce49cd6054f55ce9)
(br 172
(k 8 12 0x8d8a382ee39cc169418261a76abaf22fe46c714deaf2a58b4847cb4aee8d861ac60cf39c61a96177236de92105e8e7216d282f472b4a61aaebca8610757c3cc8393b5ec2ee8da9628e4ec4ecad1822f24eda555c1fe5688fa964845dcabb4aa183154b0bba962eeababe0df9776948f8e755d43674ed15711b0d341c729320a555c8395a17955c8d9822f6799de42cbb8f70d341c73855c569de3fcafb8a0bd3fc34d071ce4c8838de9fe3bc1cade9ce2ee4c5993054315710716739caf867cd31ce395771ee3fd4367533039d4b3a452d7f0e71ee4cd430ad1ee2e2c08e504c8729d2bc8729b5305a555c3fca195f14718657c615a56fc0ad5a54308fa86bd855ccf23e69b3605ebaa33c2f5a50cf395431a66157746d4f)
(k 9 19 0x1071ce1ce8598918a0cd0f561d7f0d359c61c728d362c3357930d57055cef18a978abb122f2bbad60c143c18a6047ab6219a609890c51a65683143cd871ca3058103bc7d604ad0c51de34ccd1eae0aae0fa312758e517757c55c6798a34d1b53c19a6985e8c5a660c13347aaf21822b434d891de0ad1826998aa7aae0f72eea78c30ff0b39866d8e317733d5f18a19e69a36038b0a3149888db3a5e8739570569c633a758e757c334619debc862a9e97a9623617b13a388c13ac55ce70669826043ac8d9076fcd68ab9ceaf86c43d57941c3ccb5b2630213a7584e8c515a7aa3655cd3099a0e4bc6055710713355cad098a66609dea38de9c10b114a3144e8bd3d42f53104e86492a7a83e84bd4b11b1b5b13b21b12d4ec9c56ccc38ab15e19638cb517726dc13d4bc97a11b2f436c679ea324a517931419eb3834d071ce31465a66988e23342f40c30fa5dccd7743d48b1243882f47129452d3167433c6d8e518a19d2245e8a51790696744d18a6682f473b6ade85e8838cb1ce1b5334c439c95304182728db14f27607297a3eb6a17a295796f437aa799d2441deab897a3e10247d7913b0815dd9d33419ae0852cab9de1a6838e730c3aa5e89553c08a7396a674bc9ea4c4ad50d69))))
(br 118
(k 8 12 0xa7a7ede8909ca4fd89392978e22b4838774f6af62b43362d6bbaf6ce8d30e322632c83abec088398915f52c9fa622d646c1a65687f85099e1968396b3048d11f11b20ebd8c126c41c19633cc146c6f460afe5ac4fd9d3144fc8397f08fa8e4fca58c32ee34acea36afab23021a608d6044fda518a608c0857d3f69427ed298aceab26257116734a34a24831469a26568bb8ad294a789791f17a0cf47c2ce1e8492f4910e717a56883867a360cf46d7b295bd1070c54fcaf9872f65bc4bd4b4c541)
(br 94
(br 222
(k 9 19 0x2de356ad9630778b7902a98c197752cf50c19ea5acc78d7b12a7a72bc863c872c62444d8c3060b1e75a0e9992f16346c1d6c59794e43023fd0725e1875ec69a360ef1a68392f4c41a698ad6a381fec799b31254d332d65e4624b528ead8d8869b1e5ac46cb3b120c546d7f0612f29c87b8e71d63bc7190b4bd4f14f23612f31ea7b1214f6ccbdb46272998bd96a31e3bc9caf2a5ad22ee262998bb8ad8b7ad6878ad15b52d2f09997956cb7834cad0c7b4ac4ac613334d6b41c0c74c4c3ad62fead8858b593143d6f0a78b52f698a7e2e256d4b16b31e42cbbac614230e51cbb8bbac6388bc902529d20f758cb78c51895ac5bcd31a733625e7256b5ed1b5244fc9982aa721862c6b5b9a16b20e99af2063a9eb58d39771074e459d1b2d6998738b3a0e6197934c30c8396b1aa05697753d1b11b1d299874ad626653cb59aa30839c8d046afe28c46ccb1c4b582ac8d2d66a96a0ff2d69988fa9660853d0f296bcaf616b30c3a54f1072f65a4b5a6617b4cc26299ad252c5ad391844e4b5b9a266bc9deac82a66996662c5ece9052ad64bc14a5ac694e417763d892f68d8b588f8e30d323c56a3648a9e2d656c62448a72236bd94b44c27e56c4fd672d2838a5a5e1462445286908f1c539034d3f41cad3d431e59d331674fc4fca5a5e3a4b78bd89fad25bcc38bdace2d25bcc396743d6b4c541)
(k 9 14 0x27427ed1ad65c410726533564524a98e55e446c30ea4ad659c1ca1cab7a92266a093f57c1aa2ee9888b57cb887aace7554b6c430e98a0e4bc3fd6b2462d67295b4fc5ad590b78b3b1613ac0a664bcac91b54c282302bca5e46d4b5a43d4b591b15f1c95ac5ac504a546c33ead8b5b0299a925a4ac8a087f8f557c2d67fa922d62d6838699331844cab29fb4a1892d248833ead9692eea08bbaa67a8999775643d5794e43264e8e898109f861a36af883ac6d8846d13504911134e44cc59cc31d628e20e9997916a30d815a427e346a59475a416aa394b15f525b111b1475a43549fac656da50c316ab8979169504282ad9671675a461cbcac69c9ead684fda529629e29ed28d29ea29e29ed8baab78c490b09f872ade989875ac31ec4ac61895acad9632f215b41cb592216f2d658c71295a539233a2de34a999075ac1c52f0e52b48d842d3f236156b1885ade74b02a48679071d216b2ee43d072fec08bb8c546ca58d2ac6ac81a169579177624f50ea9413d56f14f5acb1877869ac65ad594e5cd))
(br 86
(k 9 14 0x266296619ce1b144d412722842bed8a920ff51cbc83fc9d4cc314b5097a9661864c7f95f2743a4b5525810b4b6218468c309b110708fabe8dad2368b4ae25e42d2d8a822d238cb50b49675045a4b51695e5393d4262c387a854d494c579091af2ac8af9132be3fd33199121604c30c34e4b4ab22922d27f95924410226559199272a08a0899ab2288a08cb18630844ad27a8a097f0f754c35469ad22665a4bcab29893a3622364fd590ef0c342d391335a4bc830d492b2c08619334c4e5674604b98bb8c356456d4119914929ec08acab6bc86254929e4c56f2c613a5e4b18911335653973454c5a4bda262f6a78ad91311f53ce730d5311351c67489a8225e39d4f0db47d690369ce505390c31b60ff56d7b07f98634d7717b312b1a9248856c58d772a62f2c4a925c444c61ad21890c49ca618c718aa4871ad2a785dce512f27263a825285fd6931227e5a5710c51a68d841d4925ebc8838a3873a7e69856d33625410a796f5047790b18a2b659cb4b12036d3318e40aa660c1de34cb3902a09895e5393d4326b38a9a166245bd7b2922cebc841cc4b1e54d631890d341cbf8bda5e2a65fc54d8925e62ad29884cc9c9ce1862a699a0e193272a78a79860c99aaa78c31ce579a60e723664c610a4a3639c47cf32d42ee3fd1b1cea78a788d14f27c618a79ce29239dbf5fc6e4d3af2bd830c610e953ce68c9af27789f8c9a664e45ec9ca9e5e50b565bd)
(k 9 15 0x61aa630452cd507aaa69c93f2beb481eade8cb2c44e48998a1224c4d55041fe3149114a4c5490c118a2364e4c31bd5e5590f433c505071e62649c85649c852a82678a59a67482d6a49626584c4604b493956489aa615930c4ca966082eecc94b5644c5692826a8aa20e1335a431460ab29f93907194a2a46aa8219e113244c51aa27e4cd59525a515f0c32363a4658d55acb483fc4cd31525790579793544c84cd4b27e60ab22b29c9ca0f5272272a98bc8c5a66a5ad20e96f432c2053910727e6a862a961aa589ea2954116b2be3058118913f26652d5f14b0c7a0e61c97ad2a9a62186262658266b5a626a861d6b15b1075ad3328274a9226e52caf8b486aa7eb589093217752caf9a55e44e4608e91ca6943bccb0c313f2ce629aa13f41c3ad8f2ee6988396b2ee59c8785d8bf1a630462a7e8595f4cd590748ff4cc608609860c3302b49411a4524748a49aa1323a58127218aa09221b12d246ca498a2644cca496932c59d391b12d216941d331874e42b6df96913959d79354f56b49d))))))))))))))
(vacT 120))))
(vacT 276))),
(pb 1
(up (k 0 0 0x0))
(brp 275
(brp 276
(vacF 276)
(brp 277
(vacF 277)
(brp 278
(vacF 278)
(brp 141
(up (br 161
(br 131
(br 117
(k 8 14 0x1622a6a388f54c5dcff12127cb296905aaa66982d24f96a2ea9995e648bb8ac9752ca58c32aa39872eeb49921525a469abe5b8c18ac8c95dc14264b0e16f3255f30c5f4ce8698b75d430d6d0d3594c50a718d2725a55f099ad25045b95e2bea985e9390af304ff0a70b7aee578b79fe14eaf9866e857c538539862dc4f18f2ee186af861aa64785389f95f2dc60d8f0baabebb84b9612ae57d4705d58763c5395f54c4ccc327c2c6524af9661332ccbd2ca166b98c316117357c5ccaf8af97ab28b78caae657d4929cff33431aa997d2da30e4f860aca1653145b8b917930e57c27d491572beb299a2a65e94e1bf34e54cb2ade11ec382f4a757cc30c328e55cc7847aa631aaf8ba93e7685e8b7aca16f0fe5eaea17a59569504db)
(br 109
(k 8 14 0x59452823e5c9eeac85da3a2ca34c23c5b9ee2de4b9ea0c11fc1da5db1e0688dec799e30e1f2304b957d630afab2a3aae172af8a323c3367699e14e4b9652c6c599a175146274b928a63ca35d46293e2dc57c6794e2da2b253847d6d3159f0cf58ccd0f725c1fc2dd8b14519f334a734c1a23b4a50b69323b4b90d112e1a24f99a608961454fc4756f16f0a2b1e29c2e55f2ec2da7a9a6172608af91f335791752b209f564b699a58c59d4514518d28a4f982768c791d504870af96f484a283d4b2abe1eab7a7217d57c4f95211e1528f8afade1bc4b88f93e6085285388711eaf8568cf8a528a478a316e21d1f14927ccd30c5e427c488a716f1466199a51457cb39525a4ff)
(k 9 17 0x5d85dabe13a4f8970cd2d2578af82b5692b255c11e7a957292be8ac98d2bcd11575dc7f8378be9feb795f0f52aeb38af34414e7f95914a66ada788b68564c16342f56102f5a55b414eb784488f91a66860976182488498bd3c58d3445f4b08f54e447c47cd10c119aaba8a768649d22de16e8f8b491f16e5d8afa721fe4b82acbb1652ce7f98333657821d1f11f2dc25cff19b2bccd374c3045af20609455e4619d22acbb16a2e630c30c8b3346a87f8c9a8a08b1462ad6f145136429820b52f53915716d5d4514ba8c358ca90af96330c2c6b9a8a5d89c85857719f5646b56d5d454d450bbae6b182c661abe2bebb99b55ccd3b45e42be508baab25b457c57d6d2d2458b6969051aeeacafa7f8b18be9575642aeafada618b98b9ab22f2b196d0bbafa322ac99d09b5b42d57557c5dcab334f133c272ac82bcab19e30d450344cd2ce63d6d09999a0bd30c30ccf634ba8af564f11f224216e66867a8a2bc619ba139179336b285edbf1594cd672ac59c62cc396eaf8336ba96d3445645d56d4cc24d6916d093156ba96aa384e4a293219315621c51d7723cb554c0bb2bc8fab22f23255f09cabe498af96e619ea698578ac8bba3e1365784999e1595dcbb3541762bcd519e6688f8bb97651c5cccf374f7)))
(br 127
(br 117
(k 9 17 0x2d20ee0ee4ccc35dc36c53c67466aee659ee70c5bc5bc60ccd5944454f29c2ee60d691693c45bccd51c386b2836ebf94f70c595a729c72cb79ee0bd5a42bcc919e32d470770549ee5bcb1996bb8de0b68928cd655654fc71c24ab2b2eb483dd6319559465d69306bf8db9bf099b3234ab4bc633259583169584d983b97f0cd65cdbac6bbae616e06194e5e9ca0bd5943b9470bb96131e6e96e608c502a5771975a4b7324514bb9692ea0a730d6f1632ca5a416ec794717758d752a45bcc7a72679f615e33c618cd1255dc5a8cd564b0820cb9aeeb185dd612c6b78b88bd2faa79ee066b065ccbf98f5645dcb7ac62eeb08ee07f564bd9632de2b22fab99eed387b8f18c35a432d4f65c08b09f335755843c427ccd56433abe8cb5a54715903f966b18549393ecb76bc36c504cf17153c475592de19a36d6d035aee579610648c55a419257ab2ce853d7b0bdb1eac96f0bf87daeeac98f5d45fc6357732eb18ce8bb96eb497a0cd5642dd690728d999ab19691775842ee61ab2be866ada888a396f524334a286f4c30cf0de9eeba866a8a63435abea72d98cbb1e2eac1afe31636c6294f5a434e2cdbd19763d6f1390548b916e619ca3466cc4e4c32f42dcdd1753145145a85aaea6483d89f16e33c2ea5a9416cc33cc333449466b06bbaca4b86585d4a119a678ba97d2ca196b491d21c6640bd2e29999a5f58d17731a2ee669832fab78594cd0bbaca5e59d0ea9bb5dcd6afa9c85bccfafa22d691731b732c5cccd177366b2aea5385c4850a917aba8be975085694e51330cb5d44cd3f33471c674a930614f215975a4177634c5b3a31abc8bab061865dd7d066af22f2c5aca9c96e2d25f464465aea30662d6f51d5f)
(br 103
(k 9 16 0x18b1653cec78a29630b28a7b1ea2863d7152c36c498fb37a72c7d8a363ca4afeb1852c1dca4ac6618a31b6b792e2b25943c56d4fda706354b1655bc5bcb68b6abe9f85b4b2afea2b4e538608cd8b497d57cb99e21ba6687695f15f2c62ace52dc1e2b196516357c77057aca53c2445a98d0f15a55f146538ca85f4b4a8a292ba8c7ac6bf85e56314527eb285f4e51e2b4a9e31e35eb1ade4bb2e0a31ac5985994e2965bc10265a720ee608a29752a42ea8f8a30508a32ad8f2e6669da1650bd25d8d0af514e90a294b4e4b291f1632f4b7b9a0a752c47c9762c5a4acabe23ebaafa10a28c4b853c972be4d8ab2dc29c558539462cccd3942da548c30469965784794603e8a358ccb0cb56432d4f0a65589f8cfaea634b78558c30dd96a57ac615632c61a961961962cd255a47704895e5cc51828cb4b3a15ebca965385188fac64b9e2bb857c668b096a62c62d6f19116abbaea08e977565756645d409747ce517919b32cf15f56951c59416934ab2a9ec58ac824a4bad252cb197a19d52ccb1415242d4a286e8db25d655fc5a44bade35e2d21e292afeb98378a591e16a494b314607f2cc51ae60d152cb982f4e55949b5dcf7)
(br 109
(k 8 16 0x25cb3a722ce18d27cf712eac8b7ae228e32c32cc31ad186648be97a1722f4e516524a51cc119f0b193e2bd4b6fc3125ea4a24ab2afe19b37ebfa8e12e47c5fccb2caa78598755bc27c568569ea05494ec497a2cc1524b87a92233e5784897a688a78c9594152c489d2ca65afa31a5f499899ada5e4a79252ca609ee0d119b29e9c89c98237eb79ee186728568c48ce986528b318278aceb48be96518d16525cc117d2a45946094f186a28a382a4d12660a56254f14f594a09ee182b3ad20fe13930d67061afa4b8528a90ea539ca0419464b8cbb1a59c634a09333dc25c6714121c57c9c9612ca53825d632da59d45334dd14f16532e19763cb696f53c970f12ca1e257d970b6965335a707b394a716d29e19a6899559d3f)
(k 9 16 0x2c24b8b2a8a4e4dd2d2608608b297a5a459577394126b4853cb397720c53c9b3743042ee4285f5593c45dca90ac9773c43c5735a41ed6f08faee5a4ac8bbac25bc971452c20b72a4a2ad2304dd3442ce6e89982ee529593c44b9a2b4992175282205771332ce504505652c26e8b5334b33dc674b08b0ace51419a8f85657d2ce17d5151f2c247d4515d5f1fd632965ec2fa3347714eb7aca2f614ac68b78deaca266acafa585113947a82bd5f133564266b69ea788598c11220ee5a8af22247c1ca5bd6517d28a8f92e74aee23e12e4e4b7aca1651d45bc47cb7aca33a88afabb84b84b95f594b719d31ab38998cf96f59c5f45bd6719c5384592e5e8bb87a83d54f25c2bca734467411e7a852b3a68ace78ad209517a26c5988b25c5385b8b08ca83eb7ab28bb96f16565d6916551497052afa594a294e2cab39ca2222f65156514530457a721061465388b16616167d772ce12e35e4cc832dccd374c301fced59ca28f70bd0d298d5c43456d3c42046899a07f2de5a8a31630ed564f11593dc2d5452cc5c45194517117a5a94a2b217d5645f5392c214ec69452e27684c9ee60aee17128e3b85281fcb51461712d4af2cc2e22f4928ee28a4f982bb9d21160a79eec68a294e6086093a2a458460a720ce0d16346354f16c30c20d4f14e2bc43a8a10e29ca3334dd05996d2a430caf05b4be96f2960e2d29524e42bc9d374f70bd126224b505b4f1344c15a4cb))))
(br 123
(br 163
(k 8 12 0x2ae16e2ee578cf5b427cba9696bcaf1af2d24b8689e215e17a5f57533ac98bd97505baaebb99a0f10b5335752ee5a4cf5645fcac99a5b4acaea5a4bd1824f82eea09490ce97a7daea67832a67b5e61d5705f5af33ccb0c92423042a44b86bd772dabfad2579d619605a9495d5af06a9c636d6927c19b5a4bab3e1775d45dd696bcaf0cd9662a65b4b4b0e15966c266cdad25784855919b16a1a2d68d1aeeb492ebf82cc9f0d136c1bccb5bcf50c9832cad3d5690f56943d5950568d50cf6ac304644f132d695b54f)
(br 169
(k 7 10 0x5a4c9996c690ec69b6a7969564b917f23e53d450bb53c5299610e6e8439667a81eac99b64f87a8d519227d770cb28a29e5c99e0870db53cf909709723c21d4f30e1b64fb262e627c65aee17f21ca799e66817ab4ade5dc12eb78bb9f66783359f61c27c1f6a499e28a6484f9320b51f66789f0cd3257508f282172539b6bf8b28db53ceb)
(k 9 16 0xdd1456bc3ac7a9732ae2b26a8669830eb1a2b1b7e63475a4aed8b4b621a24c8345632c255d950cb09738cb50b9ac6a0b5e1ba6bcfb2bc136d986958d6bc5146cd692ae6586689c89738c25ccb1461ba419873d46dc6cd935954f5dc0cb2e455c5ed61334334334cb176a2aee0b49a22da28d4f282bb9ba0bca8a5d4b694f0975645d5415dcd547c67cc59450ca8fb2f2ac95e28ab28a2ada19524aacaae1e22da5785a5935945a58b057996aba9e28a5d4668374789422ea9285988f13655ccd2940cbaea31bae5b8788908e551458cab8aba9e52850850b5e15e7d85789732cb99d616a66afa15e15ea296d0cd1a21a25785cca595e335251f63c5dd07589b68c928759f6ba81b152ddd14b55c9b0af3ed4f0cb0b334458caba4a3ec32d4f295b30e692e3c425caf165125674c6a962fa494bcae61962cd9b0e6aca495751753ed595dccf1af2de0de67c5b8b799f27c4b1592e652c52d452bc292b78b9aca758a2860ab21af19a5fc9f0b916927d1f62c28a5b4acafe67cc390e2b2514ab99f33c67c2f2ac9450b4a8aa5afe26633d5709f14b6fc5b57959caf08f0beb26538c986e58d5a4be95e15729c4b9612faeb85e95e324294cb5a428c5a4af3744b8ae3aeb68cf8dd1f22c25e4b6b26438ab99e34a55cc998d14b326b4acaa7b3616653c514c986e969326a794e3ae4b85fc8708753c7f19314f21c8f1931595fc17f374871692da2d2b2b26a79572bc2ca64d4f08f55ccf19f1bf5fcc3b06d98b28a296d55c5159f18b5645bc334cf58c52cb19872de64c8709719e2ca4f9871655bceb69cdb)))
(br 143
(k 7 14 0xf12d217d3b4bc8cf8cfb0e7c93f21c67d7919327e7686348733ea0ada2bccd0b6ad20f95b45b99a6185b8af2ca15e30c2ecb75a4f5062d5733c34c3347289621ca7053aca5b8ab95e30cb4a8a27e5a414a608b699a2dd57169326478ab99e2ae5783c56932669c870a58a966cc9828ac990e66b0e2d2a38668584a099ac98f91692fa14abc8bea8a172335653942da6796918d3122d26257d294f129d4f)
(br 103
(br 163
(k 8 12 0x4745f54f564b096a564871362b2c58b085859f12eac99a5b41f6c78cb5dc2ee6682d4bb84bb26718bb99aac8f12bd75065aeec88cb316b0866afe0f3b1ebbada19167cc78c88bf8cb6bcbb92ea98d7869b161496bd535bc16d16d6458f0ed32d7516f5f55f16f2a62ee6546542d5752f229d610a7564a792ec99d60af6947884baee1615d4be8ba86eb32b689b0bc92ebb99a0af14e4b9794742da5dcb89a61e26549717d2da33434ca724a1361ca699daba8698bbb4abc817572d7929d5f3ad570fb0cb15ea78bb9410bf97a5056d29e19f55c5b59d5e45f4b6b2a2fa4f5933ad69)
(br 159
(k 7 11 0x2dac583c56d15ed28f1296b88d296ea78b298f0b299a2e4d31651596754b0632b257aee19a2eaac8c78ed5b55f031ab896f2d2a7b2e08f15929d8b03586994ecda9e3365795f55c31ea78b6aae2daaf97f14f14f29d650b2a9eb7b4e6d85d4b90e332e578a48af514fb18f1770b555c1ac3b88f2dc1dabb98b1775bca734c0fa2ea54aee5bcfb0cbaee2223d8db5cc3ec3ed971772e662ca757ceb)
(br 171
(k 9 16 0x5aa4a2e2a28af0af63c334579af0d7ae207f7045f5715a59b53cd3830d8b1e251466d4f0618ce668d798f2bc67d795dc18b724c6b5e0be96d31ad2a9e18d53cc32f2d98ba8b8b626bd7751430d6d12556419abb85298635eacb16121654af1111a51862bc710f1324192a2a42a7b3614a35e61853d772c65e4cd69c2e4578728f115ea78634de96553c53d791b35dc53d253358f25c29ec78a78b695e498ba8538538ee6685395ecd9a60af2f2ac8789590f15b4c317714e58ccd57c5e4698ac9956bc3b4ca9795cc5144b8d7969654bf99219529e3ae6947254f68cd992e67cb78788b492e19625c2144949769466b1a12e27a334c30cd53c76b920a78b4a4a358cb1864bade5cdaf0a996a3b4a78768a772c619a6bb8474f115e22c4d8bb9cb0bb94632a494a7834a66b96b28c6eb8358be98d53c92b5e4b865d250773b42d43589b6bca788f34d8f11d0788cd15247823c8b2dc4d85a98d2ea594ce8b6afa4742224599a5386681eccd1825393ebc85f5591775d45d4c6ada76abe7582ed630c10a53b54504b9823c51d0c7a4a578ac97109f3367697933411e25c2a425ccd1e2c7a4a758cd86f45e4f9334334b92b22caa2b162be3941465e8ba972378729a625ceb19b2bca708e8eb0f117d7246958d66c0c966c7d07b29ccd0c11e23358f25c2b2584b4b1a33663d7d0cd5946c57952c1accd8b707129cd353cdb)
(k 8 14 0x13958cd2847561272c68b2a8a5b4af87d95f1453561af63d8d0f128a88945196beac65e4695b128ab198d0bca8ac98c5a96b28a29a50eb64c908c9b1ab692e67c0d66daded3827288b4e1452ded38eb594a717d025c695af63d455c432c1c6d5b1a5f488ad231ebc84b98d0cd2fa1bad2a8a64c28abca9615e0c966c6d92eb4aca1b6b7b2e0b69960a976c66acaa282bc2ad8f196a28d364c25c3ad110be8dd69425c314fb1a6c9acab48648594735716946cd8d63c2e235eac8c7afa7195e32c5951152c32c3ad115bd77))))
(k 7 13 0xc79830af9ea47457b1614257c2be5a9ea1ea3262588e9726986995e61d770c91ca61c69a9e2ce57c34ac78c7b26a79831450d55645145d8a73348e94f62c2ec719832bcdb06eca772d773165ec2cabbb2e6981ed775cc2da53d8f61c396ac97b1af1a661d710db5b5a71592cac183944fb1a316c3860d875b463467463cd5b1ab686ed6d5c4695691bb5d53357ceb))))))
(br 105
(br 135
(br 169
(k 8 14 0x2d62e676876b0e55c3a58f04f9da21c3b4cf5dc3b4dd0933e420e49962438c69f220e61cbb8f92ac132749ba33c24c538ba99e76b662f247d6d1872f259c9323ea28a2b3e1453e46eb2a0e551476b0223ebb8bb8e52de59d590608bb99e768a29bab6986166166a28c69453e45149c981145574a79d25b4b9023d872ae10eb3a8a157514a79ca0b30ee23db35dc304ad8304ab0af9663045d48927d770772ae6788f94e768679072b6112305771bab699a18f41ca783b8cf05e58f24cbba0ed9821c8f08f57d871b355c0935e58718157ca70cab0e162a29591ac61c9321cbb85149355c2baab8abaf2314cf17718f5645749cb2ab78a294f2be2e661d572de538429ab08711eb785f85727c26ccf10711e498ac84fa223b45984998a53b02e085f864ca717e3045caf214e55cbb91e0a7524c55b4eb)
(br 175
(k 8 12 0x1810cbb0aae96d44c5d43b463ce35b53f0ed0b552452461db3126538b69860c6f18c362cb98cb8a76cd5d3ac57462d6b18b302df9490eb30cbbab231e31a574cd0cd6042bd6d4cc3b4604ae9d60cd1d64f8d50c5aba266ce827c5e99a76aee30d594e42e41ca5b85e9da668768bb8b70bd41c539d623e5cb16169152c78c799a2ea1b666aca8985dc5dc7c8eb634cd0eb5a438c6cceb5756d5042ca718b69f279c1baa4b0a14e7580873b4bd23e618d996ebb89c823ec69725b56950424c5e4b756d4f)
(k 9 15 0x1d64fc16ead9da5bc1acbc8c51daab8ad875aae1d69ca4a1d65154105cd675141d644d7155c55d491710b755c5c54953c2dea493f17917962cb39730bf16e2b54f5156513f18b53cb7841cc32cab3ab20e55bc20eb7ac22deac819a7c9690af64cb6a8a4f567048a8a2265c88999a28a5784f9d6abb1e6d8a29591576cc6dd730e515e1467596a2de55c2ae4d8ad166a293f1b34e4ed16131e56d4104799a27e7c8ae8992b67583ade350419a72a661131573adcb3b45d49e83b87591eab8bca724cc1caad8eb505b30d991e2cac586ea3e56d4f2dc1573b4cd2263acc4847d4527a4cc157515a531259c99b962582d4649c62dc7c8e918c9f1332ba39457472899ab2898a099a2ba594274ae95e59c32ce55143954f08116e7c856d4516d2ce56ca797a769560479672f457a7a2723ac59d331caac84e4ed53c33c5782aec59da8fa8a04397a76965504c35dc234394d50c5aae2dac08b994963c678dd5943a55726c2ae4d8a31562dd770b91b62ae5b8e60e55942ba7489b5cc595492ce438ae99d18f65cc08ed2da48a8a165292558b753c29c33c65c55a8a53c28a74a82b28a097a55c33c728314cf575490b7a9219e524c714921c5258f18f1dcb995717a6d83b58b11e5ba2631653c2743b853a926e8ed07c94e3b4ab06e96e4384fce51453e4718dd24c65c62c6b03594e9f8cba7216529cbc8bc9f2a484daee1655e541177314cf028cd129e7c9650b7504439b6668514a7b0212628a126a79cab2823cbc9ca375491394443e424c24c24da53e4bb8cf5155730d6b)))
(br 131
(br 117
(k 8 12 0x16f05f84b8c097ad982f4bf5b48714923d8f0598fe25c54c6f19b1265787f4f4af3824396d19a5882cc491814944958b0bf316668579265ea8e162192a98bd0a724d5f159302bc8b4a825745053957c2bc24d5f63c172bcab6093504b9a7e0b15ecbb8bcabe0c62f45d49362c57c57d7b2ee59a8e5b8b7811eb78df95eacaee18124c5653957c126af95b2dcc315d32a504ae9391654fd9b165504595495bc504b7b1e17a06b23c49b1e0974e4a08bd1995256f54c66c505933163165bcbf51c61cbc8c5a825b4292cdaba11e66abe0bf66c9f95f31e17ea389f99a11e30d6f55cdb)
(br 122
(k 9 14 0x344ad80af635592de9c8b28668a71a2ac861d1f56d452ac52417761c2d59f514ab84399f35e13344ccfb1ea491e0f91aaa286a90e9fad6034559514af2b62b2b78322ac9572de0cd5bd4923d6b0b747cc302cc485592d2b5a7e292b784793f31eab8c796f4f459d390265654fc11eb5b1e2ca66d5716d16531e4cace2ce55cc3514db16d33e1692dd8b0b311ea48c599f5a4ac96d19b5d4b2a7e1324958124c3023348f30c4945b9b32ee16e6198b06397aaca72af8bc8ab17930c1261652ad8726c6dc871860ab5146dc66a661bf2ad3923e30d7723c2ee2664e48f2ac624c69692da31e704b6a664389e96b31236cac96d30d6f0cca92272c0abea984f4c098516724ab69e22d46142f6acaf25c52117b1b323a54db90b5b5e4d85e4cd35a66c6ab4a23c54b3a67c6298b19b59d6d066936af82cec88b75b57716d47d75068ae217b1592bccd34a1a254d9d5e464454d795d46443357934ab68a99796042d49f9815ad4505385b4f915e5a9260c529c598579266a85b449a66344bd16d1a333e64ca736c2d4bb96b16d344b75a547)
(k 9 13 0x8e96d16531e59d450b2a3a5143156d0a719e30ccd55c2cc31e599795145149d524214ab94728a23a4985491327215762c2bd732daa28ab93315e594cd1ac44cb685b8991a2126618b5adaa2ace0c3484504a909fac2594cd272629ba28e55c28e5aa922ba9c8ae9414746049c98618617718699a725d462cbb95f0db156b38a395e0af4e4c3326aeab216a11ec996aa98c9ad607c926c08af4cc60454d792e617eb593223e302ab97730c55c54d930c7b26b5840aee5cc1532aec093a7c88f8b922612631e558c32bd677042bcc796b1860952bcaea8ebd8c78bb99e2e66d84c8b989f98f524ab12633c16a49986b5b4aa29d228e4e42a651cbb95612659cc30bd18a59c871531864d8af5b45dcaf86aa8e54c344619532ac6fcc999e1672bcb695f17a4382ce5e9864882f4c326c14e5dcab05dd1f2de53aa628e4e4cf14930c23e23c579562f433a5591a6899aac85745e96d5bc51c34aac96b1fc59c19ab5a92478ae95e5585794930c30d5f44cf1)))
(br 143
(br 122
(k 8 13 0x5b5692ea5dc13e3b427d875b42d5654fc19b3b53f17727e66ab254c5b427c548b696eb4a9e12e152b685a8d129e30c5946196ead8cd2da674891da344d899a4b8d8b9236235423466b3ad285b87692e2bc54ca764c5d5815dc3245c8b50ed0b2b26a796e16e57a7e0d8aee3445954f2dc2dcc30c32bcdd5142cea2829ca295a2742dcbd1a22962dcc35a414f52d692da09909964d6d0a995264d710d1186b4a8a6e85b44c9aa2b22ea5a59b2da538b89750ad316b48c594731eb693e0c753c5b83354f29d654fcdb)
(k 9 16 0x1411412dc64c3b4a0a7e3742dabb95d2ca2c25e41525a9875b5470dd1874fd490ae8a9274b296d0cf5e5413cc28e76b02668cf8f319f33463ccdb1626c3ccaf0f35dc5d45e4af12232a0b75dcb395eae82bcf326c179345751772f6ae99aa383cd3f19e0d13cccd0f32dd4903b45399a6d8b952c2ae6795b2d25dcc356428e498cf16e2da0cd9652a5692da3c4af0ab98131e4f8b72ca66866857a8e29c254668912dc4fcb9574f309715f3746795b15f5a4bb98615d51c30cc70aea8e31d950dd19530ca718519e18261ab215eb686382f94e488b7069ca73261aa5ba7e18e6085399e5c8bc9650a75b4b3853aae2dccd36d4f07683265b4b99da12ebb99e2ee4faa60ea24d4726c5dcb70a71930b75a4ad193574b685e4ba94e2dc16e9f8c11667699a6d8d985dd9316e67864c9928e6d95e14f2ae59d9b2b60ce92ef1aee0db17c65c7519a1b65dd6754cc30a794e25cad8ad96e62c5c40a73b428cc9694d9aee1af3566cd772dd570d9aee25d870ae8ed27c574b712eb386a86aa8e1022b46a86aab2bb8ae8a93245ccc99671712cea38254b7366bb9ba578a38d38c0876b4a63cae84a9926fd7717c2a40da5fab62b65ecd10d1324b6868b223b57731e4b8ae8c792e5b53f1d41a23242a4ed25c2eea78275692baa394ec99361b616e1a24b864c692a4c095a0c16b48d0d8aee302a795b1a55cc60464c975e4604d699559d5d0c12ce2dd6d2e4177564b38b730c5d46089f3b427c2fc5788f1b41ac478b933c204892d4504dd1950c112eae8d9aea0c8aee5ecc992e56d79344cd3cd45))
(br 159
(br 103
(k 9 14 0xae8b538c1dc5395e1c60ee2ee7d8a72bc91053b26438c993615a55c3156d08557462cbd0c99d205366d8f21c66cc71935dcfb0f1b1e66d8b2bc4da9e2ea52436cb914909b24cabb160b69b6b285c9265248706db2e2ae5258b19d5b4910b314f2ba748ae8bba9ec58325773ecaf514524b28b2b2e29eab8cb90e11e1f21f2ba89f29c23d410a712e2ae479c6c584da4a21c769215b462c48443ada53853a8ace8664525755b463d730a4adac595930262811c578d621c4d8a70c51dc382674f32ae47aee1493162b5590775dcb333431617a5944990e2bd2505bb1e55c182b29d22da628abb165dd4f17329263d4116f3165cca715f15d14e258a0aee2bc12ec7a9e7182927991e2ccc596a8e87691d03b8c094e2ca478ce9975d59b0a757d570c70db57c33a65ca712531c3155766d730cba8e57d5b0cb9a71b653853a8eb787d866c2ead1a4aab96f1dc3ed4719d2dc2dc7dae6c78cd87c829d57334c504d8a768c5ccc506694e3b59b674504a79d209f0c6d199b3ed77197021de318c2fd9b51cab8a705c8c65b82fd470afa925cc8894e14eab9b616151c51c6348eabe5385385b4a7494a7aae32e29ec795f2dc9362ceb)
(br 99
(k 8 13 0xac8719f623ceb27c8e8b9ada1264384d8af043b36758578629d649a8e15e11e2cceb2dc2dd6b1562ca5645159f2da2caa7861c8f18a65c23d9f062aca5c4b5a9e1aa336a78a7aca11e4face7a853d5715757453cf547430e30eae842aea18a23ca91655cc16c7493e4e59b3ac06b5cca784cacecd8acabe579b607716524c5ac574c55248716d1732ce5b4b2a8a67c55c2ba428935954f0c5474b9051cb591e43866d712ca5ad4f043952629ea05655d3149d15a5b424d1d1671456fca38a3b2636859dbf17caf0cd9872ba2caad9733a410e51ca9272628428c5272bd88f3acf3)
(k 9 17 0xa73ac38c9309307593ecdab20b61cc23b361823b8bd0fb12ceb04b0e66689b02eac596f06697aaf9d62bd9b21c37811d564a28c0972c58c599a5ece324d470a397233451d1d10eb583e54734e2b2af828ec594f2b255ceb16551421cb91870a75bc51d574759b09117221d6b0af16b53ca2ace6d81364bb4e19f59c67d6b31e4383b84bb1e049ab63ed8f0b299ab58c796b52487222c385ac63cb5ab67484f98a59d57031e49ada66866887514282bd9d631e57a8e798c7835a8e2b65cc33a4289318734e7aad62bc5655f76c2b20af23d1d19a0ac9e6479730b691eb59eae088e83595e1eab583f8df91d1ac2bd333cd9d5dc2d65cd771471595dc7995e28e76c28ec9aee7a87c8a395e266bb99ab383cd770f364c32679ace32238c55cbb9932ce19134a7a9c6478b49851815148eb5eb5a9e28e5ac5dd570b594f2158f17a2ea5dc3b43b5771771f22456b514565390892ee2da5d4f92d4f506315928aa385a92657caf0b528a8e85256b1ea55cd38b987c9411acaf98f6fccb8ac94523a2ae7aa8e11d1693d56b09157cc79572ecdb62c2bec7836231b46bb838d772be12a17c3c6c78ee1e651cbf0bf36c4cc931a323c6b15f28e5dca767423caf9476bc0d6a3818c39a8e29c47b9628217c538a0b4e14151c6b14123c93063126c7829da72be06b29d4736c14f78c1ac8f26631aeec58b98ad85eccba8ec58c630262d5f1e35dcb33acb7)))
(br 163
(br 103
(k 9 15 0x14f14f5b4b90a28a93ed1d07d9253042be4697214e62862a9e758af96b29e494cd14f0c50e32b4a59932b44d8c563c471f23356f53c628bcb5ec7871aee31e0ad5e54f64c0cd15ac0a9e29d8b1ac29ec0892aba748928a596a29cae96628a1412246f0f91c65385399a15233525674af0475932eeb48c2ae232e62c2dd855741f2b4ada2b65dc44c75b162ba8e8c5ab23165756d18b3ed751850ed31624aac8fb5d42b2baae218b0eb3ed755b43ac2de759f61f6a7ad2c78ae97714116d282b48b68cd574eb1750af326ae87699aac8a092109f322b4a3ace864d8518a2ea18a758cd2a67687188f192ae8668d2a26b5871860b4a928334ed24a5985c85d4a916e13e2dcc13acfb604bd0f91130b514e6683359f1d6b682d4cd565750f119a2261d666853ab2bab260f96143e4c98d28cdaea668c2abe538fb6043ac578c58af2d6718b78b7a9e2de5d4bc96ac9864cba94e1e65a99aaea9209f14e2ba2a4e30539ca5aa261c65c8ba9932d22ee1c658864ca91824faba0d65a9d616a354b70c99775d462ceb1771812ea23c9f3b42cc244a705fade75aba1793acb53351118b16d0773161125389666816a29cb962d450e30538ee23ccd5dc11ec58a74746cc7185385362c14e5a8ee2f22f23795d2fc36653853b1614e5f8d62ba7485f87707729cc53ac29c9289293e4d8bc8748d98d692866cc59771aca72bd57)
(k 9 17 0xeb65c66d672f62cc10638c971820fb6bceb27c26c89889ab63743a43ec5393e7588f67c1ba7a8ada3a0c09754746055d2dacb86d94e75abe17a038b0a5486b4971bac99ea34a728bc8b4b0a9082b6bc9ea2f2c98af51461cbd9931492ce5e8bd96732c64caf57410e2e4b11ba1267585e8931563482b4e90bd3ec7686589338c25cad9ea4f85ecb13261d2cd95ec0a9e31663c694b783ccaf25d691661b660843ab626c2f60b92f5691e25bc24c2bcf3605851a51e26056d0c095e1baa4abaa7856c132499f2c0839aae2ce5a42a4c09f21b65995e0f35a409e498af3e4598abab63749b51425cad8ad9d228a5a4d296f1527c8c115b3c4304b481cd5715e7c9b610e6ea3a13e051ada6e8a915b1b4344c11b33164b8b69812927c82d4f908f2244b95e7999a2d238cad8f91691c6cd839478af216f3e48f0f13148704c8b51ba438f92cc1ca5995b0a93e46e8de1ba2da7c8728f95245e8af36c2ea604f9166374b744c1af6cc2f4fb61c2d42f4fb63c1cc4bb162da3ec444a71112d412caf196309251252cc5a8c50c0b0e31eb69f662cbd0bd0bd5b4c08cb2927c82d2c3b1e62c3ecc3abe5b90e29217a7d84896662c30aba8aeac25e461d6d19b62c67cc3ab65bc872641f2ab816d8b61c2c5531532f429263c7f0bd67c292c096d1791665bb0e2bc5e5576cc6f04b8b698b61c62cc7aae316afb9631ebd8ae86398527a6086094f32c3056d15d33a5d46756d5245bcaf87dad233aac96d2f457c694cd2da305611871d2abb362ba1f63356d54c9f0b7aae1f2c38748c52aebd83a8f92aec5857857962c785495316230e63a221622dc7c87c99aa49e61322e45bc5b85b55d494bd0b6aba57c7c8b7524266ce96d18762c72d7955cdb3acbf))
(br 167
(k 9 15 0x28a0fb65c62ad22d23665a5450b4b263a47db1abb8a28fb5b419a5b58f2b213e64852d8f0a72daaf9531452dad386355f15e3e4b70c6ad657db724d811591da13e7d8a5b1e31e31e11ecbb1631448467c0e2c795eb49f643857863d8b4e4b708719263cc58909f64b869c970ed2b263cb587db1abb8c596ec097a0dd2a4728d299a2ee32439466b1e36c1a7564c7aee24c6715931e324bd10224c648db65c62c7db4e438428e3179126798af29d4b0912dc32e0d64b8da3268e86e833897316368c9a3a42829c9736c2dcc98c78b70cd325772bd45594514718cd1790db10eb78b6b021d225cb6a8a1b625cafabacb8574c50c56045accf87cb4e30acd86a8ad2ba335935e45c4ae8a5b265bcc094562ca70af9a7574575932421975e47da8a5ba920e3172bc85c92e12e2c45c8ad3a44d82e493062cb938c6692e26c6cc0a924c5e88119d8f336578d605ddb3334e9b1e1862a45c8334db2b45e92e5ac8f0711812d2c583e5b35e423d6b0710f93cd7729c4744748f0bb96b514b4b1615a5796e19a62aae05c9e65a4b58b755c5e8cb0b485cb2679aca1e62ca604b59d20873cc4f98a54c24d5f56c07f594a995f1933024e56b1267482dd6b1867d8af8b710e08766cc30f554c6056b0db2bd673742ca10ea49571490dd55cc9b4e139614b49ea2d234ec98b76cc5255336c971651651572ca798c369c27c594df85393e6d823c9f24c13e6d95912661b360de0de478c306f24c30eae8bcb264f864da75b5530c684fb02594604b2b7ecd8dfb562da5746349338c54c61ab65ed5f04e86fcf32545ed5f5e44796e758b4854c9309366c24d5f0c92b257b025ac15e2f2d99590b6af26db2628a2a436ad6296af8b4981315650e316e28a2f22f2cdaba6046056d64c28ac9ad6a4838c748c69812d2d7b363141e6cbaf25ad5733cc7)
(k 8 14 0x1c65a9250b929c4d87692514e13e3557916514ec595b11e5e462ababb99a16a3e42d457ab219b33423c62832aba99ab696a13e13eafaba75a920f929c62c578a752c18a2ba5e4eb524b547452c7c9250b5af20eea588f334c311d0f95242f2e58a4b5e5dccd54c47461854c4944955d66d591812baca8928cdadeb29773ac2ee7591d15e5b8758a71693022e43ad7766cc796b0b52bce34f454cb599b0b563c5ac2fd8f62c2dc1dc578b59265a8c59dad7827ce305ab2a2da7695d2f235ebb9d630c8f0499863e4768e33a545)))))))
(br 98
(br 117
(br 156
(k 8 13 0x5ccb28cd17e36d7b30656cb996517336c53cb72a6638b98c295d19b5f54f13f31e54d7f0ac97366c326d29af17d66d4f5dc336a79535bccf0c71751735753f57c2c630cb795b27ec185baee2ca5fcb78b1b1e27eb99b654c33454ca0aea3022b6b2af22ea50461b3a16e33aacaba5f55f41c5dc60cc597357c5ecafac21b35dc674c1828d8365c284cbb1e57c60caf9265bab60c35dcbe95f53c10724d8f1652ba538c0abe366bbaa68782a6b496116e2c25eb3a2826e8584bc94133431c2a4658a997a6785e96e76aea081126668619ba1ba334b705ba8216ec797ab2816eb1b0216ec78c75f52f)
(br 159
(k 9 18 0x19e1922742fcdb5a4608518f3091306a489133a998c19465e8798a7922579730db59433c6d8da29233c6948c95e5a8579591832eeb987f9591b6b2982ae8538cf4842bc17e6d86e95e33d2106daae2cab98b2922ae89e0cf28c5cc1b53313cc182dc319650af16e2caae9e62ca4387694f24cdd0f32e66798219b1e65cccf14f2ca2cd5d24422c7c8b724a4eb021fe17a2925a832ac1916908c106ea42275810bd292ae96e2e6598798b72fc1fc438b99652cc3cc8f1332fcdb1cc087324af07743c28e57a0e0f63ccbf0bf0a497e438b694141cdb1471732be594db1492ca7f94e0b68a7aca3a9b62e6928ae96d2ea604a131c55c2d4b298f2eeb98a49730cdabab296d0b52fcf333ca90bd05f9733cccf1263063ccaf16629cf103b599199304665255b414e18f56d25664d29591993056513330631e2be43965304126b2a4a2bea49596042ca3b8b2ae62b210e2eeb9b325081da4394227459b021b633c58a92ae8509770bbb32574afada142a09650d68c396aa38ae8cba8ecd85ab1e18f2d5832f632e2dc53acaa485fc31d4966c5a965565751491262f63027c8bd99516aa4aea0b75255d060b4a60565584cd)
(br 160
(k 8 13 0x2e41c93e4cb30a5256d0cea5e2c64bc32d5f5b458caf9da54857ca927465ac6594bb8a997743c2ee7fade0c1996595634bc58465a8e2e62845cccb57ccd0ce8b287f97958d250cf21e18e5dd5f15f5bd7515f51ccd6643fcb285495e19321c25da523a033d256944bd755b4a911d0976745493a658c28c7947674695251475d44749d2f56907f0b719a284bf19633a5785dc63996162b097532cce96533432cb70a92bcff1632fe196a396f2be6782fcbd15e1fe2d454996595070cd0912f45787f8cf16e6582dd5f5250f5742ba5b4cea9233c2ea6699533a33ab498506790219e548b15b4cb0ae9635dca394f2bc614ba969043ccf5d56d2f4f1)
(br 163
(k 9 16 0x326d9aea30e57c6086599ac084843cd811cca787c9852d5a517924a24a668668928cd33cf917a34a61c36b0a0c73345e9220a72663ec284ed3044c9252a42fc17e6092555c658c39791873344c92560599055c7c952bc815e54b4a32c54c7dadecc854d851f2c08336cc8f955c34e498a137ac085b9ea25e6599aba83fccb15333cf15b4133674b099a37a12f5f4b5012e67b4a5aada30e3fc5f85a8a333ccd1791f661d6f5d457cb0979179674ca8bc9875d5211750a73345bc57cb15f4b69e2a48bf14e2bc5b8cf18ec08475a532a302ce8a99775d49707f19ec98695755bc6044856f30454cb50ed16a29c5f8a999e78832cff14e53c524bf0a316a29ccf335590c3ade2ae6549d11d19e29c6089d5e4374654b08c12bc2c2d2ada3d45f4a997aa7817a5f8e6097274488c12de3c5bd1a553c2ea53ca95b5330cf05f95231c518730a925c4897a7d82bd1d0a9aae678f52d42bcc98b0833d955b4b50b7b2a25caf94e0872bd3332d690871fe36c3fccb0bf2dc3fc36c5ba9e57c20cbf31c2a444cbd0cb54ccf159065ab26794217f0b75b4cb0c72d4a79612bc62cac8af0bb9fecb96d0b4aee66d7b18357c54ccf0c71fe6bc5b8cf2be65862cbf96d2beac9792859d17f16e64c674cbb7e0872f65f8c70cb3fd9b2fa0c76cc2dc5097e36657b5e0bc8c744c79b662f22a690b2e678196d998e1965ecaf1b344cc1abe0ff31c21c5b8f32fd87604196638db0c7264b08c5879ade64cc18b0b3626664cbd98e17e2bc5b8c719ed98f618e15e1962d4a716e33c7d0ca9523485e92219e584cd2c416619ac19fe2bc5b88999e1d21664c98e19ec98d9ac28ea9216e2a666c36d7f16e5ecbf0f333c2f65f8cf5bc4cd5f55d5d)
(k 9 14 0x5f8c08be9fe2dcc797712156457c7fad218f5b42c2c3aca19a19ab08264bd16d30466acac08518f10b570464cbd18718ec285eaca2c22ae60adab4a5e3022dc2fa57cbd31c659575754f16116d2fa334aeb2e1b6159574f32a657cc715f61c2c6af98f2dc2fa6f46f59b5b4ae8b99615f4b50a91e2574cb15d57c63d4f33d5714f17d30c30eba9520b730e5b8af24d5719e0cf25c5fab619eb796a2c257c2dd651532beb69930ad95f2dd7b1535d433d6f4845bcba9870c32eaab9e2978b1899266bf98e18e18e33d5d57c31caea9e5bc5ec6054f2de53819a5b863abaaf9330c70b75754f17b2be2bebf8afae6538cd95f306b7b6e16f56cb195f13229c998b697d19aa7a9ebe92e6bcb98a7b3660c31d5f048abe5b866cb7aea674af99aaeb2e19d1525d43a4b09752455d15f3062ba5b9654847883e8c317529c30c53ac266b0e7f85f4538cf2c433414f2dd5d14e14ec39feb28ae9872de58cc31790cd1755f4c0aae30eb08c7ada5bc5bd654bc2f2ab8618bf966c389096e2feae84c8b9afe53826d5d33d5f157053b66c38ab9935b55343d49)))))
(br 109
(k 9 18 0x2d252a9e09f3e4439070ed25cc3047d415a4aeada2728984c9653fc3d45a4ae8b787aabe9c87aa7e8395714127e5f852454d3944c5ca1e0b4a967aa3e187524a58a59614fcff2ec29e4747aa9612552cb90f525c3e995266bea9e7f8b2a3a2e48996314f28e29e9f9415b451c17d29c7b14aa78a7a7e09753d333d4a90a90a5a9e7a96524452c44c3fd6d13f28e2daa99652927a833ced58ca95d429e6e90719e3126e8d24fc5247b0a78cb624a928223e32c9f16927eb29fe1572742a4691428e8418a113a1e4b908f8bd2ca7f8b294f474898b2ac648aba1592e43d54f0c3963614bc9732fe59c5950f44d390a395f054ad65e47d05094b3fca716511d5a413a53b0a12eb6a9e7a8bc813e9fada7a9da9098e08e8ff4cc14a5657d34569076b0a5a5611255941a251c3fd335a451dbd0ff28ed2ada2ca17255c8f9655645cd630b92ae14654d1f53c196a3a2609f1e6ab865ae6284b2a3aae8ae94f09944d393042bea3833a7ca8e58caf9592a6b6892a962d665418ec3a96495651871650a74fd6b0a75e46189f9a2a48b1a822be584b686b46b49f5842da57c9f6653f09fab2a59530caa7eb2866c538cdad61e699a7ea485b53f2c6a08b084fab255c29d4b2a652455d6515f2c6a099e1470d14fd6d0a321ea093313358cf95d4093584a7ada2daac9492f21f212227e548a129c61aca90855c53d1f0f32853f12e27e13e8f83ea921e6ab8abaca23e55d4f33c4fd070cf29e20e508cb07993e8f96530425c519611826eaba0c3564638b299e43c5653f4e4cd)
(br 121
(k 9 15 0x2d23d48e8b495727e3d47f87aa9eb69a229e0cf53caba2619e2cc438a92ca7f89f94713f3545fcab94729e6795eae85f54f13f57539053d5d3544fd392745f4a393f0ed0af3754f23a2fa33d5902a4dd1f2a382dcdd4fd6d053c7fa7e6e8be99eb285f8a795e99a3e539262a4ff0a72fcdd0732dc6388e99e0c791153c7fada564d15a42ce5782dcaf2b29f82bd6553c5642858151c51c678a798e2dc5645b95eab85a4489590b49fec096d29e2e54747d5d06395d15d2bd4f4e4c10b92da56433c0cf24d6d2a44742faba9fea585d53f049ada5f8e66887f8b90b928451c4fc8fa92688af5749c853d3906093f2bc8faba7496a3024e42dcabaca08b3049caba302574524aeb4a16eabac211634aa78c3282182ae85fa66b68292ae96d0f92b6bd9670f918233252849a7eab97e23e23ea394f17716d664d2a7e0a32cd5d15d304b713f1491752da61cbba7e53cb72ce18f4fcad8aca3e2ee5baae4f9a214928ead92f0b30b9b2a60c834fcab94f31c28259821d4729e1664fa3e0bb96d234a0a7e5b84bc604a09fe302a7ab655c53cab94a2c253cae87aada21d3f31c4fc584ae9412b254c9cae651c6054f2ae19956424c50aea5741dd5752ccf3b4cd1590a794917d2ba0cd4fd6d55cd12fc19a504b3051cbf47c17ea3926689fe0d15a45994e1fe6183d8c115d2b25995e14928e2d25754b3fc2725057717751c504a393f5b4cd026d773355706199a1da2ae51d5d694272bbafa292b6ab22b22faa4853866942ae8be95d47c186be8cd55c52caf08f97e524579575b54f33cf1)
(br 125
(k 7 13 0x51c9cab21feb685cac653c5d8b70b1849a9e142ae99e0d153c9c96e60853cb18b19666798e30c2dc9785ba3a0b7474c10ae8ae838aca5485b547296609fe05ead29995d2ba7f8ab19e5ad632722d65195353cc737430cd509127229e0a7a7e15e67922ae80692ce6e93f3fc5e89f93eae93a63851c4b99e19eae8578589fe33c2bc9f31cc1052cff27258ca798e0ff27e5794914f2b254cbb8c347d5d2d4e9)
(br 127
(k 9 18 0x17a524524c311f2925585e91f292598a3852a965789f857a9647c27e5b5692f456d492ec16a53865aee296558508cb14f2f4b994b28c25c23c65a962922da65a82b18538bba8258cad9591252faa38bba7e59834ea099758c9f94717328ea59260a7038a924bade52c19653abe05eabaa58a0996bb82445194e1fc4ba9e6199e29e2ca1525393328252c68cc4a9e63814965499087604624b731c31c5b4a499d0a3166166578cb1c47d08729c32c6245b4692826393254aba1851a526414b32c995749996560429d6909915218e99863abab698229628eb68a5829ca95b58108894e30c29c61b0233a655b1524a082345989d182ce8cb09730c51aba27e53c5ec51abab099a6e8296b4afa186b69ea1212fa3354b2ea0cf484788c099ab686945dd750be99e31d8552d590c48bd06098e5dccb0c30a31365e8cb33d4b57433c2f48f94615d31cb30ba95d28c3c9210fe0a327c5987f3045b4ae83f96f2ccb50b331ccb51c62cc286399917562419a63b0214667ada17516d485735842455d4fc30c2a45a8b685baea574cd5cc24419ecc979334a10b519a65a827684e86593f2ec312349072ac3d86e9064e83025593a4d89f9462fa47cb28bd25c1ec4897604e932a49661621064f8da1665944e8f263832d5d2822ea2ba30a6392ea58ae8bb4fcb504883e94f28ccf0a599e578a096624a2d4bf0bd292618a0851ca333c33d5b32cf10beb02296d2836ac259432c18e595592d451c65a4a4cd5d304e9)
(k 8 15 0x304aea9e7695f0b695d0cb2d4222b695d334ed51c14f31cbea72574e90b698617727250414251aba668574a305aad6a495330d6d3c45dcab8ae9da1daa0ac618f5046258144c7c99e0a08af16a304ab5dc9788999e74867829ccf3342be5ba9e14f4e4196be965334c33741395aca099e3b4574a08e958ca78899ba63a1e2be2b209f21e618dd5b42be374c719a9c85b4748dd30cbf54c26d3f031d393a430ced19d3c54128e2d209f3c4b6a6615eae8b695d5040ab1fc2ba4398213e4b8ab91625c5193e584cd16d2c25aa8e07f2e42eab69e2a08438c30cd15d3049f0fe9c9da266504a39ba6581466085a8ba8b9ac654a82142669da3a45a4b19472b27885a8cd55c3045a85b46ea82548b69e2335531632be18f3c45b97d5dc3c55915d37433431cb98bd0a332d633b53933d07))))))
(br 175
(br 91
(br 156
(k 8 17 0x769070b4b3a635771776445dd796ccc78c78bcaeec18c5ae618b674b29830c1aeeb9a7e33a594bcab67587186358b4fcf50c30ed1ca1866e8664baab6599335dcff0ed0618ba9daad9fe3d456cdd0c5a7e718d989f9c65cc999d6c0866865865aee31c32cc33b4678769330f530cdb17d2ba728e315d3555917318b5642faacb222cabcac613a5e4604c8ac617a2c26e9596943e499b1e075a66d58758678c7604e331e16931cf56343346a8cf0b498e718f5494356758d59794cc619635754f)
(br 160
(k 8 12 0x6d87585e90a14a7688e9765a833cbb18e2ea29e639c636c3b43ecc8969067aee4759d2f4eb11d1ab5b4ce9ba548bb9630a52ead283aca797a3756508f8b08b9215a5176c69ca2260a4973394913fc244b9833d8b674c29d61d607fb4eb9b0a5c8374bb0c331c1692f59d18319eceb162e6d39527583acbd6942ea758ed2d4b1ada19e29271a3aae856cbba1e0b333cbb95b3fc5d4f91990c7634998998c7574dd11329e1f2b18b999e4fcdb089af213629d7316558c1f46e99d2cc58c852c2b299d09fae6c68b996d5d4930850856654919d11e23a58cbb9732ccba9961a5584ba846b3a2ccbd3accd)
(k 9 14 0x694c387196b604bd862ce358c5b4c697908717b695690bbb1a6255d1691891b32f6c2aba8885746adc565c715a5312c08366aea22177575ab69c3ad8f4cc61c49863b3a5085faf22dac1a6639e8383946ea667d8c58b4ab24ccdb1b305e51d6cc30a8eaba2baac9d662cb30dd19e2ae0cf6056d3343ac67aea0bcb1e60c599d6b4855cc39d632e67aba89853ce50c0afa30e31d5d3ac578b495d16d55cb50ae8af2c453cb698e549c6a3836cf50579b6ac9770ae962374b29fe3022dac386ad8b574b28769267585dccf0ae9ba316b58c096d3b4ff0b299a6d8b686c5835745b4933ad730ed06eb022e6ae8ce8c198f1426eada758c88c896d1da668c71a235472ab22b26da660c69cac587a88eb165a87686756d4cc3165496a306048b625eb16ae9d60d2ada5745ecc79835645758b2d45495e71a7e16d19d3162cc21488af253c584c33ac604b996310730c599ba09f61cdb33434a312b194a5642f653cacb4abe87d8ff1d621e56c72ceb0fb29ed7afa1d6614c4b3ac08a7963594e50186c09fe53ce50e53ec395631aa19a374f514f2da58cdb05f58160c6141bad2986bd8c18499f62cd872e61b1614b6ac675a420c096d0c7334dd27e19a2ca624e533cff0619ca2ccfb0b538c31d070ac9ca6d8719ad1626146e8598bcb062cac5b321b162c27d8311d615a506eb0233432466a3acb838c89963316ddb0e13e59460cc09622da244e36742646e99d30ceb57549)))
(br 131
(k 9 15 0xc727cf531e594db0469fe5d87f9361b618e36cff1d6498668c70639b62c25943448d2ecff16d0dd18eae8933ad7318b1d61d23ad812cc07360ccb07f33c334db07f0bf196083334a760ceb175179362c79690dd07f32c678b699ac08c58db55c32c62d575751351cb18c32a61ea354675810ceaf27585f4b69b630e648d11aa1d6668759ba9086696a0274dd31c669fe44c3a4c316336c332b9889b360e9254c3b061422a59d1732ccb1816a38b06619d6ae8658ce9862f261cc4afa19e1863557917934435587196b68334bf1aa2e658ccb19e2cc61cc30ac986ceaba78a921721851725b43fce91d6ba96a02d4b92da678639b6ba85e8284cb5d4eb2a417219d2a45aada7685a9d20ed32c6e8b68b936ceb5742ec2c6498d130c758b18b30b6ac66199e0bab3a5747d32cf15046cc2b6cfb060bd1e2668e91ba153334cb5dc1da638cf09b33474b0219a63cc08be981644c597358c1da2f2a98c36042b6c0b660c333454ccb050996c1aee19a6045dccb1b6b982a4db19ac58b28bcade2fac1ac675813eba9da31c2ec639b61da36cc69861da65830d65374f50b9b3a4946184984d99a07127cdb09333c2cccb067aee1d660c9f17d30c0c36fc9b674bd19d574ed56539)
(br 117
(br 99
(k 9 17 0x5b4b98b3484ba8529ca0854cc719491a71c62da99a9e266a3b0209e28e42899a9e6086ac7fa9e36d9b19634e4fa6629eb18679c629e524c314127eb9aba16953cb197f2b665c5e4c0a661c6bd8c09595f433aa09596ccb9a7236610e998a494110628227d331ec2c623a99b02498a392f0acaba14720d8127c28ebe926c18594ae86095d5b4c6a9ea9827cb515309f0a496a49b5e2da5291e14725e888a094726642af210654c5d49315321c54ccf28429256d2f2cc51c9f97316d50459933674cd0beac634e65c5d59f54c2a6d39976ccb987fb069c9361811812e45257d39458cac8c284fb029f96d0c353d5d1811692ca5b54f17326653d5d3045746bc9f949604635590b3584504aeaf229ebe89995d2f2505751815b45745754913f5b44fd592a6136998b6a82ce99a8c8ba89798d09f17a3056d282d287689f0bd142908a494713c17adf8e094f5f43064f953186508a389e6089f860ada2daa785b4c127c5b59d2ea42b020509473056d0ceada2d4911ab292a78a789f1855244cc4f9ab2f66ccc18b351c60c71d734fd8117918d6bce083365a9c65cc51d8327c2742ccc167453cc35655d0e6aea31a7058118d2e6b0876af25741eac69592bace8a7afa9c8e21da574619631531475fd1d06055d1691333356d30ae08a7afa478ae85756d3326049cb82504a10cd23a2eac08a79495f430ca7949282c28be895175604605852c630aa7abad78999391735045ed49027d115b444585292a38b48d88c3b4aae899963614b297d53cfb05a55d1723e860ada2ea6149d1731ea55ced0854742e6ba8ba9ea2724799abc8b485a4be8a12f4ae8dd15d3041baae8528cb5d4cd5b41baa09694742d2718b4a661da4cd3f1470cf30abaaba54c19a4fa92c08334a08fa9413b5752fa57539674a9)
(k 9 15 0x1790ce1961ba5786193e1ab1c64f8bc95d08f30d4955d0f0af0bd32cff027d334fcbf0c305b4712d57905056322654c50432d3930c67136bb99e30607b5cca998306094f3754f152504bc83e93666926282658a094f19f524c2986878c19b62ae5cd3f179524a794124c33ea793f282b994f24cbcb360a4af271b663166cc1c54930c62c53d7944c302a495754ccf09f9f627eae8db2f22dea0865861ccd0cd0cd61d9d4fc9cb06282598b98cb98752430249b064e5b3037499187585491654e4c303059d37411a5e99a18253c66b021b65044fccd5cd333fca70538b52baa4829db32c6618c38cd066aee9c8c354c15d30eb1a925cc999fe1632cc618619c617a6d8539fe32d410b32665f85cc6199b52458d971735dc52553177504cf18730256c2cad9838db35dd4118758c2f2cbaa6978334498c0a6636cb31972665781973fccd5cc6d94e14129c4d99e1b65fa7e438c085499a36c17a6e843992366669662820c12ba6e8b54cc6d95e266182be86694ec185758332c2a433e66d4f19b3b58116d2fab48cdade0a12bcc58c08b166d5d17511d2da7884299a1690ba94e58ada54854afa366162cdaba7199e28219a538674a720cbc8fb30e11a1f65e56d0a921c08d29d5727e2bcc3aba2f221c5488e0f1474be82a5815742c45d4b55b4214dd1c4e30605b319b2bc8713e36cb30cd0c115ec08d8a9255c2ae8e98b0bc99ab683758b5745909f1b65985d4ae8cd2142ea55cc3b6660c9b1622ba714bab0250a2619b27c33e65b06306538335830dd66c571b319a32c8717f0cd60c2ba648b166c53cb6b5633a6e8f62da5746e89f36d332fd47))
(br 113
(k 9 15 0x3349367c3342851d29c578c08dd2349f99a0dd3355d0dd2a44fcaf0713c4334a493f15e5aa8e13e172574788898af2d54703247b1269f99a30d5716d2b61c41ead9ad21b35b4a90dd2bc1eaa587b2b618d294ada722721ca34a9cab631a72b025b4ad94a5747104f9892da09f67da538259d6d2f4b2ad2574a904e4a56bc3029cace284668b28b6b12574a93754f0af0c187b67cf519f4741f6cf91d5653f31c2bc292c393f0c30beaeebc8d9a82578ee2d215e5d85f9e2334870529112ce4fcaf27c5249faae0604e553d691393e467ca7aee29e296bb96a55c19f5ac5b4c6b1666a7e5388e99f2d25b4b185e5872ce33ead8c09692a54f11d2cc3343d5393743a660d9f4fcc74bc1832bc9f1723340af3449f1922eca50d52cc2bc27ccd21c296ce981057b16ab8244a115e67c8730c18e5dce51773345dd393740bcaee21ccd27c27d6718ead8b68b19812b2196a09e22ba504e51132da5485dc6397a9c8c3815264b0231ad5ace316126cb94e1a52945497931d4f5a41dc538c705488f1dc5b4a718e13e36cc795e66a7e8781cab48b495ea795b02da962c60c32a54b1fc2a54f066afa5648894118119aa795e0e518d2bd4f0e514f2bd5919a9c866a7ebb8c082bd7752cac8bb9695049c84582d99f15e5085a857ad2bc8a4965302c5a9e06756d3348eb165dcb5a7e53862d4b27e0b6b166053f3342bc2bccd5dc15e5dd4b0aca96bc98658d570ae92253c14f5a45e59f474f116929e5785d5132a42fa5b45ad3f2eacf99a0a7ad252d9f27e27e5d4a595d2bcb515d053b1666aaea38504cd27e16552ca495758c272cf8a598666d590b4a964e435e58d7d0cd96b1c58d0bc94a2c4e519ac0838822c618e2d7aba1814e46046e8d29ab5b5692ca2d26255d2a54f14b0b55751d31ccf)
(br 125
(k 8 14 0x272b99532c61826186197667830ab199e30258cb30ae98130a8f9862e69f98e0af1dc2a64d84e4b316560c4e4ae9414ccff132c2aca624a09fe29e4e4cf58c296c08c294958c31a9095d272a796d30c13645853cb2ad21665295229290a3a6386091d2ecdd11d3542449c86185c97e5a853c9116a05f54f375814e4336aca7e63830c770cf2bc5f84d8a38f633c4f8c30c097d2ca7f95915d272618e26398274828ea79592fc09b54c6ea9e564c7058d1f18552427eb99361365e8418b4962b298e1692ccc297e7f8638638614a50c75f51f126a78b48c2a82574b29391815f417a63a9e0dd29c614c7524b39fe18e5255930ce5)
(br 127
(br 110
(k 8 12 0x32ca9059ca92bc538b35745749d0a12ce618db10e29d4b29e33e5a45ecb305797e99a8e6086d8a09662fc2ccc30c3166538598c343c43cb295d2a430c30caf15b2fd7b14714e9999a28e2344cca515219a6d8c09361b65388783fafa12621e59b023345cca714714e4599e28224c52cbd23e18529d4914b59cc33945a49328e136998c360460430d6552c5a45f5812824e8182618a393f2cd810af166b1861adaae8a78bea92136a58c6a8259429c59aba7284d8c48c0986be95d181595391812ba668b688e9892cac08b1933282b4939099b0258d5d2a4c7)
(br 116
(k 8 12 0xb1a726389c9475f42faa382cd472ceae8b3a9607b16263a7260847c7f15e2722940fea0966296609962caa59823946589b16667819ebca96504bb5dc31c30c33cc316ab2aee61c26cc33060e24998263a9618718e728c39e2a4833c8e9e2a0832c7f1221964e8c71332ba608b551d850439962fc59cc310f28e67829660933604ba8182c0b3a9c8728c1a962cacc97519d2ca9c93663ab617633c598388aca666382ee394b333c2ec5749b31c67cdb5cd3f)
(k 9 16 0xa9052ca531ca3ad2334598638998f65953f0a717e181152a4b3a594594cead20a50fe2458547ca7053a962fa29d391662ca2baa59411dc8faee2ca4e56730c51c1ecc488f986504b2ad214929c29d4b28e504acb0a14e316b9a7e6d8b189b2262c6bb85047730c4fc8988b06730ca714914929c29d4127e14e505772cc44cbea8e678c298d17a57427259afa11f2ec428428bb2ccad07d15a2f46155d2e4b38c48b917d1f4ce853cc347c302619664d8504539262fa4d93318120c296c297d2ba618c09390b1574b31c4c73945a40c32ceaea3e2ba66888b1a28ebe89993f674584335415cc57549394d118d09cafa604ae9850bd67416653a92618136cba7e0aea7e59aee08529d490614b4a8e362a49665dc47492926d982854b14929ce9986296504a4ac66789994b0cf4fc33a07f2a4f508f2bcc30b493f3d429cbd23e504bb04799e29ccb14119a59aee296b382bccb1661525fa8e688a493f28e16624a4cc7713f16944c634b32664383f94e1475b4ae952cd8a4859a7e17d2f43d94ec4829cd115a335410a496929cc336cf109f9a25dc47c4e4528c10bd6148f9ca56cc305dc8f30c5dca08c329ccd0bb9864fca096630a30a61852cc3272ad85ed731669f88fa826383a6b3b0a3062cc16630a46982cda8e18e9c94108714131d5b0575832c69c8334b55057732c16631c31d4118928253ae628289863ac609b52c0ce31d4b29c9c98633644c65a8e18652c89861ac65cd7733ced)))
(k 9 15 0x5242d46040b6bc94e728cd53c33ebe87699a5d42ea5f59f3942967296a19a5f45aaba2fa3e56951c53c768e55dc5a5412265645c82cea7926b4829e5294e55cc32b67286cd4f28255c3246086196678aee1772b2599aa18114a619f20a52bc5389337424c5748994f27ce903c5492c6141292639ca2fabb8ed30c2a63b49b2c62c6618768769660dd1533b5396cc574768b35cc505630ed30d773345240f14e4334ed5dc1367687297952cc30c3525b3092859ababb8e55cc34ea5ac6ac8574a70ae8b55dc5dcc31da2f23b4a752ca0a2667a1e23e21e578b698e2da0f15b4639862da6946ac8fb1a52a9e10f19e294e52d216d5a4f10b6a8e60a2615e60c635131131472ae59caf66c15e27ece98d3c4d511f30c1332bd9b1aa15d304b498663ab20dd14b5a49c98e29e29e8f93f272579ea18213936618e30a9fa66cd8c356461cabac610e14e9986cca593930cc70b914a18e57ac6a781769997327258cc71e27a861d412920a73945782fd8f3054744c7f17d2da29e24451ccf27e6689f9760999733353f2d2304c70678c7564b18c696953ce54642c6ab8334911f258c8990e1850c35a4872da8f8a797e0af53c21d6333c60c5b443a26a383e4b699a29e7a8678f944ca70c29862da66860d470b494a2a66ea9e09f67d3f3d417d53daf58cc72a4db)))))))
(br 140
(br 162
(br 127
(k 8 13 0x16b2e6668c10d15a43045a4a90c12b46bcb48694b75dc31c49ace2ba5e4ce8b39ee1691b4ba96a8f8bf8f7524d13cc33c2fc8508b2c65f4af0bf27453cb988fac65b8275732cc294d15a4b985999d574296568a4981264c317f2e6a085ccad1666756531c2fc57868965042acaae89931c264c359c14147c574b3214b3860d7f2da141575730d1a92b585985bae6b3b3a2c62cc2925998156c2a468ada0da2a4c0ace5699a0db5ccb28af1692e656cb69651651b160cbbaba8f8ae95b2cc47cc08638bf1b4166c093236c618688bbaba57836c578b35756559cc137432cae85cc931b4578a79b615e061ab6142a79772a57d1992fe674850b19f65e4ce93a648ae84e9925a85d55b1732b6ae94f0b998f284a4ac6668a48b314163cb28d7aee1775cd9d374eb)
(br 143
(k 7 13 0x2ce1661a216326c41860946728b32dd770604a5374b4aa614a1ca54d4f14b30c6895a3d5691532d22d2c78a3b0e5ccb314f169294c98b395d33466caf1692ce54cc3374306aea7e6d8326a994a6782c62d2a3b0616328c6aaee0a521c49aa6183316b482b57d14abb986729f61663746d8688db0cf2b42a56d18328e674675591b6ae860cb7374c10c10a795d304dd19e354af056b2616e1363055d14a688cf2d4f3)
(br 123
(k 8 15 0x6bc3e56b6bcbf62c2bd790af67cf30d127ca9866d730d7aba79879af21d6a999e0b99a238c9f058ce36bc5589f1e6578518574a35cc598579e667aee2ee2fc5dd9f61c564c886bd5757435eb59776046756918119a0a3394334e355c7aaf219e30233a66b3eb6a8e13e13e3cdaf19f5dc1e66e83cdbf36c52c38d5d302a395e15733435ea395e15eb497eb38498558cb3e433aa39c615e5ad69021ce532c4faee2a629262ca333c2fc6384d99e30433cc93cc32c528b91651eab485a5472bc172a08d133cdb06584b99e10e33ccd17ea989f05f992798a9850ae66d9d60c71f426cbf07983cd5d51c7d2bc336336a395e58cbbace30215e26cf31b6c583347d33cdd5fc55c594bb97d302304c90eb31c658cd02bd5d3cc518aeaa6334cf0a9b0255c54cb19967285b8715810b5b16d88fa2a63027985f956b39ba1422ca5757f16562c3d567165182bc96b36d4f)
(k 9 16 0x5dc2bccd9861825b43357533a35eaeaa62a6c78316b6b1e594be8beaba19ab583ad8f14b2bc35ec799abc8ae85e4aeb6668c6192e52c5baee718be835b3a5ac6755d0a91822ba5aaf21822d4574af62cf30c89ba2ceb48be9790c90cd5e45a4db54c36ccd9862dceb1f61a236c2ca649d67983ccaf02e58117d2f2ab9496c4334d51653021b67295a3e86dc57aca0932ee75b022fa3ad571ac19ab58be98124c3056515d2da5dccb2ae4781575f43e56d181574669d6608d52841e6579491aa7d99ea795d3046a8e319a39419a719ba1ba0e272b0219a5086e8e32bc658fb16936c2b61324f8af0af5a4e30a79ea6a8719ca2d23d4db1670bf1412bce3374c709316d2bc6e8e50b50d52bc55c5799a718718ad9692d6316b69260fa38cbcaae2846d0568c12bcdb33d470c73061eab98b30f524c53d8f066ab2574b6973166a48a11732bc3d44f8db0ab97e31d4705f8b5aaec5b1e15762ccf0b714124c6d95e15e33d7738c31c679f60c094918b5cc5cd9d2dc1c6d78ce9b663b0616d2e65b8af63cbb8bb99b1775cccf3ad3f))))
(br 114
(k 9 13 0x2ca52c5751f2ae296618ba9652820c5b1aa09c69784fcdb18515d3dc62cbf51c1aa9f96e30c67ab219e27ebb85dccf51c0cb585774bc16e2baa3ab26d8ac8acaea2b2b09490558b75dc67aba336166bbb1628e296bbb0216f36c47cae8bf54c504b71614bd633dccd0bf1492941f25dcb4a3e6189f85399a30d8d1465a464cb747cdb18959cbe8beac6172b497936c36d6531c979474bca9926658c70cd0cd5dc575470cd5acb71592922925e8cb2ca5588f9492ca6d8316b4a5e529ee1261466d95318667a9e2f25a44cc538bc9c614936d5d0db2fa63a8e17e9785745257d15d62c605790db5a54714752c29e5954b5dc1b6524525852f2146c5a8e28ea5ade1752faa48b097560453d6918b5952f33d130a795d5242ca33c5b8cd986a78a7aa66385bd5329253c266a796e28253ccf3dc2dc3022b6b996ec182dd8331c38cb999e1731665baee9f8bb8c0861ab6a48a4aae33aa9819a2957d5854f06358b53d690be9862c655cb72a6b285bcb3292595414bceb)
(br 102
(k 9 17 0x1130ff19556d7b16b55c0cf38d8f2d606da7eb5a92374ad97b0cf5dc2fcc7a7e718bd9fe33a374f71b6a39535b42cead82d69f97738c7b8a399eab9535c43fc5c57717958d410cb27e0bd564e31d61ba0a71bab08ed51c3fcce87bac238c186b096f07d53ceb5257d0ad9fe0cf524a787b93351c524ff3740bcb7a67a8e2f2ad9c618e33d3f0c7aae2c2a48528c353ceb5b58116b13f33a27e2e675b5a1d67cac20cd98e9f8d1071a7ebbab205f8c74fd2f16e17738cb994b33d570db54c3d416a67aae36c4bca10cf62c2dd952d4998a9b0e14eb79d61871832dceb0b736c36d6b16b0c596a7599e9f833aa99d633cf70eb3fc3e51f52431c678cb0a496118eb69631fe6d8292b6a7e58ce30b595336c5cd632ee7b8b787b8a49feb187f9635cca99d6a0aea2f21d617137453d9352c19ea59f2b081d6b8a5e63cb597755c19e38c36cf752d59038d8f2d6ab8ff12f02cced5cc759fe25e71ac22da2c2a79b619e19e7186397a09f3b4998a736c38cd15653f0ff31e25e63c2cc5c4eb3fd631631613fd6f0bc9febb85e9635ac2c2374ff52c1b6b6a3e17a63c2dac9a3e58c47d7953d416344cc608324bb9472ac53cbb96e2820e097e55859996bd85b8cb28c28cc30a907930c3248531cff0a79162a43dcb333c2c24484498214629c8536cdd08f96f32616d21c146b6b169f94f36c2f45cccf0a34fc4fcb30ad912659fe7682eea596b33c374b68c59790bf98b70c62cbcb36b699e326ac85fccf2bc11ebf8ab99e2bd7751c5ac33d592ee9f9c60f72de33c3fccb50418358c60d6f3fd4905b98e0cdac2bea92a7828ccf18654d570a71972cc30223cce8cbb16c18b32dc5cccf1733066d8b98b75dd3f3ad5d)
(br 174
(k 9 17 0x19e5a4594bd2c62a6a78b196d1fe336594a9ab26082ccc122609f304af0a3933304b49721732927f8b4a9e3dc44c59852cb4a227f96a16a2e461a3e14b0b351d112e61728f982688608a4862d472925a851cff47cab85a92211a609a2679e606391f0f359caf53c52ca796718132a604b309259cf32fc2cccb2a57b31a30217aa3ad2045ada1f4a928c222648c18a091f1c4b29522f43128f8b32642642ccce9522dc8505993a5956731c47cb38b38234af51c51d8b1671664c88fa9ec093f304ff014956c9d29e3021f54b2ce639fe619ba089861a9e2ae5c99e19e8f96a0cf2445dc5985c8a716632ccf1415ccb502f4ba96a679527f830cab96728e4fd590cf0dd30c6da9e58c37456c6ea3e19e5e8599967f98e76816a678524b551c13e5aa7eac85f8af19e55d130b530ce319b17936cd39770c1ade1631bf2b6bf9921ba60d6f3fc1952a4c916aa7a920c08a131c65a9ea98bf858c54865ade6e8b51727fa822ee17d33d492a6ab81972dcc95dc142b999e2e60649425199ecd81421625dd11302162a499238cb70b731d830d3a6660c32573159304db4fceb)
(k 9 14 0x2fa26653d6d17a53d4b2da2daa98a7a7e17a0a72f4f551cdb0bd17d51c9f9c629ea39631333d453d572a652cf70899064ccf551ca58bea9e1eaa98a7aca639ba0b953c33c6ea7e7586f4c08fa3d4b685249f8f715b3fd6d3442967f84fcff36c2c66d9723d4ad1532962b655d3f3b5750615330c753c6184bcc70bf13331d475f4dd0649d6ba853cf33549d09f94f30a7f89f9b60cf27e54d813ac51c5dc688f9302a78604eb4fc55ca3b32b68be98d1ba1ba31a7f8db52d6518d14b36d5914f30255d6d52c999ba2da3754f3cc7f91f17a68823ea79ba579ee0b6a22a79e66882f54f3dcc70ff32c09d32d4f27e758a58c591f1b4234eb33c14f3cc7d8c30a79e657ada564d5068925186a59531132b231ea7a8e1d69f9b6b498216d4fca58292898ff3444bcb68ff32c524b68a48b7a7e7599e1494bc5b559354292089ad6a4a5eb68b68f54fce303acaca7e1fe8f95733c648b192f29655c8f99676aea14b35a0d153ca3ada798a78cf3ac55c4fc7a97a2b23d56d18f51ce35a4b5)))))
(br 182
(br 91
(br 162
(br 206
(k 8 16 0xae8fb053b0e2b6619412662eeae99a19a7a8e30798f91865dd571962d64fd4912f31e33caf0cd3d4d1061d470d163c9f07d1827c96509f99aa08c336c11a68863c7a9a24894901e49b2d27b8e357412e7b83ec912ecf90449ee1f26d99a1a23ec7c9826a8428a115706390e63d6b5245044bcc71764085d8fb1862bcf913f21e2c55d12f28e68857859d2f2d65dc870a090ec785ac998fa22c7d8d12827f851d412662eeae92f1f6758689ea548428abb46524f3126214a48a48f5344c0ad618f5943fd8722c24c6947aad6344a718f4cc344c305495b21d410b597721d5d33419a3e8b594e30e5acc317734459cfb181575210b5aba2ee63cb5b324842bcd1304dd)
(k 9 16 0x594beaf21972cabc86da3ed288fad212f3746683ecaf33c6db320dd6958104cceb17923e6d88f82bd2f2ee7d9ba54b723221ee33c608679c61827c9695e436ccca3e2ca47ca49933ecd513f0688cb3b47a8878f31f66e84bcc70d118e9f9c627e1995956b31e59c8f9b65a59311f0a95045ccfb2d2e48768c396b6648d2ba2d6b89ba1f61e6bc8b98af574d117727e47c2ca75af223ccd16531e34ab59b61715942fac7af21f6b986da3e5a5933042ee668e4b1e392d38374790689c65a47c96a12e0fa1e4af2e43e4cd0fb305a514716369d5d0f50b538c63cdb64cd58040c163d6b0e35ecb9863d576ac4bc63d6b0f551c63c63d2f28eabb4629e4fda71a731e2d663cbea9ec98b48b592f61cc78c3b26326c88c8b4eb3859c63cb5b4a16763cd3b26e0868b226a81bab5a5e30e2fac9a9e59ca39f612f18f504dd0c333464cc1149183574d547ded09718e0db3b4504dd2a41ba3d4a92ec1866e86e952248484619ba186504a91e415231ce32d4524d10a09ba3d427e7a9b666863caf2ae1b68f88faf219a34a63ca96e43b44bcdd28411e5e48f99a3758130438257431c6e952438d118f5e423c344e304799a759622d223e5a58314f644b985a8b49a23026093e1d638cb117331ea0b5a0a123e59c7d9ba30438ccf0dd5a434661d573ac1c6a48c7acec9a5e4285a8d11821ba304b110711f56cc3071b02374f917323e1b63758f5049911f1f252430ea38a3b6629247c4d8cd60c26d6b16c2f2b59a728e4383e8578bb38c66b1e089334509ea6ab8a31e2eecc85058f2eec886e56b524c09691572d60db55c758cf63cb4af22ee5ac5a58f30eb3819ebbb225e4524d52828f86791f3ed75))
(br 144
(k 8 15 0x12f3dc879ba41c67ad618743c8fac61423dac883358760461cc787d9bac3b12de8759871b6c2862587266bb98932a9796b2ee63c63cb5b86c9838c6d90eb48b08bd871b1e30e595934bcd3864c71af6b58b0aeed2a9e16b61ca79672eeae831ec08f55e48fab619353d5906192f23e6e8374bb9a52d2718cf1b61ee36d8753c5dd3355c1a5344679da0ce94969426d5734467826ccd2ee1428e8af374f30af13353cdb0c39e631e99879aee1ba3358304cd8f306ceae675853ca115e1832bd9d19d17e306705873ac5dd6738d3f)
(br 102
(k 8 16 0x6e9750bf355a516b5ccc088fac62d61d6978b5a0ec38c985e4eb326c0a9e29e5dd3303556b5255d0c0af2ad831aa7a66ac875830c679d63dd2f18f18f2f2ba9f2075b0297a9e4ccbbaae0c76b42fca79d62f2978a79f219e4bced07b97e31c55ceb11307caae79b861773cd7b6644cca48db199674c5b0e0ab33c63cbf0f347c3b4bca5e0eb36697b0eba862ccf18753c2ee79a3eaea8e1f217751d610bca9ec68878ff2f2b188791f11f51cb1abaa087f85c9da15e47cf30ccb167585ccdb1fe21e31cdd0bf2e6758ad8c7ad611ec38cbae65dcb39e6438604ab8abaea79879ae641c41c7998e1e660c5197336c62ceb3d53f)
(k 9 15 0xbf29e758db0eb14133ce32f41413b4c70a7ac67597215e2ecd11aa0ff4fc8f98e27e75ab658c1ea9f89f98f25e5e4eb55c38c7a8eb5242f4b1a8223a22210a679e61112e4344ff186768a793f38c34ea3a825e8c395729eb8865aee5e45c9d62e633a1fe75a825dc6649914f226c49baae83ad471470eb4fce313332c18937587575810e31b330663c32c7a9773ac7197228253cbb83ece331c3accb14118953c63d1d36cbd14f1874bc7d8579ee3d4799a238a38ab38b3b1229e3d51f14729e7d89794f694ae8ae843875b1ea088eaae25e1336951d10e38657a8e28e7ab3a6ead25487f8ab87f9ea688cb12f29255c18e9795b0af33d470f54fce317918f0a928ec59412f2524cf12f32c7d9d628234aa39592922ce7c8fb35431e3d4d114718f4bc9f82bc3ecbd6954f0cf1672f218b4bd1315e688a78af2f461aae27e7a9c625e25e2aebc96738c7d9aab483cc57aae5244fc44c55ce32c65cccf0eb32c33cd12f42929f8879ee2ee28e7ba9e47c7d8c335419eb995717a28232ceb0cb38c504c718676aba5a8ad8634b48eb2f43ccd155c55d5d0c788fb4a6e8d29a234a6a8db05ea5e5ac768b887d87d9fe5e9ba326758db634375812baa78574f31da1426e847cdd19336d4f0799a22ca284b39ba7f8998b4892b4ace8374a160417ec79592c2c58508638a160d5d11e75a7e1f63544cca78fb37447cdb0bd15e68854af21f6306e1867a22222c38c597917961d5713f15e61d9d23eae87b853cdd3cc19e5f88eb0e3eceb0eb31d8151cc1))))
(br 63
(br 110
(k 8 13 0x12f28e1b642863cb195e7d87d93f282c482bd4f1e636c7d94128e8f86945f53310aa387f87ca8ea087aaaece8b39410bb967336a387f8af5059d1321673fc89b12ae830d1f1f623a25e7587d95d2ce29e509fe9f87d9674f40af5f450b3a1e68f8fb0b4abab3a8e6082949966c978cb2b4588ae95e1621f65699e15a2644b98619e30c6d9760b3b36638af0a52ec2ce688bb12f1764095a2ce4c86d8bb0e2ae233ab294712f66c58d4131ca121447c1fe51cc73ec2b5670bb1b6428cf176509671412642ecfb71421c659b651c66d6b0e35049798e09331cd115d33c33c6d976ce9522ba21e618998d11865759d19d64c3dc7face18e0993027f95636ca10ff1e65ac31cc328e7d982a2864d1f0fb16f62455d9d2d647d4914f4cc3ac63cc49b65dc678f30bb18eb5a7e12f3ecb39863362e230ecea5e33a31d6b1860b3afa9796b0af66c31c5d98663cad029d714bc59cc32d6608608838af6757751521)
(br 109
(k 8 14 0x548c792128a5d4f50910eb0fa2ea514b919e548c30549725d9da0a0aea31e51d6910a5c85ca8a528a08c30ed13f3d44fc838fa5d85149f94759c7c95e0af4844885e4b39722bca93dcd1055ca399e2ce504a3ad21ea10a57a7e688a13c42bc7585acb8941312ae91f15d59ca90ae94f11f504a913351d6916b19327e5ad9d23e4cc284c491f53d210cead669c7b89face55c63c6783894227eb389953ca38b9a3e7897a2ae0cf55d8f1a351c6395927cc496513f29e8e8a795728a528aea8e29e28e679da18f53cab8aea8e5e94215d284a38ab96b28e999456740cb30dc326628ac98d3ac6312ae8cd98f28eb4ace18f2aea3819eab94a2fcc7a8abc82e53f1861e6a794747cc1)
(k 9 16 0x5dd4541c25e51ca10a09472f59d3ac47c4cd470a10bf51ceb19b59cc1050952142609ee28e29e979f20b559c759ea1fe10744d471860ff674eb3c418ecd92f31ea297727a4fca398218f504494a094233a66c44d47574bd0a114529e2eaab9470a2aae83af21473ac61b3a2ea18eb99f6768bc82d5753b429e474c12422ae5a9427981625fa9208f51c32d4f1895244955770451ca78c4a9223aab8799495e4a10b9a7e2eead8b796b5244fd57674f133c2e651454859ccb2e6609fe1575e4cf0cf30c2f27f96731c3dc2925d9fe2f267833d7930c282564ff186186a4b3a0bf156658c30c33fd673c43d4b498e3c433667a9218e19ec990a186608ba9496e4525ab15763c2a4f515d4457903fd3f2d228a5298e2ae4bcc317e1575149f9821fe7bb3a7987985ccf30a2a92a798e51c7b9f668819b514cf1e629256cc31f25a5570a0986282678ba8abb3aa2aee2f25ac25c69cbb8a4aae5a8ab9e2678484a1061d452babc8a13ccb598e0d399e5a4c73ed4f0bb94f30d670f33dc25c5dc639e6024cb525c3c687aee678bf63c33c63ad69f84fca4aea07d99e3e42f4eb53c3445ea9227eada421a217a17a59d4f2a455cc79722ae29eb38b397a5aad21f22e45e431d753b47d863ace15e30e55cc7af23ec2bc63ace6885d8af675454bce3)))
(br 70
(br 113
(k 8 14 0x354b551c27c3ac284b3ab63329fa8e66808ec98a2ad6538c488f25c1aaa2aee16a7d8768f12b618f354cd8c7b3a5ad451bd525571612b65147882bd9d57433478862c78b3625ceb0971425e4af55c6756951c3ac6757715e17ec585a9453ed3f33c44453d210bb0bb675452ae2fc57b6e28acc98d0399aad28355a55a429c67b2617e5d96a0bf664c082b6c0a8e2f266c68a8a4fca0b3a0dd27e5fb0e0bf33cad93f3544fcc6981584cd4bc3265a453d6716955cf309f5dc1ba5dccd0cb3c4344658cd514675690a919633a66b02a38a286ead6604605691452942a54719d19d51ccd4bcf70bb9111da1a529ebbab217953cabb662eed38438dd5acc31632ae2aecb8a299715b27eabad62823c4578b595762c2b4cb9425e57733c3340a163ccd4fc335811415a42ae4fd8f0cf27eb58b1b2627e64d672d22ca366ab8cb5dd454bd0f)
(br 110
(k 9 15 0x658a0b7a1e621ed998f1fec49a508797e2ec8514110a56843cff0bf3ad5d10f1fe12651c558bb3dc116574cb10730c5d90e21e0b4a8e7face5f89f8ae96751c4446054731ea795e6085d8d10f733c3445d97e3ac33c5d8992bc1ee2b4bb1aa1162ba578bb1026584599e3c821ece97e0ff43ccb0fb2ec6787f8bb2b4a915d2d22a61f67f864d3363cb59476643ecbb08f9fe32c2fceb1331f65795215e116658bf186b88878f71fe2fcd13054515731a60455c152a3987061a92b5b0207fa6654868ca92d6c08d11572a6302b5a92a28a331e19e5d8f318f2fd6b18610a68b320358872a5455043cc619bb0cb2a42ac678f316c3fc5490eaeb3a28e25c5392f15e43c344bf4442ac51c5ad5d18153cff06054f2ba579e614247cc3304cd0ab98d3046742e65d8cd5ac2ec5f8c315e60b3216b6747bb0233ac8859c609893dc758fb53c3dd330cd19e3ec75a7e12f2ec658bf0c32bc6790f08f9e633ccd52521)
(br 106
(k 8 14 0x30c0cd33c196ac96b30d0f1530cb59c6597954c5dab233c32c32ccd15e1965db1e19e17653ad60cb33433caf51d073c47d83345d8b18cd2fd530bb4bc2a655cb485fac64999e20e332176a29f217e60824c24cbf33455cb933d6b0cb043996668f51332bc675690334b4aae19aa4af25fa8e7b8788af0f919e30c5147c95e5a826d451792fc14278b4a6686f57914f0cea8ebcb4a6085f8c316a304334b586699e2bd4505099aa3b3227e47c524ab99e2bd5d1470bf63c5e4af5a4f3)
(k 9 17 0x970a73fc83827c51d1f3043049094514522cff0c116709f47d0725e668bb84096741cb532c2ce15b674b08c1334305453fcbb0879421fe1fe4fc664c0a8e928a994758430ea3a2253829d4709f0f32048514709f1ac30c8f1dc1acbd15304da8e3fd330c79474ccf313330c4fc8728430d6316122251cce8ab99d147445791429797e10e3dc56ca29fe43c5052f07ca8a28e3b5250a128a4cc3fd4f28e608608cd445c115d1074cc27c66cff15e2fd4725e28a5a478a82ce9967585747daee55c575470489692f45a89f8a9a8e66a4a0934fca294767449462c50aae316a28acaba27a4bcfb0934fca789294f11d5745798b51c0ff594ce98f51430250a8e21eabaf26085a85aa4233a584cd1811475c49098228e484a283fcad15ca9010ab885c952a298228a5a85ccc1172ae88f973335073b42c25c8549da17228e4fd250bf674cd05faf229e574a11da3ecc13cc3fc27ece875b26428618c490a8786ccbd33a3885e5572e6675251e69f96b2c62d64fd5d2b627eac95307588718660a7a15666d4f0aba4a0eb54c49b36a39421e625c284b1956478618ab892a8e508ae9412aece91f32c6943353f13f2f42f466a8216b2f43cd3f62420466a4a1424fca78ae97a609367899e1073346785494513f484bb0ff04798633d0704bace6598218614930ca393e29c478bb06594930c30cbb43c13f2f4a3973292c58c4af21214fd9d19d32c2c65dace7f8524659fe7b86193f0ff2c629261b1624a478a4af2679e22921f2ab87c8b3823849ace60842961047304cd55c59c66a225f8514cf06086099a5f96755c888f525c55855c4294933ca71571ea444c33ccd1))))
(br 77
(br 110
(k 8 13 0xa997e3ad4728228232660a3a28e578a2a422a614ea38d1282668579475743dc334bf0a3afa7f90f4cc55c9f866a8217e0af28c7989333d450bf15d3354762c33c618a49562ec678c72a458b3a33a1fe196388a094f33c31c7f90a624a95a42a42a42a45dcbd3fd9d5742ac618850a91748899a0af25e0b13dc87a924fd9d4847d18912f14731c30d0f1473fcc10af3fc4c854b3a1fe5048531c31c579d62ec21430ee598e2ecf70c30b29fe63982a28a790f1862bc53c5750f33d210b112f2ac4bcf30f304b9e64599e30ccd2843ac312a798e2ec51c7b8575473fc51d2f14f4fcc10b58ff2a651cc70871ee4fcbb18618e3542bc639321764986398658cc15142ee7b9530cf18ea793f484fb)
(k 9 18 0x28e1695e466aae5f83047c97e538f7030ccb43c53ca48ceab67f829cff4fcf10bf3ec3dc5f55703354118130d6b14958c5ad5705d51f20ea095754c214588a11822d6182ae97a9e8b49772aea78799a72ae5dc55d734fcf133c1767f8a28f3334334c7047d772a68383068fa0ea392f32c2e6ae88797510f58d4105495a304638a996b11f56d75066aeabba8a28a3354f066aeaa3837a5dd4543c17687aeaab860842981054d1f43c559521525188f8ab31c5da8a0a943d5d060a3e5d45599a83817aa0a1e41c5757729e55cf133ced0a4897a222840871ed472a65e8a989997915323c8512f2f455ca38a3a663dca103da8e8893e5f83064f8bca8213ea9a8e1832fc5d5874bcc70a3a4a28eba8f114f14f60478982222182ac9475745d4aea821825d44b9da0855fca78f72ae5f99a3b45c85f92f28e608668c143d791531722c45f97723c55c6043b5573cc49855d775cc24aabac6c58494ae98205fa8ec59731472825cd751472a6a499a2ba2baa38c7947504bd15d09751ced67414f2f460aa65ccb19f6678ab92f0cf54cc19331832a6478694c11a5605470bd0872d4888cd1f428e24c51d8314718e55d53285d30ff18312e2fd470bf0ed33c83aa628297b3a659d60c30bd15323e658cf1167884898e3e50714714255c2ae6695d14725c4fcab9e267825c5e4af2d462cbc9829789f857aea304335452ba15e78a3e79858d2f12f53cac85a52f60cbb87c8c70f918e608b997619a2e63c866922304788a0aba67ad619130e6699918719eae8ae99908512e5ab4a0bd694c10c12f2b4a8e7b81b4514972ba5f8b499e14730433d451475a4f73ecd5))
(br 109
(br 143
(k 7 11 0xb58c396b33433476a7e61ccda425a4d9a9e312ae9531832a62a629d691535754706256964cd29752ba29234aae99aa085f4ad1650cd66d872f2264ae85c9935041725697519a768bc8d999353c27ced2a660a8a0ed514c3)
(k 9 16 0x14106156327a2c6a29fec38c48d2aba30e90831cad18f3054553c332b78c298f5d4695451495754716b2ba54c60d4528234aa786e8439d63e5870f912ec7a1e30663c69cb5863b0629ec788e2d6438c19a729c69c5758365c524c7a8e9f8a793f2ae6254f28218753d8f2a618f38cbe8c151d69149334312a78c48cd524644b4aa6908334cb10a2bc3362263fd89282d597a4443354957420e568594ad61ca38be8f955c2b58f0f52643e4b2982a28a495318f3054553c34aa2a8e37ab78d29653129f830545322625571451c55244fc375496252107ba664f4a493f0c392533557193182a2b323360c151d9930630e60d3f16f21e53d930dd27ec485e8dd6155d285c117f0ff15769cc78abad61c6b2a7e05d57f3dd4118f41d530ab99327e668689572b41414fcc3aca21ea98b595d55cdd1332ba60a8a1752ba7590710f64c30675a7e19e3acf115318f326b7863ceb55c4cc6896b14e5053f20e6687589f96f334d28c399b51466cc4a426ea9220e32c23cbd0871ee608eb02d93f3acb498e0a725c5a44b90e678ae99b19b5a4ff0b48e366cc195e182574bf51d9d0c7ad221e16b33c83aaea28b79575742c6838b5a1e2ba5956f50431e719832e69f85f833d211d64fcff0cf19b6f55718734e37aaba1e1ba334758b999e7ba920f357465dc328a33617a2bc6092eab87fb0e2ae5fa8ec58a998f2ba1eeab87a8638af182b4831c9f19e2fc57aae1e2c7a8e2d2a0841ca38ff3d441cc9b1e21e19ea7aca1f22a663d0719134a67aaea2843c5682b59333a6699e30e758668f741d495e4574b48b4aa62ba9f82a66098f336b495d53c4fc2457514f5a45a53319b19a638b4abaa3843dbd10f64c24c5d94741c7c8c39914fc3447aad219b5e4be8b598f18f66d991796e4b49822ae6e431cf50c159461c878bf63c2a69995d186ceb9e29e1f2878b2a7e3fd9751567))
(br 113
(k 9 17 0x16905298e688cd53c5f8c78a798e9f9e609f56c9f8b12d23e41acdd0a7b362f63ec9f09f56c1ecdd27e07b17e2bc1ed4f14f21c1067a84197a4fb36b485a453c9332ca4a826383d46693e19a336cf95e0b89d63d89f2fc5a4604f92eea79eea390f16b012eab9da28a52887222bb96b43cc31691a20abaee5399a2d228e7b99616a4f8514cd24229eb49670e9a9eab95e1673746054f0ceaae5d4eb1672aeb498e27e2c4cd14a2f4af17632c282344af27c2d2a7963169175335473dc2ee579861862d6e09791b759cc720c34417abb8a333408f3ac93193374b493f1932d24398e2ec33431c75853cc72d46888e4f8b4986c38a49410d29813353f06894a2ae76899186a2a1e11e2845a89f95b09f23c184a53342957914137429453ccd0cea8a53dcf59c2aead9865f8a78759867da5e18e2fc56cc08a0862dbd33acd9775745e43ad9d5a5471470cd524524c30ed19d19d3ac6cc66b162ba57a8e19a2854966c0ad2ea6759b2f2de95b0a75dd450c317d1a363d4509f1d6a38669b327a5e4a298f5dc5e461a924baae28a33651d810975a466d570a295a19151418ec9b025759b097624a10c78da3c4294ab8a295d2ae50b825f8cd8aeb121bd334ad5e54f0c796b2fc14a24c9753c5785fb169f8284524a2b16ab8c7a7e1e2ad8b18c58c5b3aa28d2a924fd6b18b2824fc2b46758b515770b5ac656c515572eebca1e18f3acb58366bf98b3ad4718128a574b48af53c5ad633eccf)
(br 110
(k 9 17 0x3923343b43ec29ccd33d450a299e17676b3228a725691210d2b6aa28194428428a11142e9562d615e7d93324c19a2295d2c5992d231e266a38689fe574768a9850a5e3027f8509e6e9822c514af3fc3fcc73ec53c126a795e3351f854c10cb0af23e59c10a3027f8af665453042d6ccaba4c88f8508a099a6783fd1f2f44c87b8ff14526479ace28a2643fcc73ec51ca787f91d11f51c3ed2f0cd54cab1471533ac474ff2f42bc6056723e4c88f88f9fe28e7d96260bda28a1827f8eb15e23a515a511f3343ec75ad203057d5c418e97971694dc855899644214cf5143fc3fc5597e3ec6583ed4711d3fceb0cd0992bcf308533d8107998232c3eceb18eb48b621e17e33d691762bac08a998e15b29e574a9b025a4c1057547604cd132638fb1563cc608cd0c73ac3668f96710a5f8bb0fb2ba504af514870799535a431c56a8a264f516912f1e69f9332ba0af4bd5716954c4bca9879b2230267a8a0c99f6ca8ad5252171453c43c89aba2ba5259914f18f3fc53d631eab48c38fb0b58a53dc7da9e4fd2162411d68c474d2a66b484ccff1d6ad833c79a8e133302a39d6ab8bb866cff51d5d09987a90ab483d54760451d5d54c17e326b49d61167fa820c99eeb59531e633c5782c4eb57549063828ccf29c22cbf5ac3cca39493442d666d8110f54d330ff0eb2c42bcf319eae822a826687d8eb0eb1f69787d90e0d117e32ca510e7f8578bf3cc3fc758cb0d131c930c10c13fc5d8ae87fa6650421cfb31c3ec9995d2bcab0ff1f63cccf5159d)
(br 117
(k 9 14 0x153222282524a79fe3163167f87faf2a394e1631dcbb90f10e1fe5dca71ee508a9847897aea24a5caf22820ba4f84f91e30ca10a991e4bc50b3a638508408928c32ea4cca10448ba5d5490538b61151127c3cc6194722243830492aae444a506b05928c54c6754725e3d97a5f8a38a393e30c23cff09311e5052f01332fd4727c7f8c328428250a5ee98ad827d5d266a384faa62ea9785bcff0974bcbb986ce99629e31c7b86592e55c51ca08f111e2ae1e654d471734fca76745c8ce8668853cc2f4a322630cb197e13f29ca49630a294925cb9aae1e6a388f12f1113cc5bd1315730cb197ec5825c9315e2142a6c09492ca55ca7064d5329d0f042aae19aa497ebc85257528a2221e6332bba8eae8ae8aea2261854d4713f199322a3aea768c12ee63d572b651c5746454754d2506d30a5f4928da30442b020dac88a39e25254f0c5aea1daaea820c79572d5750ada8e54cc799a2ea428b886054756d250cd3043c466d753b5791530aba924fda313f28eae8a3af217aa08a38aea8276b3a508618b28bd147674a48bab1e17ab4aa65cc3dd633eccf)
(k 8 13 0x3dc2d54933c19a2ce4297e3dc53aae19e8882f2a496953c3ed730b4a9eab98e27e0d623c6d2d27a8679110c73d4c312511f29224c29cbd3fc578be853cf329d1d17907d29cc307f8c36748f99616a29251c3cd4f2c67f89115e0bd524c3284524bb15611e499fe08f3fc41cab32c79829255d9d1f4c3023ca562c55d9d0a9b3a55ca48fa1631e67f90a678524930ad1771f4af10a3d5790bb0839563fccb1e61fe61ace689e22b629e9f91f0b3a7e30c609fe1fe30d0705d9fe1ea2ed0703588356c8384294a27e3ed7322255cc734455c5754728a24218e29d811a547c30d5715762c410f30c4a3ea08c0a7a08523ee2a8a1e6ab8ae051a9e58cae9fe2ae619e22ae2aec085f4c995a19947c47d7909f604c1514282b998933a11d5d41c050aba7999a19a56cff2c605099aa394544d7533ced)))))))))
(br 91
(br 210
(br 163
(br 125
(k 6 8 0x1ca2ba4ccc0899ad2a786e8768dd47d45394b09450b52b2ba8718cf574b4862d812924cd4f3ac3245e82f5695aca78a28c156438c33ceb5751d)
(br 195
(k 7 10 0x8e8f516153c6687197e29ea7a9e7a91d38c4d9b331c15b2c2574b538d131130f92aea294f2ee19aa09e62ae2d67a8d1a8a23aae8abaee2926054f2c27b89f5845857d15b5e44bd7709f604c5993366b0aea2c2a78ca94f5c425e8985d4b09794bdb3266ab85994f08d2824747297e1835253f574eb)
(br 225
(k 8 17 0xe31ee3ad4f0a7a92474ce88eb0255cbf15733c5e455d750a2a3aac83cdaf5ac394c0ac2c58c98578cf5e46f4575932d2a795b0c19812bc8885faae0b55844455d2d615e44d5762daf1831693d4758ae9572b6a28b595b47463d8b6746b015e3da26302c79eec0b0618caf214e30cf1ee4d87b94f1d6518898a32a4504f31bc1367b8f319e55816a3ac851ca1493ad5d0f32a46f62c44d5d2b65e4b098b29e17a519d62266d8a7a6632e63c1aa7aa9e55ce30f92827992e0f718e2d4f50c71ee26c850b49eea78638db2f41ba53cf715d0c6718f32bc831f460417b4752156433c3ad21152ba8c115b06aab2bc8ab94f5c45e4c0ad6a2833c5ca26172a786aab21d6a291d574a108eb023d432671ab61916fc97af61d6cb81816bceb5844fd5d2d6c5833460ac25a58f2cc3d47985798b17936d450af53d1f)
(k 9 14 0x25e346564ad94f1d3574a114f2ee29e4bc53d8f5ec63c53d7768dc106da7e63c68d2f67433ccb88e97732e5ed4f5e411a798d59db5dc3cdb347c31c53cdb14f2ee7987997729ebd8e516b0f35dc71c53dcf25ec99ee3665ec3dd830ac9ee3cd770c0a9e33c8fad62fa5acc197b0f75dd5d0c9aee63d617fcab0d3a3a44ca785657911f25eba8c095758427eabad6c5826db31453ac374494eb604514b91452b66698b0d55642843ddbf53d7b15917153cbd89f98156c2d49994f5a432a898c5b464cd5763c3aca286aab2c197e14f36c638f70579773dc5758b0a29ee5255d196564eb0eb5a47318b36d830638c194f32c6e9d60f55a45a475b0655cb59ee49828a7b9363acbb98b2cc15ea28b52d22d22eabb94f0f531e2f45d54956c44433549574eb06eaba5a4db0ca8bf3165dceb55c2d256cae8b49812baa79d655cb598e898a08a08eb654335812b22d6306a0a8a282c58668b5a8a1bab4866b027c85e55d28a5a4a0a9e2ae2ac18216a668cf15eed83346b19eab92ebb9e612e1613b4ae9d6302a784a95e3162262646054f31c1328e8b91712ba6e9d62ba10a6894f2bd4515704ba9e44cc715b2d22eeae9d65484b84c8bb9d617e89aae3660d660d8f2bc196a29691695d425cab98e7a96a14f2e462c1ac5f92e53c53c993ace538daf))))
(br 159
(k 9 14 0x2bc26c578a2b1667855c60c6aab2c58b9a3a51460caf36c36d4f0d78ab98eb585291d1cac784745a54516b3d4b51452a42d27a976c5853d8f18b60caf38c0af3446485798b1ea5a9c61573d48e94f19a6e82d4e33b426c7194f395770729832e62f65acc39732ccc70599ba14e32a72862ce55dd7333c166548cd173177674c588f166729a223a7a8655732b22c2306ac8aeaee1f59d15d2c25cd8b13323c4cc585732cc2ea67942769fe07faba11e8e9a20b993d2ba6891d3fc474478a153cc70cf1925785149b1fe2bc3451d0ed60427c8ea9e6085147698218247cd15dc60c53d6b644ba95929e302b08c0a4a5947d11d159594574505655145acb09596059d0998d623d770ab9595dc5dd5d17b53c2e65acdb29eb2a3e2922924f9412b22e65251d0ff5945249b11f32e2cab9aee5999a7985f98f18361c61d570bd9572b631eb99e638c24ac08ada8a1496555d09f565836bc56cb89652f61415945955d5145ccc1b020db3b4ba96514e4cc38c99b1eacb3a18f55c5c55b036ced2665755960c282c187cb0e53d6518311d3cc719595ec60c60d4531eb99420f3306c39730a31835cc5ccf31c6173335336757715b06698756cf308e9653cd7325e2e6bb8c79b65987f8aba5e69cbb8b09775cc34e5dca0aba5658362ceb)
(br 167
(br 125
(k 7 11 0x608cf085514d12d231c609e62ca4cc4cd7719e19e5956317730ceb0c796a16a29497b2632e5acc7ad215e33c324f75dc584c782f5931da979d67183dd6919e2d66082d4e3266bb9aa0c314ab486a8c361430d770b2986758c0965304e51812721815c54511d302c28c2aba28ab28c09712ca2caae8aeb0aa48e88ae96965430581584dd)
(k 9 20 0x5ec0bd38d39312bb8bd9690e319e3ccb51453342fa36cbd3ac514af63c5147684bccb394584cd1ba19e5f4bd18f2bd810b89812faa296155c0d55c43cd772d25f5453d42c27284c875ae2a28be9895743958152455ccb85c5cb31e59587089b561a325ce30c7b46998f35dc574b4b262ee3ccc287999e17e719935ac38cd18d592f61c3ac33ce31ab1393d48e9ee3ac548e538c44ccf68c79aee2e25dcb4867aae63db33260a498636d7123a504be8c29710e33a6c7a5eb18604bd14555c395490a50db5a4f55adaf23c2ca90852521614c08aca7232e69d5d14537a57418275aca5ecc98c098d5ac5c4aeb0a17a38c6484b9aa30467aeee08be8acb1a2b2c0971282242a48bb94957431c524eb1ea1ea6a8658cf3b4634c79812925f45c591375456bca109c98d0e0aeebe9815644e46bd8128ab581cadab02614a494558c159615112ae0f36ccd3a92ae83d5770c11ea7f96b25e356362cbb1e25e2fa7186552f3665acf705f9c6678db1e6abad2111654608da9c15a565033c72ceb21edb8c2bae61dd312f3027b85ad81634b28bbb5617a3029c8978c30bd2945c9ca71ac2c58609650c7524679771651425743948d17718e8e9c619a1575acd50524e558ccf2ee11d5a4e33dc5ac394cf1826d833cb49a2304f308d17d32459460977574504b29773942227f84291169c214888bf0fa97977334eb12f067aae61493157284889da0e31b63ad210eb51438c75aee31a9c9693d57902d26e96b0b2a5e6a9ee63c6bc625d71650dd624c2b6e1bacb8a29da7fac616316962cff2ee6186e8ad98f2f62eec5a8a2ca609e628a6cc619b606e9ee418db12f25c36d0f64d1f))
(br 164
(k 8 14 0x335632d619a18132aad9ca183324584cd0cd17aad9d6306624b8861aba33ab28b891d2ca625631830c351466ad66e9fe2d658c33aad9d62b64f91d324658cf0585413accd165374374689ca7fb1e2ca2b6c3850461ac6758c499719756cdd06d8b29873956369c3e4678db0c39fe0f965cb2a8a30cdd5ac0f95ad450cd36c1412ccff3942d4ad8baa8275b1e878ae95b2f61ca30c63ccd58c56cb1b0219a36d5902d4f356c6aa8a8f86e8e50f505d8d51c68ea421c6214f70ff31c5d9ba1ba67a8a145374cd3021ba72ad62e6b08d98e52ea05aaea758759caca8bc8619ca38d8156d2f11f0514db1ca8791f3e43e4f30db1cac795b08e9e675809310626c65b5eb98c33743d46e9c61c6ad8c7863d7561c30d712f2366382d198b0b517ebcb2a75a5e15e1e6668798c59b68e8c59d607196aca85ab46c782d58f58c26c3e46a99a58d6b33d57)
(br 162
(k 9 13 0xce98f0cf0c59ba33462cd54bc31cff18b43d65019a354acb3a578cb5dd331071873fc142b5a1e1b64bc43c978214a73fc3fc979f641cdd5943fc1da838cf63c63d0f5643751f5cc63c678c38b99d62ca63cdd3fc20cf71c6d798f2e6d78fb1af644345793fc41c598e333d771651d63b5795dcc38c8b1e1773dc63caf18f2845cccb6bc362c7b16878da8c59690dd5953d0768b8b6ad7ae619e38c6a8ed2e6bc87a96531e31e5958b6452f04a9ee097af2609da63c5ccc89ba8fac616519133ac09fe2ca41cc1af217330e7fb1e0eb1964e45e4c10ae9ba30c32cd1674ff19d1fe67aee1776bc2e6d79da30663cbb9d61773fcb28eb6742ee75af2878d3860da73b4304304ed5dc3fcf504299a0cd1827690679a3ead87b85fb5e17e718679b635e3e44f87c95e2e65ac62d6533cf307195e3cc3cccf5dc5ac3166e97965cce8b5b166d9f20fa375771da0a35dc619d68782eec596b33c3ac898c59e638daf071ad6ceb1e18b17d6bc3165aaee16a7c9c60cb1a27c8b89ba304f70bf18b2c6498e333c31a4c85ab162fa768478c919e30e7187197ebc8264e330ceb4bc04b84bb16798f73457719e079b62bb8bb8f3654dd0f33b45ccdb47d57)
(k 8 14 0x2cac398f07f9f62bad78608fb0caaba38c72b5eb0aee4bd6302ee5eaba1a2b49fe41c97ad61af60461c166c39ca7f867897b02cb872b1e1ca2ba7faee1fe2c62e4e50573ac395690c16050f075b3a83ab60b98e55dcb1b5e15b6bc47aee758c343c1d6bb96523a678604cf0cf574f30cf5ac5648791d63c1d6c0831e71ad6b48bb8c598672a5eab8bb85ac7f866a3ebb8b2b0eae8c38e520e0eb3950f0e52d2978798bb9fe8fab619731669c41cbc98b61d650bcacabb8658cd1fe0769fe3adaf1f6bb8b48b30eb0b32e4e50b2966668a116962d0f0eb0eb5a50763d635042eeb5863d411fe4bd6302945cac6a0ac21af37472ad6654e99c6604604eb6bc3fc35ebb9d6ce9794bc1326e93361c2666e875a5ec78cb87faee6786758f0dd5dd070595131332d6c09ba12632cbb865b2e374eb43d5b18f19e36c33cf70eb31e394ff076aee3550f56539))))))
(br 189
(br 117
(k 9 16 0x60c7f8c0a7e0ee9798e14561c594c59494bc8390f12f55c1f62fd2f2eea79860b343c56c58cb35dc51430c56d412cd2f2ae25e5dd4f0caa5e55c25e599575dd9d0b51394944bd4109097aa78979da21e53d5d2842fd4732c524274c5a9e33aa0952b498d18217d524a3a4212f191504851576742a4a4932a28322548e0acaa28a2b1a2c290b6e15b4bca3b261575249f94f0a7982186e28bbb3aa287d94f51d810b19fe2c68795729e16653c57a8eae863d4f19d28aad8a2aca1854bc5057720eb18bbaba9c9ba23a23aa393d121584ac87d98b159264cea8a1fe322a38a2a5e4fd7517714f51c2f2ad8a2a9e97b260a1514878a2aee2b69785152f55c322a2a9edb85f54f27e2f2a38c28d18fb4f43ed472ca1f68e98228e53d2119d1863da768fb1c53daa7a8ac0858d0f0cab0ea495728a186a78be94f2d2a3aba648ab8aea8e28a6746746755d52428e4fd7110f25eb18bb8d1a5eabaea3e87f8a4a1e2c697861c5fa5eab85749b53c5385f98751d7905056320ec38ada1e30e43d770ca94156d2f09717e575471871873cc5cc9314e9f96618f53c58d0f2ae30e53d4706cd8724c5f9474bc24d3f62ccd)
(br 113
(k 7 10 0x5a47a8f33662ee59d772d4638798b3868ab2c195e16b53cbbb0262d3f13f55c2fc5a8604514f553cc70a7b8657a8e28a35e18c798c095d59d4560cab9472bc14aa297e36e316a38b497760451db31e61456056b0f32d66cd9305c8af5dd5d53cf7)
(br 114
(k 8 15 0x1612926685748f88fb0212e97a8a11f515770b39472fd5916b28e21eb191f2ee16658d2f334f70654b58979815f56326625ed994716b64c485773dd4f1491a747c504525974bc2d659a7e53cbb8b997559c594ba8595490b32c6a0aba14f4bc375450dd50447d776dc4cd3923ea29412ba4e4182a2b6e2829985e8d152451499859a926e83eec8a48a494616330a1a222d5b5249f96623e2cc2cd4917a4c8a497330a99b7e30a4cc519392822ca6154927ec59fe16630e53cb3828d4f62c524c5aca30e5244e55b2ce53c933fc2222b6a485249362c3b9fe9798616360cb589b1652c65c864d2f16b2faa48b097d63d4f1453025749982cd674e42f54f18118757458c97524ff2b223e53c3fcbd5dc126b2897a92618a295951cfb)
(k 9 17 0x27a2b5452b23d47f91d13f31c514f725c55c3ddb74845142fc59ab64fcb495228a6089f815a5aa8a8f8f716953d930a29fe524ab9470514b525c28a4c8a3b1660a3e35aa7aba15728e5f8a28bbaea9f8b9949282166564b3a7e5dcff18f0c15e54f1492b251455d750b5aeabb87c9932ee1ea4bb168f99a18e2b2524a38578a0aee2ee47c4f52f58c5dcb5a9edb85a53d2922d2a3b2616b28e838b595716b524a38bc98d53cf90835dccd16b0c12e4668b195e51c58c998a35dc51d4f574f73541453d462cbb88f95b3fca7841a7e7989ca0e6684d96a27e28a8f87d847cfb5142e6a29fe6888895730cc106199a648b393f28e0933fc9f3121fe5ac79a9e2c6a0856cb34bc3d4ab98663851ccd0234b32acb99fe1fe639967682bc0935cc5cc9b4bcfb514898605992fa594ce952344b8a8a18b584c2a9e177382a2aba7f812ec09fe618514ff29e41c1672bca3a8a31ea79f68e8a494717e4fc664c08c0aca2cab89612ba16662c54a724fc3325747d17d47c61c42966a485dd5d2c65842cc54acaa09fe17133a6454528228aa48b394929e47c9cafa1495f56115b23e55c9faca1771667f98714559c5155711f51c47d4f574f3334524524c329e0aea927f85497753ccb43c41c7d87dad629e4cc2fa574cd5242cc4e8a91952c6aea82be99130623ab8866ad630c5cd411735a459c8eb0257459c598fb33a18261acaa28b187aa9e60459cc8a8a9c9fe51cc70b9b2a17757465563504c08ae88fb2a11f5a43e95e1893fcbbb02a785a54f29451c15ea4a421fe608525212d2a7a3a2d27a8be95d15d594b08a48f355c52547047d5d2cd413342d258cb292e0816445ad492ca5c4cd1652826746bd7102bcff675695746fcb496b2ca3e467577605453dcdd))))
(br 196
(k 9 17 0x1870e56055b08790756cbbad23022b6b4ace10f44c7aaae0f356c3b4729fe5841651a2ca8dd3fc57aba19e0b39feb29ba38d810ff62c2ba2c26e9febba7e2ce17730ce51791bac39fe32c5e4e32ce35e181394604c39ba7f98e33c1dab397731e33d070dd15d44d0f56c3b46ea7e9c89f97315d5ac1e638d690e3474655391caad8bb9731734bc3b4de92523a6358f2bab1a8217a3d458c7a8c39931b755cb1a3a05aca9474dd19ec0a422ae1eaba9632d42ea27ec38b5b0230eb183e8c3b02ad9fe7287f8728dd226c38798e54fc4fd1d2ae1873fd63575490549ba1b6768b28d1977316b487a92161c3d49087aafac98b09650db2758d30214619e7986aaeeae82947a8c6b026e8db1aa9c9ee1b63741e6ae98124457436cbd15d16958cdd1ea3b43b5812a447461d8d30a2926e8d988ead6b495d4845745745e5633b42ba509ba34e64c6dace5ac6aa726388e8294cf3b45948e88ead219363c7a9395f45a58d0f3574e31392ba3dcd52d42ba7985f53909d5a43cd5d1865945751d36c6a8635811855a4605652ba6e982152634b4981272574292be93932a02a47d2f57d1b66556918132650436c99ad2c694a0dd22247d63302106b29490a4ac6d98bc96316347c499862ba5253317d048afaae8d9ad25945a58162cff1412ba1fd5756916916732d850bd594b93954f)
(br 156
(k 8 15 0xd78ff0b29753ac38c2eed79693ad2f2ce0a16bc1daba96b2ca504b49661bac38768dd59cff0ed17514233aca9d61ba2ee7696687ab62c63066eace2ceb49652b61eab586e9d70cb2ac58daf5dcff16763c38ccf0b99ba3165cce50e51ba718eb1735dc3ec618619c6b3a5e1d65d4b286ead20c35956b43d4518327e33c2ac67857b5e1d69faee0dd2ce578395772fa5a458c6eb0eb28758dd44456cb19967f83b4cf0b31ba5e4cd1aa3dc56ceb43d5d15d17d3161af32c7d8cf1aa62d8f5a41fec7ace17931631aca9ad2fab48beb2656c6acd7ababb8b498f5ad4f)
(br 174
(k 9 15 0x1653fc56c879491453029fb0628a1baa4ad6366a78c098b29ea381feb2a8a196878a2a3e55c222bc91f2ae37a5dce6b02a788f861d6b3fc1d6e097953c56dad0d3a9e56d6523aa4afa1fe2f2b18b1aee4fc4fd5b2d61e65dd4f2ae1d61d62c4bb9e62aec59d65dc354bb95e53c8e9c61662bc19e88af289a8e1772bc6c41525dc3acb56557144430cbb861b4e2c67bb0255d3d0a3b0665451cd694f1861e6ab91d5f41ba8fac61fe1fec59130ff1eeb191d5ad496bc5c43fc3ad834fc3ac68cc93266cdb12f2a7aee5acab8899771b133a604ff4f44743acaf0cf44c2f2c991f53d470599c1316b297916732c32c5dd6567464d1f515690ff10f3ac35e7f9ba0ab5dcd786e8eb0f715ebb8b39967f85199e5dcf717732c5e4cf1d62ee6ccb319d1d6c18b29b687a8a1ee374ce8db47c515570ff0d896abb8166bb9feb283fc75aca1e6bb8db65462cce8a319236c3acf30b12ca7fb069f83b26e8ed3621caa29fe32a3cceb0ff44c69d6316933232ae4aee060b5a7257131a2cad89720b1325814f57318b27e27ebb8c593f2bc2c6c3866aee5cc344af1967f8ce9af0374af5dcff3dc36c394599635943b59d43c2e6a28ff47d41)
(br 102
(k 8 14 0x6042f25c55719d6046bc3e56b075a5e3fc9fb0e25eb9aea37a67461cca9666055b03fdaf2d61ee8faeab1843d6312f5ccad83aca74fd655240ff1b63cd8719112f61d2131ab2a9e2ca2f205e4c5b32879ca6356558c1663b43b5932eeb1aeaa08598ed0b397953c64d1f16529e9f9b60a3266172bc9b62cc6185947d2f267ac6b1b065dcad9570935ac6194f3942c6b991f2ae76a1e2ca126ab94f16b59c5ad630d103e93658c47ad620c59b5e16b59447d6316359d8316708358c53d335dcf716b0ce9bab28bb8d79bab186e8ba9912ca604b356c2cc53c20c429a26e8c359c17158cdd0b3ae658cb30ba9332cd773dc2d6d791f33a15eb39ea04296b2ccb3ae647c659da7f861c7b861a1eb193f28e1756bc30d9d56c62c5c48f2c6182bca9e0cf0a34bc9717931e878c330e5cd573ad45)
(br 84
(k 9 17 0x18748458d9909facaba85f5571654fc474b1a8237a1b68e97d53c5dc4cd1d29e2f2898798e323e7aa8eb485c4dd1d6106718db33a5e461aae664c897533a508598b59130c720cdd1ca36c20ce35942c6678979c61b355cad9473ac4cd9d12f5cc930dd2e61912e6b299d11d5a5770cf1feba8c89693464cca7afa65855ca79d62ee3ad3f0c336c374ff3d439428ccf07fae26e8c31b68fa8a32a2ae56cb1858ce55943ac65489a5e58d7552412161d652faa793d16b29e58d410b5a5e50453c35eb59416f5790ed2f2c1855d796546545e58f64430c55d6b0ff59cc8875ab62ce56cb5a9ebe8498e50eb33c14124c853461fe419ba36c3ac7c98625e71acaa2b6e1731caa48ad9635d4a08a78474eb1f24fcbb8ceab6ba831ea798b2e65ddab3321ba3b46c57729e55c3751f0dd2ee56ac65d57151435e3ec6c50f25e6748fa8a4fc316c793d55c674e19af0ceb2ac391f1f6a388e99d27aa085c585125654bea9eb4b922ee29258d211632ca2d658d415d430e645652faa785051d27a1724747aa8eb480e5594fb1d69783d57d0ad2fa3b57953c5c4b2a7e3065dcb583ad1315eb2a1e10632c598b29b68fa8ac98a294f14927e1f25f4bba9e4f43fc43ccb19ea286f5b1594dd079864a5eab96319119ead8ab8498b35156507699e346bea9e2b655c5098608f24c6189f966638ad9492ae51c6bd4f1254f4cb0ff2d251c4755729e58c29ea2aee10a6c565374eb17d13f59415abe85dd4f3b46ea8a14f30d4938c29e7187f9665ccb189e9653745943acdd27a60858d4f172658a295729e524c339581)
(br 75
(k 8 14 0xc7b0a1ab5155b0b53d4b18d796363c8f8bea92a28a7a42b8817747d9158cce94114130ea4aea07caeabe9632e23221d6be8d99a35c45f4db515571412c611f58d450bb8c2b1ed892f1b162d4f15b3065dd3f097b0e30ed7899b3a3ec5c54f23ea3879889a8e22697aaeb48a798d16316553d2115b163505751411ad23a634bea9e0eb4bc5f54f23ea3ad216553c9f9830a79962bd4714f19e29e7da5e06e9067d87db061f649a3ea2b2612f31eab89798f18356d7517953c5e4baac659c58ca793f0e555c53d8d18227e2fa32ac3a9255d2113f1fe36cd98498c3166978a09790e353d8f515656dc33a6487f8c31f638c53cb39ee1ba678d18851ea4f4ce90a2545c49d3247c8b93ac76a8a1c633c524f71da15b5145a54729275a420ff1f63dc5154f055a9eb29ba608a2871ace29eb487694f56c29e71aae292b18a79572924f4c339581)
(k 9 17 0x13f29e7f8a29ee2b655c5e54707d9baa79d60fb234f91da146172374af4844745c85149511a634c11692ca65aca638af0ff30c31e4a982a298d0fb68cdd0c738c768638dd04aa3a3b46e98d3ad211e4172678b29824883dc5a4ff3749d0c318f1655dcb4861a9e33aad8b9aaea2867a7e1d6a38b29634f430ca7963524e518d141292b18a3872a92ba89f8a4a9e908a08bba8e2ee6b4b297d53d690b5871a922cab9a5e0c14bd670dd1ca32c31cf517d5254f0e32e25953f0498a133c578bb99619675a1e14f15e7d8728a79b641a3ea285e8dd0c90953462b6a49ba1d6768f95144885084f48d18627e8e965095514dd0bd1da474b299e608a48ad3da15b29e758a49ba4e98d2ea0dd31c7b8ed1d6a284caca908ab93f097aca5f54f15b1860ff30d670dd59432c619721261ee41982a28b19770c31f6b2861b3a18660a7a72b023085e46bc6bc6bccf2e6bcad62f2c1a8a2c6a08c18bcad61875d595524474ab9630baa927f8c6a9e1ba366978a0b1e1c6b58498b31d67fa8ab284844753f5949e8a09470b953c8e8a3b3ab485ad492c625ead8b1a8228e8e93f5d45ac2c6a7a82c6853cdb0ed0af36d0f11f3ec34433c9518e16a5953f38c5dca392f3ad4564c2b6758ab8cea8eb48c792553c4754907b977374474c717130431eab94719156ca79d62e276a8a1ba5144fc3754f27a75aca2925943ad3d1fe53ce560485)))))))))
(br 84
(br 203
(br 103
(br 142
(k 7 12 0x5740c723cf314912552c58d4f2a6504f714e1ee599b60b329e5f54b28254ca39f6b487bb022ca5f4c0a8a29e504cd37454c5f5570b52baa48214d197355cbb8ff51444c66d5d042af2a98fb51c3cc4d8a74fceb14f0459962ac618a98f329c3fc798f726c7d03885d26c53855ca724c22c5390a141674cb16424cc98f323c63cb793d2b654ca5857a8e3269f9662ba29eb8979284f1)
(br 162
(k 9 15 0x5999a21e1af44c8f83444590a504b58a72cc2d65084296647ca33fcdd0a718e5ac31d472ae31655c66a9e56d8f2ee0932eec7a7e15b2846595715ea392e2ae12e2bd4f6bc5f4594abb3617d1797154f63c51d7752c55c32577097146282ce8a163c5945c4cc942b58539662d614666af2879c60508ff1b458caf374fb0baa9259430d9d1931862eeb1a3e2c630c47c524b4b165dc0e261afa2faba8fade88f08fad2296b28a3ab62eeb18b2ad659821ce368c38a28edeaba3342ee594524c36f45a4ab8a59a35957d2b4ceaf272853d391951f6ba8b295730436ca48648508c93024a8da3941c4429391f55d0b29472a6aeb3a33a28e1f6ce98246851c728284a33255d1732a67d8609862ba5ca7a0c08ca5089c8a31f468d751212ea2e5790c31535e59d334eb14f2b613d1b6608c795a5d4a117715d4fc8792f5cc66c66daf17562c24cb9af21d6a9856986ab8a99572e658c36d911e71e72b5790ad5f4ae97547ced)
(k 9 16 0x574a483dd415ac62d8f0cd54cab91f030d3d282d797923e2bc7b86bd5d14b15d51ce323e2ba9f838d650ed2b6ae87196b1253b54143c7b99abb807d65557524b186f55757452450ab61ee5255319b2a621ebb82855b4bc2cacd97318154c1da61afaaba7a11e5cc56c1c166d77574605732847d8ae95762d3f1692ba56c5755315b17d5a4aeb2a146336719931795a425d535dc574cdb1631654cfb51ceb16f2c61666049faee27e37e4f565053a7ebbae627e58d39061b3a33a285390ed0f14f4639662e69fab60b3316b78395651262ca508788f732d63050ac6b581e2bbac64fc575695cc6bc32cf10f16755b5042cab783dc43d95574cf96f5ac6bcae8b2b4a30cb98ae975505631b31636bd5b5245dcb58d98bcb4618b5042bc5aaee79aba38667425cf356d473fc29c36c7891e2725086da3e3ec2e430ce52b429431d1f3022c6579ba1e276831ec49a35a45a4c4aae19a5a56f0e0ad2695812e20dead26251130263c21d6f2f29cafa0c58c082bd4b2aec7afa1b656b7ab4a4a1bd2f42f2718eb1826685e8e35a437a668eb604302b48cd5f45a4dd18131223c62ccd23e15abc9cab280cd18131250946e0b4670c5e472b6664c19352d771bd2ee6bca497966c7d8be84b8af66cbba8e718c4957189284b13365dcb898944419aa4af2031c8f16d9b0cd172a5aca0c966ca5b0247c2bc639f6798d3ac628e36d535754f18116f334768ae8ed12f0a594e8794762c590aea8e17a638888cb25c51caf2922ee4bd7515d2965249786955d51d8b0a493933451c97aea3b5791f4332a39410bd19aa493915d6043744e50f2ba53d650c0aba9e9423022c6a095b2a625ea48b485586f1495ac7f15e31d4729613d3b4c58c714b29d0f2cd13)))
(br 123
(k 8 12 0x8e8cd3741632e4e517cb1ade47c8718e3782f90ea79ba15d374cd0c2a9e2de439d6a9823ccd0a52826e85585599243aee14f3341922ee66a9e57853caf4744e41bd493acf30b31693242826e99a166688374f52ee29e528be97533453d1d32c2cca4865a9e2a6ab9d60c9594b58b4a962ea5955738d2f1691713ac659650654c0ae62cab1a7aae8ae8af18e33465832d690b297333aca8cd574dd50433a39432ca088b08b2cc79aba6e8b19652de2caa79d6a49fe0a9ad2624bea9e55c53c2bca7a3a2ca2d2c58bf94f474870a7acab1a962ca53c594574dd3fc669530b31213751d0a796f594c19533ad4905cd5d3fc75963169474575534f45ac6146ea9e334574b49530bd5bca7a3a0dd524b9859aca5d563504db)
(br 135
(k 8 14 0x5f4c331e4bca594128a2269e88897d30d7705388fac659cc360c504898bb9695152f394654dd0a712e05953f334a715e30d2f0594888649964b83b4a292e2cc670fe61aee7185e96b31c076a9ebb8c1a8a4b84b87186192e18657aae1daada5e29ceb0af1790feb294f2c6222b492e5dcb39ca32c2f4ed0b38b31dc5394929e6e824ca70cd28c26458c2655b25c498a72cc2eeae94f32c0712cd6329e284524a730ceb0498b284c9263484d96518924c518ae163624b38f66e8d131cff13d0f9514a5858d412ca30c898d3a9e0ae24cff31c374b38504c7186a28b3a263383e4af09ea26514670af15d570b198614b58c571130a7b0a6185154f3e5a70eb0b3196618b495d165306a2a26378b28c4a9e29e4f4c494958c5256f15d2c65bcb2a827f87c9650cd5058f25cdb)
(br 127
(k 9 21 0x15ccb12e14725c5cca798e19a31d493cc5247994e2925144f56918e7a8668c0866acaae819aae8ee29ccb0cb18128a3355d2bc0fade98132a6754727eb488e96753c5f4a796b2e658cad86051d132b3a8a27ec48b8981312a48a79894e417a7d8b32ce15c56d895745745248f97317c508cd50415a418389663045cc7b07f2144fcad83788327e5cc7f2ac302ae97a16753c93594c73742ba688a2828d4553c6255d15d504b18166c0b12ad98e0b3a7e6395d33423e5dd4527a56ca095d30ced07f16913927a515771dc1415dcc2ac62ee0e228d8553c5145aab61e262d6925c2f44f45e8eeb39ca0dd19a1863749706eb0e5bca715d07d19a6e98ea487286eaba9e8a796711d1baaea8e08f98e6e8ae99aa08ce859cdd2fa494c48c353c11e63c60a9e32d1d2ca28eae859d5d4f432c32ca712e10647cc7505690b58b294247c5985ccae89931c578b359cdd1ca31e5a4c1514474b38b3b122baa2866973504306de99516751ca29915a44ccb495d2de62cb3a9e2e628465429d4560c18eaeace12e29cb35953f36c2ca08329d834fc2ca9eade0a760d3313f4e44fd770cb1834fc4fc7686193f574c39332cc30c1666192e32c30cc74e55b0304a74fc618c38b2ae65dc6598f58c21429c63ae616636c6e95e32d5d1af33a284594c317732d5b51430cc38b2a7e5cc66d6f187063b069f88eadeae861d6530663d6352436c618a30c720c30cfb13632c47836d331e609362c65986292bc94ea7833abc95e2665e9110a4987654c29812fa166bd87997d62c2bc5891d60c1e657857966bb8a4af2ae8638b30af3245f56911d36d75025cc919abbae218e29d4f04b9921e66398356c2cccb51ceb)
(k 9 14 0x33653c798cd0c59d66e8a58eb1a27d95e12e3cc2bcfb30c6583d4c919633453c9c857a92be86e86ea9e1f2ab8c30c32bc2bd692cea282bd4b16b1265e89f99232c61ca5986b29c62ce55c6597b0b49c6504a9847a3acf87a81ec8f08f514e306f0b4966cd8aeaa6758ae97944c32c5a4eb1695e51d0a99d6514fb5fc1d6618ab06eace2ae59d690f515a3b5790a99ba509b61d6798688759693cc6e8a9aba758a9a8a30454d6936c36d6b1bc2d2374e31da3125945758511111d3d5691411452bab39ba6d8719f64383748ead21a35a57d2e25041ea5a4db05ad9b2b67a9c63ed450e30a13ac54cf305ca22604fb0eb182bcabaa3a9e0875cc1b6438ae9d629e1b643861cb9aba75b7e798a78799d6d386fceb60c3ccab071b3e133166b482f5692c4ad95d3aca0859a3aa3a7e638282106a289939497061a9e6d86186ea8e19a28a5c8375451652a6a79ea30cdb31c658604af1b630c15e5957715d53ccd3cd1f)))))
(br 189
(br 113
(k 7 11 0x29e33aaeaee59c25c52aae87887ad60eb19a514bf05f9d62f2a798e0eb282639262f23ec399692947c95b53c53d8b0f70bf66c28ccd1961422babc8419f6639d65dc9f09f29e31c5f95ea38a38ad8a0a7e6680f52b56953c53d5b2ae4fc4fcaf31c33451caf3dcf3)
(br 114
(k 7 9 0x1490a0aee65829e3ecbf4bceb09eac60b2966979d6126a7858ccd14953cab3dc62c524fb1412922ee3ad570cb29d0f30c3344984b8a09ee28e514ae982598ab15d19a2945e8c58c097a29259859a3e166b39ba5f97d5f56953c33a9caba514515652821851a556c9718529d4930cff)
(br 110
(k 8 16 0x5dd9b2cc5f9ee166638ae8bb95d3dc2ce574f751c28e53cc73ecab07b94f0b32bc19aa094f3ad4724c29e292b29693dc17aa08a798e06f504bf14526431ced3ac3acfb4bc5cc29c9314612e292a38a70c12927b8ae9a22ca574cd2cc514524adaba2ce9c87b95d14ea08b395d51c59c59cf714e2c68fa9e6584bca7ad22d2674c8a5eb3897ae256d451396242e2a2a9229256d5d0ca866956aea8219d51cad8b1a822c656d4929e2d2b3a3a27e0b3514a49922f449aca63899899b163165181bcaf08515eae837aca598668668e615b514b347c166a2ace5f9fe02cea2947304504ae99a7f83fd493dc3047594e598266a2ace182a79570a79ee1827faba2925749994115d4e4cd2bc1feb38af292282344604a2932598514ff0d13342bc528cd53d1f2fcf3)
(k 9 14 0xa798e2b629c61859cada8a5741ec5198e599fe28a83822653c8e9962fcf10524c32faa491d282659e210a47d450a399607d27d49574ff0a49fe27c529ee18e57431c973ec3dc51c9f9453fc5d4c73d452453828abba3e17d2d25749714e09756d493fc524f72cc22656d7505997956c5c5490f559c56c9faaea2856ad229e30459aba638ae949047d692b6ae92519aa785257d33a27e56ccd514bf3ccd116f21e29258c5dd5d28a504ff2ae1fea784f56313d19d5055b14131c30d570a153d2f18315d2846759315d2cd4702fd3f14f3dcf331e15b25c674bc96f55c55ca78ce8cb56cc714f3dd2f09713e29d7715d1734fc34e61c970bf41c2cc4998e2ee65ab61862f25d54127212e61d4558c2fc4b8a494ea79fe0a09252fc20cc756c5e54f0bd1623064f85f9e6aea8e6685955b1071075dc55d2f4f44bd4f16518666c4f98f0c718756c31c5715d41c53cf73fc56c5f55729e97a9225e53cab8c3879a7e2c69795712f53cc75147f96627c8e96623abcad232c578b48cd2fc5e43ed695c45e56f0bf55c614b494553c3665dcb306593e31d9316f60c2fcf357547324eb))))
(br 142
(k 7 15 0x17f1f4ab3dc798cf0b59ee7d9651654fc9e87da9e5042cea7833d4b27a7d82bc659fea084fcc13cd69031d493ccba8f5344177504ff27e2de0b33dca7a961ee5e4a7ac656c3fd5d1734fc5755733cf106e96f524b183754955c9f863a9616755c50461a960dd3dd4f5a4296b493d30452ca79413c45042f54b5d459433d570bd4fc61549574db)
(br 122
(k 6 10 0xff1ee3ccce93d1da2a614b5a4ff1e618e658599392ca2a653d693dcdd06d1da2945993d1ba9798e2d6294f738c41cc29651492fa3b5751250c297d2f54f2a6b4829cf71da19f3dd5329e9c855d694f4db)
(br 137
(k 7 12 0x33c39aba85d4c72ee679c62ca20ea49b619e36d8514b0b2ad653d392826e8b59492ae0db33c374c753c838a49a278b5e62cbb9ca374b18ad8c3a925983754b59c395793fd5d11110f604ab941067a82ba9da18157456c978c7aae718ab9b617a2b617f41c7faba38d812ae7687f89794e25e524cf06db0e2de538aeaee87862cc319636d573953d)
(k 9 15 0x13918e7695d10f25e718594c299e19e5ac5dce357421ea5afa21e47ced14b3ec23e76a0e618dd14112e31c505070a12ba7b9672ae6d81e25a4db07b94a2e4b3969395850db5941b663cb5aca718638fb19e728294bd38c79ad24e4594704e333c344f35a432ca48c796333cf10e54e5bd17725e56c678a48b49c678830db539a2b6a49cac08788de9ca31e6143e9e55a4db5f43cc63c52a7234aa482953902f4f728252ad26558518131eb29ba072b02be8615a5504ed0be99e05dd1138ccf30ca98579113cc33c614c33b431c18e5f8614c119e799721f46159516927e33c910e30b93ccaf36d5d53c2923e8ae9492345046894f16b2b6362c28de97d5d416b2b6deafa68a9217d524a09960cea9665830d630b36554915e2b65ac5256f2ee10f5256316314ea593f33d5d3c420ea493d1822c6654608a48cb23e78aba2ba5c8618ae96553c9e853ccf5249f97a6d85751f09eab62e6a089ca9e2c629e8faba679da16752cad859c688c796553d4b14f4fc595810fb4f4ca863a82b486155b17d196a7853d8158c56cc5963595390c721e3861b632c63b062ce304f30a4afe59cc5ac6de84f56513f67428cc38c7525950a318e43cb38b36055d3742f414a5f9461666085f85992e2ac539a21ee29cbb15d09e9727b8b483e9bac38ae8dd1bd5f4a736c5a429d6b16629e2cd770b494e5dd7317324c52cbb8aea922baa087ba9eb199e1ba2c66dace14f18558cb282f4b556cb492e17d2ba5e98114147d7716f15d11f53cb2b0a5a4302beaee5383f93d59cc3394ff))))))
(br 77
(br 196
(k 9 17 0xcb0cf1d2838d519621e6788398ebf874b0e21ebb95725e15d5251f30c54c619493ec5acf70a5067ad61ba979ee12e3c4c30979ee33cc70f719e19719eb598e2ee57825ce50ed1815acc730cfb0d10c133c33ced0f73743b4374af574f353c34441cc70f130c54cbb88f25e658f33d40c0afa728af25c2ba1ca678b314b2a65d85f4cb30d7743c0e55accf31cab83b4cf1e2978618a996b31c678ab9533042926a9e2838688cf3cd1307bad629229e7b8a79826e87d95d061982839d20a799e7b9e22ae1e26785ac499aa344294c799e2d463caf4fc2d66a9ee79a3a0789ee2ec638dd5ac5d45ad7b30e6042ecb2a7e728728dd06e8619cabbad22d22e6bb9ee1bac3a961ee5c45accf149272639790cb5dc3026e98527eb286b43c461b1a186be88f98e728cb0d2afa688f318b1f66ead2a785a8458bb0f125c5e4c133c1e2679d21492d25d49092e2ec609a21d23047a8d131c31c59460a726e865cbe92e069d7d30cc192e2ca5f49e97ec389c93d5dc2f453ca51322964885e93d2e43b46eb2a2921329e99d604c73955b11f0305a55dc0612f49720e29e608a5af227a598a79814fcc73a42f474862d4b2f23b4c11e619722c524b30c31664fcbd05997a4a89f9827899e19d19611ea491f3c4638a4af214b60cf71412924fcb31491ee304889e66884e8af09d31c60860b026e835eb5b0e15b69cc3a9e14b5fcc38292ca98131ccbab634a2f2d78d2ad2a7b7e18331d3f11f17abb8bb8518bf15b2cc6384cb2a29e618678c72454917f0cf5dccb8b598e8885885997ab28bf97730e3758143c0b15e5bd5f4e5574ff)
(br 121
(k 8 14 0x458bb9573ac514769fe4b84bc972d47896613a3c4bf14e17e25c2d2ae92527a0ff1752928f92e2b27b9665a84b89e95d2fcf134447c7b8af0ab9a25f85f9d66086898612f2ae51cbf15d1427b82ba4b8c15151f14f2ae5dc2cca79572b218217e59abaa395e6a84b8a715e09718115ea39fe29c2ccc09ee608408609663dcbf3742ee5055b2ca2eeae8a3ab22b61663742cd5b1f2a3859a7e18725caba3e5f85654708b1baab88f9af5dcaf0bf1572d65657f25e47c55cac95e34a5e54f3dccd)
(k 9 15 0x16319353c7b87b95e6591f15b41c7d89f91f0dd31d7f37ea294f2fc3791f2ee7b90f0bfb7e3dd075acab09716b0a295b27d770a75fd0718e20eab84b8a118ea798619a0c119a7695615e2b25f85acab12664d7f18b2f2a782ba6e8d15fc564bf2ccf70ae9ca17e7b84f94f31cfb0cb02bcc764c7b09f2f20732fd5b1795a4aeb060af60cc992675a8e12e51cab85786592e878a71472ae5f84b9860830831ec334a79267598e1ba1ba668639d63445946cd570a2b5eb1850a9e47ccb1411a22c65accd2ccf70429ee192759f697814260996196638a488399629e524c304ba92649e20a3966097302a39456ccc92e624c51c4b8a3996c1851cb331ceb0771450adaca9c85a89c9821da275456945241828eab25941722ca5eb4a28e5997956d8131c15627cc716214f31c9c9472f431ca294730453cbb85eb0e61aba2b6564514ac8a795b30ac0827549574c70c38c7575470a4a8a594ae8af0b528a5989997e30c97324e91650ad50456cc38c394f25c4457730c5dc63861aca47cb5141186186b29721395dc30d5b27e14930c971d62ccbd0d3ab62b6504c729e282a397e28e11153ca29862b64fd6530451ca094909714931c61ab64fcbb9a27282b6bea8a0b2ad62d6a78b2ab6a28b29cad28a783248551451c598c328215ea294f25d69030a60ad23954729e2d61ca3ed6919133aad8b595b30c56d775145156560430aa398b0df9412fc619774cca782822c46193a10a7db2a186c58618c9605490a48bbb0274830d493ec5dd9d5145dca0842a922d252581149514b357451453d692ca57539374ff)))
(br 97
(k 8 14 0x1d61dc2fc1d4b39f64b878ac65783facaa0832d4156c56ccea8a1ca3354f5dc644c38304dd1da2ca72a8a1ca3225a5395641ba3fa9eb38a489c8c108b514dd1d227229ec083698b5945e95d2ca5859d0c1ac62ccdd524e524a0b21f41f4dd029ab62b2609666692e7f82fceb55c1a252424c3a9ca2bc282bb99a18153ceb3fcab94e2d660c334b794e0dd2927f97756c28ab58ed2b2998b5aae1ba30629cf12ba1aab78ed2d69e8bf8acade167514529773747482cc25d6732ced4e5070eb27a2d65dcb1a8218931628462cff30e3396b53c3354913d59c0e35dd3d55c594ae8bb939266ac87f8cb53c1823c53d55c594c2a924b8ac96b41d0f)
(br 113
(k 6 10 0xa796b0a79571b32bcf309f5dcf70cb0de3945ca8a15b514cd0cd5747597e0eb3dc3aceb2b2126ad97e5dccd09353c9f0bcad23025c4bf2ae33ab386a8bf564ae95ea390f)
(k 9 17 0x2ee4f85255d3fc3fc6744299a728514ff19a6087a8c59632ee66851d2f2bc3445a4c128a2822ca57485182669fe6e8b094128a23eae8514a398218119a3baba19a51c102aea925143351f25c538524ff0c1574305453dcdd0aeaee1e253860860aba2c228eae99a149574f13fc2e6a293d28e28aa49ee6882ee4b99a3d4899aa060a8a524a09570b099aa795d06055d304ca94115d53d470f719a51cb337453cab8ae941322157514aeae233ab4a8e2ae51c51d4f1bc51ca78a3af2c79aa579e60b29692ce57545172798a38f333455d131f619a51c266ad9fe3ece51d21fe11f3fd5d0ff3347d83059d2d248430489aba0c1514ae99a799a20c13cc15ea3859860ace79a8a15d1a22ccf315d51c8399a44c6042ba525810d2272a285194a728b495d18152467545274578a29811395745a4c0a8e23ea798228a52431a5588f94628e59aba1412ad65334ff374bf0b316229451499051d5d17e1327b96624cc105297e518ab94e0c0aba2ba7f94f304af14112f53cae939121193166b4a8e5e8a38284a33fc574929e60632e61252f48892e2fc25ca395924cff0ff16528a4b8bf4bc3fc28a7f94725c5f9e65985cca39265dc3fc7b29c0f325cff56cb30bf4fc594ada5e53cab844449966a38f50b30b341cb907b94720e599421fe5393e669d62665bc2b266a1e29c43c9995e2b27b8564f753c53d1f19f1ee0f51fc67c9f2ac326b3a9e28a8f8a797e1ba3dcaf0508b317e4f9d6a38306a395e27c51c335630b194f24c37450ae62ca59b667b9130eb075ab6a089eac655ca4a1e978604ac8acb4a0b33ad6951c374a78ed19d1baaea8a23a1d2578cd504059b5e674eb5dc3acada0e59c7a8b384c9072cced0ae95e74a721450caaba584c099a6ea9230230aa08aea722baa78a09475a453cae85593961559107524f13fccb)))))))))))))
(vacT 141)))))
(vacT 275))),
(pb 1
(up (k 0 0 0x0))
(brp 274
(brp 275
(vacF 275)
(brp 276
(vacF 276)
(brp 277
(vacF 277)
(brp 278
(vacF 278)
(brp 120
(up (br 174
(br 206
(br 102
(br 98
(k 8 15 0x21e9d95f61cbf83ad3b60c244d08679021a92b63cda148d7708595f5fc5dd970eb60d590ed09d22c41c4588d27c3e822cab19e116598f2126234bb8838ff1a64f841ced2fc41c7f863a7e558cd855aee67867a164084f88399e19617e799da50831c7f9570b347cf314627e4ed073445d0c31872ee7f97b0ff27c0b327d3f15627c598af4ec8d14254c99a0e29641cab9461de4fc8d9871772bd390a10f220430caf32c4914b276091ae2685773022463acd0b0e4389c8498ff4edd107584695e9f93929620e9d96609f5dc5dcff0ff1de9d88127415ebb9814dd2509f08b33c33cef10719e3fc7787fa6620e47cb310711f59c8b2343ac778ea23e272778599fe58847c838919de3fc6907f8d22085d0a593f27c51274116778b11d63cc67a6e23e3bc7f93b344c1)
(br 182
(k 9 14 0x9f8b4b026643022e6cca7e54c61cc0a761d360da1175505f16b42a62ee336bfab3008b5a8227eb8860df560459cbb8b4a7e11f2ea7d5971672eec1a82d0b7a16b15f18d55c3cd974eda12a619b4ed5927e0d5afe9fae230e68569042c5d28428469162342304796041ee8d8d5505c50778f728448c779222be6083fd770c341c578c90f72848913f2465885fc5fd5f2ced5841da52be21e1e69fa16c18839a127eb9891885b06c38a08d5afe42caf9875dc6717b3422b2b798319b0abb36779735dc31cbba7e2ee55d5f1410f35258774c19248cb10ef28441c929229d9664991f57d8361c2cd7722441cd097a30424a878f72ae2fe61d3f28417644877942116598f22e84fcd519219211241cb31745e85ec89304284284d517b304791232c45509fafe2fe83841d83276c383ad8720eaf8c3aae2762fe9f8deab2246d9aee13f60cbd9776847d26c5fc57d491a51da3fca4aee54ca286aa82678ab8658f318213633d073b42ae49b420c3a0e9d89d9e62922f460971342ab8bf99e54c386ab9251e69fa4630e33c9f84fd772928d8f313b494ff235d1)
(br 70
(k 8 16 0x166408ed0f727e47db302bd7765c166cb9eeb58c327683a765dc2750732c718275073ac5049da3e2ee6784e4a73fca719630c698cf1c62768385e9d620e24641da9282bb90e0cb3fc3fc5057774c4d89fad63ac2ee7f9073026796619e1d67fa6eaf8838d51874ec41c6aaee2465acd3182d28a28c0a760bd1829d8a2865aee618bb99eb586a44dca49aa41cb5aee2ee41c92a760d495b1f450aee9ca461962d66086593b17a2bd0713f494ff3bc19ed08d08f324c4cc8793723e28a778af1774fc67ad61395dc9fa468585dc8118351443c8f8a497741ced1250459da838d09e69d84ed2515b55c8d833cf723e79b661aa4942cd0711f19e798aba6e1e666cc1a922ee4ed3948c59c7b88d9830f35dc5dd4526e1e66853b11b504b30cb0cb15e839de24a32ca73fc5c45046bd457a4bb9a15ad7b)
(k 9 17 0xb332c2250703d91292865857cb31922f69b9360a141c658bb9aa324ef1f457c4ecd317b1a66a85ecac891aee144d53bc2d2348a111220455c1f4cb15e28a724e823ebb85e9eecb8cbb0220e3047f9236c5772b27a461cbbb4223648c60b02af86785798614527644a7214e224d51773420fac097a302684a11770a15d42857f304ef13b1a12f4bf8cc9b104097ad0aee11f5dc9d9122e63cccc9420d0a0e1e62e92208b174a1604224c09773050b13b08f91220e9d9bd182d88b597735ac08a29773024eda15ec13f23611e2fcd50d4799250354e491057a72354891812844fc7b8af24a24a5085792528c26d1b1e626833c8f15f17b5dc9b0872724946a8adaee7786c4d50d51ec354a31592ee9ca1609f942859e63ebf21c85dc7d11228415e4fd9b0af30eb58a4b065c4ac97741c14944d07183196ac9775d434cac8a0aee8d85dcd32167987795b27e14230c4ec9d2ee2f43aa6e6089f88795729212320e5dc350f71f5b11775a53b1775042d23e90b1a6898b587a56b1f46c5832eea287653731a5ccbbab26ab4a2762ea6596b05099623d570ff19e608758ff4e431c65863853aee758cf41c4ec7b8c193b41c8f8cf0bd18e20e658ab90f10f44cdb13920e678838c13ad5f0cf1372f633d070ac93e33c919d63dc79aee4d8448c097b3dc4e46786aa9254d071810589e6bb97b47cd3041c2e86927417f48cd51832fe33ca9a0e50854d974e45d4bf982ac832c5793a29c274bd09d3044e4b13fc24a55c60861a0ebd8285075cc30492b029d858852c9293948c7f96b32c26e918588c332cab96b0774e48f08917a29c1ab23cc32844dccf089142174d08ff27d070c72f617a2c4cb1a610e1f44dc7913a224c33546a4ad84793a2b650861a6e60aee7789993f1771574cc2ee508894fcd50d54ec17abb883a763d855d3b32c5dc56467a0e9c84cc9f8af2845dcb13cc27499899942224c142c55))))
(br 117
(br 98
(k 8 21 0x2ee2ee306bf8a34946089f93b41c0cf4fc7d11a798c39832ee54d1b1530b699ec482da5499ebb839c8111a54c9bb025fcc19490f34ec46d892ee27e5fc4588f1827395220e0e741c811d246c798c10a9a0e27e8d8739e654936de8bb8bb9810bd27624c799351a5bd0e75649d0f31572ee6793b28c30234873ab2508ba17f4944ec92aae2ee32e9da0e15739c67982296798a495746d7b07489da4a46cc904ecbf324f30ef09341cd317f17f1ec478f31732fe57c5fd3f2f6838698c155ce71cc3fc4ed071075bc52c9a941064a0e9d91b43c2928d8a0a0eaf854c9a8cca76c08d08c15b44ecf30a15655732c18633d250c70cf55c9b9e6918678685772f20695dd8919b312b78bb96f60c5dd7f6f411a614bf8d228466cd08d0aee408d08d0aee3eb523665dc9a8de9da60c0fa23476aee55da11074ec910bf8ba0ea32e5fcc18a32f4910c197a5fc8156539)
(k 9 18 0x1821525f8cb1591225086786645153932c3fc679e619674832cff46c3bcd32c42ae7393705519ed489a9071fe39c5dcab99e21c3fd3709aa0e4fc9b8ff2cc690e8aae4fc508b35b44d47f8cf514c123410f2344d96d0a72a439d7b2ee7f9571de65855c8133c2a47798e0b6aea57ccb0cf55c32cf348c5d45cd392ae9a9623e8296578a99360ba598c085daa615e9d86390730ec189db4213e9f9321862da4d465b360c32bc65b06342af8ab8cb1e69d8778838ee4ed532a455c55ce92c47d3241e6588e90f336c1424ecdb1071b63bd570ab9a67398210f0993fc264e72c4ac815273aae2b22be59a0e3fcc132c0bf22d8126a3023a53b1972ae0c34eca98a9162778c093657c605351f434ccb82c8e93bc41d35564c92746acbf81f4ac99e36ca327e146698ab8549571575b443d3517f2de55cef0a93a24d49c94157d750bb9de699962ae1ac31c2da67aae50835834855284a7166608d48afab24fc65c5fd370cf5ddbd19b1595dcc4aae74813a6486489a9d23e93e15332432597059992af9353122e93913b5ec2f64585bc8b6ac1f454881177285750ac9426099610e39c61830abe08ebb9a6838538af98612630c698c941c6d8879972bea98a9aae32e292ab99e1a62be4f8cf0ed15f5650f5dc0d35dc5cd5f33cc18db4fc0c35255f2da302c19590cb5dcff46cbd))
(br 137
(k 9 15 0x1391a12726d836cb32fc2bcc106253948c748d50ac850ad65e8c530448d77166638608d78d9b3eb386cd7b5fc23cbfb0e29627299aee2fe266748bf8d0aea65abe1e634257ca296d15f2feac89997e09f564564bf5dcc104e996354564c117e4e56906093e2e2bf86097eadaae7384e8469a22ae32ca916209b1526dab61cec28394cb17e39d77026cdb3a43a46d91e272ab8a30c2abe36cbba3630a4ec2f55f1595dccb25c0932b28d97532c2be6581bce7314639d219612662a7213617a142658d557c549b659814e2ccd506a996508659a22c55f2f60bd27665ada3149ca46878738688c565c9b865aeeada36b7977132236478f49bd5fc3a462af628c7983957b4e4970468b10cb2744ccc53a45196b0af27a30ea4a363cc5dc32d7b4e4b302bcd118a6593948c52c548c50cb352af8a58a59ce6057b2b25b44e5331832d6a2937079ade9d9827f8a0857cbd2daab8c52660fa2f21026297a748ba89d2ae11a608ab9332a44e4c3827d3b1592765793355c7145a5a143cc539c39cac8a08bbab25e84e8bd0af23417ebd986b58ccabe17a919a611a1664881748d2a45ac4690b2be37a548fa051b423e842c7d2446283e85a47d1d4a907d2642648d5042cc87aa631a2bcab8918b361d3b1a116b342b68d3514d10738cb15ea0848a7a51418aa9983055342c48bfa1623634287abe49842d6f2fe1573159707d132b695f1772fe4cc9b17333669ab20c521657dd307334c285bd0c717abd842cc708d34cbd95e19931c1bcaf2ea11a69996b582765d93e13e2bc32d3d43c4dc9e98e34d2335507)
(br 127
(k 9 17 0x9a9826585495911b244d111f0b105d2ee54a36166749393940bba3628ccf20e3cc9296630c3a43a446d1f33c0aa3a5812da2eea29965887997910ea58bd94b1a49a93b32c6a44dcbba960f72ce4dd4b604cf04da7eb6833d072d6a298211b19607ad48d220ea2846c4c859996348598ba494a91693524cc9d8b5a8a6083054523616616f32cbb0b33053b1ce342b984b85d5256d05d98727e8384ec5d24a264b31e646c913448d0599691792bc811222461367991614530ca91771ee5ccbd94621e27a8d93f1ee312a49662ee9b99e1963cc928e931cb111b2d232c7987999e13e20e619d219e5899211a1ee548548488a92ccf307b952bf854aea16d65cc39670c492232c33c43ccb2a57746c2d63ccb30cb56c9f82ccf348c990c393f2642cc910bb2364fc9f0ef0ef4fc4fc8d26a558779352bc46c525330af4fc66cbb96b5149d8cb2a5073447d0658ef3240fa87857cb33a4b10a91925d8bf05899661852cb487b8fe28c2be9cab22969a93b32cc111b3943bc32c929860fa548ac93f09b2cea593b30456d3536c9d0bba9621e5fc2cd7b08b2ea52ccb3a44fc6583dccb2cd6b1771ee5d433d4b1d251827e4dc695ac468e93041b627e6791e2be28d5909a95f6a457d591220e96f47d5fc26ab782750f57c1f57b32d3909d8cf5ec5649e9495bc60c59a7e1a2998c941c296cd861b02196bb8b11770a5b0e5dc9b62457d971772be468af867b125482be67a92bd8de8b4a7e36c4fd335b51b2f404fb462cd3f2f68388f2fe2ee2d24b89f9691694ed07091236468235075ac46d7f11b27e31cf30d5846ad29fa4a6889f93b30452ccb05fc9d9668794114146c31c60a961d318e3b8b788d3065ddbd08d27d3f3a4196878afa364d423687a8226e3cc6251b52c4941751b0f348d3f33cc5)
(br 157
(k 9 15 0x2a8811231391d22a8c11c43a41ee68a0e2697a09a3a83b8658f35a41d24097a0f42f4a331418258837a304d0a6a7398a1de24c2ccf30ef17732c8f8f32da919aa246718599230f34fc8f9a646858859a4243cbd8a36f4693421960de20e5dce90d58fe92b7a1d232423499684551810c5495690c91aa314b4ab20d24493a1a232c9f8719771e624a4e479a460cb1e65dcd51a283b7a17a1d2648739571463ccc51a2d087483dc87aee2c49190732c3a4929924485ec8395732c519252722c424cbb9aab48fa1772fc6285f9e624abdb2e87a0e1669f95717b166799691aa7385f8d50f34944fc79a0e15eab827e59b7a739a238c1de6a8a31d217e799b608f1e6b48bb9de48c598d08ef4fc3bcbf04b9e628c6aa3e6992217747c1cebb8bba3ebd80d534c973cd8726e0af1aabda0e18256cbb877a160a332d070bf15e798bb82bcf341cad8d339c2bd2355c24625c83996196648599ce3444e4ab98736d0f18919730eb68799895ac56c6fd6b36668c919976045ac91aee30e5dc5dd6b5cc41c73b069f8ab8f30bb09360cb98f317728c5acab9771562d65dcbb0af2eebda462e660d5935419b55d692ee60cb99961895acc19ab12328cdb0cb9872d660891aee2d69f9a67b9362ae15e17eab95f39c34cbb89baf638656c284bd982ab9de0af1aa3257b0d0967744b6b1213ec086895f61c32c9195ee1877ab615e5f86894613e3bc578bf5ed5741c5dc1cc2bcd10d161c57ccb1920c9246c398d1875acbb9aa32e30ec1af6838312cc85fb0e839770c55a5570cb9ce36d3943cc3)
(br 97
(k 9 16 0x1821226a833ced0ed39c1e98a07798a2694220e43caf87644d10f09b92e31d3515431cef5d452c1a42aa0e60883a361de2de15e11ebaa1e9c96b0d555c3545255737a9aaea4cc0d457a7232e4d48b12327269a0e20e33d1b24434c2d64e5a143c27269a0e4c97a2ae1de6a8cd98316f22c3453521657d070a10b79de5e99e39a0d497a9a8a10508bd6a4ef6f5770cf20e4dc57d971395bc2f5350b7a0e55cef68455c41d3716f29655cef1333427398a08b2f5691f457c57ccb26a4e442c9c8f34dc26e919393bc284c113939c4e41164cc5534a778aba161ce9a87782c97a69859d393150727443c8387156957c1776f50f08d10b1965e97b0af3146483881c5d1234c155d35043d9b1e661d771aa1969185488d06fd6b30e5bdbd2f4648489aa83a9220e59c5dce71a946c7d465cc1b7a2d6bb86dad21aa2be59cbd97ad0a1ea0ada15213443c5dc32d0f5ac33c60aae1267382bd411870c12bc69ad683855c739a22c42d6839829a91a19e2d687887aee2ee738748244d52bc354b59a128454cb5861d6b2bcbb9a28382bc3558741d571f545)
(k 9 16 0x2162ae548990508c1122378c39166a8ba1821ce5985988f9826984499e18227e7996b34468441cc12844d4b12342d6608b31ca2845889a0a9a3e4fcd513f3a49c87b9e655c56432d6b41c362d69d12b2bb89f8bb9e65acabb423e8272588679821261163bd6b166166509aa4684493f20e1aa3048d0c11347513534217b33c839a11a13cd6b1a10b33cd83063ad6b489a9a11aa5ac2a4f35dc7d01c5231826a8102678659162d27398a244688c90cf3044c89a20e688c51166a845a7218a748c1048cd12443148b1a434c3549f0c726acd8598d31c6bb8e20d50d548c31539244204e70f40d50f47126439c9189a5e84c84c9d20551de878598afa1e3889089113f1c44f8ea13f34d6735436c778859665086a83cc838deb398a4e810774499344508c196d10b734d513713760465d3f13f1ca28d831574d4604afa7a29655c90aee216a29396842422162fe919226a8b3891a1e6489189fa1650864a6a1c64d4c197a1aa2365eada18341c7997f1ce35267873ace62b7a0c90e24e46aafe16d6f5775a47d564af)))))))
(br 98
(br 102
(k 8 12 0x1e4348d0b0217f2eeab8b8ab632e14ebfb02171342ab9812fea798230e342be8bb97366437a50afe9c89c90714b0a118768433d7d4e57317d47c1e58111f13f41c1d6508b114f33d1b2d64e4c16a46a433c55cef284664b10b16056d0ff1de2dabf9876a4cc9a15cc60c52c48d6d0f3296bbae6578ff26e4f94b57c9329e558cf13e1de5885895ea38dead6c08a78cc96b2da2eed0ae628e1e624ccf0cf5ad8128430ecc82b6cc99ebb8a7b620eb51d8155c3ac779691730ef5dcc0b3213f3cc838ff1ded0a76928de87916b60549)
(br 172
(k 8 12 0xbf95e9f9e626634c9f97f41c1e6d9aae30215e3ace70ed0b513a738e727432ca115e4f8cf55c13e698d109f33ca9a362ae6049dad6608a49571575ecbc85e4838bd99ecd883b068d8b88e6af2714525995fc47c4fd7f23617a2ce348a12ac60b0a6a85e45f5772ce8d8b897d2cebf8d297d55c2a61b45ea36182bfb0a7485cd6f32e6ac3ad7f33ed48cb94f6957d1732f660da10679ab59c6a573060942bfb322ce4dc1debb96726e2ce67b562fe0da2f5b309d304e761539)
(br 182
(k 8 16 0x4d4a393f2cebf88d93f10741c8db5243c659670dea0e9d9fe23e4fca784fcb1a0e9db4227691883a6ac488d8a3a262366193b3546046f5491aa0cb604c11891aa9dad61d31d113b7352304da76d08d0ad619b6843acc14d5890d5342d2aae19e0af33ccb08395e4fd7f0b5a7e798c08c095e342d297918161d570711a11571b46f49193b41ca90548fa658b10f327e50b120d21b42e833cd11f433ca11628d8ab8ab8da11623e39c5d0c0aae9d95213b1a4a130411b6a4bc9693420d2276b4b125c427e20e9d97ac38fa1e461455d2327e509aae28738cc9a14d4624c0857b42a7832d470c39ce3a6b9a7e7f846867b025cc664c0aae1bd2f64889f966304e714718739ca13ac3bc839571fe1e62ccab9ce04faae738ef34c5197b0409ce324eb4ed25)
(br 72
(k 9 16 0x5fc1fec08698cf6251b0c0ace5fd070bf8b3124389393cc39c7f85fce714733d81181142a7834d674ed250235bd62429ed497368453d7f29211a13b27cbd94f685813a46a429ed4a4a4e41ce4eda91cd1236a5d917f1fe2363cd492ce2929db7a0e73ac67867afa24a91a9ec48d8ad22f63527492512526a3a4bea9e2361d2bf8b19ab6246acd1a4a26a5f5976f5811a41d65cc71296524ff29e678d31734e434c739634e57746c58d89302678679395fc33d6b18955c8f0c311a1a22cc3fd3f12334c75b1227653d3908b2fa59c15e22c8da9e59d891892367f8a7a72679e60b533c58c7fae6302ab869a7608b6047f88f2760f6a784fd3b2fe19e4fd4f3cce74944ec7f87f8bf98930273a7e2263fc6192e0c35cc30d492fe758a4857ac62f67f85ecabb4215ebea9e2f6c086196667847cc096230c678c493939c21ea49810cf1ce5991ac29d2d9839c83a7224aab91b2d623e65c54c9db5229e3ac9da4a55c23cb38d34e4524618d31d68db120d362434d2528c4ec166a493b2ae23e4fc839a63ad8914f13f1b36bcb3a4a73859c899ce53d393cd8711329e21e2fc7389b95730c5fcab87391f23655da128ea7b661471a155c73a2612e2926a52328ea7b0e332123625bd34a52421e41d236a4b4a766a82e67593b17f20e73a721733cc1473fcb199e8d981614ed)
(br 62
(k 9 15 0x55c9db122ee9c88d9575cc1c432d8913b3a467b021e67449c8604cf46d4f0d10cf1d68d83cd3f0cf1468d8e214f1d65ccbd2769c8bd9c50e715b3aca7a724089c8f2d489d9b10e6b02ab89c9577144ecd5b12bc8205f1302928495a90bf8c3b4230e3a57d312d4be224a34949125604510c49391a4bc8a7907272157624624bca722c653cd5734bd1a10d56249ca761e61c431c618bf9d67488391b5e43accf6045e430c39ceb6052510f20e2ec518678349ce2c639cbd14f60439c28d0f4ecc305a8a33a43a433d1b2f453cb993b494ff0cf0e905199e8d97a28e53d8127627214f1a52539ceb6a46d0678eb714f2ad22ee4ddbf2fa59c56d075e42ee1d27fab6d488d8839aac3831d4f0c333c3521e6bcb622ee51ce9067b9ac49d614f30c33caf495810c08e96243a451d811aabf8bca72494e706254b3fd1f0bca0e1de41c59c61c57af273a725ac3a5814ec0a7a3e1469db125f465cbfa7211f624beb621e65f468d6b605cd17d0cf624bf9530eb1fe53dab0ff47c5aca7b020a9b128799f2f6146758bd8eb14657a76d48d21776c44fc758cf236c4833cf35ac5f421ebeb125ace9525bd)
(br 52
(k 9 15 0x27dad1570a7afe312929fe0cf53d7d2d6e68838c129e3a227632c59c6bd351af5f4c1a9ef8a4ae28609c535a2fa3fdcd794a48af91b2d632ed88d8ba2c28e698518553c5c4c4ac62fe2fac49253fc1854e4929d618961492a9e3125a4bf9853fce7048c7fb12a7a3e36208d3a461d1b1e6c4a920e6b2e6bcb3b126947357d2929d83a465d1b1bb5ad490ad8ff6243fd7f2d6e6866dd1615816f41133a4608ff0e753c6aafe26a2e69fa4a2e6b582fe748a7a4aa594927620e59ca7a72be87991b0e219746cb597f3a44cca78a7a7e4ecb59822fa38aa793516b4fc9da4ac08a98ad94616656cc30932924d432d7f3ac4d45f4eb53c296758929ce7f853d35276276b5873a260e74d4eb0eb10e2925389da0e59d2339c7496b18227e838f31961492bccf0cf28cff2341d630239d7d23e4ec3ad350c111f33cff1b427636a46588738a49d61493ad7713553c26a738879aa9d942c483122ce9c9ce89889a46366a7852d1329e4e57d0c31ce4e433c739022fe4fcaf92648ceb1135ac3ac6094f3b41d2408798e923461ca30f31d24e89994f304ff615a9)
(k 9 13 0x7987999e304918c38878ef0c3b425f4e74e4b583cdab07718257b1221ea9a7619e0e2648e70e706d53c9d9621e41c49d09c97f39c679426183889d0715cc504bb90213914ebb88393a5e88d8cb1395ccb113911b33cb99420bba0e4092518220e4e4a139ca489285eb1220e32ca11073cc58a7675813a509ce0c75cc4e8a12f42822fea393b41ca78102a7a7241cbf9ced583ad0710743c63aa68988d9633a53f41c658f32367f8c48e6aae9d83cd890af1863fd250ed46dab03fc619621e44e9d211351c3a4ff24a24a618ed39d7f0c318256cde889b0a186a7883a76a98c28c289da4a304d35a449452c52d1b27e7f83b4c31420da2a460936a785e95e6788d8cbaae37a296608609bd1a346d476c4186bf9573a40da2a6186bf9d20da8d96217f304c48658e23a49d13f1473a46f56b235a92fa3fcf31d246c46de90e918218279a9e2ae6585fce93622fe65d892d6deb9a15e1827f8839861fe4ed6902e95275a4a0c141c5dc3acc146cb58a59473a58510581)))))))
(br 116
(br 194
(k 8 13 0x6c4d48155a931250a3a162162348da113189474509496cc9102646d1a4a48a1564292388c08a117323e21626d810c3284551b44896a139312698578349fe3acac82aa3a6581d65088a1962661de7f899a26604e70db2968f8d260839d131a943c83a266a487966ac8d591f6243bc838b32bc690ab23a53ca12926a8d986a5dd11d15e2ab026493a14f1545ac5ac196c49b13fcc11a4352624a10ff14273a3a1622d5490d98c157c32d77057ccb5fc57db151c1de60ad6685812341b446851c738c144c57c7191318651d4f10728e75819b53c6b20eaf8ef14929651d7b604550f8b8a1c557cde96b6c4be9d91532be1feb583fca7abe5adc52fad487f826da96ace6832cff235891a40ef1aa4d8c32a62ea3bce71752feafb663022ee57c9b1de60ab23d22bea594114b6c4d486ac8f9b63fd892ea5ac3fca3a361b11cca788f86db56c498115f27d3f474bd)
(br 146
(k 7 11 0x14f0be8d27385f47f9ce684b99221892453b1771fe17b2eea797314f274468d25ccff32c2d4bf95e2d54f1821333fd7703ea9e2d4c339c664be9894eda907f98e30c53c9d8ff2c41561fe2a93a6086983acef304678659fe15e2cda12358106a49d5d435a50af21623526aae21aac699906593ac08b5979302182c699923427ed593b6251d)
(br 158
(k 6 10 0x2b21f4b9b4231ad4a7234a285991bd6043028394717330269a361a518d5dd591cd60466c4fb021d6bd8c15645657715b1829db42ab8de83fdab28ad49592e210f6f46b57b0c342d811a96957f)
(br 230
(k 9 13 0x1bd21634c3fcdeb12312d48ac8eb19e41d8d26a5dd8931a60cb985e8eb14733d79065c43d7f6f5891896a46905eb42312deb02d99792041a4b10bd3128e858b022441d632cbd2740aa4e99227e1d66585e99e508fe13a2842c48d5c41972fe3487790b2f49d0bd2c46a4624d48d24685e8bf9811a4b585eab24d4a13042f460864860a161de1debf97a2342c4d317f4d473067aae1864c9d6bcaae77860830cef5dc2c45e8c13ad7f060aae6985ea6a6588e89d97f30265b1217e3ac55ccf19219e23a605571894fcbd06993a1fe469823124fc5dc779825085fa360c128415e9fa164d57f53c192838eb0af18624483a165a89a17753cfa8a7b4232e2c66793f1ce2fe838be8ff2d66cd776f59b20e559776645e5832e25f45dc3696b20ec08fab122726244cccbad660c27e3ad8326630d7f6f40c741d732f25dca7b42778be8be857a1e2d6b1957312678cb82d5815fc36d894fc4cc33d570af4fda10d517a27664a0e8585e85e8c941c28458cc497a6782854f2e6d08eb4d47d)
(k 9 17 0x6c4276515b11c5604d6af229241c5e55708e9de42c9aafecc83fc916240af2eea7836c5544c4fd3b09d11a2f4ff0e711a27e5ea3a2458930235623e6998146c1fe8f88391f57c6ad0b0c323e77846b024d57f6a436211a609ad38a32ede95979427455cbd47409d2c4c68d21aa5086248d0c9274508bc83fd770696f5892f4325710a391ac0bca0d22c40db625e5274624bd0ff234c16a4624234ac8c49220ff2345fcc4b7ac0bcaa48ca2365d4d885f4d2a722e2ab97535a19b2e2d79bd0bd5ddb165c37a5eb423ea6f415f6eccb9b336eee9bd68433c83b8ac08774e2b02cc86ac5093b6f4fcb121bd312684ac945285fd1672f253c7391f276c493913b5acbaab62767586a8c941c16ac4a7e2f22c6c4b7a142d08ba8bcb564ec5dc9fae63ae4e45c426d7346c33cb8ad61a17b4b8aeacb89f9771594fc469fe1de7593b6cc9ab3205ea9ed589fa3e4ed890678eb6ccdeb020895dc2f49d8cf302de88f867ae64ecc0b421595cc9da0e19242c53d894fcab1812d6a288d96b07faea6ec5e4ba97b4e48d9621aa4e8c91f12d40e25a8b160465c75852c9fb86c48e1b0218926d0f13914f296c4af65eab70ab5213b37a3be6cdab6244d4deafa1a92f4c481ab52c8d2f5bd5e42feaf935312cc8cc8fab627145c4a397711a625a9605e51bd1995e42fecc8bcb6236268cdeb022be5dcc19990ef2bebfb5a5f5e506196a37a17f2f2de9fe36c5fd7d795895247d)))))
(br 143
(br 182
(k 8 12 0x5e91d324474bd5ac5fcf37141a64ca361da264264bd55c29e2c47999e15e6d85e9a607fabe504bd23a65b1233423a2ee51cff2f4768d08a4aee54c3cc8597720e9f8d0a8266aea1a60cf2350709f9b6b589faea15e8d827c9b11d2f5570ff3b43cc2469fad646c63413e50b3238ac0aae0a1162abaea6698235268455ca1031cc4a7e5094147418e4da9e13f474cc9a1312488a78b113f29e5e94513f1828e82aed08c4a3a9f94928a508d092328a4695e21e34a634cc9895ad3b18731a087aee60d3f0ef51ca0aea17761cc6aae0d49dea38cc9a908969549282bf8332ac9a12fe9f8c3a8e112a48a4b525056b334d5)
(k 9 15 0x2f213f1e66085789aa0e4cafe32e664c6aae20e0cb19e468c13cd890ff0394ff1a24db1234c66a362ea6c432edeb12362362b59c508d3546923a28458b12312608608cd5d5a92f21071e65788d86796220e5e8f33fc8e846d8911d55c83b621592bc9d8c4b52334c10aca96236d4932f28ca2f6d897b33cf699619e32dc55ac0d12657f3628384ed6b1871776657f3426a86aa3623a1de9f95315f51c9aaea1a2236a5854c519963cc6aa7619ea7852cd5475890bf91b2643fc345076245f4de9e6f2852d7514f28a3cce2aae276838a38ff46c474a79452766a8a78bd6257905dd996c42f432c5e9b61e633e5da0e3ccff10719648c5195e688c70a59fe67b122c656575066959664d55247d041cff0d25e8a094b0da4ecd11421963ccb107d27653c9123a2ae2164fc1f4a91a67989d8ff6243fd070a5b128d8ba27e2f2838a28b8a3a2f256d77177335570ff19a8d89dad609b4749a95913f334a2afe6085dc73b425fc5fd8d17f083afa348bfb1211b2bcbf857b122ab5212316a2698911b53c910db19234c34c4d604a28638ad9792fe276c499616b2367f8af28a688fa3121a6305572d68e9322b22349d8c398d3326691d0a110b17f38a6c49b5e4cc8b590b6847d0a795e37a5ac36c26d2353c7d07d47589355cd0db57c778ba9a64e8af96a0d4b6659cd52f46090b0afa965fc60c42d7f4fca385fcaf98952ccb0c71ee3056b06da7e34c6a9e68e82beba96b4758113f28e28e0ef35469a7eacaee2d632c354a593f2bd630799770609e6c495ea78bd832cb5067a965eaea5ac8386d84699e8d82365ea9252d8916314660c2be61d7b51cc13fd85))
(br 179
(k 9 17 0x41c41ccb1f4169494cb17541ccd0c30a1334c10c3302648ab8679ce58867851d7532c304d0aae14144c91a0e30e5dccd8bb9c68d97a19a1392848399e08798615e679420a12bce73543943ccc499e2e618544ce70f34ecd52cc0af33cf313255ce30c0b5a6a46c59b07d6846853d13d5ac2d64ec9313b6847fb123426b5251a9356474b98b5b02c299614119951c8d8d0a4ad58d0a76342b58718d11aa71c30e73a7e1fea0b121895a46098760466c17a3059b685575b48d0718e74e43fc266479ce928c08c31828d88dbca5a5814942f5851543fcc093b6242eaa5a462365d4c48a3981614c127a21eb699613b48cb991341c43c8385799e20e43d8d08d98621e658659c61fe608839aa17343ccf5dc5cc30483b02638e20bb344668cf21e2361a28386898219943c8d94b32cff068a0e14b6c4bf98932c30c65a72354e71c646abe20e2727395704e95e2f42bce756413939d132e6bb9630a390744d8105ad4744d6d0659ce0f339c6795ea78b596d514304355892723cc39c57a4a9d823c799ce2fc6784e49e97a8398623633c13e51d252ee5ac679ee0af302b6a0e669a613f5fcc493b060b366644eda12fa063ada6ab12ab89e9570b6aae6aad615743c12e6199e2aed889db125fcba9960cd1424ed3f14529e2da4f4c70cf4fd5718902d53f5fc5f5890b555d1d226739e60b50b9ad66aa8a2ae9d89d99a83a1618d5644eda10d0b8a5d44ec83b121ab6f5391c54f5a917531a4f4ac89db12685fd13d7642764e48397f6a4ab9b1302f2819e305c56042ea60d972fa19760589336d898d3429286259b18118148cc4b8a6f4714c4865ad65d479b5230611ac48e1b0228415e839752f5a15b535)
(br 215
(br 80
(k 9 18 0x3021eebf88eb0a6586388e8eb3bcaf867952a595326a30a5dd4932c524524cb335750cf19a1d95d45e5a132d570614a3aea4d4cb0cb5ac32ccc9a155c990a48759495dc3ad810f74eca78aba3a65b1214f4d40fa758aba264ec5d58123a312c295209b624b119a79854d0728e1867188e95f29e29ec499e28e25c7b8a3abe6d8af99a8d82be6250715f19e8dbca15929e2eec09d61b611a67a3a39d850db19e1b6ab93b0c4b02514739521d64eca29de29e9ab9a17f3bcaf99a2b25c433d453029e98230a30439c16b22c7d27a6157b09196b5ecaf23455c8395f39a11d2bc458c1122c4822455da15eca48638abaf2525891bd7347d0b597f56453d896145ac2f6d099955d3d26c060ab2e68e6a3a4eca48ca13b15922cc318e3346acd093b2bc2f29d9cd5dc8e8fa31215e475591495dd8517f514ef3543343a2d09992f2ab8a38db2f6624778bb85fcef234af99ac0832c6d8cf604605bd1ab302e89713423354f0684ef3343bd9907d5e436d894ec6041aabc9de5ec39d5f1ad5c43558947525)
(br 89
(k 9 16 0x26a5ac1355fc990d88d31c44fc9a97f265cd1828385fd5f10729269a365d44fc4fd8111352444c39c604ff6a4bb8799075248ebca21e9db12268af87b9755fc798658ada76c489a95f2669a9873025ed7f07fafec4a0e17a6045cd5f46c17f6c535083b024ed8918946dcd1071b15ec5ed7514b20e2968dabe20ec4af213b09da0e5e9362e64ec7391a6a8c09bd1c51963cc8d9b15ec46c46d132ee16b5dccb2762d661c67a0ec48c49aa312afa923e8df8d32f657c3b433caf8659a65e86590f275752fe1ee11a5ccbba0e14732d815ac41d890c90992d40ed57c710e334cbd0d319e2bea585eaee2757507fa92c4a3616a2f64c975046a92c49e61b618151ca599634c4cc9f9ce608ac8898348da1471c4bd113235a9173474879aac2843cd51353cc5fc5ecd541c32ec08878f75ed1b4f426a738739fe58c34cbd873b128e8a38a59375ec39c9fabe162c4851cff4d58113d14b6ccbd8b18ff4d57315f4ed25)
(br 71
(k 9 19 0x1890d141c4ccc1093116754d51475d434c578ff1d6475250c1a4a1591ee2f23dcff52c0fa7f95919aa388d892b1a1b61352d454a4ac48c4b0624ac2a9e515ab32c31210734c3527fb1257d1b1895fc362c29a95d5ab2f438a4c8cb8e2af2d88de8f0af22bee8aea20ef281ee2ee2d47590f52ccb5d457d070d30c10cf5dc83abe8d8a3ad6c288e9e503dd1b7954f62451c83887867a9e4dc5fd3f62428e6989fb12d98c29b12fe624ef7341de3e89109f962468778cd30430451ccb030d7f3bccd2741b63ac5793a0ff1d66591a5485489a9962964fd5f2d5250c124a17f494b5a6a65d3d6040beb623547197557c2f4715813bc7d0c09322f256cd99de31a264bfb4a19e29e8d90765c3bcac869aee6a8ac97728a9a81d4669a63bc9a97d305cd14510f56444d811c69e8778bb8ada6a75866d811815f4bba9e17934caf8605793bc605994752504dd8122630e67cc097d53c305e50cf475cd625570bb9632bebc86946adc51f4ad99730e605a12ee35634d79734605690bcb3265cc3bb21de2f2329823025e589199302625e555c2a49a8d33cc1763aee6ab6b5841d571aa9e8c38b597d34260c34d8165c684d4860b029a95f1973bc15e7b9372b6c48ab9d5157605794953b0bb9812d6d886687d5d4734d99a55fc33c34c77aea5fd850d33cc246bb85482a47d34433cb13cc48cc0aae6158906797a36211ac49a203eb623899217a5f4d30c91a233d751b1335070d8b2e1a93fc3fd811d620e89b12312698c4aea2ea6243acb56151b0839372ee57c69a26312a78ccab21a63bc44db330ec286ad894eca28cd35549)
(k 9 17 0x3047151d11d1a61a532e5146cd8134c2f44c8c13bd571b12b2604a2a0ee68c0860aae2657f04d5d42ea5e9490c10cba362bebbb623a2bab02c289d8aba3ac4832ceb06493a8e88ea7607798633c8d0afa961c54ed570a951ccb05aa765fb02928bf96b2ea26415629615648d772bc9d9de077ae62ee31d4917927e9d95633c18e4c9772bc22c5793e7785fdb13125d535055a9237a34945276549860d21772f41ecaf1262e69d9de0d2af97683853d492ae14b5255f46c189524a93ccd10c493b3dc4ec2bcbfa9219a4ecbd3bc123624f71deab83dd2333c5fc2fe6db7e28ad488b2765d4e7048cf72bc758e70be8cd55ccf3cc3cc0e2624cf43c5cca49fe19e2f46886799a7ba360fe15e3ac3ad81276648e70a9aea6686a5590af2928985e9493342ec1a4b495e2ad3b28a6aa0e4d866866a769284986797a2bc09355c9d8e71ed250a915e13b2c52526415e9a833caf1ce549e6718d886ab322e62fa5ed6b0711368d8b98b9a6a5257514729e795811992f657c715353022e2265e534abfb520ad9fed59812760ff2768387fb2e55cbba922922928d95753d891bd1bd6c42ac6242ad072fe5e9818546a8c08c0aae46cbf98971432ea595715757ca98c0a8ebaaf237a30237eabb421520b5a2613abba92292a78a7b024edbd10f152ab8a785bcbbba2abb42c48f69c53622d6bb8bfb122b260443d3b10f5dcb894541c189604ccbea28ad0aae7786f4d0b6229ec4a6ae684d55b2ae2e69d89d95b6042c46a5351356046048d0b111ac4a9e169604de9521470b14ed815e52532c7d))))
(br 188
(k 9 20 0x1530f34dc8394f27229e1de2ea7f94f2fe6254b2726589c9851a93fc7b8ef17733c3cac4ab69c8fa0faba83e86247d54d070d54741c4baab25b4bd1d5515ab11307fb52352bba9617a1852f457aee1f53909baeaac85ea3a1c541d455cc0f70bb9631ee658919aa3e97a515390a386250f5dcaf99619743c7b9a204d8fa5e9aa1eeb6a0e0588d51827b8aa1f4b6a4a9d83bc638779a633cb10928c12c45799215f32cb505893a2b25a97e0af264468ac96a688d08d198933e342bb8c4a76342ac8fa312f285a53b1b3624784e28c169465da15b43ac679692b68e97a058982a2925755570564a5aea494a28bb9454e5730899332bea989b875aee9c8ac95f52c19e3e86d8635595fc919aa2ee25c7ba36a783e83e97f2da6a8bda0ea2b5634234a226cc82f5d16847d03559934aa386654734a60ada0d5182765a5187685451d92ee624ada3aab8b781ee6a8fa838d18305c5634624609592dad283eb3218614665b42ab83286f4cb1233547d1b69c86a91d4953b28401f4c1bc2ba88d5b5a535a6f4c28695757642eeb68c29b3564a29aa28a11b66cd18bba8afa8bbb7a615b11bd1623545e8d685dc91b626add10d2afe1e6c3865b3e2363cc83b2e18741cbeaeede8fac4a921ee09a734d68a38bd5b57f0d0ada342e6aae19b3528396903957b684c399955c68479855dcd41cc2865d575b4c11a10cf30430e51cc1614b6a36e283e8684648cf65c2a64c8c13bc2f4d313b5ec65cbd8d351c3055f41c684d185dda132ee695f197346f2aae07f90732c878f729ecb85a54730abd8c2852c61547305e557d1b6c4336c28c2b6642c51d971470cb9a132c60a96af8a39572a657d6d5d41773ad4b1572ee57d3b06091a182bf8578c133c33c3fd5f2d54749581)
(br 89
(k 9 16 0x5dc32e9eade57c2ee23ab78ff27ec28c2b9a0c2aee9ca7a5e832cff56c57cba839e8da8e658a3a4a1fec4ada1856c451cb7aea2eec482356f1ee312c394726e32e9f9e6076b0a61d7536230ec4a0e2f616d5d4beb2e1bd65d8530e18765c336588f35bcafb128d844c44d856a413ac29995645d4cd28a5b4d55243fc8787f96f1974fcbb89fb62798878f33541aad48cb9630d4a8ac3977734ba8bb959615070ff2da43c66d6f16d4fc6343b58557d1b1591595dca28859352be5dc9e8fa21e4fdcd1596153909aaee0eb3429fada11a57c9e9fe26e4fd1d4957306c57341c60851caf27e79883b1239a9c9254ec4d452cf728e16a2344e9ce1825089b8609ee2169fb0252424439c48d3f0689fe7b91a26e3fc48d3f0ff3dc7d0e72758909d01a97a4f47689d65c6247d0665a932e3e82859931a9e842cbd6146a5896ac6253b4e41826149db2e27a0c16ad854e45b49f86089f97ad58b88c16a43453b292182c2b121413022f50f2fa0eb27e7398928426460b52604d49352dacd8d4abe336df8a2afa625ab16d1b1604cd1895257f41c31227ad5b2e09e952c08a3af61076ad5f5fc2a45ed811a657c57c65dab2f427e5eb12c2866d8114127ec4ada312a4a362fa60cbd9810e726ec4851d8107393b5dd990e727e4ed895b4604b689a96d075ada57c9ab02cd8bd98163416a689816257f495e5)
(k 9 13 0x16d0cf0cf4dc5dcef1ee9c851ccf2be19e7ba36226838b795b32e1895dcf7075a4a2da1debab0a2de8da8e17744ca2a0e2daaf99627e27eba93733cbb8f31754fcd514541c19e3ad6d46c3ac5b4cd23a928cc8cc9851972be5dda15643bceb28a9cae62ea9e96d2f6182bb848d6d7858d2fa060b9ac6848d8d5b57110b2265645d4608a399a42c3bc859aa6956d6644f465d4519a2ee30ecb8acae6e68cb833c6090b5ed9b1731cd24a28ebab36bb84886aa8a28a66b1ab6b4223a19eb6b12ab8b68cc8d48ccada6a8234f73042da6ab123069f93d5ac31a664be99a68465cbe860b1a182cc9961c6c48c6860b3218248d89355570d518973460d5b1a9332b9a723320619827799a1de6a84fd9936c5ec75b1292a7635255c55c7b81f4cf3cd890cb0d29a93125e87799ab6aea2ea624116ac99e335070838cd95f33d8905ea1e5bc5b53f5d51b0c39de6245dc625235b45b5753545d4c48ba9073ac236c4a9e29e6a8b591b1563b55961549)))))))))
(br 190
(br 171
(br 180
(k 8 14 0x4edc10c559c36a7aa862760e55dccd3024759d15b362cf8d8aeea58b1a7a5b46759f3d4839861e666ada58c177674f56c5431c11773d53b34433a9e93d704cea3a28e41cf50c15b430cb69a28385b4d13cc19a689821b559cb54ec33e7a9631990c17056d16d5dd43062b6a9cb0e15b604605132b258c50c50dc15dc66cce8f719d6943cccd3120a5334c15b53309787aa7a4759d19f65d6b13328679462b124747aa36236698e511b304064b36c098a3d5870cfb62695b1197704e28e2ab23685eb1a0c5344704684cda86695b1334335390b1b02c4b6a0529a2608d09c11b9345895b54f0ceb8a13931a528c179434ae2ada13a7aaf20fa2742741a635e54b2e38262b02a78a199958c187705814ec31c4a8b10951a2332345430638fa5496a392ba89d3d4186af8674c11626982c5af33a5e4ef4742044f8c9066dc11f4a91a2102588a50a50e70cbb72704c33146d5b525)
(br 96
(k 9 14 0x7b9ca4d44e98d2e2069142394ed24a5ad9d1253a44ed674f46d4e0ae2c08a19330d799e246395a55dc695af6d54f15f29e3157f13359c31466d4326620e8597767450ce2977072b2e5dc42ca393b67cceb4abcab20ed66419ecb8ad10b2ee2b5b513367559199272296b898a6686954f0495811b461d990cc9524a8bb98d34a68a7a5d453d714743342a4784e097a382688e0828e5297af0af2382b8b4a1813723685e46d19a315a513206199e694a50f3334a16656d17131a61daf35629e5fcadb3630e35ea7b2e1436c4d10eab0ed095a19e14308592a678859cad7a9e18636677935286bf861dc110b142d0ab6e68d88216d098161c42c39c61a86d895a1c12b56b0c31a266b3a095604728c3b821322a472889ad630c76b423453d01b4d1684dc9c11a1382b8ada14a39c6d86d8dae08369a6286688619433943cc3a8d099f32e6182e936284a92b465cd085a85795a29d0b34a4a8569da3823456d0d895a3459d5e545)
(br 82
(k 9 20 0x42c7788593b27c38cbf13b0ef4bcc309b29e3a4a584d97e21652c3a48589f24a4da1e4d428d1f36c4bc52497a162166d92531c4bc19a5f89747c4bca798e798674ba93933423c5ecb597916b644a7861a86778f739428c26cf704f9460aa2bc53ce530c28d433bc3dc6391f3ccd10a92be42c77aea514618a905195e728b112f1a25a8779762ea5b4675392f44948598e3e8978618a294f2b50b23649442d3923c4bc578ef1ee46ca10d11eea18af9d271aee1b610b2bccd17627213e394ad0cd97a11e6192536c14e5699a1b6688c543c27c36c7190b2b49293931c2ec2b4cd14326a6886698e7ba462ea18642d870c33b414677837837a92514c68a29754d4c30548c52da5f9e62da312146cc885aea1542b4af5242da79a8a639a23a5070a3a4a0f623c4c8e918e61866c618e21864c9751d218e8e92532421e648bd1860c9494ef12531cdb0c31d24949c98a33a30eba99a1393143349b0a2992314a91de979d633a15e5b5890a299d1ca58cc68e2292c4af228a1c43d5892c6b58a483459d51575163091af227cc33a45e5391452922f22c6a18ac98a9c8a29435d4ed028a578fa18a8d8a2ac6748695812dac482bd631ca9ca9e0da4d4ba8b1975604c6939494cf)
(br 208
(k 8 14 0x3949a9cd36a27a3959d2e23762740ed4e4c358c8984ea9e0eb4f58124409117a3ea8603e97abb8c3a76ce8ad076b326285e9426684e9350b595b4f5a519a5d4b89ea1810e6b02c48cd8142f4122285251a226456b321869082b52116b664cd7b42b6e0b4ab68718568d139c43cc30e73b45e4768d13cc27c739ea19613263936568859920cb0c93cc9b3b41e6bb8e73442b46885693e66842cef1ce61ab61a2362674578799a23e85d4b18fa254c91211ca668769426780a32645782ead798630ece9523e9a228432c618cb96d2866885ed770c33cc858930c339c28cd134cad0b894266a0e07d32430ccd3ad45)
(br 54
(k 8 15 0xe08698a298644c8eaf22361d2bc93d6d444c564c31c63cd7f1630cd1593cdb330216330c3a4569a6a2b22312b68b18618509d2a287493d47453d591392f2618e9514a791d061a72ac96d5dc18a9c99a67858cc31c144c74925113186226276c48f69324959934ab687483449b32e30ccd95a1d229e29eb18e52b5915140f6b0e66c65ccd9a6e0b02694c4a3a382644276cc9c15b4cd56c19e1da66839c58936698d1514335590cd4ec19150c4fada4ec31abc851a66ac93916308f126698c89a208f34d875143323153909f5b4cd30c5b46889e9a60d3345451393351341c2767b431492b32694898cd5b4b88cb862b6a664c8a7216d4d5810e90c753d5948c187664c4ada2da8e83a53d6044cc4ccb6932236a7ab21a55b46689e8b6b0ec0b822b212aea9995e45b571125030cc5162265995b5350ed1b12f2c38b69792864c89aac63a4264749a6a282f5632f239a565994e4eb)
(k 9 17 0x1591073822dacc9772465685b5c526415adaaea332928cca725e42daf692528a694495750ad2ea4944bcc31255b599665af3225e45d4929456e4d29b538228a5e5b15dc5d4b69771c16c450d393345e4b69b51997051d25c24af289cab25b45d4d89a5382a2892a3a3625d428ad89ea495af1b12726687a8cca4a3355b33c23a4a87695228a4e4ba91d2c41ea548afaf2292515c108d99e475432d46686bd751b150cbc9392f47149c925314eb1791a55b4054aea56868b0e618569a6a28515c534a2d6ba9251451ce5682b5456c4f517517a1a25243c95a2849c99a8386a1c16649c8665393142f4728cdaea33c34cb19753ac2eacf89cb3abb8cb8daa9e1dabc876b3ad2ab236a674ba8cf9b133206a2b462a7266c1a19b1b737ec899d0cd664bca72f28c4841cad2eecc84cab24d461ccc89d1252d53d0c56c42fe5adaf2b2ba9ea0b569416a7585a99e9ea3a186216b19750769ca5ec15abc9a61caad82b476aeeba85ed9158c38233ebcaeec392e0b51528e8e50a13347699e0b5474768cd3ac3345a8d10811b11c46447b873b0ee0830cbc9a658ca91c1344ad0ad3b507515d9))))))
(br 162
(br 156
(k 7 14 0x2e64a8c10b5095304a1035334768578e51691ca73997322dc8a51352c45097933a678674af1420e6aee5a9691627398e0b14849a8e532c4846442259d0e430e90942668fa1633b439d872e65bcb49672d69e859c5dc83a863aabc99d1c4ad)
(br 181
(k 8 19 0x5d50719743ca7863a8e29e1962a50f0cb19e2f663a0e302302639823483350734c1d9674692e67b8292799ee3fc6589919e698c70cf2bcdb8db8a18d333c19ea4ade7b8688d34cc52587067a926757b2c68385ccbb1460c12acd33bc524b98668ad2da33ccb1634ed0f5dc30e7f837a5d57b5dc1165d5490cd3d4bd89a996b7868b0e0ad1cc4497b19a698bb97f58d07068a0e34c26a34d0733d671970ce9a22d4548ad41c5b4c10c0adab3a1e1676045dd491eaa79861961466782a4b1a0e20e89af620e0af5ec7b96333c7f8e350c41cc3841d87182638529ee77a5e17b5dc5dcb18b198e9785dace1a60e933c60828ccf5dd6f2c6a78638e915e2eea48c098218e33cbb853ace65a1e0579862a4d319a1495bc2d431d671a6bd96333d0742c304605690c3b82bb9731776751d)
(br 151
(k 7 17 0x14b34452d790ef61c0fae087b8c15e54f07596961c182a78a798629ec3af652d712e62e61a32a5910325873acbf92e2bc5d875b1e61c2a4c31a2304e70553dc17328ccf0d12ec66a0ea18a193d0d16a43d57969433cbb8d19912e661883af20ad64468d731b1182bc98e53c15a71b0e85ac619e1863ac41ccf30e3dd431435a56f0cf20e0d141caf0cf1ce5d887887af20ad5e56329e18ec3a1630ecb88594f5ed67)
(k 9 16 0xef53c60963068b3a2ce2ce8588597732e4d42a4619ded18fa2ce2ee6748f93168cad0638779863e8ad3a447ced30eba8564f72ea2b68f9471351ee34c5797519d47d6f069af20d339d3359c47cb3949024cff0689a68fab60cd34c9aace1a25b5696758729e0e095a26685ace4d4a7b621364d454afe7985b4ad04cd77177344bc99756c15a335331351c12b4d159dab1772f22ce689ee04a87995e69ace5dc186b3ade1a62ee39c85824c449a66195a1762b4d10619de34c858d13355b61c2f22f233d0b6ccd2815a698ee674d3352645ab19e10b1ee7bcd33026cd872b5c10b50da9aace15a4cc2ce704ad34c77ae60ad34a698cda6a16230c58ccf42d6f0d9aceb4b621352c63447d061b3a26a42c66ade35a2a468ac6d1834cc31521a63bcd12b40ad34d6710b2ee39c68ab6c386457b3b5750d116226456839cce9a25c4c11330d161cb695215b4ccd98acb465ccef0b399e36268a6a58d7f41c4c430eb1afe12e6785a95e23a33cc10a597b564b49de10b1f458d8f15a4b8af29612e67b1e305631d62ee698254c161ce70b199e7a828cc78e761cef53c53ccb868865ac6bb8bbace7f834cbdaee29667832c519feb18a583a4cf0ed2f2bbac6738bbb0e3825b4cead28f82ce689ce4c416acd8e75a45882b4d30f309915a5d4e73444eca50b13357719e304f7030c7b99e17933caf0cf15e2ecd10579ce1cec78cf8950d12bcbdaee69ace04cce71866995a3043dc999a2ac8266c79a614a2c4608619520e22ccb51da678739690c328c3d45798f18639ccf3456341d43))))
(br 165
(br 154
(k 6 8 0x2ee59d433a4cc87ab62352c6afe6246a4d18989a3674c3aea1d62ee352af9fe186b1a72065986b184e875b1ea78a7b023d525)
(k 9 17 0x1256a45dd1d0509a92442a432cceabe8eb321634948db020cc96a9291b3d40c36c59d29e14abc8b3979068abe3159d1a68d8b39771fece99e32d7719d4bc33c659ce2ea8633a314675813cc5dc1a27a9961fe6c4c091d11f53d2f06894f5dc65ca70d10ff50cd19ee37e53c65ace8d88e9e6c4834d670e08da628a792f181274628d218a236674bd2944bcce99a19d3347381a4bd295430c289523cce8b3474c10bb8d3068aeea197f6c5750628fa18aa78e0a3a59c4759d11d054a3aa784eaee65854836b82c0875860a3a73826cf72be679892543dcb11de2942c49d14f3243bc7b952344f5495690bf853cc10c118abc99d4bc53c6285aa5ec4ad215f59c32c32d5f0ef32ebf84d85695215239cc31de97b4625ec3aea2de5e4c394f1874bc19eb48bbaea7f8568ba9872d46656339c7ba8698846d6f0e72ee748c48624a918a978e91de5d42eec4897b3a1d2bf8699e65d4c70f361c6f4ba87f8baa62604758c34bc799cead8989770568cb4c438d771316052f098979664e9236afa9223e3b430d31075abe3b59d03bd7515f15f5fce768c63579179674e91e62be2be5e57746c1ea18617a678679967f87f95ebb8cda3e1bd5e4ef0bcafe53cf70a799e332988bd97531a665772d273a8617f3cc29ebba8628e0e933a67aee8d8de8f32867398aac85e5bd15f05559cde8768d5af26f5773fc37ab3a261ee2ce3945e873862b1eb4b7a2954f0e714a0cf0cf1fe658e717aa1853ce734c39cc56f563039c63d891ab5dc3959d3fca7abe5cc29e2f253ccf624698c50d997f3151359c3fc34cf70e91a6314a19ceb1b5228644c6a55f1671330bd6c461cd8abece8ad39abb8a1ac631ea78c52e66683ddab14f5dc0cf5dd4363cb98bb9851da53ce70999de57cbbb3a1de39cc556539))
(br 153
(k 9 17 0x2da30e12a8e89d5a461d810e08adb02342b38c78759c1604c55b4152c08609bd65ccd987314e70e718a59d8f0758e72d46889d3d56949418a928cb5fc0af9b67f9ea06d9fe694f55b40cb36d690bf16d36c7a8a13fd8f1691691693dcbbb825c58146c59c1f4b398f167334cb1630eb30a5a4911856a4729ce9ca9e2ce5dc614838b794f2be41cc316f66c3cd670cb0d359c3665e9a567430a6598a1a631573142bb8af8b30b361457cb9b3a2ee44d671ab2d2629ce9cab207ab0e779672ee2d21ea7b98f53c4c45645a4b19ea19675860a3a2c661d3157c1a658ccc9871caaf85a5af1caacaee16332c69832d77474304c316930e988b49d63954f39c63c3126d83d57730d5f0bd9825dce72c61825dd5904b9773d473ad216953c7382ccd15dcf73fc1ce3fc42c73ab20739feb197b5b58f0ff2c62b2c78e75dc30d6f0c31a633473ace1fe5bd6941d431712be14212539c65bda1432fec78569ea38adc8dc8f539c50cbd6f441c98b0238ad2ada0d318ae287386ace7474304ecaeea1ab22ee4756b0cb2ee5fc5dd431e60bf46c799430bb9963447384c57734d071c430228673a6207f97a368895b42f4a50b13342d665a3a60ad2a380cd41d872f61873fd7f199107605772da2362ee83adece866cff2ee43c32c668d341c7b8de931302e2ad632e1cead844cc0ab68380d13fd07302ad8989e6c38879430de9a234d071e6bb841dbd2eeb683dd1b11b60465a9ec48798334deab283883981624bf8c787faeea188da9e09d4c418e42d990ccb2e1e6c3b1218e3cd9b6f451cc3b021fe41d9f07a9963344e8669a63dc32ce55dd6b2b549)
(br 141
(k 9 17 0x758e3062b1e658e096719638262b0219e8f8898c3b3e5e4624669bd19f5d4cf3fc1a683a26b585bcbda263123527fb0ead841d7b30eb6832e61d5b30c1ee67ad6c084bc972de1d631267b023127b86058961d4f5242f283ab229e2b214f564cf31429e62ac62eeafa7230212f19ebd819e758ff2a5811a6ad9672c61a6ac83fc27d0f56ca4ada9e838647cb30cf2265883cceb1c56042f260ad2b6867af63f85258117b53c47c304c0b2eb48304b157c3cc33d7b0e0b8ac08bcad2b69520eb37ab687596d16d33d7b0eb19ec08bb9815642fc7585b4f333d6931433c5b4a79692c4ba84758719e19ebd85e8f568c61d1f12519e47d7527c5e4ba85797547d771770ab3d56b34d470cf2b20bdab267867aeea3858abe18f16d16d2d265aee6786d9eaa78336a795936c6997719e8f83429c98d57c346bdab258c186a78628b118234547196b4819f66cc4ad26d8b19662c653ccf3dc372d082f45785a996688dc8c136d691622d22d2c4b1ab381a22f4f72cc5e468850b1e2be12ec78a32f40fa5599d19d5646756d47c2d4acae6678688b797a29e2d2b79ea61819eb18acaea5ec58cafade5e86183f99ecc8bd9752a416a1365e99e2ad6916903f9522d44499e2d2608c693268996bb9fe05099e17abbabe3d4a48c3ada0254d15dcf52dab48334c799e30d631a30c30a32d268aee5e55941d43)
(k 9 17 0x2de799690cf9633d4bc883883b0e20e0e76f48398762441ded58c344ce8e2b0eb4adaa185e5892f60ff20e3d58961c5bc35283b0e6059d16f30216f50d890b7b125ecc3a0e0d33d47056d30256abe0f361c7aaea1ee25e2dacc99d392705772b43d5750db18e3cc48cbb9462ee69b12c38705876042ea334698af41c48c83b0e3dc5d4c48e0b3abbaf6030cef6a4ff33e5dc5dd3b0ad3356f5ad4917507fa5e2f65d5775ac50cb5abe2ea614bcad2a3851d750cf50cce820ee2adebcab21fe2ee3ac16a74ac6d486996f19d2766685bcc313b41c739d617717767c335ab3acff030c758c16a55f1a31da34c19ab998f33c73a0e19633e608cd3dc59cbb98f3fd6350c0e532d6f1ee352bd8728693042f4cd1771ee528579631ee2c6738deb1e67839d632de758628c7af2b482cec785fd6339da90b3b1e2f259cb49cedeb0aa7877842cef0bd5dcceade0eb20e20ece986af8af9431432c6619fe3dc5dcaf8b539c1cabb873b0a1ce758f753c5dc173314b399d6642c6758b1b3e2c6644baaf62beb797a839daaca7219930261d072fe17761cc09314bc3348998126232e5dccf0cd1775bc2debba6219ebd8ba8f7604cb0b699a19e17b33d754c489a0e2ea2ea838b797b5dce95ac1d658c838e91990618c1664c3ac65a53124a2feb6abe9e82eeb7a925a4b1a761fe24a6758117505ed9d3345ad755dc30eba9fe18a89a925b41135bd6b2f261c4bd3d4c42d29797f31261cb5a76ad8ba9795640bd16232cff6a419941d5f2eeaca7217f5243047b963131131305691d2b589a9850dea763dcc397a19a578749671693145a57f39d3916d30239d2553d0f))))))
(br 182
(br 171
(br 186
(k 9 16 0xcd0cda9219b6044d5a138d9d14947c34a679b930217ad08bba7e47c304e7284b3863d9134a2620cb2f4eb57c7145a58f59c3cda10c8a865258912312352468b7212356468450d9957c57d8917f54c24667873a625a58f38c31ea49891b31c56ac7599954d0f5e474412351d496e4c0874d9b36a2d232ee88b4b726d5b31351cb525ab62417951dcb26aaf83a26e57b6449a8cf84c59b6d414a4d491ba2cea92356c48e5ad2bb84c8e79bb386ce8bdb4ae88bd9236e42f6dc9bb645d719d12374c38c66a6220ea19462ee2ce83887a46d596963d8707587ba4668433d310ed4fcbd13f6643b48985ea6229433cc35240ef50cc313f286768bb98136a3a61da8fb72a499a067a46a485dd9d4fc30d3138c3b5350dc99a2d2a19a207397a9f8618bcaa6262c7876aeea4833a61931099684bd0cf29430cc90c93b5350a2af268a1ed18e98988c8b3a5e5dd0675992f2eeb6a2f210b4fd917142464fc5e8c142c6a85091f5ddb90c716741c6e59d068a0e52891982322bbaa61b9322ce91f0ef21e47c9aab6182515a110f48c36c1966da1e1b5524cd19b38d3128c2846e4bca8a3d43cc3550f1c698838c7d21e2f4c30a51a230c30cbd14217a57ace13f48c7b8775995ecc08a397b17adc85edb93323ead2a9217a0d52f453a7ec899a67ad618f19d5dc5e5470659861b354c3059b33c4758f2ee3dc2b4e750d9905dd4331a14ac8ba26e40e768543674d119d02959d3ad91061852ba2648c1286cc9a14d525)
(br 162
(k 9 16 0x382382bb9cd3020a17447944d4a16842f6d0b826059b0a90a54020ed47ce9ba209a285c15c45e4d169470432ec68234ed685356e4c103824cb46c79710c38c32d6ad85ad5b61c9f9312b5c160454cc0971634d2831ec38c6ad6e09496e429e382b59712b428ecd991345a17b4142d28538578fa142618c968411ad298203c95a30418ec89a115a26c991792c5c11b45dcb887857968468591286322b39a217131ed2a926a8428a10bc8da4d4b88d13041f5a519b1aac88798b88d1304a50152719421cea1b1e51c3cc644d2b0e3443cced5c434a859a15ad3f047ce090a525a53721dac08d28c7b0ebc8a4b361da1da5ad9b1a2d084c8c31da5e468854b42c8a0e17972cc3858a7e1792a466b421797045e57126a609d60738d563d871353b4bc843d9b5ad317146e44c4bb99b30c56c988e0aee13229248579322c7b0e13568da109fa920c361d312f2152609a15ac3a244d9113f19161c7b94a5e4684c13459d)
(br 210
(k 9 15 0x71862a9e30cbc8548dc98a2f4525d116b604bcb661cb604bcb0e1ee4fc50db330e314d10a50bd154ed0c3b82344286368529a21872d6e08a19793447d1dae28c79071422b6285a11231432768393f714bd26430e48461c262c3b8266852a9213e16932d1d2a41f464ae21525c4739da3420f74ccc3b8247c77cd0af232274c6451f6cc6fccd8a53b4bd14f073a8ebc943143334d1714851790c91a2334334a541c5e4688a519b5ac61a4623a5dc838628d13cc3cc3cd773b4564994fc20edfad22d620e52838cd117717e6688397a3153f09f99a7ba66266133335491da988295710a557c29468aee1c619edfb1e0cf3b4538c31a266a861070bd26587159372bc8988bf107294ed12314a41d6b4ed9d179100a86e684fca18a13b4618a18c553dd138a3426e45c5797f44f97e2944f4a7a1e1de36d3b0a7334334c520128430ca3863a9eb88234992a5c113b08d284295430a90cd1143346d0c309f334a129c75c36af20a9214628a511a7685ac6d26599076b4228e8f8f0858d4f684dca8628e7147853b5e4ce82bebc98618f26453b0e1cb4025dcd0a76a785093b2f2b5b825e8bc99d0a399aa184684931458d0f344c105c4af0a72f26090a15e27c6091a14761c6756b2664885f99905dcc793e5d8af18208f2f23697e9d87788d43c99098b0e186ad8c10c308d0af1863eb4208a60ae25081f49108d0a71b94c4913344c4a15246445644ed231593229f8d2049a76c88970a1b229f8c8a46c3848d875e42ee5aca3b226e55b063c7d2b6a79332f2b484c8a168430c1863894e2f24c9825e813628cbd19d2864885193228e60b7e21e44c8d344d5)
(br 198
(br 154
(k 8 13 0x50c9891f1de2fc2869299e12533ca13047186d8a793328419d28cbf19e688bb0a131c5d06394a2bc345236854f19e344a51433ac5784ca626087596242833d6317609f09f494cb0d312533c9b0a519d30cd10cf284c107599630ca90929a632c608779325891a0852a450c4693b08d30c27c63a62608878e70c333ca13b46243ac98861a0e698838c494a7b834d070ce96741cd12bc1c126d3b10b2ce618678509b61cd30ccb0af344710688d326d8f10f3ac1dac78c7b3661d310ef0afa466d8eb0bd98653ccf294c1189087b72624c158cbd)
(k 9 17 0x164508264588ad19ae08ccace0eb342e09423688119d1255e4509072a433417e66b3a38c5dcd094220eb397a3421865ac508508c134230d25704342b5ace9e85090707bba25e4ce9b518f705775c41869e883b3a13d5a45a54f59c5a57934423e1b67b8e706698f4947682f4688a966d4f33c75b42579791823545886094a30c668afa4a1c6548d09b938a294d15a43ac624928c129433c75b4214a6184099a344675590d330ec78b88d13b57718f2ce19130c9999a19e768618cd345070608bd19a17a7694f0bd30ccf0cd08133c33ca917a578579a20bd30c3b4cd0cf345070cd1a27ba46a1830c929821b656b0e354494cd0a52a43344946a962b49a133a16b3bc53cdb1252a4c1704674494cd30e40834c6ab0e0a130443d87059674c30c78c13dc5788397e2d2304cd9de39d256642a41a6549ce768698c8af23826258708790761cb18d310f1ce21e3886694a6098630e382918704452f2b4a9e0db43c839da5e82f469873ac6b48bb94a3dc50cb498228659da10cb96763c3dd0f0f72bc23c7b98234d231231960bf244f70bb58c48c65823cc795a3544284894adc95e1823dc57ad6839a29d8c38a99da33a63cc48c38b597926630db308167476b321a633a99832cdb5ac714c4b0ee095a10a045266264b5b365a4c39520cd12334dc10919a6cc8db1b4c116319e10f6cc39c878a52c66086795e618ceaf233658d330919b9304ed0e761c61c625790ef5ac54d3311f3b4d32f531))
(br 102
(k 9 16 0x10ac88c7a4a33a32227e27eceaee18ac3a4a408315a137213f684c89c130e27ec787b98705d31e9fb72ce83cc9f18709f9e6ce925295c508506e50b5fcbb88d05288d4fd8f674c13444cc27e99b3a20ec380f753cc3b82c899d35429cc109f99d714608489472eed09a25e8a98579aa2a65dc3bcd52b441c9f83722e8ad27c36c63cf32ee31c4294ace842cc509f2a6b3943085674469826885ad490a393e5dc6d8778db5acad19d16b31e5c448d7728ec39aa0ef61cc1042b3a14a609a25383545ecc1060a0e2fc6ab0e9d8c3a861aaa4843891a92324b58bbb0e5c4304d1674c30851a21b6508c78eeb7e4f98f11a30c1e4a56e4fa95308d74460b3a23e3ea14a7d5b50c17459d0a3982f2c027687782c8c731464451c618cf3bc51c679ee18633d7750c26c48ca393e31e5c4d51430bb48c63ce35dd3f063d3f09b304529773dc7586196709f3144da0e1773d4cd8c931e77a7692b3229e644cd8cf891abe64446d9b2b45ac4ed9b49466c7159f3044cc1a46490a3366097a1b949467cd9b8a0d25e892982c78a384fd8f28e9286d8c924ab584953b30c4959d05388a608ed6641736fd3f0e0a4a24ad09c51826296713f675711f515f15f5acc38649bb66ce8b3aa4b02181336e097116b27ecc83e88112230c68b420c7b0eee841d3324613f4cc5ad871f45a4c396b322688c09dafa83b53f02fcf34fd3317b5ada167427ec089f8c095ac89691696744fc918ce8d15a58771521)
(br 66
(k 9 20 0x27cc11aa102588685330e714ec486d875a66c8863dc50c1684684e2863b82c4a9e322674715a15e4bd046cdb16332c678c91f4bc95237233a31e64863ca9645c1342928c4991189322e286e589342b38c89897046857906084f9914fc578c8b0e9d89da26ce9a20f88c382fedfabe5acb8bae276e5beace8df8e9acec4b6a1a23961a263cb589ab0ee9b122ee63c36d33113344b5b3ae082c5c11c1304204648409623059d77413b064b36a396b0c11a2bbb821c3785a17d42b4324a5182eea4a2d615f2e699b3a2c66fc3dc3056b265890ce9896fcb59a216b17f6fd9d3b43ea1d65ecc166cb59710f5182bba4a2d26757987434c6a8c903e95e2fc474a915ab5869831d8713f38cad063b0e6a850b465386581de31c7d09f9de33d1d2a4474af15a64856cad2fd250d509f98ee986a89f2625f84f99222641c2c4eb0ad4c4cb069a0e4fcf713119222658b229986fcb3a263427a85798f1071de5295b0af61c59cce97e9d9a2f6b323ba6d42d261e057046d5673ca37e37e0fa718a1336988f72f6192c8ad61313dcc499161c27e568c953c7d44c4bd19b324997047844cde568459c18e568cb192e0b72f688d93105e9a6b393f1ee1e766cd0ad653c0e331c69b82071b3e66dc12f466cc961c1d63eae2e2979061d312f4ed1331332f45ac5e85a5bb10b61cc719e1c6648fa0c92a4262b59872f4992f23364d4b89da26ad0b3a0ee99d38a9996b0cd9c57054f19b0eb4d491933029791352a6714ed30428e5e4b3852b22336ccbea7944ec9ab3a382dca4ac0832ce70c70cb3d4e30a51234ec4eda108e99231c50cbd4fc4ed6936c5e4704d09233227154f1da67850ded1ed794276b3b6a1a16d59d18913f0a32bd3b1eae08c48b3b663b4ce8b4af205d5a5870f5685c534521)
(k 9 15 0x33a2bd8f14a61db913b19d63c7958914ad086a89db3a3cac48c3b225e8c78d518f61c64525099b1e152315251675fc3bac7b0ece854b12e082923449115233a264c91f42666a8992c43542e9420b21de33c65848986688998c32c48d05d8af15230d250a9174c50c51a252b321a11f43143dc8d8d0a0e5e85494a3886785d14a0629312a4cb2f446c33cc52842463e962c482f4a93ea192cc841cbd4d45293216292b020cf66448c6186395a7a8a112330430cc5665251a11a1305c5015a59cf5142cca4a7159103498a19e285772621424f8c39ee568b10c30a533cc16646447d53c71162305c1191774da8a7891684bd1a10a5182e2859cf5664d10a10993d4b3bc2c481876ccb4b225e4d0b8a09910730cbd1a139a342da92229430ca1091136474619a64c8a12b42864d8d0aee2b4799a2276588c3899142ccb12908d08e8b46246e6853cc38618c148d9f70448c2ce30c7196b48d9f060b3663d4f1352e2d0b8a30e13127e4c91b6cd9117909194a24630c31ce31a6568d19b333658b821c553ce098a92b0230e53c928e28c89a219f1c4308d1162e0b120a5152e09c50d14946ab4219f342e291f1712b62764f58713f23628ec398f24ad9861d23123494142eeb2218f56d4f67c6249f8718a3b0e5689fa4a1c68d83152534da3704624704990c5494d0a6ac08d08d094f18130c26c79b2231e6895a16723ec88cd9b36045acd098f56c991671a2284628619331421ce344c51bf50c9b0cf47c798b1625210548b114262847cd318e23e3d4c92643d42ce7a9326888ea7e186988cdb7ed99710c88c35ad5b07aa7e3223dd312b69987a95b1d16ec4fc7ab820619ea69a0e186dc827cd31ce98b0e1916e4d12b43723d42ed3b262c389d8f556cd5063ace2ce1ea6388398656861cf535448c30d8131429430cb398a18a186548a51aa2b656b82dc8688a917114a5d8c515aa18738c798a33ca1495997b46d)))))))
(br 141
(br 163
(k 9 14 0x6692533c334c7a4a5e57b092ade758644854cccb1792bc2f6b5a3e187355490d69070c519a5e4eb0cd4fcc2b8a698b315b38cf2865a3e11662899ace3325c4cd7b41b43ac2a53f2b6e08b399a2b6cc867d5f5c4c2a4ac082f4b3065a9e14317aa7af66046057911f5acc10a796b5ec2fc599074cc3345acd328cd517b0c397a09f61cc172c504688bc982d08428598a974c6291f4fc23a27cbd2643149f8669a66ab8ad2892b0aa7ade1aab58b7a825e59f14f19b5ac608ed0af4958119f61c0bd3056f07aade928e29256045247fb0e758928669621a62fcad1253142b4c09872f42e261ccd1ea6a8cc9870b5b36c09829983acff0b11773366099e0a933ce30eb34c5ac695ad1435c4234d28ccb3661ca10c12f4cd0b314215e5e9aa0af354719ea1b366d495edbd0cf2ce3441ee2fd670ab2bcd516705eace2cec2a9e61c59d7918f344c11c6b482fc494cb0ed33ca90eb15e69867867867b3e3f865867b1e5242bcd328c0cb1f4b13ac2c5695e40febc96b0ff3b469ace19e41c322589d65dc32ced2d261d430d502f57b3fccf0a09fe658d30d330e6696947d75)
(k 9 19 0x355851910cb1d6302644cd63d07027c75b1e83ad217a3350f1810b4b1e0bd1826db367b81826d8cb3dd530e30cb3dd771790c497a508c52ee2ee669fea78b4830c879696acc787186d9fec084f8db32c61cbf53d5f18f21e1a55dc5fa9ead85bc7a875b1e2d265a0e196a78ff0d129e7bab20bca1edc8b5b360c35d45688f9aa3158518719743c6254f3ac63c3543556b7042f63556b47c1ee1a233dbd5ac34d7b1535bcafb3a19e1a254af283a92149714ad8af88f85cccb57d6f1ee23ea7b1a2be23ead94f31ac383545dc3fd1f674a4b4abd8d29a12f2315630ff33660c5e55332c5e5490ff63d6f14961c63d7b033d7b1fead95367417ac49790c3af2a4ac629e5ac3356f14f63456d8747dbd0f730e31e2ee6355f67465d6319d52454c32d5f10f5257915347d75062ac618aa799d02a6ce8d2b1e548fa0bf9fe6891a3146a9962a63dcbb8ff5cc31e838e314f3dc1895dda119736c57ca9b3a63d0f2f453d1f5a54115b2ee5ac2a6bb9871ee508564c797b2c6838f714138acb8a9aee2c6524a9afe2b6c396b2cc3b4c396b59d3d18f14f17357c067a9ede9a55ecc68afade2bebaaee2ee305670578c159d693fc19e5ed771b661d1f0a7ad254c2ee6694f33c58cb48c10c19895a4d116929e5ecb799e2e65ed773fcf7068aa657c758ff0ff2ee57cc304595f3fc57cc333c17a618af9aa1ea698ff15eb38998bb9860c33fc6791f1755cced2be186c399a83a86107354b38b3a3a1da19a7f90f05e9da5accf5dc1da504539d62fc2fce304f97e698c882f589282429b633a27cc896b33c09b6959709294165d752d259c34c6db0ee9abe04b9673fcd117e0b123425cf333430e59cf334c718eb09b33d5b0c494157c1fec3841c6799a6a8c3b12b58e9b2ea4834c7199e29c0d519a12e6d8e32fd8f0db1e67fb0e5acb38758679a638d7753d3f))
(br 144
(k 9 14 0x75aa6bc87f8f707ba9267899ab618e91ad62762465d4c2a92c485a43b4eb16959c3ad4f39c56830d9f2de5ed772bc9f97718f53c5dcc361cad3bc59ccf13b16b30e9189f92336c36c5889d8b32f4cb16915a648a78bd33cf70c3a3e0eb61cb482bd4f5dc5dd593bc5fcb486798953c4ed8717f30e91848c698e32f45286899ebb9ee5186d89993f2c661ca785e9d67385dce727e5789193f2ee778528b5868aeed0873a7e2a6919ee4ca8617f52451448d493dc3dc9d8baa92bb8312a4848d49674a29fec387b85acf715e34cc3a8ab386898739c2fc56ccb19e32466856d872ea76866ad68f8345872d631e3b46883fd8931ec39750b998e33d6b56c62463863b0e35219accaee695490d2ad634a689695653f3cc67463cce97e5bc63d6b2fe30e30eb591f0b1b120bd30d755e447ccd061868b0eb58b58e0b0e66b3aa48cd8ce9330bd5e5495641537157930e2f22f2bb8c7b0e54d9d0cd0a995a23454ca934c6743ddc119b5e4d15ad451330a49594cccd15931257cd310b312b58c198915939caf96b0b5a9239cf33453f075aa63441a661abe1362c46482f4bd98667848d8933a62834cc32c612434cba8a4b0ebb8678a5214579a2d485ec628b797abc8a28f51872be619a209b63c58cacb3e57cc38eb1866991617715f30c17a6195e698c906998618a5799e1773d44cc698bb1692bc61d230af644c33456713315310ab58524ad61c4fcc382353f2f61a269ad638256533674cd50d07)
(br 135
(k 9 16 0x668d097a098ac65dc3455f684c295aa0860cc7a8a11357cbd5e450549018e91a9218667aea53cad8a48dc9415d5770b399e4c45d55b51431d635ac0cf5d54916b58cad94f62410b4fc36c618cf19631d5f0c756c4cd5318153c5e4db276344d2987704234cb0bbb425e4a90cb604174c0a6a2ceb8a8ab598230e04f8cb57cbd50461c68a8a19e19ece98f063a7e23467abe27ead8a0ac623ea79530b19ee5dd3b13b1a967461cbc98d2eee09a118f5c5455ac30c1a2b1a822a69d93f1632664ec32cb8a82af848d6b5644ec32d332de5ec9f87045eb72bc89f8c13154f05accb3442ccd0ae23bd455fcd51330eb63c30d6f0c6a82af82e2a0b1e6cc9193b58c2c66a8d14fc44c75ab60d158c345ed5243445dc668bcad2266b7aa60c7ab631ea9ad22d2c3a8231a5a4b7ab233654cafadecc9a530e5ecc0a9230624c344e714130e9da7e15216729463d533445dd491534d54567463c63cd2a825a4b38c08de8f75bc4cd99060b726cd6354c694bc9693322f2c098757c2f2b796956463c66cb99ce4ec266b3aee0e763c63dad58c634b1aa6a2afe2921bd504a9ac618958ca9b322c6c68a4b022c6bd8668d54fc1bd342ce96719d5e4d11821ee30ccd0ab2c62c6679961de08d32cd1355455ac18357c5dd4561ca4826a618d1292ce8c79455e553061953196eb8619532f2688a28cba9267ad60b396339cb58ab32c1226199e0cb2f4568c33446a86894aa0aea8385a4ff16957c57d630af8af942315bb11e30e57d6b1691832be5c58115f5cc57c6a97763ccd0e73ac2ccb3ac69f83566186599ab4818ac7ad2b18739636f42b432ccd5d541061ad2634b79630e75d45d57354c2d259cc11632d2578c08c49815a4c5181064aceb4862ac66589997b1c118527e6d8e7604658658cd634a153d25)
(br 153
(br 146
(k 8 12 0xff665870de9fec48798c79fe1d6624e75a4b88c0ad61ce1c16ec4fb02af8614ef1775a45a4304c69ceaf83d5990c7b325bc6ac7399d635910f519a31e498c7992b4a0ea98182b48b49feaf8739873bc7ba8618e069b2256b7a4747f8eb19130266987332a38af97717763c61c1ab31d873d41423c6479eac8850b7230a65b7a0812b45dc75b1a31a68861962314684dc982738c497731a608811aa6146287f9a27386296763c1a2b382a58950cf55a44fc9a8cf8b4b8a1427a8cfafe37a30e9f95b2d214260b76e09676054f)
(k 9 16 0x2fccb1dea393f0bd3fc2ee61cc13dc0c3a1663a7e1a54fcf70609310a14fcef1851365a4f714744d7f1ce6a83bccc8f714f5a41dea78f71ce4fdbd3558919d0f733a65859ca7b12c09491670345594fca7a3a30ce7063a922a67b9471feb583055318153ca493f5fcf313f14918757ca728e6859927e2bec197b15f3325ec1c69fac6c78694988eb57d8719951c694196af8c16649faee23a30e9893f177332aface187182bb855a7ea79ce1ce2ee689fe30e15659ce75a47ba862a65ac34aad8a9b222a6c08c7ad2302745496744fc62949624645430a9869ad6988a4b120699ea9f8de898b1a5a46459954c34c3d4d15143dcc393f5259d2862f8b58c4af219954ca3afe0c4b0232d5b07bb36a9b82069a7e33268ab631e4d5450c3945332688b1524634b7aa6ce82c6de98a292648d508d14668a86d48675910cc95617ad5861cc3674c7889860986659a209f2ac214b31762f45f84497b1262fc4f98663c2f4a0846a8a659aa3560bd54d810bd30c658a98a294723c51d3f3d408f0be559ea2445f87a90ec79a60bd34c658b317627c2ed3f22631e9885f98673ace18f54c54cd9ace2a62a6c7ab62b69f854c5552459d8d0dcaa64fc17e898ff0438bf3ad5363c514515b318f54d671531690eb54d8f5645bd496743bc798ff28e176c78c79a6a18bc93f2ce31e34c34d490d32f43d45e9a2e08618689de0f34fc4d8c31de6991a17e63ccb2a6b591630e292d69a116b644c68b5b0214759c2f55905e90aa9b8a28a50cac94704897ab5842ae208d2fe225a5524d515930e5a4c1063d5b2043d463d530b5aa6659a25c42fe63cb7aa62a6b49432f42de688c899f2d25e9a51532e2c6ab22a60b361c1aae0b4a6056b5259d33507))
(br 162
(k 9 14 0x8989b1de0fa2eed6b46335a12b5ad504bc9964d432d490cb3443449a982ba8a39770ed47c3454108fab6c3863d872f2b38d694935440b5a4d4a48c313f30e102b3a82292bc8d1674152a393f29e27eb3b7618e2f63ad750eb16731cc114113559c7054f2bc59cf70b39872cc4da7ebf9e634650447d870ed6a435aa0ace5e417731e689411ad26a345870d130e5dd7956c2ee61c6cc69b1e6886988d5e41a64082b4af3454108d30e9aace1732d20f76fd9134436ec7a821a25bd7954d9d1bf09db1eb183456333466c33a689ee2de638eb2c6a9832d411790f72c6a08a0b86689710c70d13dd9b19b61c61d3559d7f41c08133c7f8ef2bc9f89f98e28e5ec9f9a618eb187f8c127ec38f718f27e3364fdbd0bb07a94931c6ccbb6f459c705bd34d870a499a17527e61d492e26a8b39a6bd8c3ac605f916568c116733434c6798e19e59863d670469a12459d1475e4d13dc34c34d670cd1c159c69af658ccb41d6b0bb9de39c3bc9fb0e0d33b4b487b86db0e39c6796913f15ebba9e8f8c68b7963644bd8b18668cf1767697963c63c5259f18f4fd6b0d116b58c30ccd61c39c6784c9a630e618678c32f257833a55b0e2bc37e7bb362762bd913456741d43)
(br 146
(k 8 13 0x37639ec8863ca3b0e67c27cc7061cf363d7b56ca18c7ac60ed0af9426399e19f57d432f6332322664f559c3426455f67475aea0d35ecc28a797b5c459c918b38e753c59d7b1b457cce94f0d35eca90c3ab61cea79d60c115230eb895f2142a5750b3a9e51c162c8abe368af9711626698e14f1d6c395f1ed5ecc56045041a67a8bda7639c314b19023456717b0e7214204589ea33436b2263cc49420af1ea488c73443722858f1ea548644f51cec28e89892ce3158153c18ec38c499f39c3cd7b0d698f61cc48e73ad5b6f4714de8d594318f2bece8c52a4d0830ec791e31ebb9890ef1872ee718e719119a83abe2fe1cec48ce98f312af8afb026287a8e750c68463c2a589604102629ce2f663d9d56dc115f63cce93b2e65dc56d832fed08d09c16240ba428d1aea29e50da1189675b909d98f53c2459d2c6c89a21bf276ad84ecd118ac497766569)
(k 9 15 0xdb1feb39470cf5dc47cbd9ee2ee4745ed0b23e638525872820c718aa79415fc2fec3941674504a7b1218a19a8f99912359c34c42cdb0a728e116cf8d33bc47c1a52f51f2ac5259d3dc9116706994e778675231a67baf647c8547c4899a674335490cd5cc59c3e94219a10b47c508c215e2166699e2f6bfb4a19a17147c8516733a2166697a10634c599ea049a165e942de82f4cf0cf28433d675d4c75acd5067cbd8c198ec3ab63b460c625bd2eaa0828ec8ab65ec63ad634a2f6c397706aaf67b88598ea483dcd517b5dc5c4a498e34a688ed5641aa344baab6276acad211f67cbd846b0218e0c761d811813ac366b38c51a347d6962434a509810204af39c6398abfa9e798c4866b3a60c69463d8956ca48c498f1a55cc6f5830c515b15b5a427cc8abeceb4618f674b38d184f98eafb0e6881766691a0b33ac674b995f3349f09f5d4674689ce768684685bd1bd63c5285a4d13fd8906a8d15a42b6de98f67d9d15f2fe34cb198369457cb196719d34463aeaa083345e8bf18a5edc31910ab191332bd9752444ec5ecaf19ad29aa26237e42d7b3023345ed6734c26c26cb398134c8f8b98ac95e79b3e2b23d4df88599a57cb1866b0236667d671ee216bd8ff31d6b41c5fc29c838d2a9e664bab1e19957d8717562414e41c7bad61821ce76b4a099182182bbb4aa78778e761d7b07b9775acc48b5b2232263d4f1da149625870acad6344b194f30e1aaa4b4a2ee2eeb58d19a261d7516b2ee644b98b5abe12357d876659f0739da53ceb0cd1636fc68cbf9773426454f14f29c53d875a543))))))))
(br 162
(br 198
(k 9 17 0x142362c091a179774182b8863c63daf3051d7042c42d4991712ae1cabc9822e22144c9a218f5e4d52344d03ad2f0ef5dc7b872977177344cd54c10b30ccd2f2345570a19a27049aace0f4a6a4ccb5982167305a10d10a19a2b39572d61a22a66096b18f2d6debd22d637a6a9cabc91a12a18266823ea1877a3a6894aacb3a1c10d116f2d659d59262ce99afe8bb8a50ba2d40382d0ae25089a6a939334768b59e926a060ad60c330557394909351432f26c46aae23444d2342a43448d139069354688da35e604b591d2e21b93946891d2e2bb9820c1605a1255cd16b2c62d62d6bd943382b38bf9c110b59c60459c4bc859670e7216a1ae2e097f0768a52b263d571c54bcbaaf2d7859d812f216739450cd16859d3045c4729b939a50db96f4e8af2362b38a11c4182604e51b1484688bcbca1575e5712341b95e5431cd55c5e5e54025d4a91a12d63f2bc874452af2688bc8389a2ac8ac8dead690b3a1662fc2ccf32ea22452b223722ce30452b7678cbf9b10e92aec08b395711f50d711415adc15dc59c1b10af50dc159d7102bd4318f34d675e421634d670cdb822e66748d2febcad62f234c50c7784d9a6468688d32a4186b790f26619a7b87bb0218669b82a9834cc31ce152152c79a10a95adc10852ce33431e295c128427c8d0d32a571171254214ce8d7af268aae0baaf238ab28382a4b59537f44a847cd311f5eca19ca21634dc14c4ad10718f2e25a9590e0aae5cc59d7134ab58a18b396b63cb9b0e0e750cab99d3453d)
(br 186
(k 9 16 0x6b468b523dac88a082687d0a195e2868f877aae528d33442c43b2b589fb0e6aa42143294810b48fa28468952ce83459d0e5177345b10cb6e4345912920d7b624c5fd18f0c7aa6d88cb9572ee618bb9a11532aec7b0e1a257b626895774c50cf70c79a2658689021af30ed89b95245257b5ac54d416742046886bdb9362a49eaee99a142286dc8bd943644394a1b5214a19147ca9142de9da0d09873625ac42c61885ad6dcb3a11f6f46859d5e4e50cd8c7b725e45dcb5b0edea920cda92de82ce6f4811431f5a12825e59d0ceb42c89a237a10716761dbd644d0ae21635e420ebcaa63062f2c89a32d6ad8ad96b4c42d6c38bcb1e2b6cd8b597965d490bfaf2182132bbaae2b66185389910730d5301247554c3fd7734455c54c72b725ed6b282ce88388f8cb883a865e549142de8adb22768bc8c10f5af2eca3a54861cd315235a7286f5b90c360454c65ccdb7ad8863db95ac50c35ea9b5a37adcb0e3b235e50c50d976f469869b5a76a9247431e32e23e32eeab06306d18e8b1e30631ebdb72d79411b92b631ea9b0edeaf2342366ad9531591597541528fba21ed684ec855ca92eee894361c991672b254ca71530ff15761c394a55dcac9863722a4908d51570c112621e59cc36e430c42d0f32ce50ef34d6b1a10abb622a6bc9732ee5ac685873bc55c30cc134c0e632cef1c639c304f750cd10d15059d1c4ad)
(br 188
(br 142
(k 7 13 0xb398f55c59c5099d35455ce91634bc5ed7f6bc30ed7987215bd1a658cc3a86c89b90b59c6d88e6bba1a21f5a51d90d337a688a56757718f1571576ac55c6ab0ece869ad62f6bfab6097aa6d88d8aae0a912aab959714254bf9573a42ae54921674eb0d89c50b17052f1e635569)
(k 9 16 0x69b1e6e5212921a637a6790209730c34cb316b2142ac41cd3264d1049284528678a51532d2658b49a60cb6f42cc839a661cd12a463c1e41e4b30678f25d92a5ac1325d8d09663425ac265572bc2f6b5986908458ef1ee689aa10715b284cb0f71ce23e6992a1a6b38a19692b654cd106992a3a2684d155c2542ced09a2b5982177061a62ab9521310af33c59ad60bb15eabb421debf9aa2d655c55d0b1572d6bd98216b1fe295772625a54316918206787238b42295393940bbaae2bdb347c366908d141c25cab8bf8a9aae5acc118f157684ac860ad6bb89794a30e2049087b9ab30e68868aa6839de0a59ab30e908d168441cd09824c5430458af1c454c685ab48436cc10ab95e698d592120434d490971661862d6469822ae529ca8585fc608ff18356c950d3484a48d09ca13b685571075ad7b0c393155c34430cd341cb58192d7aae52c6bd6b16b1745ad7b30455c216ab8f320ed98778c330413e7a883986698ab9075ed5b2a45acb185dc4d8c315e83890a725acd315b1592b6838bf9d22de2feadb3a0c3ab6bb9530e0ab6c7a724bc304b78cf865b2e83ad677821ecbad663c58d9103050f5ad9d1bb61c79869b3e366c3ace564ad869ade5acb1a0e2c62ce58d874bd0b10731e28e5649d9715fc41c39cc14bc1ee3726750710763daf5ad7b1631635dca987b8698d141d6707995e5644bd6329e20e778f71fe0af41ce76441a26097752d436f4ad0c11430de91620ec395239420e3faa18abbba694a96c49c8fa36225e20e2c697af620ea1b7a23e6995a1d641c26c41cc32b42ae5dd1f1d61d6738b185d9a283a860cf47c2b5572d669939734ed))
(br 184
(k 9 14 0xa1850b42a7861cd0a9e6ccd0b0e2bd8f18f5acd307ab0ea1acee086bd8f52450cbdafe18f27e978c3a0e1961a1356c397b2c673a86c88b18cb96f2ee32254d8750c2bc6acb9a0ec3991302e0ace2c6382b3a5e1873bca1afed68b38a181f5cd6c41267a8b5b9a6a8c12341813623e8839ea4283e8619ea6a8a19072b42d64fcbb9aa142d089f8c796b0796050710b5dcad18f2ae5fc2b450a9e60b9ae08528509aa0e694220ea49aa3e8285cd3d5a533420ed69cd041c734cf1cea18d3134c114307990710731ca919633450cc92147d17b2d60c165d570a720e18632cff50c44c619a6569da3aa17750d910a99677040e71b63fd67705436b42ee748509aad28c78a79ded598734abf8bfb62cd9631d275b2e60c37a739b163c4fd870cf1e65646f58f14abba8631eb58ec8284e9695570cbaae5ac6a4c3b52c79a318766c3ac73b0634abb86c4b7b5e1cec39a565d4306b4a150cd2afe6081d277afec0b9a8e827ed49a15ac0bd90b63dbd38ab58568d52fe59d8741c2d659c3558742c18754daf3bc35ab18a15ed2f16b3a4342b196f38a0b51ee1ce60b527158718f06596a3a46a841d8f1ce60b52de83447b97b16a3d587073b0ed58c3ae61ead18ed6b42b42b58708d3559150d3d)
(br 172
(k 8 14 0x50c33438ad79434f412aa18d1475910e9266c08858ad42ca19351ab5257732219ab987994319ac1856b0210b254a1a3a23a346668bb8a19ca68cad30c2ae34c59d4347468c7d08517750ccd16f15720e778c897f2e6a195a68b3a35e1814f5a537a6a4d0877832cad43c3949a981304395570abb025dcb79a6030472b02858e65dd3f0cd1532b45a4bb94334a34cd523a7b8bf863d6f2b40e55bcad3424d42b5215dcc1b7acead604c8ad645cd191694ed)
(k 9 15 0x1f40d1215c1036cd5286e086ab223e85a8a19aa0b551c68a0e7a8e09821c1191276f28f51f5396b4b339cbb14e3426184a8e5065a664096207130ca5069a6654854850cbf95261895304152678d31aaa085d8af1821ee32cbb9cab58598c10a9a0e30eb59de2ee5ad430c7a0e699a219b344345531871a2c783bcd11febb8838cb0f3272a08838a18d3214d12045dc5dd8709cb1e998d139432c14a7794334441c815accd6744d90b1de6a8c1034d676b5390b3a5ee289dafe2eea18c797767435abf8b533a50da30608304cf2d5a51076756b0ef1a650cd14f435a77826d9d2545ec778c198612aa7a5e17734cc78505675ec5492f1a531e6b57f3cc704cead68e89e8bf8a38c3a0ead8bfad210b4bd6707ab82b587053d1daabbda2fe5ccb4869ace3b46b5dd0ad475b101debf95ad68ab96b4f4e90618b518f53d572fe33621679876a0e2ae978f351ca793f1ee2a683823ad795a7781a6adaaee095a41c704c142d6b7b42a697856a0e16f66cc7876aee68498aae21670438266a62b58b794f2d65fcc16c44f43956b085b8234cad3a5cd16f098aa655cad1ad59cb48e6ad6056a423680f2568f50b116b2b47d1b5c10b21621570e4ad394cd16b16b59cc8969475c5060b0666cb481e6b395742da12ee0f36bc83860aae1ca9790f31d0b052a0e1c6ab8ab9ca2ae699675ec41c608878ef394cb0d318239454ca49de7bad62d22d2d18c10ef15742ce51672ee69841d5309f684c187faeec3860885b0e17732ce55ac59c68d5707d5dd7b30c1b634c65c34d7b2b49515b0569a62956b5245ac658b5a0e54a66042cc130cb5aae3cd3567581))))))
(br 158
(br 172
(k 8 13 0xbd93f18155c57c2bed2aae34d9d0d346c46cab97b50c34cb394333a9c85685a9e618f50cc10a135474879943674838bb8bbb321a15ed3b0d116ab484d4c116a33a9db022be718618e3634bf9772e6305991a55ec4d5810b7abe182bdb1a50aae0c295a3aa60822d432f42f4c28c1284c30ff10b74ca196a17a3b41ca6195a2859d4e433c5ecbb8abb4a4d8b48a728e2eeab93f061aee63d071eea1a36d18525710b50e96f5810d530237abdb0a33e2ee31d816742fc0bd34d070d53dc6391638d6909933a26e7487985a9d2bb885a0e23a15ece982d280bd285072ce20e98b1a177694ceb2227638d6913b0cf38c674a10e53a4635676055713f1ee1ca32c7a87b97a5ccb330a17a614a10af3a4b3a7223a2f659d070af33c69434d772ae3dc9b46d6b)
(br 180
(k 9 19 0xa19771472ee1d95dd4317755cf507a9bd7642fede98d3556327613b131276bf9aa2868d8af9771aaab898898aae60848a7228633a8d85dd432ae2863dd1b3d467513276688838c08bf898982af97755c8d89887150c2264c50f1574ec43d7735457d3930da31310d551cb3830c33e98a0eafb3a28e57d7f13150cc7b3a714a38c318f4c467d130c7a0e38a9898d6cc3dc98a7631ab189899d5dc2eece8af8ce96729dc54743058155c36cbd95706d9eaa18d346c1c6354bb9ea44c30d634e58706a8d113f11b51c8b3d451d730e2a62c7820eada7ece831d9d60432c6393155c56c18ece8639ea3fc354ce8639a68e8a395e28ec09774fcb18b1a7218633c698cea3a1a633a8eaee34ab18618c160434c79a62abb7e13f1ee55cf50f55dc55d63089aaec083255716a9885e8c9474e30d31de9dad61aa3cc4c49d9771312be31eb1a5e2621226aafe8782cca190a3544743fcadb7ace86aac68da822ee2be50c6f4c358c1fe54b022ee37ab18bb97116ac08c93ac6053b13f2be14b60ca08ad941306de8a1ae21aa3fcc7aeecc8dab420a955cdeb222e26f58109502a45d9a2bb98123415e2a59f3025dc850a92c45c45493ace836b8a7a852c63cc1192ce8c1865ab62d65bcd323c31c5dcc7a96598cbac61716746cc7fbaa33a52dc10bbb3ac88c8b8a182c6abe11ab3816b68dc12ce6e58d06092a10a548b1077b3e6ccc96755747525)
(k 9 15 0x244282798c68b3b7a92a960d35bcbd96b2ce8d8bba7e4e42cc244e958c52d3161458cab8978b38b555d87076a5e41d3f56c61cbda361af0cdb4a98ae6ab8236c1883b1ed79310695316846358f55d630abb0e4d5677b42164742b6f488393f7049896755c2aed78839a68d84753f2c659cc17b56b02ee8d986ad830c87aa660d6f15309d8b7a6a61b360994d4c3aeeab88d834a9a8899ca26269aeeab99e41c69869a362eeab869983694322695775ed5b3b454cabace0d307f8f556c474d331cbda7e54c3dc77860ab66841ea69a0e0db4753f0839523bc9a8e54c44c4cf55d6b67431c3bc7d1e911b7757b06996b1a50da608e555c5ed6317b46cc307291b5ac4ec8e8b5a62ab9322c65ac5ad57098a1e55d0b2d4e9063d63033d634d5772f65cc3ac67adea584d82c6678c31b6cb98533a548c794734d5b15b5ac3823a5770cf63c5ecb51776341d2bb96b0d31b54758f3041dabb860ad6ce9a155d25604286d69c50ff6741ad58d25092a7ece8ad87fa865ec69a3613a6a9ea097b0e9f81d64fce750c74a961b32865ed4b6751d0d326a1fea188d91323abd82ee699e646c4747aa86a587691d30e9f85dcc898750c7490717b1072f6c7a36b18292cf91d4fc46d872f658d6b6f446c3fd5f2d618237a42ac60b3a86a591b0a1b7ab18d2c6846cad0a59862d4c117f05487599230485674ed17b0e097b33ecea7eb585a96b3a418230c41ca39a617b674e0952ad8adad659d2560571)))
(br 154
(br 118
(k 8 13 0x13316329667430cf299d55d8110f0f352cab9633023e87382f59d24a2b6de9631396a424aabb02758494b3831c60ab6cea721675dd4b3fd7514b10f2c634891262c2867429e58dbd2147d0c536a7143cc4ccaba0eceb0216b6744c5576644ccceb0a10f1fece887b0abaa920db304146658eb0c93ac4d9530eb27c284c330433a6593aab89c8ab982bd83324fbae196518e718d30a645534cc0a155c75b3abaa0e19e157674c10674c3304c2afe5d40a133cc35ac0c12844e9392ea618619a23ad0743d59)
(k 9 16 0x1c427cc130c36c6194e0c11cab5932072a62bab0e2ea2ae304c352c2ee1d6c0aae928a49590658d898261832c60a62d1aea13136d6b1774950f039cff5c4c08264c156533062ab29c8294664186bbb627aaae2eea58b885da66186aba9229252d85149075ae2abb024e48d0ba8b1a4a052cff2b2ba9861591a4529821575ac305754c4305816745644cc56492a966586da72296564d36149d0abaee1432ae34ac61c136a11a295432d6dea9e0b3a6658cd7a4a52c0a5142e0a4a59c3059d55d810b5982acae2c68a18748638bfa467bb4634d6f734c885ed4f2eedab1a60431a61b3aab8c28b50c6acea799d0b1aee186b794f735390186a98c6aee1a632d6f41d9d1d20bb96f645cd043d77644c1883ae620eb3b3a2ee0e35dcbd8a9ace87b0a9c8b997750d330afa1e21ebb86356f66c2622ce4c4c319b6458d2ee60460472977675571bd034d777358d067a1ec2a7233a1864c4262ab90f674d4b1a21e4e585060b3ac0aa6b5863498874b0aa5957087a962962aeac9631634c58d68c6158710f26230a18f372c2b1aacad61323ac14638da30a14c413155da343c5653908726e61d4b30c10f1fe61a9655c21e61819666cc32ee2650f1c6aba62d887f9a20c12a6ac838dc90e36c4ac8e4b02abad6ceaea2c641c41d331d22965bc2b661c26283a1eb7963296de8ad963694abb122662de83b0214b30c1f4d130e0cb4c56b5d4564a9861d811750d799b5d44e98930c5d5874c45dcc0ab2ab832c56441d6b17555cc343d6f04e8d132d4b06050756422ceb4cd9d524bd))
(br 142
(br 160
(k 9 14 0xcc8e31ceaf9732fe59d750b899a57cbaad217533c2b45498e34d851631ce2c66d95f1471265ccef03dd855ac6157534cd502f5bd0c75ad852fe17b6159d1711855ada517115f2f433d852ce18eb597f5d4e9047d8562434ac286d96b5a55b2ea7981aa1e654ad234c5fd5f17750c2cede9696259d0a1aee24a24a5fdc15a45a43fd7716957d9d634624624e90bd8d33a5bd0e963433ca79471693dc63c699ce13aafa4ac28798549855ec2a58902b5c50cf1aac79ce3ac312659fe1962b4a957c4c4da8a995f614ce9a631e47c7f8625311bd2627face0cd3fd7750d7552c664b898d0ef5a43bc74b0a1fe13a738a517a1c53541b66ab1ebfb1204d9ee51d7f32c798bd8f70c70bd3dcf50d51eec78cc98d5cc2d256cef28e65ad631e3fc3fd8d1dea1a6630a2be63d4b2b605e8b896936ccf63c36ccb53c5a45d4c2abe17a2beba8c7ad210a2f6dcaf267a8e067b3a3455f2d258c50c2cc538cb9772d4cf17e36c5dcd15cc17153cad8345b92e6b1aee10e143674b9aeeaf8b4a8e659fe19e67453cb196b26c2ea678a9b3a614a93dd1b)
(br 172
(k 9 14 0x52ce953c1532d277a6618e1debf8dead29f83dc63a7e1aa8faf6b587f89b14734d1b09ba665fc8d8e2866b6a7755700e8956d43a417a74bcaee8b39cd36aaba862622ae9b8bb95750c2ceab85e8bf9ce2422ceab99ea1b6a26ec28e2c684dc77aae46c31a6f5375e45dd3f0bb866aaed185e55763543077869ad20c8baecc868868afede860ad28586396957d3f286b58d59691771ee55cd307393f34cabb2e1fe2ae6993605f9ce30263a7e55c182638cd1aa9ba1615727e6a8ab9d232cef1571ce4fc634ff0ff5dd434cd9d09f93155dbd52c9893f6d44dcabb3a5e89886d5313525ab322be4dcab8b55c439c9bb0a0568d351c4dcd515f50d210bd55d79067a962b6bc86757f4fc3526797917f4fd433442ae9b8ad8e49696153f286b5aea1aa1e62d674a6658c14633ccb51c4cc69a360cb5cc9b850af2182ceaae019a50a66ce9e617e1a6d1a360d165d570c298e3bc3dd6909b1de5a55b0d50d55a4354699e618e74b22b5a7e31a5c45dd7913f5ac05eaeee6aae748da9822f634c2f2ab9a2798af8d346c5a48fb0aa781deab9d61ce9f9471210b54fc3bd5717b2e65dd331775e4771570ab5dc4ccff28c242bc85e59b31e5dd7b1772f26885c4bcaae3225dd3f53ccf50da5)
(k 9 16 0x19e0a96241b355d8966c75432d9935219ec48e357c75471981312c7a961aa25e7a82a4cf19ada8ad1c69f8778d1b121ce3d4549570bd1fe60c54867aaed88978e71fec4a966186986a4bd35a146c49850d32a54b15f0ef312aba863622860e757d2f18155cc497a2a4bf9854fd870ce97a664b3af20eeb3210b1c6c897a9f877946b58fe8cb9861734fd9104fdfd4c5a31fd0e33d56b0c32b626617f354f50704d51f56b4fc4cc6056b0d54c45ac9991b6441c15acd50ad996ab91b3d54711b26225e46c6a8fa10a2766a8ab8b89aa0f723d7f17746cf5182e0a9ed288d8ccaae764372715475d4276ab9756c43d5bd046c58aeaa3b5a0ab9ead28bd12a0d351c9db5a6aaf212a17f4cc70460a9ee2863d4f3542f45a85e8b5705890d9a9e13b705575e58d03bc699aa3555f15234d1b0d54bc2c4c391b2d6ba82f4658e74ccb58d3305470b5a8ead863cd50c393668c798c723eb5826c63ad616659d1b0e73cd334fc57c718bfa661aa46da352c16b624c10c14bc6e4c49790d3304b3a363721896e5311bf2626f44c5a531ac78b591b5e4b39aaa7b0a1ee4c461ca9a761862665ad971bf5e4b384bc5f98639c7ba76ab8ab8e302cd5b354abad62d657c36d1b1e61896cc3dd8f0c71e6c097755d334fc2f42ee39cf303058f39d571fe998618d98c355da352d9d1671ce6f43dce095f0c19894fc304f72be5996752c3bd5304e9963d452ce72cea78c7863d332aee093b1663822bebf8e0b0a1ce59a961ceb38ab93b13b57d796346bc2cd8508f17f2ccc8859b0a9f9672f2ba87797727634c1c619e3346a8c8992778609ce9fabe0811d32f64a86795218e59a7e39d5b1b3033d8f2a5972f61ceaf98952c57c4ccef54d9d49569)))
(br 146
(k 9 15 0x4ec956a59d14a27658dbd02a6b39632b60daaf8b52b5ad3d414317b286dc9792b42eead86757757ca9963335ad18f1d95dc50c668a98ad9915dcf577476856d77675995d40754993d44aaf2d699d6241eade869aea33a4eb0a153334af8abaf23fc9d94f6342b6344294eb0f70d17953b0a594327eea9435dc1a69fa76688b885490a589ea14a0cf294eb1fe4ec31e685e553d8d0589ea635850cb16b34c6786092a5c418275859cc153c34d3b6341c153d8d614254c56048d04ecd36f45284ecd36041a44eca536c1a4d50c509994b27e6a9ea13956cff0abb321ea4a8ab9529d8548c507398a1366da7e1d6a5b02ce93a17f55c3dcb98ff50c5c4f75dcef2d634d573721e534d8f53c10211a68aae2ae3bc55d5f0810ef0812bc58aaea1b829d85c5431c9332ee9b958c2bee094b60414b286ee9a2664b8aea0f52ee9f852a860c79eaa59712762c83bc55d5f15750c7043827795e63d4b5dc2eeab9430db1c6afa764089f8628f52be0c55dd8f52c3bc15ebb9eea18af9fe2b62be3bca18c555d3b3443ccbb87f962c0b3a66ad202a5d52959d19d6f43fc9db1a2ee0cf9072b5ad4e4f519931a3d5630cd3523d467c1feadaf6ce8b9ac62360a1aee8d99a2e63356363571052bca0689ea3ac688c33d46a8cb5dc3453b2359d37a06a9eace93a2e62ee1ee3fc7a9a207995ebb902ce8a1a9e1021a29fa762860553459d6f4b199ab482d22c49d16a1b634c4fc39d4b6f4ad3d415a9c98d067a7e46d5f18d5a4152ad87a95a59dbd3fc39c748cb1ea37ab3a9ec282b55f2863ac3fdbd0ad1bd3b56309f94b2c6569ea08108157d9d19617357ca19fe1022ce9f8689715dcf51671ad332a197158ccd5d541)
(br 186
(br 118
(k 8 13 0x44c4845dceb0c0aae898abac6a4843d632ce15221e898d1987067a1eb5aee0a1334334a555c15267aee39d07196b1a92bd8b18a39573ac55d1334caf8739070eb20e1d673aee2927fa8617715b2eed48fa2beda859db50e70bd41d4316b644bc8b38ff1735e4ad58c3fc3fdbd0af9fed48699432a61feaf99acea7217943cbb91f1b555ca593913f5fcc69736d4ec827d070cb52c9fb4608fa96658cd97746d85061a6eb5883839d570e719e65a9651d791b54e55f067aae1135e456a8e4fc6d51f34c2f64fda905e85ea923957708f8a59fede90766db504c97a1f4e70ff0459a28395a27e47c1a35dd1b27e7f8e713f2ae1466893941d9d50d59)
(br 102
(br 210
(k 7 11 0x13112f12f3445251b13155cf5143068bba9f89898155db509fb2236a9b8d48b9ad2a188793697a3e25ed7af61aa699435256b0aba8e0d9ad6604b1bbaa4b6207aad6a495f13156c55d4361c3d498a820bbb465c48da862aea489f94934419f63d4961c55c27e72843d375c4a18d156421e6055917b44d495ac1febb9695059d)
(k 9 17 0x2b25e9861772a6d1a922a64c4a4b0e18f524cb865d59302da89cb22b586e4d0ab250cd115f1435245dd870a498698b5a1976f4196d6a62a08c396b322157061aeec396b684c8842ce5604cc8b598715942cbdb723e852d310c31775ad496c4362bb83aaabb466e559344524664a4aeea0b3a13157c2ee2ee9897aa5844cb1a96688c8aa62a617f54cbd99717758cc352456446c1643ea72ce89790707aa7258d770ef55d4314315f286aba622ae1a6bba9217719157d312a61994c427eaf9532aec8a8636aac96a2b22b29f977345a31430e56446755b18f143043d2355cc31a2bba921ca6742ee778bbb3a50d4954c2728988faeeb4b0e33a32e5cc67cbb8bb9feceabe54c685631535254113f33a56434c4bc1f4d51829fa6217756d392a6262a0841d6350c27e1b6aba622723d4590bba8651d4327e27ebb95718151db325e305b50698ef286bb85aa1650481137050c9b99ebb9412059d6642364fd911416bc4fcb9a860cb644a0a3e2b2ce8ab89fa1e989ca21e2862eec8a7e68861dbb36a0bb664c7b5e1b539420ed799e3bd7b030d572ee988bb8c36bcd304c4cf0abaee69af61b15dc5dd3127e77877b02ce86644c5b155cb184c4bb9de87b2e50d495addd05ada9262de8d10f8a62cc8c38c3a926c4b59410b5b32332409494c4286a49a20bd4c4689a910723650d496f4f50b8939164184bd29210f2ae225496c44fca192f14b6c42a6d888914aa49a22d213163c30d770bb9dea9a92204524bb9a2c38988d091b1994e46aabe2eea99495042e29b9432622a6a08ab953236065aee77a1ea484fd310bd504cf050d771a15c53f5a56b67455))
(br 94
(br 206
(k 9 17 0x52c52d392d21234c5572862eea484e55b17755c990bb9ea44d530c38d4abe9c95729615732c6a8d9b62152e89a957c9798352d31098b1ea484e51354d7901c6bbb0e0f55dda307fb521febb871b46afa720f5123226c39794e44e5b354cab86a5872d26054b15f0b49221f43fc69072afb6261c27460af21965498352d31043d2355c1235dcef54c484a5b06a49860d0a8652cf52926884593f17714b3bcab8d31a129655d5f0ef38cc31531490ea9aaa18d994354d570cb8c7baa778eaabe1d6a18af8879860cb97f57cc7b4273877aa6eea961572fea199b14354c9ba42bcab210f3bc21e38c21663ab6191366878e3352afa6219ec08cd9fe15f66c69ab21a6bba7e21e17b32f00877b527f8618ab9deac855c879de42d8106390f10710f55d7b11634daf077aae34cb7b3618e5dd3f30e98a920f71694fd59262a18d99431eaa9ad613f3d444cb39536f444ceb07aabe54c1ead0ace1c63aa43d5f11359ca52d6bb852c2b42b49114a63c684cb0cb36d0f57c32e67c3bd7743d6b4c541)
(br 214
(k 8 17 0x1532960fa3021633123eb7a1c67aa9222631d5b2de59ca994b3d4b19d135263d395e42be5fd4b2ce296b19430698a39aa57c265890ad10a194c118f31297a9650d794c42ee2b61895e5636f5493442be7a8748748fa15f2a67aa865e5a91a91a61a6b190b0c7ac66a5435243d43d4bcac65dd691630bcabe6254b2864fd3168c57ca39432ee1533bc54cd317750d491796040c2abeb49674fcad86aa965244fd434c42a6a18c78e89eabca72c38a98de89c9eacf86f58f1b56856308390f57ca589f8db21eb186d8b194b32d8f15f0cb52d474c541)
(k 9 19 0x1395e4ac850c5e4a1aae988bca820c11b93a2529315e5593225689cb520a550419731ec496752c31e5dd5750d310a51435ac50da3262acb6a0bca960ef5e5375642a4d19874c444c98a82c284c4c1ab659c31289aa609fa626a427e98b0a8f98f13160410f625970cbb12d49c930a30a98a92b58c78615315ac6155368c16b625491d93a2c2a8213961c4e433e9cb0ea98c38989c6b4861d4934454cb1a822822965058959c35227e59a92284988a3a3e197524b493150cb38c2a82b59ea1795a42b2c7a9250468c5a450d59272bc814352d7963cc09974c4724cb9a92f2a48bb9472b654d911f45e4c790b32e4dca0a1e2b29fad651c21eb5ad21795654b05dd9752469869a9613165d410bca82858cb97714163d4358c2965a5a1282b3b6a2d2684262d19672f25a58f1a32c6262adb06346a98b38adad2352322cfaa61aa9889091b5256b0cba9259c685312f2a09ea31e27eb495926219752cc7885aa64e5790a98a5aeea496727e51db109fab22165dc97a92236a39531794e56b13121e262b49532cea0b0b068b38a0ac61632ce98943163163625416d42a4a0b0a113614b1aa63522964dd8536aacb1a16732c56cc71432f254d59089a1ea489fa622f21c65e5491493fc54ca4a261431a6bcab20a9ad6a4981226c3852c729435e53122c21eac85e549286b58b5a6259ca70309591220ef56cac8fa9c84dcbcab2a58aca864c45dc97897a360fa908328ac9532d63ea1ea49863461fe35e899590e31fea1a926445242954b5e4d114b18954c5e5631532c638cb39ea4c5412b5bd)))
(br 86
(k 9 17 0x18691843cd13057914b61430a5e54b14b56466454943143395574c437268d594e418635e68af24e450d312942942153150427eb1868d850c2acea08b1af29c8504b32f250d491872c656c5dc1f55b07d58d491131fe3d5417442d46bcc31635e58110b0e71b630d5f14152417b34d410638db504d1abe9f8728728e70cb1fd5f2862be47cd352c296bc8c356d316b417b525870659865ad810a550450c41c91aae2169b86a8e752c3955724632d0b0995dca18d55ac1ce839430e752c9f9a226e89890887af216b43c43c5ad5742c69a9221e2ae91a961075e473a864e4c30d10e726e41c8d89ba7261b46ac8ad83baa5ab24e49f9de5ec2961cebcab24dc3453f57c2f2ac96b1a259d4310f2cea09fe30e2d6ac8a9865ab234d21177504b88a93d443c55d6b27e05dd0f5ad4942c5ac9f9a630e3955f18716b55ca9072aaea18728a90b794356430c408a957d790a961d4b0e32d61b687a8298b3a1213d41ca1aa3956b6443959d1f4312ad9535e418f54cc4af21c64fd6b0e35dc20e216879862a6bc87190f5ad6306196b2f2ad8d196b58c1865ac7d2845ad0f3fc2f634d1b2c62b60e565d6b43d135242c6312a996744c286b19fe2c65c4a49eaa082ee688e73fc39ca59432924dcc30e718632e2fe65d490ff63d7b0618d552cef21654c43c859214dc5ec7fa8e2963fc61a86bc830c8da920c13942ee63d0b1232ee72a92878858719ca3553f2722424fd430ef54d6b56461418eb58d331261d491a35fc312504c3a92a585e45aab61c6b19520e730e30c63da3282a58c08e7286b39ca31e14614685885afea48624cb3950f4c5bd)
(k 8 13 0x9c87491f2f2ac941069a9698850952c2838b520d51410d552ca4a620c36f4989411a5850a48c96f432c6d8a498630e64a623e8c3852ce54c42d5496a461cd197960450452426e5192130c30da3169292bc9aa1166a4b396a7ab5a13f4c4a595315b264305392921a6aca962269c81aa90ab2a18324f721e6aa96395311830d51ceaca9214356489aa6bc89b9310db13f3556929219246c5250f2ae518989492b27287aaa6b586099252cabaae77a962ae989aa2c86a8aca8654d210b4a9654855cbb851a626a8b15249c850cff0ff4e4ac887a62729861621a63d452531355416749d)))))
(br 198
(br 160
(k 8 14 0x44c9d94a1da21e4e49d94a3fd77046ca5a263fd851892ee7498946c9c93b295a919a0769d61d652aee33457d13065a6698aa6262089abed49771074c5855ac46c9c846d5f27213132d6f6154f0c4ae62d698ac613a0e914b1c65695e14f46ca5a3e528ce8ce8cb1c15cd77335711432720c496b0db2f54f6d5bd2f205e4bd6f46aa9ec2863cbd0328d098f624bd2942725e922f287f850d776f4898dea76ce84e8b50c7843db533ab5b125ea6219d2864bc851e533a9c8d533569)
(br 172
(br 56
(k 8 13 0x16b30ce69790b325453d8535439c75985304354408952d428629eda92a2fe4cca7a422fe2aeda9a212355c6ac6190714a90af216b4eca1825537286146d0a765dcd155c9c8355370778e7304c314a99b3a33a46c684dc99d2ce9cb0a2f2615312b44ec5acb5a6e4dcc15e55729e2ae99abe46c6a4266ceabe9c8998bc99d55c59ca7a720e732c264ad26641d3134c5ac55d370e933a9c8d10e91574c49ca9e13755c43d315e42a68385ecc35ad333bc2ae5ac5fd637342aee6af21075e49895a060af2ab91b2663d2b4b6a16b5a44c4d18c355c99b3aa197a2ae2b44ed9d060aae46cd313b5ec47c838ab9ce11f55d9d50c2ee908ce943177734bd4e4ed)
(br 210
(k 7 13 0x3bc4cc304bb97955d430aba462ae5bcc10c15dcd09aa2d653cbc9aa3a45a8c12744ec35474a9e2ee645430c15e4bd25423e4c5570bd12a17a6aa865ac2d6ab9333a5b516f24246c322bba660afa6ed189bad61ca17a9daf24c441d3355c14ab898f17957cc196b1cb1da344b4aee1ce2ee838ff1ee99a86ce8b5b0a0d0b9a2ee5ed850528ed5dd9d2f46147494312a7346d19116b2eec299d27539)
(k 9 16 0x2b453cbd7945bc43c5691b1372865ead616b3946cc309312f43944c461335330e52867682f4268ad0cd52d433459d0d19ca246b5872a9e1335dd991371a350c4dca1a662ae46cb5a9e5e8a78cc8bd0d4394ad13959c2f456b3a29e4cd773342ae7294316b286302ce9772f49c9da345b513729e16b6e539099850a727784e56734c8d95f0b59de2ce69b3a5e8bd8d33b5850a18af860aae615c52f414b50c71430ca555cbd6d441c8794b2362f6182e2aae56820448ce52b40d332e30a62204bd04ed5f55ca193323652b3abc8ab84ddb55ac56834d330eaaf22d63a23a2d5af2afaae1824cc305570ab8285534ccbd13733456a0e778a5a36ce857d33030cad55cde8eab3abc8fea6233ac29d20ed2363aabc82b57911f3b4c7a964cd9d0810bba9e4ccc12d62662ee63d572d2ceb6a3fa74a863aa1da4a829e56b726843bdbd33ac29fd1696d5390745ac98850863d6b265853522422d669aee83aa657c79a6652c664254ad1792d65dcbd09d15a132bc9caab8afa362ae5dc394394f74cc17a7b856a3626272af25a4266b4ad6a1b3a13331e5dd330950ba7797aab91b5e4b488d839579346ababece855ca587455768d9d1793bcbd90b5fc29657cb4b3a15f55ca5af2a189d83dd9d4dc33a9bb0ab59820a5b46bf96915f0d350c2ae6994354c19acea16b58a78a1b22bd8af857c55ce7394bfbc60ef68cd78ab94f1decb94354c85af2e2831ea18bbafe68c46c30cafafe2eea1af2a5839d7f236bd8bb8a7afe5ec1865e86198221633abb9b910b6bce55e557042d3755d6b1372be6143948595f09d34d770bbbae17aa98609cabc8a1af6999d20b5b32bf8bb97b15a7547342d6bb95accb221a12d65fcbb8cad486ac2be5e9da485772d2ce8568cb869aee5e8a7afe5ac5ad8f177675854e5dd)))
(k 9 15 0x15753c3fca79b614b1422f4ff19d5dccf0eb1b69da7252af22863fc6d5631534ec7045adb553cc283ac9db3a1bd625b514f614910e310f36c304d111b17952cff13b3ac79450c9d8d167433d395dc625630bca7213b3569cbca0ef61436d0b1a2e0bca5e4c105a88d91f18468b82c4a9e5284bcceaf21073ac7fa660c33465ad574ec7042d6ab91b7141b659cb5b6ac4a9ec080c89a68382a50732d534cc2c6b5829d6b304a1a9e19d50cc4a960e53bcc39430c32d6698b598f6246d56306d94a0db2959d099bca6758f16a254c155d3119130a2261a252cff276ce82f261a9653c62491604312688a78bd09db3a68b7a6046907113b13b30cd10ef0c3344759820a7b121fecea963ca6245dd9d50ccf272528a59432ae12a2f45a8a18152659822d54f14b16355cbd6d5890a59572f452c2466196b55cc1675312347f46146a8c217914b615c53120c352c99b3ac08c29e50d53024ed9d2444e46086d9ca528c2817aa7bca2d589061883a66a98bca86196a58ab8b59a652c6d982cea624e8276246a7b82085102345570af90b7052f0851a21125aa86e281dea5afe29e47cb39311a2ab89995750cc10228817053979430eaf8a1b065ac5ac4bc42d5717113957d4f18716aa18ab94f5adc1715b500c2165572d661a764e41853315f15f1de99a96276a18ab96b2963422ee7f87fb66a191303dc8d55d3b3459d33569)))
(br 118
(k 7 10 0x2a5630cb5ac41c9d13136258cc096a3884e93f21e12f52c9fa62294ad1964fc9990f5ac27ebfa0e27cbb8c157c6f4c51472eed2a3627e6f46055f046d774fda5675590ad0ceb4a2d662ab2b882753116f1a6de86591b5ec362bdbda27e46da50d309f93a4c5b13320cb5dc7f95f0cb4cc57d3f6959d13f069b7a488a52b541)
(br 94
(br 222
(k 9 18 0x5dcb598f1670c39425ad5b2a67a8284f553c184ce9ab0cf63ca50d899d2d637e83b1e1cec3861ace2d677a6299830475a361a6988989aaa388d96b25e6256314756c28e8396b15b46c6a83ac69a0e5fc97a6258d3f061ab60c530cb597958d3906c4cba1e2a6b39860cba5e608d55e499a9616b31e6a88f8c791f18a3dd8918959c34cb391f304314d546c1d68d8d51c6978625c1085ad643cc52ce9ca9eb48bd8bb9a60879de3366cd7b53d7f15318683846cb3a66ce8b48748579aa9f8a9ac60e91aa9f9775ed6b1770839a63bd330ef18aa78629695ad3916b5e5590b18c71ee8781ce65d8958c2d4acaee0b52c6bfab65bc31c5dd331774fca3ad6748ac8c38ad2d63a45e58958c54c619875bc34a658b19ce18e74a668382a6b797743cb5838d6b4fd2f15331e312ad8cdab218f62436c67aa6b185eccd99e1fe628c33123126d8549c620e69ad68da92061d1b53c7584fd4725e98ad25ec4bd6f12f0d359d771390a56245dc5dce93ac4cc295390d346d1312f18f16659d393d55b18716f21c31eb496f0cf4fc69a9e27e1b633c69a9e5789994f30c61ca79ea2f6bb9135ad41)
(k 9 17 0x1b10914c41aa8d8a3a0e7a89f97b2965a4a7a825641eaa09594e46746756b0c39860c74cc9fad65cc65ce8ac62e6c4b6233a33ab58cea36ac8302b5a7e27eac899a96b484ccb597b5653916b19f57c44d6706a5135cc5ed6729e294b5a721ea5ac52ad2a08aa26620e4584fd9d1cd46c711532366db3e5dd9d57ca788f8550d2459aa1aa9f94b2ded4b3a3a549038b7ec08a386da7e5bc3a46a8a98ceb7e99a9208b6b5632960839773a54943d3113133a52d672f2d88b58b5ace1428dab229658c674a593f4c42a6998c7a62282ce92253c1855914128e33a27e43cd54c4266675316cc4fd8113327eb194f11b564711310a5262266acb3a53cc15a434cbd8698d229653c2eedf8a5b5259d413d459cb186db3ab4859d4124439cb48d59de33a6997b56442ca54e49d0910b1b12988625631314fd0b35a1aa2367aad20859ad41c978e20e2b4b02362a0959059cf52d258dad4e4b50bb94f5bc57cb58b19cd6241336fcf53526a8af8a53a549099a92bc86053f0c133ea3ad206987499e9fad6ac8ac9772d62b2b19410bbab6bc8aca9e9c861c9fabe113236c0ad616b6046c5a95bc2eebd8afa7e5ad410b5a7e46d591590eeb02b59415a45dc5dd792b25a539675a5))
(k 9 14 0x1fe588d52e260430c698cb1ea604196999821ea6aad22720eb4ccc539cc11aa6254b1e93129c8b5a7eb4863c5ecff2c42c4cb1aaa0b7a2663465dd5f1794e42365287aab62a46aa82d2874839d1334c6a83fc619621fe62b7a18a09131452a261135ad811aa27e98b4aa482944e4d898152ca9af22a63021074c5534cc6c43553311b25ebca962961eaa98ff4e56905dd3f5ac1eeb5ad227e1de59daf6655357cc359c608c55a53313318aa584ccc54e42bea5af2ac852c31465a667485dce9196b58bb9862960c352d310c3ad6565330b5a62724d8aee20e30e8d94b44cd55242946c5773322be2bea593f1b15ec3fd3327e628d56941cead8ff2a69cb521d2355bd034c54cd541d330d54fc4bd4b3d427e54caf94b16943cd54c5412741bd2725a4314913fc16931457d492442453944c5c4b4831430cd55249c922b182d28398a34c5a4a494b32c16440a722c42ceb48c31072c699820e59b62a48ad96916954c6c54928ebc9aa7a85a8bc87116aa489f94b3058113f1d254cbb87bac6d89aaa495f0d8ad2a3a665e41696c4bc9aa3054b2829893ad684e54112114924454d3757d3327e52c4cd991334e559149133564c0922ce818aa4b626042a69caf250432c9c8d51592826d8a594134d9d3d432c4fca5b3a1a6362a5963069a0e9990f524aca624e8a4874b023d439c48a725a81ab5dcc7ab614a61d4f4e4a39533d5790cb1390c552d9d16314f33a9f8bfa968f8d18205332f2ce8a7afe739772d69c93f2965ec42cb518a5085acb52f27a5815642de98853d3f2964e56714a1fece8838859895e55b2a62d6b3a725ec20ead883aa69994b3d54113325e20e0c341c8d8ea6989899216b21e6588dafe624db0d31927484685acc71a64883250f56422c629793d421e6d94a19d294294e938c3d02ccf538c1d2b1a6213f38d5915910758ce72d5496f4ad))))))))))))))
(vacT 120))))))
(vacT 274)))⟩

theorem closed0 : ClosedP 2 [(277, true), (278, false), (141, true)] (rootT 2) := closedAll.1
theorem closed1 : ClosedP 2 [(276, true), (277, false), (278, false), (120, true)] (rootT 2) := closedAll.2.1
theorem closed2 : ClosedP 2 [(275, true), (276, false), (277, false), (278, false), (141, true)] (rootT 2) := closedAll.2.2.1
theorem closed3 : ClosedP 2 [(274, true), (275, false), (276, false), (277, false), (278, false), (120, true)] (rootT 2) := closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c he hl hr h0 hne hav
  rcases he with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3, e4⟩ | ⟨e0, e1, e2, e3, e4, e5⟩
  · exact useT (by decide) closed0 (by simp [e0, e1, e2]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closed1 (by simp [e0, e1, e2, e3]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closed2 (by simp [e0, e1, e2, e3, e4]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closed3 (by simp [e0, e1, e2, e3, e4, e5]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

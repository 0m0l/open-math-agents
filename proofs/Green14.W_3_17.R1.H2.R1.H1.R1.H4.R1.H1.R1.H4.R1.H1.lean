import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1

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
theorem closed0 : ClosedP 2 [(274, true), (275, false), (276, false), (277, false), (278, false), (120, false)] (rootT 2) :=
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
(vacF 120)
(up (br 144
(br 162
(br 182
(br 186
(k 6 8 0x30ecdb52e88768c1b0ec08db865b02b586dd6b1b766d991670cead6abb4219b714d49a137abc8bb99b31e68591)
(br 226
(k 9 15 0x5ecb88669673025bd8f0dd14353c8db0618f46d5b0cfa3631adb83b466a36c096f54c37e5e419a69a9ec78de93f6cc1da66ae2ab85c4b59821ce5c8ab8e70c79d62d6ad95725e548d10c3305a11d42366192f143186ab94a768c199d19d5ac2aeb5971574cd03ecdb3045e46490a3d42f2ab8e731e68841d5d182668da0c23421a432ca533a1a91c4a111f142142b89a1304550678978e72ae60942368769831836a455caeae21da53caeb4212f6a4b89a15ac85375a5076dab36e3226a59f2de605671a92f2645bd0695791ba2f2c8b7a18234415abc98637a42d6b41c604f955c18f5e4c8aae31e31ebca365ad5b5f446c236a998e1a6b38e705d1ba7b9570a915d0a12ba6eb522baa4b7a2f2126ae96b41c53cbc9f20d330246d531bf59cb59571d15243e429442854c8530456a0ebcbce2d641c41ceb0b5a0e69838dc155d5b0304f359cbf92f2360a33b67694f2baab8375572ce29e6691b1eea18578f515d674a4853cc71eec087caae2ce55c53cc31febdad625e50c8db06d0b3614a3340f4b4ab889d860ae2aeb7a644dd0a7b7a7583756702e5b35c4cd8d9b1e5ad5741c30659d911b3704b595717d12f3ad790cd3e5cb1811815c460d4f10b23639d8f0d2ae260557171302b5a7e1fe336ab871b1e2aece84ecc7b3a60c66d573cc42ce08f95ac5ad0756d87)
(br 206
(k 9 17 0x66cd48d496b1d11a92aeb5af2f4b4a2bac391a19b2145ad990ff5e45d036db7664ad15d16b0eb1f53f0c12aead99216b1571e959579694ae883b0e27e3acc91792b4c8b7a19b5ac55c79aba15b0eb1ceae95766cc1322d0866c569820d4982cd977574b11a530e7c8569ea1e91791a9244493220489761ee61c8566427e2ec856a45dcc3b22448fa3046f46642d655cf32ee39da5073956bc8d4b36609912342a44899118256866d6f1571b75acbe9221bd55cc6b22d09a21fe3bc3048793f1a644836c5796e3a227ecc9911e618683871ace20e3455b2241d60f31b6b2844afa6182144995b3ccd16645f4b28a71a25ddc1305870c389fb666fc72c5cd3f6a5dd1f239634a9f8f90b9a7e16e7cb52f482b62162ceb2a7e7998d07d18634577225c10db0ff352332689e66085ec916056b1771536a4c0aba1566342fadb865b020d366c77af6b58bb9e9574c8b4266861cd10f4b0ebe8be9491a2e0861cd174418218246885345a903458f2eec3b220705991997a57d352644e899b306c398619a69418621e61c7d1a2204cd085324508578c3305a90af0a116720e2369790f774f286a4dbb0ef499a3ba1c16fc43d5b182be97615b157305e9695995ac30e352beace1a55ad49167644fb09785eccd66c2faabb6eb59911a2d082acbdb4207bafe61c87ad654da9574dd)
(k 9 17 0x25e1a53cd3f07da5e759927044fcd0b221571ea2ba3ec85684685c114f644b918314f64463c214a49571ea29491684d10286c3ae2d686ed652b65fc32c61d653440ba50ad6cc8bc833571382c69522f62b658ca799ad082ee5fd7d76c2e6bf9436ac6ad8d18f6b4664bcb3e1ead09761436856f14915732e342cf98131a70410ad08e0b02cdad66446446446458f7046458119b1673367ab422ce684509492e2634dd53c4fc60468b423226e9f6f695a3525bcd68b7b82684595990ccad6668768a98a9afeed8bfaba20e39c7ba862cab58575a155c41c979575bd9b0cd165664595c12ba2babc8b5b522feb7b0e0993cc2ca3a86890a1a4cd1791ceab97f25ea78ab9e61a12e2ababa2ca63cd10fb1a25946cc32cf31a6332b29deb58758e750c8d0b33660d09de618db55c30c6dad623e6988f96b0b5b42c58fb3cc345431432d655d791b42aebe8abb1e276b59da157214b58a1375a50d4b7a65c6dcb79975e42ee55cbf9761da66b322aed08594bfa3631e5952f08fb061bac7a862fe1a6cb853dd363d576941772ca66b32079af274d570ab97174dbb0be9e6bf874d5766420e36ce997955d4369427e41d2f10750c47c9dafed4b0f0a86ac5fd3b31ed09d137a2d6e0839da15f40dd63d4f2d629e3ed716942862babfb365ac66d8314f336c78b58a15f5a97b4c1))))
(br 161
(br 188
(k 8 14 0x1da7a8c7b3a1672ae5d84b9520f30f36fd5725ea595a15a17614b2b5bd33c5bc2b4cf5f419e6ab3a16723434c6d8ef2b43cc77afa02693abe9ce2ae37e8f8a7b36196978e73b4c16841667b8ab0ce9763dcd50e31aa618c69aa15abe8deb3a30c9739433e3967798f25c675a534c1ee6894a1aa1aa5f4ce9de19d30ce7156568ed33a3ec798ce9ce68812a5c9ce34a7b8ef34cc11b12ae5698d52c3054b2547a8664d8aae56afa16752d9d0c898f2fa568f533a9c8be855d7d6c4d099d5bc5f47688eb3ad299ebb8b78738f759c30d5712f1ee3bc09a1b4e7304ce872adebe83044dafa678738a79a68e9f21ee014abe99e60aae564ef0bb39c1f430cc10c12b43dcd136c46c579a50c6b4a36cf70f75bc5bcbb95916f5acc79766a8bb96b0ad1a53d4a91772d65d87a8ad4e4d341c3945c8979da2ee61ca596f3045f4b78e720e1823b4618cf4bd63030e76ae27398f53ceb)
(k 9 19 0xed7b5c50ad352de8714f50ed322f28ad6b423ee28d56341dad68f53226f5d911f0c34bc3358f0a939d8b38c758e763c6ad8332232e334c6b361db2a58707b9b137425c4a82ddaf374c10970dd304d50c1335a553c3d43d41af3dd8332d4f31eb783dd635ac6ac8f883b0e1d6738b79eea98568a79aa0d4a9e73839d4f63cc152c2163bc374e763c13e3bc73b1e2fecd9973b41821aa3047b9ba1827687696a335a51b3336685db0e752d870a107695256b22abb9ab8832e568c7976de9ad2de1da2d6fe8769ead48fe8a99872b5910b587bb622ed6716b61c59d6f0fb30e3243dd6b1af5bd5302b4c334263db118f2ee30ed09a2abb3aba866ccb9a15d4e685c5cd63432eb8b4a2f60f505baf633caf33419ebd976839631a137a694c68d785dafece9ee11d2ec2ed0b08eb3a176c797769416ed78d298d674cd1070ce99e668f766d3f5ac5fc2fe5ccdd0ad674c69ee34a0b734460b3abb833d9d18d39d673ed59069a0e0cf41d6f16f1767b8674bb2de1767b8d319d335770c3a5e25e7b91f097b5e63cb598741c4bc8f8f71396657f0c7b0e39c1c43b4c14bc8fb5213973439c3ac548dd4bc4bcbb9eed8868a0ec8ac60c79ce0c139d874bc8fa961773dc6bcbb8ed39c8f9075641a23b4704dd30439ce519a0ed39c1ba739f65d8c79a616f37471852cce9821829c9ce5782bc699ce0c139cbb0fb5bccf0f50f333412e618d316b2bc35661b0e6e85d9a239d070e72ee0dd675391bf5bc4e4b7b2216b2edc13dd6705dd9911f66d731c162c0e56bcc11af19e6e820ebb8dd1e639c9d0fa7cb3a1922a5910f70b7182738738b90db28d070f31af304d08609071ce1c4dd6c439c35e5b8e09ce3dc5bd916c5770f729639c3746446d06f034b223695a1c5b133cd117133a3626fc755a10c36e5770cd5240cd675770d8aee568674a5aee334c1705870c11a10e7336e6851b22678375b15dced55d7d))
(br 133
(br 110
(k 7 14 0x30c30c8388396719d574d327e7985dcc397b574cc80b16c4711c1176568879826195d5f447d7118764419a3057153d571710c38d88c5982abafa5c4c30bb3ec644c5ac62e2a7a5e21e2e614a31c5d8d359ca799625e32ca10c11c16c45ccbeb32284ac97d1cca71966687993621e5bc679865ed9d0cf5745cd7155c33433a29ccd176ac98d63c1763942a4d3674cc95d5256b)
(br 86
(k 8 13 0x7056f18733430e116b599a25c61c61cb995b47c4795211f2a57934c2725789c9a631c21eb59870b5aca55d3f1392ae4bc55d3f2a42a54f334e318729e0c75ad3f36c1b6609f617d0ab89728cdb3045781b661aae5d8c709c89731cd519d18b47c3826747d316b583055715b1655bc20eb29712eeabb0e20e18e55d5b316b59861817054f334ef05298616b56ccb2ae33c55ca48abaf218368460b3ab7833d2f2f22ae5292e2ae19e978618af3bc2f2ab92f31d3909c96b6742ec55cb7b3a1de9caf217933c30d2f6442ae5ada114ac08c097933ac691a2b22b26455713f63467581076d576f57910f362de98625d5b342186bb8334c3305570c35bd7d1575cc3bc55d872de53d390bbafa53c2fac099131ab3831a31d876cc2ccb731e19ebeaca5cd2f704e5)
(k 9 16 0x6d93a0d32346388d1322c44e9a61a1274c757439cbb0bb30e5e51d3541863ec73aea13633639c9d574428b58b586188b3ccd51a615e7391a1f630e73a3a6082c5570c327455cc10c113ab59ca166394684b59de059aceb59c60e35dcc18b2ae654c4bd672a434893142214284b29aa20e658c15ac3bd5d29c34c578c108a1822a43e4608ea2ba4486a1124e8ae8350cb5ac4991a2ae177304ef284c33359d18110713a2f260860ad6c686c5992e21c65ad813226686096f19a8e85956b2aebe8b18d88c59793050710729e6685bcd51ca0a12ca6a99a19a5bc6398f3056b09d0c1474354508a798b304cd55dcd1632d617d2f260860b422d55757426439c6d8d52141de34a5bd792ba608609a646830cb79aa1a6ae93a2fa354b10c139441c33c594d55ac32c838d51072ae20e449671426098666b3a2685e4d50e31ca41db12722745e56b0c91b11572f29c9ca0cf39455ce73057d09d04c9aa2749c9ca3245e4ab89b026cb755c5e57b0e50a917677ad66189d2fa60b3a19d2d66095716f0e73045d9aa8e92a0cb1e6648ba8b5b3a0aba3abc9750c3abad08c38c39796f59d322638ae9766a8ab8594f32ba6446859d35441c41c41c8b1390c36755b61c674428d51464e883883ad6272bb85cd071653e59d2bc5c461d9d4fcef16319d2bc598b5863aaead8c899d4fce33341b1605cd12f6b42ee9cafa2faba82d6449871226689d0f92659d3947d)))
(br 119
(br 206
(k 9 17 0x658d51653e4354e50798eb34cc19822b6136ab96f33c23abc879851af234cb98cd5dc61c1b634ccd41c758a599e1073fd3f0cd3e460cbc982b2852cd5564a7060afa2eeba96517720e55d731652eeb7841cd519e1aa7c8ab9773945bcad9770ad55c5948d305790192699e660d5b0609e6a583fd653422b6be9835bc16ebb82b4668e53057d55d8730c3cc609a530e799e6c1b2234a61d7f07d5cd3f0475a520ec38c8b6ead862d871774bd4b5946c46dd5b5d42ca838ad9825dcd0ade0bebb62eed2ab651cb986795b182a596f5e42b5591a12ca2eec38bbafa15a19e12aacb5e19ea38bb88d3057955cd10304f35fcc1860a9619e3cc564c15dc0f34fd651d63e5730639e660d6f3ec234568c90cf10f2ea2ca6353f34441c659a6548c696535472865854aae1e62bc2bca95941872b661b6e5685493a608678cb09f9771f44686788d2b4d10619772b4e505791a11a6189d304bb1a12ee5ec304bd9e61f2c1ade6042b6448449f218660977063bc6474bbab2634c0841cd31872ee8787287cb0e305b7050b821a55dd8b55c1e6bbade2fe61c5dcc1b32332c6a7eb285dd490ecb32b28d35eccd5ac2f65ddbd0b5922d0850ab611a678684cf1a141c2de5acc3b425940d43eaee548ac94220e5dcb5912668ad8cf19a41c2344289a1a141c3dd770bba0e448fa6884496217b2d6d08cf3241e6b797b1b317b3cd77159146bf86bda93626856b0f32d6c1855d7b1475fc3cd7752c68435a7997751c6856b17960d873055d)
(br 86
(k 9 17 0x1cd1ca39a698de8728d3176c8981594272645656342ec608d35c439455cc10a30618d314728d5752c56cab855ddb5eca597636634d396f453d8d23abc81a26e5bd524d88ad8e6afa7158116b1831875ac56d7d735a114f5c42b6c0aca27e56c316ab91e29e3b4a11f6c885f5b91876f43b5911f6ba836d5b1a22ee698ab8d333c06f30c67aae838ab97f30662c55d8731e31eb298215b734baae62ee1a630cc115741d970284cf30433c609da4757b5e45ac33c9f9915958d2a4684b88c5b022b25c4c09420b2afe609f61b9734d889cb422b228c0d32a58f32eed8c7a72de86aa3a2ae0d155ca91bd3429c96f5f4564bbb1abc833edb8db85acc1b6edeb2e4e4d0af2ec8ba8e49a1316be8698beadebc82ae76a3e1dabcb02285491c40fb4fc32261cb9afe5bcd517f3cc2f2979820c35dcb9a722de6c45ccd12f283aca2ee31e5dd3917918f61d650c15f45e50756c52c6f58f18f30219a8e8c3838c79af2c7b7ab28182ad90719e332bbaf20f3186838bc99e11e60b62be85f579685570356ab96f5f48e8c797f6f5792723ed5911d13f20e3dc8eb025659f32e1421e460b3261cd0b9a2f2de8c08de8c16656516f0511773023c889664c58979776857d0d89975958d5adc1)
(k 9 18 0xd125e1e6574be92f3043347695d1795f5570d799a31a2debe982b582c58114b5c4305650ae982bcb6235a12f52d8d23a6a85c8688e20639a2389e60e2838a795b2de2f2575792de5c4c30cd63d572fe16531e61c13abcafaab87695d5fc31ebc97d56cf30335714bd830cb2ba11ab28cd5acc11571d95e4c695906199ab28594cd13f342c6ad66ab9a5d44d1b11a216b5e4ab81cd571655acb78b2ab6e69822f29c87285e4d3304304c91aa4e8b896b062cc17356523416e6486490a12e5bcc89aa3451d25427ed88395750eb3245d4d11653352f09f8d4876b225e57514a1c4c73cc23ab58ed16b2ead8996165324668bab5a2b67695d214162335650d097d3455d2ea83818ebc9714745c4bc8d2aee2d6d0aba06d1f2b28e6ae220e292d0aba6697535456c28462da91590b5942c0b82644cd162112728224c899a19ad097219a2b6ae9aa9c8fa2ea5c41cd4bcbf8b2a7239aabb0e31639ab8a9e668ab8ba986be81874e5812e21af6c5652fa66ad60225b11f57d344bc81a6bb86397556ca902dc9f952ab97610a4e4cd3b4f5)))
(br 105
(br 156
(k 8 14 0xc16743056b2ee674be9910955e45ecc798b59c674e708d23ccf55c2542e8ce8951ea3748d07aaee3749d0264b5b1ebb8cf2b4f70c389354c6785f56716561dbf0be99e2fa59dbf5dc56cb999133ac787a8c795abc8ce8dd15eaea0e3221657058706eae6ce8c39531815ad790e7a760dd4eca9b0ec583b57917762d8f07695a19ace81a457b166eaae1c62ba30cdd1ce04995a619dab3855c5ad3b62c5ac9daf22765e459ae62d6bb8ceab619e15e15e61ad639d6765d0f0adad65dcc882b58f2ee15ac08950759522b4f55e54f)
(br 171
(k 9 14 0xdd2fc7c8b5a0e33a33aae841d815cc39d4b5e45745758f1cea5af24fc6657318b6445e441c7cae663c60466a7ece8d61b1302c88b59811813359d29633aaeace2b661ca7967076b026657917d2ea5e58b0cd6444fd9d0d899a3b4644dd2ba1ba5759d5cd1f0ed2ba59c5758b1a13025757915d0a711f574a5b0e1674fd6b2e6ceaf62ba1cea588397910f6745919d1ba322675810cf33aa58ceabab382e5811810f53b46059d2a4134ceaba1f226c3d5073340c133ce752c8f0ed2a60cd66c54ca936c13e76a8e8fb2e19a0cd6640ad684ccb7e304d10dd186c599a52c1b4ad1866e8f95cc392c5ad614b2b42d63499ab3b6229630441ca595ac3afa3222fa2fa568beb221823e59d33433ad8a96b28334ad16b1b161d7d33ac085dc7c8c10c10359e63c86d11a67a96475797043d4c887a8d5182c58e6a3e5e41a25e43055d234574b50ad93f2d4609da3546689a1824a8ae9772e65f4b8991374334334c10a33445f4549ba5e418266aba18b594316b2ad65ccc89810c15e48d675a5)
(k 9 15 0x1ea28e549810b915a18b2b4c895215abc8678ae9ee1872f2ad96718b2f6aea8e0adb0e5486eb4a60430e6899a33e5ecb984eda161d5d47c56408d61da519ab29674fd9d3cc29c2ba579c632c354f90ae9aa6e86a8dd13f0f519e15a5cace32cbb3021aaae9ee1672ba674bc8bc9674ecf7196608a79f65254756d8731e28ecf97b047a7e5b86098e1734fcbdaee33e33a9f99e33e18d0cf6745799a9face17727e3995d18159cf73cd6b0cd97154c644cdaca2f2c78c08b299ebb8524b298133d6b14f2ba1325c89a254684aeb3a15e56b0215b27c5e54f3d42cc31e67cbf5e4cb51c0af52c6685fb02a3ace2d618f56c59c6954f5ad810fb2ce5cd711772b659c66c7db3aac8cd8b32d631a7d87db3a59c2b45a99ab2a7e18f0b2b3aa98b998b292b58ceabac38a784a99d0e32b5655dc0f919eb29495acae98f05bacabbb2e1815ac3b55309330caeace878678be9862ee182e685494b09b6044895a76861861aee2ee59caf3747a863d4f18b51ca997336c30e0b76ecceaeead95315315d5dc33ebc8ceaf65dcbaab63622b2ce9712eac5a8e2ba2ba4b8768b51a2574cd59cf347d1b0c7af25dca98c0ace2b659d871a506696e2ee5e4c3b6630ec7ac651c5dcc087a99a19a6eace1522ca6698154db10734c11346eaba0f52a42fa7ab02ba851965016e66986605676c42fa1825f5a519aad9672a619ac0b0e1532a42ca46b4a60579061a3e5ec4684e9aa3445dcb39ba2f66686a95eaeb3a0aea92172b28ae9966a859cbb3e45743165745cb4ac38d2b3e5ecf315d0c32ecdd0af1961baa49521e630e4fd490f32bc3cccb3342e4668ad6040dd59cbb8b9b1e5d819ebb976be85497d7242e5810a711e11e6758f0ad1aa5784888908967ccf33423411a6a8d167462cdd694f55ad07)))
(br 189
(br 91
(k 8 12 0xe298d3228e89d0ed5d4d499132430ce515d354668fa31a2ba6447d1910e51da4c8c15f5e508b0d538c2ec679da33430c3fcb323e32c3fccf1790b333cf71f67295a19e1d6768719861393b4cd14f3543b43addd5e4f50ad1823325ad5914f085694ac8c396b5745758d1c5073ace60afad483555d0ed152bea920d5142a79871f6c89ba25e4eca3860b1e60c3741eed29aa335870c126441c41d5b0ff0bb39d670e755cc31873426b41aabc8eb19ab294706cc71b5e33da15dd5d04fc519ee6a8ff19e3062ccae8b7a0e6e86a87b976394e30ae9ba334f35ac0f715e30cbb59d7d2ba6e8cf1d61ba72859d832ee5acc13ed9d)
(k 9 14 0x1792ba5ac2d4ed32c2b4cf0deaca15ac69ca3345c4c69ba17179452cee95d31abc81e65ad5d6a4dd12a608de9ad1bd3dac898d0798f720e56af216b6a46847d574d51651816b4c695d1ba9c81ca6188389c90730ccd0e51073556b0c32d66083fcc119e7daca07999ab5b0234219e30c5acd08f90a133caf35476c728f92c4354678e713b2b65bceb305790a38b29835e42cda11a1334eb0f3236236679c60eb1861d12bc61982334cdb42342b59ba1473cc2ece71ee342b59aaaeb3a0a498639cce8ce8ed3cccf0ae8c3304cb0c10579827d95d3742ec7f8cf38c33a1f4ae9960a1234674951da678ba99d324574738b1a5e6e83755d41ceb07987f8a39e63ad5d0f35ad9d07fb0e5ac6e8b59e65685246eaba8387595d1da6099a548142ce87d3ac0ad6f5793d415a609da1ea3ecc12ba6747a9d6182768be95a6785f81f4eb33a7f8cf1f628e55cce9e6648a78ed19e3162cc1668d8c147c5699d3cccd0cb0bb986302678cd46cba8c38c0a9e9c873aae72825e5d8cf30e7b88398739ca78668f75ac33c41c7d5742b42549c9825741f44b83eaba7b82bc7d17f5accd3ccd5070557272be94f065dc15f56b16b3ec5fc9796b5c46a58d0a396b6a45257d083a92d0aba14720eae8c32ae5f45f4aead625e7db3a0a153cad8fb14f55d913749b))
(br 91
(k 9 20 0x17d0f759ca38ac92f2761ceb38b8a9e6184bc83ade2cc831652ba53cab9462fe31e16553d7f2ee5743dcbb8c759c5fcbb8b2b0e9fb5619e3755738c51c29e5dd1b38c3867f90730d5b0bb94f15ed7ad625e4e430e9c96b31c53cb396b3dc2725d55b1795ad0f1812ea9f83756716751cbb8878ff2cead8b2a7e8db0630e2d629e59d8710f17d3746d91f55c53cab95b20e36d1b30c3dc46cc33ec1f615d51d7960ceb16b08b08b39c8f8db55c43dab1c33dc9f90625e2d6c38b39c316b61cf71752765dd0f01da7fafa5ad5b28e8d836d8712f3b53f2cc70c7585dcf729ed586e8f91d6c384e54f31c4bd3f0af0579ce63aae29e574b595716b1654fd8746ce36cc47c2eed894f64439d872ce37a41cc88f931a6e5790cb1c61967b8bb96b1ce838b58f70cb43c738e335476cb596f5d43068f8bcaee5acc78bc9755251b0e327663d576bd6308d9fe1cabb8fb0d13dc4e4e70f74fc56c8d9b60c73d4b58668499ee6a8e741c0e543cc31791ca5accb0f71ca6d8658db334f916f17721e4fd1b2fe236ce8668c32ba838668ed2ba9c9d62ae5bc1429cb9a19955c3edab12f5bd7d3225c459d8d0bbb3a2e2d498d1a95f55d37573060836c850c32ba7599a354344304972d651c52491344678af152798eb1c63543accd2359d0b296a2a427e648ed214448b29f20ae8fb3acc914910727eb29a21427693227e15d2ece713f3dc7c9aa2ba15b2d6469771126889f9922ba5accd0cd07999ab29f2ce876a723e82345e45d9aace80fa639521912a4bc90a15238891132284152639a2768112768d51d6d791f0d10f35ac6c4c3912ce99a7a85940f26a839c68aca60b3a468ceafa4a81c536255ce323e25e7dae2a78d8ae65bcad86bd715ac55c5ccad86655b1f59d1575257d0bb85ccf723a5dd9d5ac7dab20c1afe2a8b891a674284b88ce8f76c5730b9afe30eb897d6a4186b58d55255d375a5)
(k 9 15 0xcd1f50f14f374609b633cf9020e5aca791f2b4db33429e3751b16b186838ad9fe639ea1b67d87f88f8418c316b2cc568a32727f98e0b33742c67f87f9661426195a1427d99e0bc95346cc715728e609b67685dc1f2b586694f5dca712f2bcbcb1e5c4b897566d571572ca9787dad629e594ceaee678bb8568c59752d4ce99e1625dcc70cf2bd4746c51c2ee8d99e19a97a7e3fc1722d65797933c29e5951b172132579b63fc296599862d615e8d8c35dc5e4b886353f5945ad774bd0f38c29653d0f07699e36c30ccb1c65cc5ccdd55c1ba6099118f634baac62ee0a7aae6e9962ae5d4c131ce70ae8ae9ce334a78c70c10c1334b19fe0cb30c519532ea58ccf4e41821865f4c919ab28335712f212a3758d53d2f0a133a36c334c10b290e1424b8af32451ccb16319a30c6d87198351c2f236d4f54c53d3f31c978978a716330c58cdb43c56c67553066b3aae96333d1b1732b658c334aeaa62ba58ca998619d3057941ceb))))))))
(br 174
(br 156
(br 172
(k 8 13 0xb78e8afe1832f65cdd91cd0c52f473cecbaac5b425d431a67ccdafe62d7d0e719e39e668c562c335772fe7781b35a55762cb39a617f39c1e6c597f33455cbf96f3050b0bb8e72f45ccbb9a61a6759c52eeecb7a4487794206a284c13345fcb49832e634cdd1732ee0af3ad7f1de62b2ece82f57331a0c15dc2ee5e8c562c2f467cc55ccc1b3ad285dd6f19b59c2a6699c69b9d66743acdd0d33ddab0eb314bd14f1ee6745f56732c6accb8d2b3a31abf8bf99d5d41676ad7716765d7d0c6ace66ccb97f5ece70c6ade33648d7b2fa9d862d2318b32ee58bfaee2ee1a665c7799a1a66e8bb97f1ba62b3a2f62ea5dd97685736a416739c59d9d2764e84dceb0cb53c2e658d370c71b35fd67063942a79ce29e5fcef314738d226434c5b9223925a89d17b2163dca1057b167787b8e72ca608779650c1284c534a6a82dc8918a20e0e49ee2a8c113a5b8738c1314a137585)
(k 9 16 0x7b85c98739c578b186ccc4b16e88c58c5afede8c58608bcac6af97217f54cb7873abed4857d5367ceb163352674cd0ce93710b55ce3076aae698dd16519d55cf3076961342ab9de1ceb18508678d28baa6ece88390f33a3dd732f4579651ce75aee32e306ce816ebb8669c6ce86ccbbb3a66c5dd833ac26cdb2f4694c4aca7f82f6cf9822e632c5b9763425845dd7955c1d6b98b9b4265c68434d770b93ac60af2af8628ce99a2be5d8335692b614233a61979305570ce97955cd3069aee75815ece8bb96962ccd1aa19d334c517619a1e6615a90c595e91982b79de1962dc15726d8b19f182bc98505e936305a96242dcb90ab9362e4d30c29aa2e638c69aee779eeeb8f714665c57857aee146c3875aa633a15f3ac26cdb04491e33a599a65e85ddbd3542bc32ed49966e8d21d61612dc234518b76a4dd1691ba15e7598a15e1dede8f73547d07696630e6d8738b71da34c758a331432e34cef354910d517719730a739a618a18a699de18a18a699d631661cdb2e42e6bd97d31a1dec58ceb2e61ccd43c1461671a439c57ceb1f4cb2f43acb90b399639c5c9822f657ccb967334ff4ec38c3bcc119a34c17e62c5b89b977314bd3ac3342dceb28433c5b8db1de5786a43e97a35216ebb9832bc60cb93dc352c498d2f660c1b3694b75dc66d851a905b95e6e98561c183614fb0bdb52509673046a466c66cb95e4c68cd85bb666ed7717960dd5057d630bbb5259c2e5794cc2e4d3304624699ee1da15e2a4dd0b70b95e4509821da3043b4bd16e182508af314eb6ace706eb9a2f2bb85e577172d285e589685571672de342bd8eb8ed5dc43c7b8af61c284cdb0a1fe1856a4db1da39a1427597a1266a86d9ba348b0862b9a0bd18ad0876aeed485bb0a4887187b9ba18632c684c53ac2dc2dcf73547d0d33422f2b495b19b32e60ceb06da1a7341d6d098a608c199b614b90ecb425a4cd4ed4f))
(br 157
(br 121
(k 9 16 0x304cd8cf9471bf33ebb9a62de0dd5bd77077aeebd95e2da34cbd9d61ba2dc51cbb9a65b4f706d9a5304c38375974dc2fd471fe23e3341de66aee146a383e88f8b73746d8779aab78684738ff066af6a3982c395e28e1cec38c38c38d0af6c283057b5a4136c3ab62b230c669ba8f88f8bda8e3bccf8dd18248d7734c5bc2b67f8bbadecb83fd9761c698b7ada14e35aa39772debd9d61422a45f8b7ab254c538ac95e6e8a99b6608b68539825883749b34c2a422cb12ca54cc917715e6a8c38b693665cd13dd9d1970919de65c2466686a9663757b2bc1baa39a62da36c699230c15dc182469ba2462fc2fcd3354f75ac34215e6e8d547c758b502bca916e6e8355232fa3fc5b96209b48cb509b2ee30eb69a27b812259d7b0932d636d8747c5ecef15b2ee9b8ff11f11f1aa579371deb785bcc3ada2d65ec9b1870d508f8de6e8aa578234af08d3fc1babd93630e48cb4ada348658db474f7305890bc97e2de30e34cbf3342fcaf08b0588b95e4d315e77817e688d09722f2674b695e9185b4a905fada4d857ab26e9ee33a2fa23ac48c4b3a5b43dd614342da86886972bc81b64d96d2fc4f8c496e17e73822d8b3bc6b1bd17d33aac8374b6ab2d286d96d196374738ef624a130557)
(k 9 15 0x5f859caf2dc35216eb18f72bcfb3747f80d25b4f71632da7fb122de51d1d0af30cdb1a616530c334bb18b48c698b6af61a67b9de0c119d5ec69891861aee2b669a1e7785dcef17b2ee4d8284a311a26cdd05eca31a6d485bab260851830450b525786e8fa1468eb12167614b919d5a4f73542ca624ff0c13bc69865cef43c1aac282dd8915e354dd3dccb13710f12334c334973bc51ce706e9232d64d89196930a5c9ee1d63bcb18b39a61a67b83fced17b39c7b839cc53ac3dcbd87d8c51d6919de3d842ce716d3ac335371d6919de1aa2c64d9ee29e698d296d3248f0bb1232f62ecef1a61a61aa5c91d2da7bad66081a6a79ee06749b3dcd55dc3126287baf69b869a8e5181a6bd9ce51c2bc2fa739a6b38738c1a8e7590f0eb28e3bd6f0c6ace625630b51726245bceb0bd2da2da3e8b55a43558507d374f732c3ac6e90f0af5bc7bb5e0bd6bcb79a56dd8906e8c12445ddd169456c60c60caf305af0b6adeb4b12312beb56356c08e89896145ac246b7b121de43c7597b1d72d25ccf75dc17b73c878f76bd8303ad371de35e7baee51c6b436c3dcdd6256f17728ec18bbaced5b3a1896dcc18625676bc60d4f08eb5e6b4b5adec696eb0831267433a699aa738354d33bc33a33a6998725ce35a40d50d55e4d317677ab60d317907d624f73552303dd79123674d51b63b4a305d9ce3dcbe815ec49b1674ac9aa6e8b48e3069b2e2d2ce92e0e356c39c7188525c4db4209738c69aee19d30e7ba4615e177674cb9875b4ac8cd374b70595671652b26282e5c3142618c59892f2a99ce18b312e686296134c18a69af21a162c508d35b4624bd8d32eece9de09b11d434d30d35b46ccb91590db5b45ca4654cf730557))
(br 165
(k 8 14 0x173142ac859a3a58c7190f08e98a6d86389199a17714948cc295e31c60ab27789b8d50eb0d539d7b47d8539c5ecd534a1aac48eb31453c53ce728e6986cc758c5b06609810c2982a79de0fb1d6608578d53bca317f1cf67c71ca3b0228e8e96318353c6cd6716716739d8932d610639c61968785a51d29e2ee1a6ac8b4a3a6a8dd39c1b353cbbad256c33a6699e77819d564509862b25c91d39c66c186bc98b2fa66c22d9d56430cceaee77982ab83359d17755c304e70bbb3a33ac08ce9814dc33d5717f0c129cff2a41528e832cc13fd89062d1d0cf35e6755955c334758af51cd30b91371575dc5c9821820fa285572c21522c431650982ce99a2ae03e99a6a8b95dc6095e29218e25d870b118e428a39962ee578659827f9de798878cb8ce98914f18b51cd338ccf15929e7d8312a7952166698ac98a6d8564bb9da1daaf9893fc17734ccf1fe7982be6254f2ee618cd3751b)
(br 155
(k 9 15 0x17369577584e297f61c2ee579872aece8356629631baa49811772c63fcbd14f55d890d2aee3ad7508eb0e58cce8acaaeb583bd590a9b562a635673b12b08758ff0579deacb3a18936c17b30ce753c186738629b6ac8d08bcab277aae60858ca91ba0aca666085daf617a37460ac673862899aee16e6e8c10c1335770b351c564c52a6cb8374891ab5955f0a995f18a6d8c1153375890c31772dca38c90dd39d7b3ac5cc5ec5ad3330e5ccff0c935e5e462a3a2aec5815e668c748d770d118262c668c51755cc33c32e669823159d564ef41c2f6598f719e41c39d6304d9eea78b18f729e6d82aeaf8ab85dafe629ceac87b873ac61570c55fcaf564dd0b738c674cd0578919cd28c478d49423285e48e98e17741c9195e3347d0c70b9304c505c9ee53c524b9a3ac286183e8bb95e3343352319e19a60ab2ce9de6a835e608b5474758a4860a3a182668739490e76f4335810c1594c48ceb6619ad29d6548608bb8d5b2e0bb93a305ab5fceb1592eeb788e97761c65cd9aae2aec496e0b955c3541ccb2986604565771726386758719d5bc62d570a1304cd3bcf3)
(br 153
(k 9 13 0xb697e35e73aae0c93ad7f0eb5bc1815fceb1727b8ababe0c717717f334f33fc3fcbb9ee2ee66c66d7917767c3fc3bc66ccd1d6bfb3a2b22ee7f8bd99ad78be866b5e0d36bd9d03ccff67475afecba0e1773ac192314eb3fc16e758688c53fcc7083b3a66833a6695941c759deb781aaac866cc33cc5f4cd1ce838dd06ea0e39d7755d4915f292216312342bb85e5af304e70858db30473b36ab83b465c65cc4b025fceb57c7b85e5970cb9d65a58154c17a639575dc19ac0875a927fa36a787b834cd53cc304ef0ab8609e6d58c2ad27383558b2fe5257717b604f319d3bccd0614615ab5d42eac2b022f230557564b90e30cdafe1721728db4a7b8ef1cea78698e317730a738bc9de3051d0bd9e6302b48b30f341c3bc674db3042cce73fc2becf97f17f69431d970bd6746946ccbf1832dc62cd305e9fe18e6054f0c72bc5bb2e1a95fcc297957d1b04d9530d319abb8f29775fc5dcac9bacb8ce8dd0bd5dda541c604604bb96e34cf33ad47)
(br 164
(br 117
(k 8 14 0xb785dda9366c385e85eb0e31589062b1251da503e96d3245b4bd0b358451cc50c18c199b51c60cad9475fd75674c49960c3ada3163dca95bcbb8668b71a633a5fd7b51cf305fd5f15f33d970db61c5cc56caf98e4d97f162162b785eabe16e668c198915f31cc565c58460d9d16f2c6c4b0e7f8b98594a93246e83245bade2dac3b067b867858d893fc35a68461d8958c69abea78ce8af8d319b2ccbd0ba97a2f6ce94233a5484d8a917a2dc60ccb1f434c27d5b3346e8598d30af60cc50a91a6152cd8d998a336bd8bcabe58a8e8d8132d89751f42759d07d28460c778ce8ce8fabd96d2be428325b11835845ec565a52da5dd9d0bdb3a5099a3061f42b6ce99a19aa395f19d5dca90c4af2179625e51cd2cc2be51cc1b6216326c63b12584bb8fa16f60c60d471835dc69b3a18961cceada5e8312b0b5e1891d75ed7719b5b59d37507)
(k 9 16 0x6a418ecda3631236638d9b18748c375830c396ebbac21ba5dc91aae0f332448d231de3bca3264739a23e8b50b709941c7197a19d0a36847d3543bc1a6c28c2891b3a7b9aa2fe7393a1ce628cd8509aa20e2ee39cb71aa34d9d0d51a6799baac8678ab8ab8cb1aab586a99d51cbb9c6236166b09ba16d38cdb20e0ceaeeb09571592ee6a848c48d771a6ce8ce977285073bc35468469aee2ae5bc2bc34257af634d776745dcb0b023065acb09775b4f33345bc798b7aea5dc5ec5d56f16f675070f346c1a66aabe132324684d519d2f4628629da1a1354dd55c43c8f8b7a0e21e5bcb9b2e10f5ac33ab58bd41d8706ead62b266ccf05ea0e16230e509bac492355c37461d071871a679aee1076248d8cb57d6d15f16139c61d0758c38c0c53748db125b82dcdd1ab5dd570b532c3bcd553c3548385ed613cc8d95736210f38cbb8ad841d8719e34d6b0af1a661d773bc65cb79873cd9d334c30d117a07d3445eb125f4675830c3aee60ccd091876966638599ee2dece87bb1265832cbb0cb31c33c5dca333432cf75ac3242eeba8b68b361cd10598b79166397b1612bccd02a5973125b4d13dcf30a918a0b30f7624b68cf3ccd146c36c3bc3bc8507d2ec1f4a911a688bd01f5b106ad835bcbf8579875dc29c60c895ed9d19d584ef33458ce741cff07f8e71ee598bb8b097f3126a8bb9e655c9705bcc70d517d3355717734c5dcbb3bc18e799fe0ff2cce356c31c1f45e4c48b73dc6acb189d0a13dd851766a8264d51ab274d307d2a41f4b51831ce1ee5e4d32f460c7786a942648f299a838cd8d8aca18a61411b53cd366d890584d311b38d9b51c355771770d56ccc29891861ceb18669e6d7858cd99aaaf97d33d1d))
(k 9 14 0x548d31aa718d498b33a15e2f6ce96e0af5ed9711f11f674579a6798c09571571a52ae518519a65ecc3b3a7781b35e55731c66cd28ab9de7b88d826aae608ba8bcaae698608c58ab9dece86a8798c16748dafe66831cef55c718ef0dd3cc1ba799a6bb855cef0b738c6993e2fe3bc3cd1f0d318a2de334ef32ece81deceafe62c60aae6a8bd8c59b355c60c799822ea674d339caf56439c1ce6986986db0e3dc71b4a3bd611ab46c362719616054f0e3067aae19a3bd8134c34cdb0d3157302778869cd30ad29ee0f73546090717534c6ccc58c155c33669ac273a3a33a17b3047183357b3ccaf0e71e632cc70bd8c717a11a2f4cf3b460ccb1b68d8f73fc3cc29ee288eb0a38ac586a4cb5fd1b0bf996615b10cb21a615750bf8ef32c61cbb98b6956118b2ee0af41c60c57a3632cc505e9975dcb705eaee20e2bd8b34c584336ac996778798b719f19b564cb19b0ff19ebb8cd8d362d1b6cc48cb48745a55dc7458717766d7b674694698769792c21ab5d4bdafe65865d831ab57c60d7b1a654d070c131619d3755918b2e4f339c1796c4c2a0e32e2a68397b67457c54cbd97741cc3afe062afed9862af262c31462d5f614264bf8734c50c55e4c2b625d5971771976bc34c65cc566cc3b3a1856c4bc8e1b3abda3617f3246757b19d334f3065b6633a5b832db331561604eb)))))))
(br 178
(br 167
(br 171
(k 9 17 0xc799b0c79b61b633d8907a98f5e5b71895c4a91b110b15b7059b12f1c156cf28c3b62cb82d4e31b634c66ce5625810f91ca312246699c61b633cef52c65c34ccb98f18f6d462b6231e1c636eda9522c67058106db66a5b120f536236ec495260462439d8f52d790c7b12305a50f51ca604718e72a4c4831ce31a6d2a7e14b0b7152639c636c52ce548c16e32d0b0ad9ca6d8e725c1caa58394ad2c2625812de1a636c7b952678918d32d660434cb73e4564c48acb4a60b9a5e8b18694c139c30cef0d7b121de30e63ce731452d8b2f269a3a16e36c42c2e4c09a6624e50d30b96942e4b739c2dcac94b1522442458138d0d1613620cb42da51cd644644336c098f34a6452310b18ab18c098b34cdb11f3d4362c090b06f5b160597067a1634d91050a1662c354d321ad29c618a1813159b31e0d330450b4a2c2c58c5b227799a1b7624356c898f3361ab644cdb82f69b530232e356c38c4b36de87a8e98d32f2778699ce27e584e36956d)
(k 9 16 0x608cd65cc88dbb1a18d305690f7604394668c10cb982197305c16356f16913f1694744fccd2da27ec69821823956f694146b482e58d067a1616ed2a1a18e62a7e1b615948caf1eab7885885adeb18c58c396f3bc8699a07a8c5183334868d34fda504fd91334d2b1a19ab18868d299a2b236266b1ab7ad66a8bf9671ad13f6bc34c91b5632d810b712318938c334c09a69f8c09d6db86acb71a616d33660860aee0c13356b0758fb48c71afe2da5acc49812ee24638d7f2dd3f6946c4c88718ddada43448d8d3563ece9ada63438d0d2dc14e3bd231c66cccd6947e463416ed9b4ae891d2dadb8d59a51ab48d8161c23a335b118769434d8d0ad0c5334ef1a51d1635890e51a6316778779c639cd50e72ce61466d8d0e763c39d8332d4b0c487796e42c6b56d60c0eb2ddaf694304624eb0cd18a77830ed5b4ab6a46b7ac21de186738e30cb8af37a16e7297a37ab48b08e52d2668c08af2da394668c163431438cbd1a5186668214c718238c6286086099a314c33fc6946b46099a6f4b69922a633454cc51c6c7b0e75875871b6e304306608648e33ada5035e6597a10a5b4c93acbb8cf60438c6cda5302b49ee0cf0cf604e70c09ce7a8e30d796e72863d89302634b69d631a1d6c799ab18614e703358b3bc30662b4a36e60cc3b127f873b2e19a38c142669de648738739d61ceb18334ef1d6624e363d4b4bc3127b89f9690cb9527c86387cb0e698d996e3dcdb163172302302af8b71812b4c30c896e668d298d29615ac09a6728d28c3b1666cc696f38618f604b496f31aa989f98131a698d699758ceb0c92da1b12a58f1975ac5b42a5876cc3025e8d98c0ad663ca962417a5856d312d28c08bbb0e5a45ad8d18f2c265cc3977694b70cb99b0b763ccf1b35dcd338d1b))
(br 181
(br 164
(k 8 13 0xcb02d4f538c0d127edeb1279b0e5ec32ebc9b90ad6c433d9d5d41bd1bd3d4b6b329f8698659c63544ecbb9cabd823accb5eb19761775ccc1865dbd362918cf0d341c71977069b7a33c9f9e62eeecb3abd81aad7b3262c366ccb2eb186c4775f51aacc8b68893b22eed8b3a332be8718f34fcbb92320e3bd9d083b366e41a2b69c166448db12b5bd61ccd0ff16d07b9e631cff61c8795b16d33c1a610a66a3a16161d6d41c31eacaea18e584704cd16d2f61af674b6b06ac8b69ea1aa6742f56d1871aa66a760bb3442f4e30d134c3cc7196a10a648c519a8ea7ed283451d11d334b188e86691d1c134aacb3a58d3f0ceab258ccf17d0689e6ceaee6156f)
(k 9 16 0x6090f19d32e19d695c118a19a35e5dd9d19d704ef5bd5911d61c54c54d9758cbd887ab60b95e4c59910bb33258c695913d41f233cad9b60c73d45e9c63942b4cd6041a2334f30ad9a2186669de8e8c78c510719d33cef56557018aad959087aee5ecc39123059970434a7a8abb2e2c670cad1572b60bd19aabb1619a30e6955b5dc6942b599565c1187615bd055d9b15715758c2f2b197acbb7a19b0d348c7c97ac083fd816943025eab20adb822aec5b3666b9a5f417a334b09855658d4e4332bd8cb8dcb1a2dacc8cb8669decea46332605850ceafeb483025b97732e1cac3a1e2ed5b0ce99619a6986d96d3e42fce302f6ce9761aa5ba4615e719690549b6354f902dcd5694b6aee17e3e42fcc134cf70bf0bf0b93e4694c118b5bcf73cc3340f9334c322c2fcf70f91e6578ad9ca0f975c3e46f18b5a46957734c1a656869afa1a6668d2ada3ccc13bd574ec0cd17b674675894ed670c38cd4ec674774cd5dd9116747418161d990214cd0853441e6ce93219a60b32d2861c74da5386ceb2230ec4ada3662f4394ff21a3224e4cd19932233a3fda50438ff6fcc797319d644c099ab685d9910689e638c6382ddb3645a50d2863b3ad9ad234a3346d8d79a6c0a3a0cd3cc43cd31673fc7786658730a332c49811876441dedb8d330e3cda52dd3b56c6bd630cd0f366c336de95a474c0b82b38735ed37abf98f0315996f46f59b23ac282ddaf30263c63dc1694c68cc98f0c1879b1ed2982b68b68cc977077b72c68778f32ee635693340689e63947199ac78799af60cc6b4a0d2b3230adbaee366bf869b1e332c18695b9634bb0dba1634a77adeceab218d734dc99d1911b76345659d4ec6441766958d6756d0b98f33443bc6cd6d18a6d8c09ca0d12dc2ed6d38cff0b6b226e4c08c6b3a0c0ab2e68bb9814341de8f90d5b46299d694cd5853f))
(br 125
(k 8 14 0x5dd491a62ee2c27f8ce97f5653f0ef1a6a58ce97f0b0b4a1d662460c79b3ab7a925b84fd592a60bd1f5495d40af4fd6f0c79ce11d624ff2b2a5859db32be39d1d18f35eaca965b461d530ce98d5642ee7f879b0e2f65fc5dcaf976214b79d6b6a7e1a55fc34ab6ade9dac26089f8e31ca13f3947ba7618a5b4af84982a4f72de64aa6758bd83147d3acb698705e84285eac2b69d6d2833a758cf5b472ade1d61ce5d8324bd9d6d28324d29d65dd6f475490798e70c530a3451d304718bb8c13942e47186098a0c15f4cf18f30a2c2c08c0b2e33ac599275a96978b196f37a614a58bb9812b27285b4eb54c34c31c5dccf3ac5cc799fe9fa3613b2e4728c53022fa182ac8da1370ef2bc72ab227e5c833cef159394ff0c11ca38c4fcd34ecad0919691d6618979372ce718ac93f2d23acc71f539)
(br 195
(br 165
(k 8 13 0xbd09fb7a568b50db31c4e436c1869c9dec099d3344fc30c9192f304c48394c31c6123604a34e461472a3618b334f33fc1325852f0ff0609feb08b09d90c56752f62ceb0d10ef186668719ca6199a778799ce0cd3bc739a69c833a668e74e4c117933a6a83bcff1861de334f30cd18631ce30993ad2f0e346c1e630cef17d39d575dc4e4614e715f31297ac618a57c4fc7f8e76743443ac73982c484fcc71c68d873aae18a18a31c649d61e6688e34bd1d)
(br 164
(k 8 14 0x2fe6c43bc37a689e646d9d0f313f3bc718eb4bc6a8ceac227e4bcbf8475d5624ce856d1b1d917b6752f19d41c6a961334764344978eb6742b6799231d61e651b1227e3ad1b12f20e2da8d83945b4f36746757f2b417b674ad764cd6f45dd7576c1d6978f30eb11b366fbac233a798e0b765fd3f19d41d6d16d19a7a9bd0f319d07198e979890e346d3f0990c71929784c861a5e6288519a3cceb0488489a66886d9421d6648850d32d466a0e8e87a8eb1e6c5b4a33a0cd3bcf30a106199abb8ceb16314eb1771773cdaf1cd33a5dcbe8f503cd773346dada5987787f8b099a2d4f308dae660c799d69f8668704ef1e6b68f51d634a1833bd9d474b1a0e6156f)
(k 9 15 0x314c4836cc547469418a83b021de1f2c099aab825ecbaa63bd8b2ee1b64bcc49071aab188e862b02b081e6638ef1b68e9771fe58c624eb56c32e32ede855cad66462dad58c3e4d286986d86395a083af25698b34d576f462c63b5a316ce9ea2fe62cb18c09c12ce6741866d97d62d5719d316bb99a33a2dcc78838c09de7a8618db0bd19a36cc73fc37acc9ad58d5b4e46cc39c979aa0f736d3913956c3dc2fa8f8ff56cf30b71b61b6668e51a630216d3e4db43c26e579c615205eb5e644b6b4a918699f209b3053907c9b634d813dc272694c12d23e4e755d3b05b4c1172798e30db39419d6956d19d366b699d0bd4345b4c56945b56f584eb1ad1d65b5810e319d34d1d056da534cba9ea1ce0ff38ccd0b39e639c334bb9c67a869871aae1c6668ab9e69d8668e3474b508391b246c888696734c635852da10d3027f85cda51dd322734c6b666688683bc738e59b33adf74023a6ddb4a3a20c1745a56756d58438cc887a8e321ac0834cd999a36671ada47416e7182dcd339c38cdb4ed5729c1e6b09571571c633ab08ab849ac279ada182123366b08e32dc838b09e67f8bb9ea33a1e6bf8edaae9d879879b1257c0db36679b4a33469aae38d1d3453f)))
(br 188
(k 9 17 0xef5646c4b0b021bd2b2bf92f2ea186c4883b02b197b0c334a0af65d63036edeb2eb19722b26f58b0c32b2c087b8f31de0bb3bcd1475570e703e95b2f4eb0f2836b9a32ede9d6c082f5813fc0c5b7a7597a5dc32e6c4bd35ab1865d632ae5697234a34a1a65ab5a2d256c32e32e699893165eaae695bd33a7aa7212f6046f432ed5b5e5dc38c79afe18248d891b93162f55909b5b45c982316304f30f35fc644c5aeed2860b321b3246cb9996055712f0bb0db6055758c366ce8f325e5fcc499932e37e564c4891afe4bcb095f69455d815ec43cad8cbabe5dc6941a562dbd5f4cb8b49232eeceaae9ca7617a1a51074ddbd2dabd8ba90731246d635244bc0bd6757725ede8608e523625e15a9c81e667a6e39d890c5675bd3fc26ec488db2e32e5cac61b32faab875a5e1a66941bd34cef2b446cff0ff0e755c9797a3622b57d5dc39ccb97758cf51bd0e31b626e65ceb1fe9c81a67a8db4e437ac7aae167394ff2b42f561161435811a506f59730465c5697d33cbb8deb1eab855cd346c6f59d5654b)
(k 9 14 0x604ab8c0866d1d1b365c37a39d1d5ed5719719718aabac65dd3716f0b70ce9c69186d9f22f623cc117d246b3aae9d8c193b1231bd4757b30a1bd2de2de72b3abb8b7aea37a3125e883a3a335635241a67596712365cc28b999d2ce0f367438d2f2367f87f8ef48d770c2abe624cbac60eb4bc7984bd832f6a48afac225eb98c6b0a8ea961992c62c67aaae2b615b10f16f3dd23624bbaae9d8c4883b3a6f45b5a50f325e625995244745245cd3b1495b4bbb3a2da6cc2b6d298d1831a556d6d6750716d60da50ff62460d992de0e35b58f2c69786956d3220645b36959d5dd570669916943bc79ade16d644cea762de2deb689d99ac68645a55dd614fc62cbb84fd773bc4fcd30f32c62b65ccff06499e1feb4b169787997755c48c8e9a55854b16116f1eaa4897a960699e6a599a322ab8a49530a4afede8c8aae2fa7a8a499a52d631630d98afafa918bbb3a33219ace9893055710d17f2e4ce8bf8bb6f4674f54fd3b0cc9a552441c5fc9db5e584ce879aeeab87197717739d4b0e31a61a62a45a9e61de306839763041a55fcc79973cd574fd1d6c4d1))))))
(br 182
(br 164
(br 102
(k 8 12 0xd68b79632f637e4bc5fcd1186f6b42061bda13f3bcab8e34bd6b6646848fb0235a2ee41c7056b66587066c60d3f695331da61c5dc4ccef13f0d341cf31333426e8838beb0e618839231bd34248cf3079b7abb8dd3445dc5dd3f0f348ccc9daab8cc8cc93f2f6e183b6d09e955d9b1771d3246705bf1bf664e59e9382fab7ac38be86855766c24660df561d810c72f661da93d24fcef1e6374375c16956b6745ecab8d29b533a6b53f13f3ac5bc9f96b41c2d63a6422a1a46d489182258f745a505ad3f47cc5b023f2ceb0e0d12b2d28d4afa1876959d35a6e850d8713f16f0b71e6d58e361da95dd61)
(k 9 15 0x1871631ed67c7b57b684da90a2f21daab88d96b1f4c32f4628dd0dd3d55712358d893d4a78c32c66ac9f87a891986186beaae3a22763d461b12c395ade82d6c48b5aee63c21eabb363ac9fb7a19b6f57b6743a2da85e8e31773ac7ab123a21777459b675750a18375071ee5dd6b5ec9f9630c31ea3b4624d0867cad7b57d55c1eaab86a4c48d4b321bae0bdab983eded0ed55cb1abe4281dacc9ad17f6a46a56b5cd752ec30ec499d057dad5842ee688c39bac49c50cdb12715a17841856b4d5ba20d15dd9b1a961ce2aea3563126fcc7b52382d095f2faf6ade18e33cbc8568998ceb0e25e7daea15466c3dcfb2d6336a788387d5613ad8707da9ed0838d6b1f68e90a648f68c3aea1d642b1266cb083ac856742f2d68918eb675757d438a196ba9613aca51ed33ad087058933a2ae9186a58973455d9b1875f43d431ce317561d6b6f4bd056b365ac55d7d063ad661c33d576741fece8eb21432c55dbd2462d6c3aea175325613b43365ac186cdaaede98ac08b594f0759c64c8659071e63ac17d61ceb0eb3cd611f425e29e5ba7e6146785d8c736c1ce469a612f26427e73ac27598a0eb11a4c9ea18a2943a2ac83ec3eda118af69323e87e4245a9041d6f2aeac98f7447d6741521fe429324683dc7d30e11a91839c7d4fc6288514ab09a238a5d44fc9795713f5d463c5bac238ad08698a941ce712320e246ce87f8f5186ba850d3f0f748c675072641848392358420e8e90a6d816e7b95718e91853cc72c26789d86fd6b73c63c2ecff584585590a19eec187d98e6853f38c1b321453d2f1c446c4bd4f2646cd7530e6743dca78295d13eac38c3912b09d65e857899ade2b2ab830661df5704345a9047559276428c37a56b1d10ab9332f623a7bad627e7d87da9e6846890ae2863cb5a7e2d630abdb7e55c21e186be8857843dc3565babee8b0e1f61d6c394f5bd61375a5))
(br 157
(br 171
(k 9 14 0x569de0ad98a77b020699de374ad43c36c344a93dc5ac0a36856b16b644ad1895e4bb0db176684cc982368608d30d30779a6a78c12d674cb5b1210f6ad791790d12f27bb423365a59d16b18660bb6548718699de18a32c699ce19d34ced0d32f261cb59eec082c59d05d12f244d10ceb22b58ed0db0f73742c4e30e334443ced076b227795a1a21ab332be9da60976de873891866d23344bb8b79ba61cf716938a36ed099d3326087187b8ef3446756b1b32f239cdfb222be684c89da5d90a1de2d66d8e71c63cc324644b597a1915acdd0e597abc834d5b27e322bb8dd3b59d1812fe1ee4d8dd0f7214c33dcd31b63bc34ce31e6b5839cbd5e418a698f3085375870c31ce1a6878bb3b5c50bb06e9da698f7584684698469de36c34c77a9e32e738798e730c3cc73b0e1de36c73af20619a6778f31b61a6739da60b4a0cb06298276a1e1862c27c9b630e19d3b53f15e798bb84fcaf17e979c61824fc5dc3e59d0c33056b0bb9812b4645611433054f3bccd)
(k 9 14 0xc384fd5b30430ead87b86e8f95ecb1996196c48af97b14f27e11d53cf72eed286955b312c39633056b15b30e3047f8eb15e2f27bade1a6ad85cd5b05bab6b5a7e0c496e9f86697e1d67fb0e79b3a10b33639d592a653c58ccb5fc176304e71de30e7585d85d8c099a9f90f18332e5dceb56c56c56d8958c1f67b8bb30243c3743eceb1993b56f0e758d53038ac1af61c560cc4b0e758609890549c6c38c3b4a1963066eaf61d6325813dd4f4bc077aeea795e16e14f6dc5dd6f3bceb0ed1d65d8d311f069860aeea79debd83ccaf1832be7591f61c1d697875875b125bac62b218718735660abe183694d598753ceb0af9d6b1853d7b2c615f6958734c58cbb39c2de37edbad259c182b799b53c322db96f2d6bd8b7ac62dec38979692de5acbb987694f750c29eb7887ac62de2d2608a79a61de53ceb16930a8793f0d32d62d6d286256b4fc7d89f90f19a30269834cbd3054f2ddb710f06895eb78b7a7e19d5a5ab16b0c13b4718b59a6bd87d85b8699827783b53f16b334f314f17b1854fced3ac16b2dd3f38da55dc43c9f9630b321e18257b4a09fb7e53da5076b7e53c853ac3b4a7b021da25cc09a62ee1829f976738c59b71b734ac797718d18d34a34adbad660435ab4adedf8bb8694c14fc4fd811831832eea18bb9852dd6f3ec2eed28d2ad2306c0850cc15bd4f3dd61))
(br 159
(br 167
(k 8 12 0x3068f88f8e70e70cd2f438c8563c5ad8101f64bb1e5e91f1ce60ac20bd182605616243ac7b861c305830d0982bbb4a7386d8e70db3dd1f187306306d09ea1872dc47c5b87d9821cb2dceb05e90a34c12e2ddc3156609ced2b1e0b72ee758ef06db0e8f99aa18d29ab0558e35dc2867196ec781a6c799ed988e98936c3acd98d99b67f8d2ad68d8d08cbb4a34abb85dda113269871ac23667b8c169434c609cec7874416e858e70e7305710c71ce38d776958701ce5e9523056930ec48c498f30e694b5b0221637eb59a11bf216c78c79ce34abb98964557)
(br 181
(k 9 15 0x2161c60d13cc6daae2ae5e87bae68e8ab9721ee31c36cc13fc0b93ccd311d17a639ea08e88eab2584f719d15f4bc475572c21ba8597731da50db30e23a1b67fb4a47c11d3cda555cc12141c62e42f4f51da6387c85ea3a2c2628ba9726987f8979ea2e4f7604604af8d29890d36051d10719d56c604c73d4684dbac61a563c23a1c634dbf69437ac3b3ac08688b9684c485dcd31a22e59155ca90b72ee34a5c82eeacb4a1eec7877b021deab95f474177585a50bd644af82eed2ac2ce9fe1a23fc6d8ed1071ee6eae632237eb984297557c36c6789933a5d4f902dcdd6741f25e8ed5d46747695b265a51a55dcf52ec3e48f855c8f973664c6854b02568539817142dcab8e08798b755d87071aaec88c38b98dd55c1f4f33e59d0ab9de2aece8598a11570af61c5f90a798142c8aae31ecc91f1872b657d810abb0e3bc5b8cf18eab8af142c8b3a568ab91f045b4a7998285857cab9de374157215a538d2f0ac99134ace8c15dc47c7159f14317a30e8f8c6ae6d48c8b3a1bf6a4ce8c8b8a3e5810a198b0f374c112e2b3a5786d97a1de3ccbba3e605a5584cd)
(br 125
(k 7 10 0x1a63751b18f0ed39cc10e74bc2de608af8c4b0e286738d2ae20ee25e7b8a714339d8f3ac5cc738e318f24663da53565e85d88539c236d2ae675aeeb08675690bba86af91b10b0bd9823cce706e9e61e638d1b0e750d7769418e79adeac87382e4e750d63)
(br 153
(k 8 13 0x20ec79fe0a10cd6758f3127981a6799ea2eac78e717718f085a0e39d830e35dda516f34a15e694cd3cd9d564b1838a669d616e6e84f9b66255f08e90b0b4b3a3dd77564b98694eb17734c608a90b90b92e6b18bbad25d9ce0b91520b963cbb1a673839cc798227c39ca702f88f63cb73ad5f50c2be2eeacb4a2bec09895dc7193eb8a3a5484f9322dc625b73020ba5c9a60bd5dcb898f1521ce3cd813dc664ba98221631e316b497339c67c74d8f57c39c508b71c6bb873b225d861dbf0b713e2c58f057b1e31ec38c718f34c5c4ef42c42d5f0c89a53cd7733557)
(k 9 16 0x19d644246ceaae34aa1838d6115b3ccb18b1a86161366d28d2ad2246d08335c56455763c714ceb062c2143214f557c36e7f87fade2e642b1225e1c53d51b1230c79d65c4bbae618f23ed29816cc48c5cd8f18f6cc6055f1735c4cd5842be3067385e9b6758d30d2ae21c6c791f18f674cd50c6056702dcd33d4334dd1771b634cef0d339c334335b32ee71aae1c61926946ad6f3027583fd890c93cd5b0d3312ab8798e31a6bb8ba98160c990c8b4a33a6686685ccff356d2ac2079ab6ce8adb8a5d438c798e75845854363c2ae60869591352ba8e08d5ad2e296157c57ca18c8b3ac18ab8578a918e7fb1268b0e15739c16e79862cb8b4aab97534c39d5f0f325e63843971674f32861e60a13cd8f55c37ec39715843cd2f16128618e8d92f57ccd1751c533a669631cec18c38b8b4a684af8c5879a3e5cc5eac2bb855c55d8b63c6942c219e60b4a66aee34a73ab20af93e5dcc712f07997755c5dd1f30434ac38cfaee2bec586db1e634c0ac26694a0c156c31cb98f31462e65d8694e7305611871735851b0bb8c7b0eb0a5e5d4ff0c795927c46d5f17358465cc185bb1e978978c115f31e60d4339c57c1822dce75845ccb09e62be16ec78e74bdbf1a52ea32ece8df95f1ceb09735dc27c978ceaee39c4bd5f3322c2b885b87392f5854316160431eb08f356d873aced)))))
(br 161
(br 102
(k 8 13 0xf36952355caf96f2ce2ee1a564438c85b1e5dd5753cb599e0568c155ccf1b63ccaf0f519612f3b4b599e1e6ab96e29e08d9f26db0e2d6798684c115733ced47c116bd86797634c5a434d570c33d5331b63ac47c2b4ce9ea2be58430d6336c09f30d573cc30ceb61c21455cc38853d4d141c57c998c3a9e2be123215872b2e28d09691bd14f644cc95a5dc2b58755c2eeab8a78bbaae34853d7730e55ca10c31e6658ab8afb0e8f8cc8b499955cf690a6082fa61a0eab8c5ad2342bf96f4cc182ab9da5ac63cbbb0ece8db9070ed2debb8cead234aab88f8be8c7a0e31e675230d15dcaf1a555d87584ef)
(br 93
(k 9 14 0xc4ac65fd9d356c68d0aae1236357b1532cee296131a55d2331ac483bd573046d67c2e6ce97f1ba5dcf518247c6d66433a62c67d895a4bd8918b3ad25dd8d1891891ceaf99d66485073afe5dc312d0aae0c5aae5dd69675bd0bf96754c634c497f17f6855f15f5ac3ecaf9b31dabbaea18f0ef57c2c6c7a0e998778e70c797d345bf55c39c838d115f3aca71570f5345cd15726659cc31532ce4bcaf8979671ab57c57c8539cfb0b19ee63caf9671632be1eac7a0eb5bda2c659c39c77aae47c5dca987792f3442a6ce9f64cd692d60e74bc8f95773454c5a5892d663dc315720e2aebb91f5cc21455cc11f223e3bc3b4e75d4684ba9d62aebb83ec8505b9a2baad21ce182759696355f6dc36c678f71f62ae3d4af9de20e36c31ab49773bc3d4cf30c32c153674f73ec619333ac1ea779dab784bd61042c2e4e71a283ab2c7831ebdb7e5645ac7daea1ba99aee31eb7860860aee2ee18660b7e2ee5e5b31775642f2bbae21de39d8f0cf3b5570ba96e5dc5d5070fb2d6b0877aae2ae10a999ce2ee76818677aae3ec768eb15739cc157da5)
(br 183
(k 7 12 0xdd14f34460c3d55336c2ae778ab9b61de1e62ea694ef55c36c6ea3e6186da3a6083ecb70b097a53cf718741cc394f2bc4cd0725e5e98f0bd57cb706096e53ca13244bc64986097ac2d29073143dca790736c3bccb14f1536acce98f33ceb)
(k 9 15 0xc491f61c61d692ea37abd853c76b7aab8bd861cabb7aa79ee17966c41ca98afae2c6866d572bebe8af848d5f61c3bc7b8e71c648d57625ab18d38239631a5a47cb82c4b3e2be182b48af8b9afeb197b0f6977036cbd16e32cf5624f755c16eaf8bdaaebab421070c3305576745ec53c2f6a79d6738739a60c147c3ad5f41c2bc8d853d1f33abd9335dc2ee6087597557c39c41cbb9a63ad6161c2ee5859f2fe61c5a45dd8753cf70d10689de1e63dcdd0c339cc11c62ee5182bcc51a232447cbd11d16e608c397269aae1875c4ab863d5725ed097b2e26198f0abaf22f6d0a9e608c89a118f55c99076ae2ce97519d19d5f46094f5a441c186ab98730461c609693ac5e47caeaaf9522ee57cc7987061c8f98a30e6eb8a3886e868aeaab85dd3319b61c55d7967461cab9772643ac74d8f1f630e2ee7ba9eb082f655cbd5e415e55ce71eea7855ce729e3326e8da9d339a6cd6161cc125c1f655d5917b057aae73a9e29ec391b15714f5dc66c66d4f0d133abbab229eb09ee37e61c63d590cb13339c41cc919eaf8c7a5e18f5ec5857730ea79d642b4a1592ae5786ea360e757ca796b34c57c304e725e7585dd4f3dc35629e61cf51b32d6b19ee2c653d331071de39d570a98a796e7ba360de3441eeb49b629e3dc5b9ba2d25dce32bc5dc41c998ce98f0b9305791daab8b48f92eea7873abe698bb815e97a9e61d8f0bab22a9832cef14e0cb5d4c485098273abe674eb2a43bc2e44755f0bdb0e579ce0af39d57236177564342624dd30e5dd4f0ba96317761cd11967a9ee15f0a132ce715e0fb14e3b55f2dc5dcf70af992778608c90b73b43b4cb4bc2dcbb8db30ea79d642815e838ef63ca783f98757c5e4a7a3e0c341c7d8c39631ed31e998bfaae2b255caf39c41cdb1de6088f8f50f553c3d59d3dc2be31ebcb6661c63d4f0c1b1e978c3953674eb25db7))))
(k 8 13 0x719872d2c4b362c6d085a4e3342cf863ceb0c346c7b831e609ba18763ceb0dd1d630ce75ec2ee61aae1d633663d571c561ce36940e318f1c6a9ad27b8c498f58c6246ccb1b1ec385dce31deabb6e18539c678ef0d098737ac18e284598e39d5303698ab19d60b73ac67d572c661c31caf38c1c67c82a44297932c584c93ac54ccf3dd81061cad157584e31872c67f8285573bc30e628a11827599a3223021e673ace1e6bf96f0bb9ce18f39d6955c2fc669e65a4c88bf34c6e8ba82f4bf674eb1815fc674cd86699619d3ad915bc1d6c79ce8383accb57c169304db216302694f70c498f5a4bb8c139c1532a4db16e18d1eaaf87159b60418a304db6241c52fe758ed6055331c5a4284c11d63758f0d118931d770b48c136c604eb3fd1b53d33)))))
(br 190
(br 156
(k 9 13 0x266c8bca284868d08ee8a91dad8869a6661d9d06998619e86885838ccf30d8b1673422665ad913165c8728e71c63222f41c685b7a5caf2b18668304cd0c15e5770ed182de8394f729443c624db48c3ca674bd19a19ac3ad218b0a9645bd19a6ea762be66c2f43fda51a65eb3abb8bbb7a2ee2ee609ce0e759c6756f039ce51821ce6e986af873a167d839cc10ef37a57ced216e6863d6716f16f3bcc316f3165cd9b16957c0cd3bd8b42c59c3758f33a33ab98ceb16bb8bd9671bac2a66ac8669736f4e731eb1981624ab86d8fb1da678e53fc304eb0a91a92ee564c139c3b4356b1af265abe0fb304cc8e50cd61d7b18919d312bb8659ce12f5a5972ae1773fcc09570cb0cb5e4e757c9b1672b255cd30c28609f62ee76ab2604179304e71692b2ce861ccd6042be6094232cff0e5133334eb3bd4b1072d21ab41c5cd7757c1da33ac396b3bc55ccf1073accd06eae663c1c63b4cf55c15eb38bb98757c61cb90b95fc3525cb1e7385fce72d67bac61ba2f67785dc759ce61d5f1775bc6f4182619de2943bcb919aab836cb79775e467d6b0dd61c779ee9d82feb48eb39c336bf9ee18633c5dce73b42ae76b9a1de1073bd8f2ce57c3ac738f75dd3356543)
(br 164
(k 9 18 0x1070c71ea394c2a5e0dd16a35272ade1a261d990b7b52475a53da2ee46c65a965ec2f472b02c48768698dd2745a8e505dc91b82c399a604ad19d2862deba8bf8bbaea2be3dd1b3ec46c1cebaa0e0839cec7a8620e374c290b674302ba9071071eea1aee9987156f33abcab23525bcc71a62de6752f20ed58a59796944bc34c3cd6f67599077a5ec08cb97946c3fc8e979302c486a4675814bd7b11b1de33abb87fafe336312c78668d35dc5dd7f41d330998e53fc674eb19702ccc73fd333d57501e666b520ff3cd1d302ce8798f523ac48798eb1af3d57507a869aee605892ea1a5474474cd0cd23abb9816750761d5b05ea0e2941ce838a530c6757919b19d5dced0ad19d30cdd056cbb8dd1a6998e28c0aea76b5e028cd11ce838dd4cc768cf50c35ebbb0e18937467b1613231256af27a82663b4c3b42bb8ac9772b4cd17718956c5dd9d0739a2143344f30e730cceb7e052b4a688738d32d579475571c10e5089664725873027059d16f19f30e1ee3cd6f624c08b78f70ef5ecc0a5e37a2ec3cd6f0e4b3a669815dd3b0c095a302f68548ed1de4e9a50ad0bd9865b9ca11223e31c7995a1c12b57b3341cace8674e095a66aee1c63446f5a530230e1125e8a515a72b1218129465dbd5d4ff0624dd0b31ba688cf2ee7b98105e99f2eeb78e0b022ea67ca931c624bb8839772bc34a83abe152778cf34c33e5697519e2fe2ea5e89d16a34a6eb121a95d4c4aee5d8e099a7a85d85d8de9babd8bdb3e2ae344624dd694312de8c4b4ac382d4c71893756f19d2b65dd810c3912704704ad3351d5ac3125d81f4bb3942f63acbb9ca2f657c529892d58105ada933a6045533456419a9dad62d6c0b4a33e2463adbf0e73ec9ba961bf5dcc091d55c6044dcfb5d43941d63751d52c3ac6eb4a25e16e16ed28ef3fc28c155c95dc6e4ce9d5474cd0ef34a60cc487bb6648d8161d61)
(br 172
(k 9 13 0x3fcaf9370de9baab86982849d982296c29decd8a58a5a365fc675750cea8eab8a3ac2bb866c3357730452c6699ea185ec5dd4b1672be5da86286bf85dd9d55ce70b79e62debf832ecd982ab8ab937336b08b08c139c1ceab8dea96a1b9a6dcb7aae6f4cf89bac62dec68c6a8607aa0e6f4918a1aeeab812abbaae60b4a2be55cc319b2f5611432ae5683bd9b28655cc11bd39c304305570c11dea1aeea5834a6196f29660b3abc81d6c0ac25bc5dc3057f52c39c39d770dd13209558cc117b3bc3b6bb9ee5d85d4bdaeed281793bcc133abba96a187ba3614b3cc58cb74dcfb0cd20e5bc3042de79b36778a390734c858c596733a1de66c85b5e079982c5ad233639c2bcd341c80434d9d5dd570d333657cbd8bdaee8d8da82ae63db5694c0b165ccad8b48c16757506e99a2ee2ee619a63ac3742ed072be33a31e60aee05e9a6095374c125c1ba838b39960952bcc10dd57cbb6bce70669e62ee758dd67c5dccf81ced28d2b3ad792e7b815e62d9d5a4af8eb0bb157334618e741cef50d33)
(k 9 16 0xb59870d798b1890b39ba60b0ee0848c6ead630c688878ef3345acc16740db2945c982bcaae1e633a624ff2c62367a83bcf31571de60a660c0b3a1823ac3051d39c2f5771b3186c4a5e1fe799f60ef4bcce8f52ae2aee2af2a587f869577177274f50a94740d34ccb59875dccd11d2f261d3b19d19d4ec67c5aa3ae288e8bca762665ac34a5caf2bb98233ac08bbaeaa384cc799876741ee9996b30e2ea67db52f21ba274345771472d65dca597a176d98b59773359d0a5b1267466b167a8bc8bb9ea1773d466b3a62ceb16b0c161c2dec396b624bc8b58cd30ecea7629618b5d476c7ab12312a58cd6d56350c33a8e88eb6623acf8b1b0218933e177474304cd0608d1334dd0cd48db10cd0cd3bced55c362abb4a1773b46dc2dcab9daadb029d83358715702f557344cd0eb091aeec3b5212361c668ed605a518705eb0e2e6ab99a276d2876b02afa8e3160fa2eed4a7620e3ac47c83af646c2eebd9632bc3b5570c7aeec38838e4af6b19077758f58d776c4b48f9182375b11daab8d491f11d735871072be47cb3b1a0c155cbd860b925a59d15430e1e63bc71af646d770c3a0e75868aaed299a13b5dc305072ee47c1a5571571ca6899a2e41baab8cd475b12f215e19a47c73ac61ce758668e74758718b30e2ae5ed3b15717761ccd694970bd8b52ea8e858cc6ace27625ed798b5ec58d5707dac6c7bba0b50b1b62669757757709daf655c39c759a90fb29563157475890bda760cd0df97ad4af65d5770cd55da52ed4318718f50c698758738eb5a428e75a466158b16330ec08768e718b1236a4c08c3af64d8728c11960c348c8f8cb334ef3fc2d41f6608dd15b345890e7187182bd860b12396a18b50609ce69832cdd0c139cd11551d52d61))))
(br 142
(br 164
(k 9 15 0xe2a0eb58af96b0990d5b11af2e612629e3ed8f17f31e5b9871feaf8508a93dc839ba1b33755707bb966bc83b0e1cd6bc6bcdd0e362c62a7eb5b120995ac1d63cc69b5e0c71ded78d355c0a131dd316ac38b596618e61c34d573158956c30e3146a8dd6bd6b16b5fc5ad732de18b5acd9aaec4b3216b10ae28e28b5b024c8d55641d65282f468bead887598a05ba0ec39aa17f56c56d5710aec856cff15b17f19ecfaae5ec3456f625791810b79a23d2c0ab62de35e5d86e86e93f31da50839b61521f4dd0dd32c6a9ee1b61c664b0220e20ec08315814fcd31bd3356b065d6f0638f760cc5b4a37ac0866cd2a7e37ac096f3356b5641435bcc39891875ddd53020dd1927d96b2145bcc38a5850d6f3bc893347b461cb599abdac20c56f4bd83445d9816f5571b9302c38c39472d65ec20eb5aae565a51a55bd7967458cd8861ca95ac5886e95a3622b4c916b1812d6bc98a0b7b625acc509162434c8d14a18a0aa509ba1322d65bc28cd30b79327b8aa0bb5aca79226ab4a0b194b32ceb1b618a6982366d8ba1d64c9922de1a6a58b79ee2ecd527585)
(br 172
(k 9 16 0x58429eb09432d66e8af97f20e2e2a196b05e8dd3eca7943585cd0d487db5eb0bca0eb20ee28d11aabc8a78a7b160f51aa7ab16316ab8e0b029f8cc86e982634c0a6eb58366e2aae7657915b39a352764605cd62cb98605472aebca3614f0c163d71316382bd84fd075acbb8bbaf21bac6a86d2852ce69570a13557131a664c0818a6ab4abcb7a17331a182b88bd98d5e5a52c2605b518d14f5fc5d9611610fb46d4b14727ed28c799931a132355a55ac26627eb5b8ac0b0a2be1cea186a8639de39c6d8cb264eb19e38cbd0e334a5c8d29bd355470569a631c9b8bb2de2dec79a21a6a985d8838eb695435e47645bc9fb5218f694c0b0a0c7af68382eda94fd435ac5ccd48b998b0b52ee3244fcad9a22ee6ab523be1a9142e59ea63dd969419675af219207b942176c58b32f2d29aa304c0b0a0f56a56f4cd7567cab8ef1a526eb78c59a618a2f57918151c63ccf97950ca58315370c50c521630677a7e30269ad62ae4fd432965386045d844b4a1ba31d3713f3dca1ad63e838d6b18a1a66489f8f70d35e4c29aa1aa609320c15ac5ad5728652cc30c58bba86d285799a55c55d79079a7eb794b3445bc5bca598250cfb0970a1334858b49ce13f2dcf71820c742c6686a8cd3bc3023353f34cf318f0eb3141744f9a68d8b996732c374182628b71692ec4fcd32ee738f713f0c0a7e669deab82dc65d774fca382ea4b94b30452cd31672ee4fcbb39d434cd9d)
(br 180
(k 9 17 0x1c6a783dd8f4cc978a7aae29e55d6b0c5b8a2367d86043753f27642ad60cd2154f0b50850f71f4b93545fcc18a7b1630c53cb50e729e5ac9d9f660b8217228e53c911072ee302a393b1b331651d3312f236a790ac882f41c6a3972428ab94f0b918a3d5473557915b0d553c29e9f9574358918b2a6312a58a59894345acc8a9e0c594f714b5b8229e6a9897941a653d4b0b3a96c48a7aa629e3dd3b5840b13554f276bcb1a1bd34aa386f54763cab8cbaa63664fc2f67197317934d470f70eb51d5329ca5828c799ee56c5ecdd3dc778c085b98e71828c4d922d29ee6a8578bf1de698c10e317b30e7799aa3863877aae2b66e8f31c62e65387b8c70c756c31ce31f42ee7b8db1c61c6bd8719de1ba31cbb9a6a3a7eb58c3877ad654cc30608bb8e74bd4b3ec3fc3dc5fc335b32ee6a8c11970c569469460af61b6548d346d4707a9aa0b73dcdd0bf98b374f30628bd2dc244d518b31e609ce122304c09b336c42ccd0d519a19a6298b3bd570b58f331e1c67f81526386696e2fcf331e32e7fb669fab60549a67baa699b3a2f218d1615e49734a5bd4f18d4fc5e42a5bd302695470e731a3ed4b05b9523242a5892c204a9de638ce8952dc244bb13a324d514b2c2714b91858518f33a29c3d4b505e9d634c366db9521020fa5487a9b92e46ab4a05ece32f43dcd56747aad60f739c31ebc9c634cb51ad3226e4ceb0ea38bc8ce98b1995e56b55c644ad8d9b3a33a1ee2f4638db1a62a4ecb4aab82ac2f59d6942f27a9850e34341a65b8d5674196bc8ceb0a54b66a3a6654d75)
(k 8 14 0x1a22e2286688779f6b78a38bb9c90eb5bd43312c386e8eb2861d6c48d352dd51870fb0c161d430304fb30ea1af655c50c50c6bd893ed4b21423450cd118f2ee54ca3850c893bd87097a86a58a187f9876c57b17b057a86c3ad66682a8bd0f931466b0216f1d6a19370a19ce34c39c3058f1873ad5f52c356a78a7a761a65ecafa967c830e33ab586898763caf1872f461ce750d07057cc30ff6244dccf1e6bd95f1a67da963449d8838ef0bb39c304990e73443bc58ce73ed430f70db31e18e718f72f43046e9961a69d8b89cea7b5ec68c7831e2f4eb16f1ce608688b52edb118331ebca860c10c139c2be648b797a75a86605870978bb50d530d30b9877b7263db733abc869b022be6cc39d43097181674d361d475d4392c78d89ab0d363d4b060ade9d8bdb3a2deba838cc960585))))
(br 186
(br 172
(k 9 15 0x17631c66c33d4734c9f1971de50c6983d4c71a67982ecff0b534ce35dc16a9c9570d350c58cc139c16e51c9f1475ec4355f0bf9732dce717f0dbb2eafa860719a65e873982285773ac47c39c6354357cb79570b72ae2ae31cef4dc5bd4930c3ad530d517a2162463047f9de30cad07a8c11863adb734aa1851c9b9531a550cbd10b2b42b5816f45bcab8d32f6a39571a5176a19ce1de57d370d3286cd8a1aa67685b9370d557c8595343466caf9372dec6af234a5bca187b9bd5dc3cd0d0ed27c2fea1b3a15a85a7e17b2fe5dd4339ca985e8779e69b876a9216a2b433a769829cbb67d8525a938acb95f216b783b55f0ed524bb1bd33ac08c299b33a2debb8ce9aa525a50cea92a98a48bbb520c09debb8bbb4ace85d8bbb02c285c99d1ea6a82b46a87d6746050d42d3f0d28bb9ee4283553f0d547c8388698d34abb976a183d5a92e665c2b486b0a9cad63523025684e89c84d304344ad6745e46d4605791491796d5a56f44e45dc9ca8628e5dc9f98f05d9c6738719a6d2838c9f1ce0ff112d29695dc7596ece97a0a139c5dcc08eb0c14e43fc63b4ada8c0865b4ac28da95a0bb39c264614cb34c7786898e7a82b4ef1763ac27277982336d9868b4a1a54fc77a861de55c6054734d9d3b533)
(k 9 16 0x718e721a3b53917731a2dc2ed670e74bc39d1f20ea183e8ed55c5accf99709b97ac49831815dcb7a9209995a1ee5ac738fa3ec605794e43625e5431614fc9cb5a27e154a18d09528685e4a9634b90bd2f22ee41d4313934c4cd470e757c4cd5b1330c7a72868fb1373b431aaf98305e97f4e4b7aa6bcac60ed13f4355f0bc97a33a76ab6c080cb214c143457c3528698161c1a6c587755f6057913f14363c9785bd3f57c9b9533ecbd0e7044844a1a675a91db244122bb96e3b61f4a52f42f5810a3b02649dab08ce858cbb96f7f46b5b50b7aee2b6c0869aa6ce97a32e2dc5dd431db5eced524eb1bd16f3bc2f57b0ed3021de2a54733a5cc3942ee5b8c3af6769332f2302b59472f55b0d4a1a3b417a60432cc09da9cab6af859d811ce644b99470ed1812f4ceab61772dc1da48d811ce1dab9abe1f677ac29f8674c919d3020bb3445ace50e358dbd2b430e3955b2d62b634a6052f31e1c6c48c0aee2c27396e2c61c6b59525e8658bb0bb16b2dc3bccb604302cb9525eced524ff167034d671895e4bd02b55f30ebc841c63af25eb5a2ee18ebc85bace3bc699da30e19e4ccc38d35dd9d56c1ce7683b46b57957cb5ac66754315f0a1b5ac38d4ad631215a2f5ad5e439c5e4d33b42f2a1b3aa98d68345a1147644152bbb3a28e286cead61b76f4549a55e4674639774e4675ed0cfb3a5e5ad2f569054bb61762ecc4b5e6a56b1a562c2a5b130e34abc97a16ac08f68ad1f45e4c093a3b6604286b187f8ef56d3330e2a65bcb1af2d68152c098e16a28e548c0a7e5dcd303bd7755cbb0e71762dc67a8632e0cf3ad435bced524f5))
(br 198
(br 172
(br 56
(k 9 15 0x6988391b33a5e8674b08b099d2ee688336a196b0a15dcdd14a60b4a1771eea18a1b3a5fc50ca9a3618166c1829f9ceb097a14339c7b84cca1374d51cc17a31c13b50cf7344a5073ac21ba4cd9d0dd2b442c73943344af0dd0db3ec374998d13cc15e7d94f2c25e4e713b3b4c113b36a6742c2a78fb16150c99866d6138abc89f8b7674bd07dac22c254cce97750cdd3ac17a3746a54f16b344af0af5e4999aa428a78bc93a29e5e4c10d50ef1aaa795a07d95e6088f986cea865fcb08bfb9a1965fc585431437354f3742b427656a865844cd9d0ad1b4674266ce8a550cb09ba6884fcf304ed7b584c113b1d6bf91b3b4971370ef266ce83cc304ef2bc75a7e08586196e7d8b09de1de3556b0d55fcc10dd3ac2dcf74ed6f0e31611ce2a65dda953c3ac6998617717739d9d4cc2745e87b85dda91a93acc2a9e15e999423ecdd0dd1333aca50a50cb95f2865e9d615a2be59cbb93f2f4d33b46749981676d4d4a9e0af3dc738c73ec284d4a666e9850ef2b44507d9ba1335dd9d13b62c1ed67059abebf8f4ac20c339db53b415e30d6b0e757c65caf90b5bdcd30539)
(br 42
(k 9 16 0x6a98266c4e82f23ed7f2d6608bf9433443045bcbd35450cb59ba18b5aca1860afe66b9a1ce296724d51bac28838b5a7e4eca584ccb78bb8d54fcb58bf96b4ed972dc0bf9da60861942668609aa2d2182b7860ad65e47684dd332d65fccd274ef0cfad663c5ad3f2de20e16eb5a6e5e4246b58b59234dd7769419a2856b066a7e99a1613f5ac5dc4fd6b6945dd4b0688a13369f99a34a334a59da07b95e15e6bce75dcc18bbae25ac5dd8f20e59d331075e5436746743ac33c50ce51433dc6986a1d629e7394b30461abe50c7b8d31c639dcd0d31ce38c950d3674bd0891ca16b4fcd10af1226a8bd434745850bd1c95ac17a7dbd2102276b5b9a2d65bcc3063d431f660839c812f452873912a785b85b86588398639c890d26083494a10a5e8b3943254d137426e758608af98e182738604e73c65bb5e13e1de638b70b31a650ce74fced58413a9d83b4952f42bc2f42cc7d90a274c1069316448c79426e857c38c739b353e0514f186f48fb1da8681427dafe21e5bcdcb2e2dec585eb020ed30462c5e9a616e4dccd1bd65c54c434d53dc4ec3ed8f3756b73466cb58b59ba3ec2f4e49a93b4d285c8bd1bae6ac20a12861da6997a1821772d260a664e8608608fb2dc5dd331a66e8408e8912284cd674132734c114a2e43ea50899069274d561539)
(k 9 15 0x1de43d3b26e132859772a61537151b17950c1374cd770ef17750d4b30218f4cc0cd4fd3350d6917913f26650d970cd42d6713310f4ec2753f14307f8cd4fc99b72bb877a6eb5b3a10b5ecd58c087d97935e35ea7af6d984dcafb52b582be9f98539c30a73a966bc6bd0b2a6c7ac210d2f614f1cebd9ba0cd17aa7aeed48c086eb52b0850c99aee5a59d0c161539085ad65dd3f26e34441cbba86ce94f16b1a2b0812226982295cd0b7b9a0bb982a1b6a39ab58305435e42f2c0825473a9ebd96f0cdb9ab5ac2266266a18bbaf217734c3babba86b5b3a5e853c1b329c5ea9eb0979272da839c669822546885e9aae69851b413b6156b28630a2f4254e75849c81a6448951435dc4510a6159d3b41613ec5dcb0a9e6082f67da725b8cb1612ee798509aa2c260cbb9396744e5070354b0a9ebd86096173460d9d03dd33674a7aeea18305a91aa1aac289dac20c7a861821e4d52bc34cc36748584fd9d2c2284cd0918f76748f9855dd6b375a5)))
(br 156
(k 9 14 0xb38f28cd6447958b30230eda815f2dec8a66758c59911f61f6cea76a98778fb0fb316614ff52c14a6e98f304548d514a2e5c109db6a374cd1890cd276e08e77940a97050d12a19af2b020952f4294dd19ac8859d3b3721ba2e58f302c2a9e2a64ec0852f4eb086bc64ecc11feaf8d598f1da6154f13b0af9d6bb83543dcbd1dabba9e2a8b48b48eb54c4ecc7860ad2182182c7ad6a7b7a0ff32c3b49d87b97a6d863d4f0a197a1b69daa60cb2f660abe7594a2be2961772f5531692be469d61ce2eea985ead29d8b3871aee6142f56906a9ee2767798217a2eeaf9d637a614b48c139d4f2e42be76865ceb0eb20e698759ee15f3aced54c5dc2ee698eb0a91e935a34d0d5a4bd53d815e462c14a6e8b93ec27ec09da17a605791692be0f938c38d9b15f54d8116932c1222e55f39cc182e42e45b96b30ea19b34fc3bccd63c6058553c19e0cb3ad5f1c62dcbd0c796b2f46d8a799611a7398215f2f4469720ed57c5b8ef334ff10f1d60a7af673873a1e29e5b96730421ea78468dd39caf0dba1e39cc796734c2d2a79a516b2d2a19ee0d33b459d9b0d315a1826e8b93ec59c5c8c11aa34a3bcf70d52dd6b18f33653c67d6b3353f4ed61)
(br 176
(k 9 16 0x19a60c27e83827e60b4a73abe1323ed8126e0e761cc0aa61a662c3bd8718118f182d485e97273a96076b1e3ec6cd6b4fc9b8c792327ec48c38d3216a985c86cd876241f67390730ec787699a31eb5a86b18668c118107391ac18c199648d5f091abe26e4d875b0ec48352c19822d26697b0c148c304638ed19a659de0e35ac2e625ecead65b8b59812e67787d8ce8668d1434b763c3447682c4c716eb98344b71827392357c5ac264bd02f4fb6a4c10435a92cedf8d4ad658cd10688bd18ed4b0ec4a7e7f86990f1ce1a6758b49ee2d215eb385edb70304ef6dd6f2ce1b75bd5f2dc6bd1f06887db125ad6f0b95a4f716939d430b9abe1ce25e57cb73b41cedf9b166c1ceaf8d331e7d8b783dcb39827db1219a1a63bdb706ab6e2cec496e1a2244344a50db604694b93dd6b4fd3b1c915f31212e2cea5b1e5e8cd94b11a624e717b2d24fcc2a3e07bb4a234d51232b44fcd10ed0bf2344eda530431e9fbaa10d4fc608869d639a435a52f5d107b97a3bc2f4304cb3ac2dc27e569de688d5833c553042dceb3b4624e50dd1231d63e4bd14332c3949fa3ee894a1ab2f459ccb1894ec6b4c48a596763c579630e750d8f2be6cd7b2de0cb52c50c859895bd836bc36657cc4b5e7c88f89d8b38e737439cd116b47c3fcb597ac484b8bda962f65ada563d3f6a41d64b94b06158f18f52cd31d621431e73982468af83eca1b1e9f969063d8534c0fb615d13047591ad286dddd2b4b90dd0a19962f4550a196771446a761cd1551f063d6b4fcd786eace5a442c778bd23ec3bba1bad299a1a61a65c831ca5172728624699633061d6528699f2d782dce32c69f8da90d5a438c75a465e8918b90ad3e4cd6054f)
(k 8 13 0xe71fe5dc71581063c99aee2eebc9d66045dc97868b1246cff52c0fb52d8916b2966a8f698950d63058cd11c161cce8e299d5e54318533ab5a7625e18762d431432665accd1c50eb6758118958c2cec497933a2de4bc36d1f1cea1a76a98f28608c117af28d11e5374a571418470468b7ac48c484698952cd50f2b6a61491143236354f68869825c850cb59ed09d98f794daafee081a2a1bca25eda8215c15adc5028677982245e536a6a99a054db51ee5ea5e334bf96b03ecb38cb6d44a90d2f5896054f))))
(br 78
(k 8 17 0x7a8868348b96b4c11bd1ad2f27a9aa14b24429662b021aa1aabc9eace8348f56244fca59770bb9e62ce3cd812d2998c0af21de5eca7afe10b38a69899b3a3dc42cbb10b3042d25ecf53556b0d516b1814cd9d18118134c5b97b3b51b5643ec2b2ce9322b43d4738d32c42366996a063a366d8ef0c325e758e731416f2dcaf8c530eb1b6252ce49ea674674b79222f2ac9aa0d25647a87a9891862a4ad159354dd0c7181061abe638a54bced5247246b47a8acb3ab483b465ab246d810ac9e62d246db32be6254b5c434c2766d8698ef3d55b0c4ac659ce70c79b639c6b5690c560436c5e4d33d54f19d1a631e77862ad61a6a7ab237a0e71a53b14f12f56cf50f55a4ac9aa1cd56439d4f14a35a564f537539)
(k 9 16 0x15a3046a862959584b89693521da53c30d6b17b46c375392e25086090d14252851cc51614343ac51d613b58103556b2726e9693d465c625670f53124ec67d830f53ae7358f56cb586ac7a87ab1e568cbb0231ec3a9e14f1892725289c8d53d4dd0a79826e4ce981435690509aa2665aca58712b41393ed630cca7215ac083556365d6b7345ac52d9d5e55913f2fe52cc08a78d32f68d8ce8bb5aced0ad85499223609115261d6b3bcc52b4266bb94f0c4a36b182ed3b1863127aad6564dd0bba961d634cf306995231c604bd976b59630f3564ed525bd04ecc156cb4848839c7d982e8ac22d27a85e4f52926a89c85ad693d41ea9ca9e1ea3554907d8c2b089993910b33627e9c8f70d527299ad60a55ad6156418b3d54929653cb0b626e89d86099603ad1b254c960428c39c39d4f1d12f65bd3b304910b71e6073a96b09821865dc4fcc15ac2c231d9b18230c23e60aee8dab20a5a365acc10ac982b0af211b2c2ac8b0b3ab89da04ec6aab62b662a7257ca3af25c45a4244d553c16e27636cc13022766a9220db4ec32cdd30252ac286b4a1ea5645acc495934c6a8c086198a30230262a760b71e6c08619a6d282c66addd09f8d2b56eeb0258ce7186182af9a5735611771868d8bb8c319b6056b56438c5fcf30cf0995656b25e7a84c8af8b75846094a76834c4fce77444fc79b02122122c09492b4312698ed3d5ad06e4372d294a13f2dc79899605613b4584b90698f318a32c67a923b4f52340b7584798c11693549c922196528609392e44e424464839c9129e13f2453b3b5616040f75fcd5076b02798c0ad639a29e6a8d34e559434b5))))))))))
(br 114
(br 162
(br 206
(br 181
(k 9 16 0x5b97b17e0a9302979f636c36ccf13f0cf55cd30deb2e0a965d493fc46c978b396525e55c63af625e25e51ca933c19eb7a6a19e5bcd344c24c31a66af67b8ef0c6aae6041653558716f55cc0b8217e2ba2ba5f8a9302d98d996e36665aee0ad7046595d59c2dc32c344d309996e4db1e1122665b8cb27466463d6516555c1b163d6516eb48c7b1a09b76c26ccf2ee635792a42741c4dd1a619e274d0952342ddaba0e92ca699571962662666596eb7b2e19a29414ab786aaba2a4ab0d50cd5944d8b9aee2666596e06695e608b2aae16e65865965112bb9867787b8c095a1ba4c4724c08ab952bb8549f2658ab8a90cb604c14d50f05691b36c718ab8d516e16e698db1962bd4713f2ae678b28578c33045b82d2b79573345bd7727e2bc609aa18217755c8f32cef1652a627e2dc63ccf11e2bc5f99a182182d8aba176304528ae95e2921c6ab8af177304cd1ac55c2ae679473349f9c90cb5dc2e666b6e575a319b1f25a468c60b5e1829f8a48af196bbb020a1aee658a195eb79ee8c8a48bb8e3286579671af38661c2bcd32dc15e6098e1a60c31162ece1986d78de2fa176d7861996418718c366c24430cad0ad2a4d30d7996b999e19a304c096f31d570579aa2ec2d25bcaf2ae6182dcab95e0d8ae6ab9762ee5a56f32c2f655c5a56f20c44c5b2e66785d96f31c5ec59ccf18e32d814bc684ad8d0831cc315ed797355c16eb7ad218256d870cf19a35e63a7e30e2d21c6c3b7a30e448ab861b0e3826c56f59414aab9961692fa61cc318738d7b5dcef0ab9862ee2dc5299614e5dc32cab986186568398c32dc6095216e2b4678c11a632caf0c31aa19654aba2ae1aa28c5b8c1594304af1692ce6599a0a532c32c698cf2a432ccd1673058143d0b)
(br 174
(k 8 17 0xbb8e90ac9aa51c28e6a96e1aad99de4642c5350ef05d3a4c10d55ec2b65a4d502bc9d19a2a4609debb9961651964684699a2740d7973744cb5dc2f25b9b1594a909919b2a46cc7b97b30e5b8d89aad0833c911653362926c5770cf2dc6daca3a2bbaf214733665b425485b977274748cc8bb9222fe5ddb1091684d509d2c5bd09d152564664b71321962feb2b620a942c32d77684274e9374336618374e770c3bc758db68c232bcaa633654cc3a161ce2fcd0a2660aae1fe2d21fe33d9b18747d470cd96933c8faee2ae2f6a38abaa62f632c8faee698c19771532a421e1b6678ad9fe54aca2f2196bb88faf6d082eeb9aca1795cd830d0b7aa396e1b623ebb95328e69b2e2a62a67b96715355c1b6bf91f19e62d4718328e9f867aee8ca360b49deb798716f15b5fcbd9fe3424d434d9b59c685570ef1ce61c7f8cdab619eb98bf5dd39)
(br 104
(k 9 13 0x26a2a428eb78a9b621b14d56711f68c60ab259ca99472b6bc95a0f71333bd530439de6185296e51ccd05ba7a12e5bc5bcb713f4641c456c5bc713bc4fcd0a32ba95a1821ce898b4922469aa2a647c5dc8fad21772bc2d2a582cc25cff3ddb747d650e72d263c335654fc2dc678e759c3dc67863cb496e8f8ff5bd431670cd2d25bd6516f1875a466831eccacaa58bb50c52ca9833d7d12632e7f8b7594a90bb0cf52cef4bc16e54c51d7932c32d5b0678c128e65ab20ff63c2ec234a929665ad21a65e434ca9aea0a537431ea591a62d692b68f82fe4fd595d4ada928d8d8838caf09115b2f25498644db70b728e66877ade1de2942a53f17516e564ad17923473aeede839d9137452c77982238bc8d198f2fa0a52fabcaeecc8ba833ca985baee56af25482a656af239cc10186edb5e3057708d17615a5496f0a91f4cf17d2e65dcdd6c4cb0dd19933c28e528b7334d8891179146608679772ec24450daf342b79ee37a2eae895938219a375910ad0a932ed7af216e5f41825bb5e374c7b6223234d1359557)
(br 125
(k 7 12 0x6aa8e1ce2bd772761522a5b72a5753057750c4fcbf87faee5d9390e725e3fd4b5944e49f95a52c4bc8d9521766aaca51d7304e4a192f2bc4bc7045dd9747c6d9863fd655bc15aa18a196e0528af374bb17e979390ff0ff0ff60c2dd2f30d1b11f1226aace28e39c3dd1b16f1aa18632e52a368f92f54c1825dc9f89fa365685693233630c859772942ee568991825bc489aa37559)
(br 153
(k 7 12 0x6084d9775a4c69aa16f2965689d0ef10b4fca38f71ce6a8569825bccd56c3356729687854ccd3dc2b4549ce1cea3996ba87f8ada9205b9ee2ce8799a6589f9768d83fc3353f564b783dcb71ceb3a8616716763ce72fe5dcb78f70c13bd39)
(br 97
(k 9 16 0x3320ef35415265ccb0f9464c897b55ca187fa364e49d07116f50c1c469a363543fc9905dccb2f65955715714b47c738ff50c8d9821653fcaba724685dd1b17d0cb2cad7aae2aebd842d5715754c33d67157152bb90f1655edb70bd943304305532eeb7830654cef32c32ca90a1ace21ebb8e62ee55d652f6a58c88cb1d246d81033d5742d392b405d48f8cf5dd1b50c1b73fd1b5fc25e87ae61972165dcc196e5f43bcff5bd651b712f1b6cb887afe5bc5d4879794d46bcb7aeea988591f0c1a3e8d8a185bade7f88f91b34c334b7849a162ea6593543d6717726a76415275afa3742dcbe8cd9911435f5bb0d316e438edaf22ee35e608679f20c15f4dd42d653422f26bccd9910d796eb2b7a07d264568858cd2743e5735f4bf9752ee15abc89d2a45f44ed7760416ebb8d79775f443c85b3638666da15bccb0bb9a112e3e50b4e5576c4053aa68fb6e2a61de638db9fe2b25bafe27632c8783bccb5bc50cff1431435bc8da3ebb82865ec85b6e2365ec7056f16f3fd775952f16519e5640a32e65b9de38c2dc2945b9de4d50f0e31deacaee2ca21ec88498489af2f2c899e135366c89653bc9c88f996a985dcef4ec97aaed18778baa3e2ca1ce2168f97616e36c5dd913345954b10b1cebd98155c47cb49672de2ee77a862de2fa5946055742c6845956911242ca9075aae779430a916942d7b4bc3ac8f869a1e2b67fa362ae2ca16e718e74bc16eb29353fc594ef4e587)
(k 9 16 0x25e46c2f662ccd15e858a94bc4bd1b05b99a35460a760ef4bd4b14b12f4ed3959410f2dd6525e50d6f1752d24e4a1887a3632e3bd2f54c63cbf83350b18e978b71824e436ca985b9fe8d87387395ea1ace06eafa68567038d7b5f438cf70e31a69caee644c685683c9761a6548c11b9131216d899107d362d099a1eec0aea05b8dd2eca90bbb7621cc7854a166686ea962a6609395955712f2b60ad2fe4bcd55946085d8898a59a6be8d8aca645570ad31a644bea861ee34c638ff4e41eeab8c10d34e5812641aa50c3e4e91964e84e94a23650c16e6593a634a91821470a532e8d99e0a333c5ba861de11b15355c7d2a4cb0af0f26a8678578a993622628cbf55c55ccb0a199e8d98246832c7f8e730446c85852aae3fd5b1574c4ad055ccf16f32c8d08d216d08ad4e45646847f8b311f1fe2867b94abb86849b1fe21652ab63420c71f4a53ac28673854a1e354f90cb0cb26cc12642dc8d854a8611b1a632c712340e734c2a4ab99e4686794a9c8c108d03091a4c8c13540c2388990711aa4e95963410f19e8989b11b3fca91822945d02944c91a2864e99631c2a41e44e48d9524699e2de264d51f41674e4810c21a126c7f8f215e296b296f2a6548658a19392946a8d31573022ae9c94b2de678294cb46d7714309b20cba85295e0f21c5a13043665ed574c4ad29d79)))))))
(br 158
(k 9 19 0x2ca2cab7a5e165604be96f55c3a55d1652ae1a95955d1652e663c7fa721863043ec3ecc159430ccb272c0a3616f0ad664c0aca5a4262618739823ac4c4cf55c658bb98633c60b325a4d09910c16042cccb46c30e98afe19e16f30cff4e470446da131ab595215212632d4725e1f6618ae8d196b2ba5499e2ca3ec57459d6b1473ec9312f5246596e30e39c31673aae89af61771522ca9f849ad6196a3a3639c52cb78a5b42332b285cd9930e65cbdaba3427058d0b50a90b57044c4712b4bd8739960e756c9f932c08a9854ade15b26581645572726986d8ab99e63c33cb71654fc2fe618933fd430c316e16568cc38b2aba6a8cb061aae608bf9d2778352684c6ad65d85ad572a44fc59c4fcd08778cf6bd6b16b3055760430e7389f9de55d4313f033cc359d571812ce55cc105cd9931aab9d2ae8604b997d32261d571ce9c818ebe8c3594b98bd9f62f6b49810e31de2725787797617d594c70c12cec0b0e3722aed085db525a466cd19a9167685811816356b4bd0b)
(br 110
(br 190
(k 9 18 0x50cc107db32574e90c30f739211266868952b1863d432aeb796908f98f58cab8abadea7838abad88ab8ff25e39d390196b99570b5aae4bd8b322548c5962d8842d670e725e3fd4323625e5dc61ad62d650c3356755cc1085ad611f50cc3061a3e8d8b3a5e1675ac2c43c986ab95a2d6186608fb3a459c979574e5b91692f642c1c5b101e4a92de38b621522b5911913324cac65a4b3a8629e0e759d433043fc2f67da5e362a79d212f58c705671672ee4bd7312f16223258cc31635dcb995b2d28fa3629e25e2c6a78e7645390c133218f70433461b1628670485ae61a22ee4cb22d88c58b3b821522ceccbb22ced8b0e13962c59cc59436c4132549b1272c8a9eabbaa0a9073bb2e4854b8225ed493215770442da930439cab9e1191724645b915919155dc10a7952725d92b42328f85ad6723e65865afe073a3242c9a9c12b434c6193223e644b3996ab859d573043052f085aae12e8f8b39fe15a33c4c8c13dc55c5d9c939d436c41632ce4b850cabb824d4a7ade575b11671351e460b5236255d913a44d44d4cbb9a26ac8a7234850c46c46cab97f305870995adc11b764446cb597f6a40da114890c1097a86575991992a4990a1873a32608a925430471042cab8c3a325ad67664dc8abb2256bb22ce29e8d85bdc155c2ae4bca90b3aae568a7982858858d18e6b36ed81ee3fdaf6356f0a96445bd8f50db11672862ae43d0b1822166c5a932210b4bc52d432ae5acaeb32748352cbb9a9caca15b3b28d8b7ad64bc66557055c97b762cda107d705ed07f91f56ca7842d1f55c1665490b4bc30eaba860ff10b4bcb3286b595a1f653cae8ae865dc15bc63ad616f5ad573a549)
(k 9 15 0x574978a4ad613a2a5571bd2ba55cc11694e4acb4223e6e4c7ad2608ad1d25249c84c4e0ad2525c539a1d21ee3a56b17755c232269824e55d6642d63a4ac9a91a4dcb1a1b15a4c6b22054b821675ac316b586d8ff52dd930430eab94325e5ac990a9182265390993a5dd01f6bd91b2d6608e9066ae6d8bba2f69c8859b111b63c2dec598f5ac3a48f862cc14657f272e6b522ae0a929656a9230eb3a96bda5e2ce60860a86346ab81fe56952b588db621f65ace916b30e9cb8216b0c16c48d272139234b16a5bd0a908d854a86db9572de568568e093250c1f456855a861876dc55d6f0bb3ec5d2a5b10ad3a591060a620c162c2d6ccace2d6a197f70455c15aab8fb1662ae8fb2e2e6858d795718f2ed43157063d6f2dc4bcb5952cb8b797350c5cc30cb5ace85b82d881025b91b6c42ba4cad6d483046e5cd33216f735b125431c2e9322b430c4088916215a4cb82748db84bd97216152a18b7943265b10ad3a59163565))
(br 86
(br 190
(br 173
(k 7 12 0x664704b3b0287832d9b32eb782cccb1d947cc8aea0b7af259c8f996bf8c88b5999302e09d219633c33cc318e0e7464e32261a673889986e091e11318673ace3a426c39d195e41873bd770db66d1f0cf0cbad66847d16b22c33c47d8730c2dec88c895211e3a58134247d4f054b2263cccaf285aae03b9fe5b8879960a963ccf0ff07fb825b87f952bd85b8cf0cf26c619a64651b)
(br 187
(k 9 18 0x1962dd790b294915ebc99e23e50cd1a1658ccf0cf38c2ae8591f21e658d31573bc21eb593916b46d972f62b8e48dca0108596f50db16f444821d793058f17e0e72aec89fd15710b525d95d42a4668cc9876c46654b0a9362b79810659525bcab8b79576c46654b3020c22a4524c3bb216550c8d9816c466cd8aaf088ae0d355c61caba8619e26c7fa360cf53ce91330ef1fe39d433058f0679a63bcbf10f16b3bc8d957136236bd88d95750c32c5aca7a5e33218674aae2aea1a1652b8221672455db11a12f270458c2f2dbaaeec88d8704cf182ab83055750db10cf2c653dc92a46e4e09a12f228610b55d796c56f1572365d4a4b021733163fa685790a7af2eca169c8e2179322a183aabcac6176b3b625fc9c833662dd56c4f09f119b764cc9a1061b62c8aae5246c4725495ac382d8b029a8ab88f8678ab3dc32d1b1de3325d42ddb155ccd143053c5bb62ab88faea858fb2361a677952292e48a18c12ea6c46c5575bc53cb397560519)
(k 9 13 0xc32c68d97f272216978c0863a92b585956b2ae1792a5992b22865e4778ab94342db10c70c33bc594f71750bb50ce746429ee6b020ef10b44d5710b2ce978b3a3616566ccc981346b59330ff1ee1767396f50dc10e72d610b32d671674ec735810e718b2ce619c12f21963bc638e742d57684c109c9432debc94916f2f2216bcaae6c5d51592aea48ab9991575e455cb7b62b2b822ce186ab842d435bd1914310b15e2f21a4c355c6c57510b5bc362a78cb87f8babc881594a916f2364bcbf97518b23e216b38bdac618639d7955da117918b2f254866468ca95945bcd1a92e08978bca1639ac08c59c12f2a4b42b58a18ab8ab9762ae548a1ade286b19a228658c10b50ce0b62ab92f30c50cab8a1ac6768a9342216c0aae1a650d6f0abb22b18b18b196f50db110b2c69791b53c17618647c4d952ab85cd0b5bc58d1b5e4524ab865db9157524b3986372382d18c759428e59b020bb70454a5e066aae6981bca91575bcaf18e2ae67cb797617b2aea48d329ec080a555cc32ed6742d6b6bccf)))
(br 198
(k 9 18 0x744c88b7b6268468559382173704d79311cd6842e627eb3a3655cb58465cd68455c34d6b4c44c4b5af2e282eecdad62e66bcc8ace54c5dc5ddaf069b36989672f22ceb98bbb22abb6216f14f59c3369fad6e08bc94f322bb9d2c086c4768baaa61572a5632b2c8865c4c573316ab898aa6e689a9fd1b146567061aae2ea6591b0d7b1e38caf14a30d572c60c355d53061aae6f56710f5accf13b1976c42a4db96f296a18d51d21964651b063db36c4608a555d770d31975acbd9434c57917717725e50d6718b2ceb5b82dc8a091906e575152c8855c74b22c0aee1d2e68b3867a9ee088d87b8ef1fea1852ad614aab8c78abaee1c643c970e92ae714baa960c355c57ade19650cba95214ac099ebc8b3977177734ac81ee8d97f2d655d772ea18f55cac91b2ead7af2608bb8b58cd98353d811195653f19b1da38a61843d815ac7492f28615730ca09795d5311a4152e083a5c16047042fe50dcd5bc70485976382548e0b02d88d79810d79fe1cec796b1b6e09820b3ae6e08e0a82362186e08d117f504a7b5e0cdb6225ea0b82de99e1812821fe236f194319b5ae01704ac8e08e6afe35ea18b5ace11b2865d8cd5cdb10dd96b1d22d6a1b82565fd5dc705191b32ea3fcac8d1858d77286d88a197753c5dd4133c7047058114325e54a7ec882a4b5b9a16b2a4c0854b22d9843cd30cf1b32d669aaee08d98d8830b822a473581322cb96e1412d6e08b5b72bd9434c565)
(br 222
(k 9 17 0x2de2aed18bb8391772ae5fcb5b82cc8c8b426ad8317f5dc39d5928619e42c42d7755cb593b15716b2ae5d8785571576bcd199ee89591432ce60a96c7838ac795355c33c7fa365aca914318f0c8aee28e54d97071b8ac7b6e21ea5aae2ae59db10c5aae19743ca95adb91430c7b62286e2b7237221eab93b5ad6f0e2a3e38a2c4e33461c634d4b63c65cc7885b66a99590618d36cc6643c8a92dd7755c2eeab8ab9bb63ce90a599e564644a5aeea186793118f50c6e51b6c5d50a917752c2eea5b1e296ac96b1b11b155c5dce95bd490c1865aeed59572760d2c7a72bc8d886c42deab922dc8c39a31532ae16e40b7254b223629882c468d57296c795316311f56d831571836bcb799f56461c33c609412a6c78609432de38854ca1a3e28673861af623e2050b2a42ae63cb39822a5196e5790ab91f0716e4b59831432f623e85b1ebc8ab99118f16f645674641c5310cb23e216ab8e72a4690c59772a6d798715366c61c42cb195362db902dda310f6bdb963c5ac8598f18754d79525751b919b6c462cc799b1b161d491570cf09796b76d7b16b16b305870c7b166cc4e4a5ace68c7dca598f50d77704286bb96b12f61d4966432e1feba95262c152d8b1e2d646d991430b731eba8db2ce5647f92e1b962c68daf0ecb72cb88d97561c5d58f1af16b31eabb32db8ab8ad8c7854b2e67aea19ea1a9615742d395e565)
(k 8 13 0x36228621e989520b75945bc53c6186996eb28618d0a9ebbaae2ee1a6b2a3608c8fa19e85b5e216599310f762d6b1a13169cb02097a1646442c8c9763343fc5dd195bc4bc46db1705912723222b653dc11a1594b397746dbb0b2a3611946d676c456cb397b7142b65951b5fc236e0877afe748388196c7a16e08b29de97b020e27c41c41ceb3a321b6a98a09b1595d95d5ad1b13324c411f65d1b1b131e64433c98b2eab943272e685ed1b11b322152978e091b6b433ee0ad6e293908f9732f25dd5717732e8d96b272e6b025644fc6bd913b2684d69795d4ed))))
(br 74
(k 8 13 0x1431811c43042865bdb117f3041c434c9919729e60b02e6860897b02355a90d892f236c08e91aa4e86048d6442365aca198228646c6e56b0a9b661dd6bd8f1b95ad576c43543893a3a5796342dc46d191652ae54854a5e1f2a18ff1723bcc30e6986548c74e43925a5c51c56049c8e22860bb9f26455742c1a48d957181265196c42a42d26c56f1526047107c9621fe54a724e823e5298639a6786393a748c116b14b3028d8749de2ae6097b0a79914bc5bc304bb55d0b08f92f15733c738992ec2ca4c8ab982a58608678e2b7a8618218233d6b042cc73042ece719eab8344cf50c304739328c8858c105cd0b33c5f8c71c42ae4bd0b18ecb97b0c13bd391b57d)
(br 62
(k 9 16 0x528a96e43525c8a511f2a423e54aae50c9cb2232db96f4eeaea0a18a95d5bd2721524e5c50ba9432a5b95e41c16044e565035565165152565397059906ad7f199272bd981595a97746e4eeaea66866cde8cbaca6a5793323626a4e2b02302d0aba04caae16f6f5b15e49c84c45ecd48d2ba939322d69651a90bc9d2dc89cb221d2132b2b820bb9a24c89d139294548d23da1524c8e95257d149352ae8b48705b15f435a5f5396446a8d49912ae35234aea2ee1522d6449970b595234444b32ba97d524cd7f43029c89918b3321691674e5dd604c899a0dcb62bcb7a1966e47393b11b604748c0a72d68ad866a721812642d6c09a1272382ab952f687c87c96a74afa1ed6042aea49792d22365acb4b02d88c085aaf2524e9272aebca11b17755c5dd4f0859f2b599a0c5b42548684b72e5390ed1c416e769323a42ee5b96b15746ca19395e40c7aae4bd3153c4c56b098991244d50a94e5651773422fe5e4cc9813a42fed4877af2684d50bca9268465d651c532ec0a361d26c4cc98118b2f2216c08b59aad0aae1bd595395741965485dcb516f1a32ed4317216a2a4a18e2b286cd57054adea1b721b455c53d816846046e49aaae286216d1aca7c832c10b55cb533c7116b071196ab9f21810a955ccb56dc518108fb4254854b8a18623e8da324d46c5432641965b94326a0eb11f30cb50cb14f2d6c094a1352d4c75dc2bc5b8c33e4679d20cf42c3ac85b960bc9b90d2678e70bc8f942ccb2a5bd025c5599e19e7c8e70e719e5a89d19a12e5ca16bb853d81685395f5cd)
(k 8 15 0x2a6748749b10f93421c455c32d0b1572dce96045dcd5055d651650a531eaba966592f17950c2d6bcaae6856f304c08305650f934217963cb59a13056f05b85baae63cc114f685816c48d63432cab94315725c50d4b07114f1de60b02182cc9913b416b32c7b8b5a9e1da216122d8a9e2eb0264450c30c6a5430e4e090b060a9e2eaca31a6a99a1663026344fdb1332609a117f05bafe42cb50b30ef5fc9d3a4342d88e916518123e5942dd79464c109d0ba1c4d346c1c42e5a111f31616ec699934242c684bbaf2608d885ab32304e955d5d06689d172c082ae3cb023025c8cd63416e8d8b957452cb78bdb022160b76051b10b2f2ababa2ce5aca78c7844bba5ad6919930242d5d3342ae5ad5d16b0b5b6246b0230266b1a6085fca498d352ae99104eababc834c8596a2c416e988f9275813a42fee08e0b1a09d98f2d6e0ad2644cd18d234d57944d)))))))
(br 174
(br 102
(br 206
(br 172
(k 8 12 0x2724cc758f709143c6a855d0f0893558b4fc43d6713b16e33c43d7765c46d4734c17a6a86a9221124e8bba72304ef04e4c3714304d50557243057709c86789b46c8917a244224c17455f1370914fc609330910914fc60aae1de31c678b71029ca162ea15f2ee888bbad655c8db162d25ace28b5b92c6888b0651caf844ade246b99aa316122888cb5dc1e41a6bb9128d8c6aaee8852c7b91b216c5982d282165dc9155c62cba8abaee26ebf9813042ee9985b9814fd6b0758cf5dd1113f1d65dc28ede93f6043dcc146d19)
(k 9 17 0x5b84653f16151c2dd57244608af9532a457d370c10538bf3055702c55f33d1b15f44457c2c4d6a7e5b8778b09392dd8304697e236444cf1de0b157cc19ad2dd4762c5cd614fd2328e5ed112364cc51d531993025d54b0d54dc23448ccb15e445391d96cc7b91b2ae3bd5b52c9b9392eacc8cf26617e7ba8e2ea3dd491334349b8af8bf4e5b114b36232c5d5230a73dc85937605f50abbe227e36e9cb5234a4dc4dd39664d88cc887b62a4aca055d812dcb0a7e52c32c4cc618cf55c6aa921da9c8878a595f52433c16e8c9a52be75a7e8886a8525572fc27ea494b44411a5fa724340af224bda72d4832cef2920fa6953f2724dd7548c5d42dceb1ee0d35d4ef05b97b19e234eb1de3dcbf17b435477443ac1e4a4a1e19ea391f14b0ab0b333d3f28e47c4e4b59eecb8758a49ee2222dca5a1e47d7b0758679c69f887a92af830d570a4b762756b12351ca584da727787785acd50c74e4609574fd0b685770cf33e26ecb9871575fcb785955759cbb95f0758af0eb46c5199e31c17a355332fc2fcd351c2be5acbba922be24665a964dc123524cb26eab8699461a6296af9aa87a2609faee51d111393042046796546c1baa4ad6302146a483e8a397e14659a2216b2cca58a3a664dcc1272bd86c42cda12ee6045f8478c12a51b1a14e415223c5996217abb82ccb12351157c18146c5dc5dc912f45dcb5946a48b5a664dc2e63a2d2aee1a15dc4e5a9302af8bbad6352b2a7e5b860d610a34e4ef3fc2fc5385dcad95210d55c599221a6688b12dc374ab8b5aee2d65b99630e17ebb862d77306d286e8a72d214ec39a12eeaf8e1b2e2eeada2217b234448ada16112d2ac21b617721a5bac232e1d6af8db0bb96e2c4d34446046988599728d570890fa1a63bd613553f0ef2ae2f66a8b09732dc1c6bb8b4aca1126a886982b59ee0a33fc32e7595f2165b81f4b73bc65cf74e53b))
(br 134
(k 7 12 0x59476488afa16b2aeec8a793f2d65dcb5b165f5572feb4b4a6341225dc6083285d0ea54a221821a230448a222d66a8889412fa9c86a8cb32ebabb2d08a08b996535427eb59820d352c9faea16e32d396a41fe1d69fa220b72be42cc1362ab97560455c2c42aaf62760d52148892216e60b4a276604a795742d61)
(br 110
(k 7 10 0x5ac47cab96e658d4a362922363c88910b23658859996b095755cf71fe2bd8b1570db46d1f16111f6a56711b2aeb2982276594b989d8af2ae0a3182d497d332b2b16182234594609612dd674e42ac1fe309692dc1864e8b308d1a15248d2c28796e3c8469612042ee5b82caa496ecb8c6af618d7355f2c41d63fd8b09f91a5991f30511)
(br 230
(k 8 14 0x1d644cbbaae608305570c1604a4a362926a8cc85fc5eb4a269810ff6346053f44468468557067a325f4b29776f4d8b2e19733c5bb42888445a1714244778d09726a8fa1de1828c8c68b5b0ed2ac21aa46cc08c09232343c8619525dda1444685610468d09525e9114e42f4c082fd5f4444e4ef13342cc108c90b16e5fcc10c146c2fc5189d2fd190c32ca5b8d113f19e43c9b44414f695a11821828cac2332091445a10d2b42b08af83ca323bcc123c4d1a11bd17766433da1444445c508db42445b10bd0d22e4684a94e4b08fac585dd1b09db2ea493b342af8a59495fc19956d0f5dc68451a8e1652ee635810b58fad0a7e888858b93542dc8598231643c658f71a534c43d0b232b085c8a94e4b3067aae3b213f245a1584584584b327e0ba67a36332584c6861d4f2ee2e5a135456ca58cc8bbb7a24633c0f261aeed095b43c34c6da7e8885fd4b2ae2ae3028da9e19e36d3f3051f)
(k 9 13 0x4451910b62c46cab97b1b35d43bd99054b16445af1af5d5993523ba2a5a123c6a4d0afaa48b591b1734e49d957222b38b398d11a465611991751aa448bbb7a584c697d046ac235485b422ea354354baa3658460b528f8a38d0ad65fccd842da1714232cd88cb06d68d1b02b997f29e27e2ead7a362d65fcd511b604684a594f27e8f88597b342b08cb9872f69cb520c39972dc61c61d3957da916142c6a51959c23ed08ba8d2ac21615cc8546c5ccb396123e6581dea5aea2e6b58d2ac26a8d0aae1a53545dc916f4cd9776f4a90619964483bc89355751a5585490c5b529c8bb862dbd5d43baa4b42342bea22fe8fa08f94946d9911b16b4658118119b52455cc6855d7710b2eeb5b025a4b717f0abaee152c0a9259ccb6c460451d8b2d647c605a90bd181296d491f2ae8d9821816b4d897d31a1776cc55ca3a32cca222fa17b2cc30446b3e0bf3058b6042166cc8cad211a5ec4dd196bc66d3f63452cd5852c85982c09496a5611a94e5e5)))))
(br 172
(br 206
(k 9 15 0x3928c83fd394d46989c89c90b13730c750ab8f24e47d2dc09caee60dd12ded28659574d59905385d05b8c3434578aa6949105fc858d296ede9220cf27e48c91684695691f41de0911f50f30c893542d243416e30c434af154d29aa1668d9222466f442cd29aa1a68d8bf844aee2ae6e932cc9a2116498599ce26ab38b70e71a232c990538b32453b0ef13b42c9a89b1a45d0599223c81346a87f9865b8578c31227789fa1609a30d190cb27255c7ba6a1ee464858ff3747506a4eb1742fc7b8ef0af30c7f8ea0af4644cd35216b38b5a7644848da50f71ce55d350b71b633c6a8e757c07d9222695e4e42bd3342c09a579811ce16e75a32429820e74e42655705dd11745a5061861b4a44891354724b4a324e8658f727239c244d52ca32e13f65d392d217e74446cb324446ccb9126983988927232c4e4449862d2304e49aa182738e4aee0fae8abe0fa1aa444910ab922d085fad2304304b4912778449770e89125a474488922112609de2d228e2ae6a9224e4d30e49bd5dcb59d10739326096ed287b860aea2e65dcaf9672fe9c8e90c1302aba6a077aee88861a360ef112618739321325788530430d69464bd)
(k 8 15 0x123305797143047496b6a4525990685736a4685bd2fa3bacc8d08d5524444abaf26344e43a4bcb5212371444411660aae8c88d93b6a58d0bca226bcbf97966c46dab0c165dc51d2c088889d8e72fe60b32f28ca0d5664d08d0b4a1a162c9f85cce95dc3165dccf27e8d84dd732921363bc9ab16ba8658d52cabf84c862d232e45a8bd4e5a90d4aea1815d5a11573a488af22d26f43bcbbb321d24e43a57d6a46a5797947d1491990d7a9262da531a888465115fc0f2664991a53324eaae17f6a4e918b15759cd28b5b526083488517a5944ea726e8cc8deb026342eed798b196354634c09a1332748c155c3429f9a931a27e3a5815ac684fc82cebbb32ee9a934a9c843da13526342ee5ccb296ed28bd9a5302634d346d3d0ecad64e43b29c9817141575e488b2e67ccd87e5795d47657d181685bd0d51c55e58d0f09d22ca16ebf9aa1c55ecc585cafa9c9756a50d))
(br 92
(br 134
(k 8 11 0x13f2ea21e3a56b06d90a32d3916955c10a498c33045d46f4b48854e432c22665926ab82ac5d304a90cb28e5187fa722ee65af62f62f6c0aae10f0b33dd975ad3911e304748879962f2ba95757c1821aa9fad632c47c9f9d215b39c6a86d9825e55713f1ce32c5a41a5bd55d396249b10f2ce5dc9f8a593f5d439ccb1d6738db13b56c918919aa4fd570af847a9e73873a7e9c82249fa1eb59a60c14ecc4857d391a11a95ad3b0e71a63ed772142767baca1a11ee9d873a7ec089f8998c13a49c9fe17317332c851394ec5e4305b11772fa6256955c2146097507d3a5811571570cbaae698c14fd653acb7)
(br 158
(k 7 14 0x1732c660cab96b0bbaae16eb986f47bb12c0a360b5b42b198d2d26a8268e72ae608699890bdac22ae6a97f2d61ee55d892dc3fc759471895dc3fd3f46c1d69f8ab93b3dc73982312312594bd1a15ccaba72c58bd9892be4d469ace2ee9d8b99965fc32d8115e3fc7b93f5842ee8793f1732ca7f85dca9a1e3dc5b8ff6051b0594ff2e68dad626e3dc738b718916e7f87fabe9c9661a63421fe36c6f4b7189685812ae31260434c65b429da1e304e9)
(k 9 17 0x6a4182275a96342326a5b11750c11b32f6baac2d098d0396244d1a12d26f460af21756a4272d89bd5e4c686a58d624b48d21a15d4624ba96e3428d82dd813a42dc2dd7527216e8d9896b4ba9395dc2b6cbad632ebf98732e5dc4e57f1fc4fd8111b272c3abe1a124656cb75ec27e5b9396243545ace9272778b59894d5a902d6c3b4a34ab48c4987684b758429e695613120db31c584b723e8da3217513962da92d25f462c0e5a9684312d48d4b42f69790585696945858903128d96eb0b421d21736851b6a44d7f47d08fa361b1312bcaae1da9c84e9d209d957275792141822f2a398946c2bebcaae17b19676ac20ba74b0227e32c51c9f89face47d1b1791793627458d312ab855cc09d6302ad93f3a45e5392f42dc23e8d85baae8c835648b1231246cb5961604312d5a72d485b8bf9d24e4b09895e47d13b0ff23e8d8c489d982b585ac7b94b30452d1b6042142dc51d1b1815dce90a3a366085dc5a55f182d88b4977635571b1625790b73162d65dcbd8a59475e4c09a627e504d78e484ecb72bd692aec485ecd9b6e2bcef1a93129aac226bca0609321c827e8fb624e4a926a27255c548ab91b11f304658489d2c0b1211b68434248b120b72447d4c4b02b08c488f87b8f28d845ad64ec39c778b088fad68c8ea1b6ab82451b2d655c23e9f9331d4b73042442ccc30d31de5583c9822dc588813a44d04caae27e5fcab9d20ba2651b0658e9236c0b124e49d1b13122442dc2dc9911f32c5e46f5b10b71dec09d2328d50c4932244d0ac22f2179165a113513a749894e4bd09906c4b715b5e5bd0992b613256cb7685570c096e2ae8cac2342232b088f9570bd2a4b28b296ec48b28a3b024ca361de4d45b81fccb1862ad770db0c09b65ba7e748b2848b422ca4ed892b6312779aa0ef0b70feaf863a6a31654b4259439c778c589197a5b9356f5391f5cd)))
(br 72
(br 141
(k 8 13 0x182182a78af94f33c33c1665ea1e47d7704998610e5e8db10f57cb329e26cb70498c343ca70b714f2be6d97e1b61812fcd351c2ee9f8a3861b7e55d4f31c2ca5dd5719b4fcaf8bd98151c52474a9e13d2eeab8cd8a716a16aafa7e2bea783b4e319d34d4762c53cbbac6679d62a618e166698699d6878878b329c29e478c39665f86385f9b63a22ccd351c6242f4b29734f45dd4f18157c29c6394f524444a485eb3a6054733d131772ca50433c6f4d1524594cea7a53c30c689630beb7a599812a421c5389f94f31c2cc5496365c444d498133a47d772ce53daf2ee5a4c39671772ce9e94105998e59c68a7e5bb12302524524531cd21c6ccc0b3a16a21c6089f97ad48744b2b3a089675e51877344fcd0861aeed48ce96e27e60b16af816e679870bd31d491a93caa09475ecff)
(br 116
(k 7 10 0xc73fc778db52c44d573046a8b1186449a630ca38525333fcb31566390f1de16a7fa9618660aee0c72dc1348695355d3b43ca39a6588468b526e55cc310d11a609d60ab08d2bc30cc106189a588b352ccf0b30c49aa5b8bf0b71a13126a8cf53c4ec38cb72d40b12dca39a636c679d605d36c7598216216a5b8c13fd3f)
(br 136
(k 9 15 0x4347d4e489dbd221a7a47a4eb4fc6b4685e952d9d02693f724232cc887b12d799d0a214f1f42cc3e97a10f29691b3ad083bc9f89a194c113f435cd05d4c4a922f6d096131afe82cd3b02f4bf4ed770cf1fe3041fe43d755dd4b13529227634c67aee5d57733e376af851a8e30657cc49755fd4b3ac3fc608bb8e716e75a662461b634d3b069abe6258b0b985998e7589d9a6bb823d5f3122dcff4fd9d1a10b318148cbd1772fec4859b02675331d3625777d41fe99b421fe2d53f1341de6249f8c5a662698206ab423124d4c162c3051f194312d08d09772462ccc30bd342678d08d0b121debb9aa3eb9a30217752da10ceb42af9a515f13b3021d6d09a69fa1ae88664684c33122ae2dc14b4658b13f2cccf03916a19e5dcbd0972cc2898609b624779aae68fa14b2fe54cb793f62c1742dc718b32f4768618fabb85f98762cbf8baaeea5867ad62ee182a5a66182a3863a7e7f852c52d773fc31669a8e898b7859b0e09d2fd7717765c166bb8b11aa9fa76ce82ee54d9d5a4c0852c9fb16d0a1ade85dce70a79827f85dc38d576bc2fd6f2fe57c55ca7afa7585fd4729eb4834cb50c4a9e16aab96730c31c718a78619d67786199e5e85f49b14e608674bd21a3057715f28e28e6791f2cd4b1230a5abe60c5fd5318b524eb14b3127f8758c31c61865faee1896f4d89ad0eb246c096953d0f1830cf06088f1943e9d63867f8d6ace1fe59b122fe2be3fcb58734af9d6bbb162ee3fd8312307d6f58967421a5a4b70afb627f961312c68bb8ff16639aee86fd8912357cbb9833ac60ca797e435814fde5)
(k 8 12 0x594c4b52ce9672760cf21a7fb029f85dc1c6bbb665b8b99fe23275ade5ccb5977182182c08b18b76253b2c64b85aa7e3ac6797762cc498721a59868b0633a434b143c13647d7b1de4654b584595b33426253f19e2ce68d2310b0c339cc10688bf39c6da2617e5f43b48f026647aeece8538998c323d8b2dc2ca60434d772dc6d85dcc096e638bf434eb028d0b1c62f843cd117e4b8ce96748c2fceb0db3053b55c43c6791f0b2b161a95950d2921b13420fac4b9aab821ebb989684c69ad0d48fa435a55854f1692461676753f0d698931a9fac2077aee878878c593f26e77a463056b4ec39c87887887afe55d6916b0bab42a58cea8e6782ce678c752caba4629655cc144cd5))))
(br 62
(br 212
(k 8 14 0x2362be2dc2dc2dc9eaee246b39962460d2bb8bd3550f043d752666589939c9c8d88624bb99621e4fcb758447cb29d216a2245e8cf46c2bc39c2f4cf6ad390878b53a48db02a7815e919aa1bab086e8618d12dc1ba56cc316e2bc51aeeb585ecc49ba2d56132c2b6b59aa87837443d612dd3f0a31aa1debd8b54e53b17727e0dd1864c8b543c2bc17752c9f8925e8b593a2d4e90ce8b798631cbd97a39c9d8448bd595390c304daca5a8d10a70e8b124d856d395ecbd1492e61325e89f9733442f5652dd1b3fc14625c67539189214b70cb27257832cb72cc2fe4d830d7716139c9196e6386054b19d0afb3abf85bb169c9610ff09b09b2255f1322ca1772bece9025ba3617712457d1b0428e2c09d25e84491b2c20cb225391d20bd16e748e25a86385ccb732c2d4e9274eb)
(br 222
(br 84
(k 8 15 0x17748ceb0dd4ec618b299d15733a5d45799e0ef28cc34e4292cb8f717b30213b1d6d8af21496bc44c9d85ddb352d7962430d5b55c734bc8eb0eb29ea4afe1ee1575e4e70eb3bd39051d793ad7511318315744d0f157226c0839c87a262bc61aee3ad9d32c0c49d6a78bf8bbb32dbab6cb98719f5dd8918b376d086d8eb0eb33d5752c32d470cf4e419ecb8bbb4219743db105b99ec0a7ee681c667838ccf3ad4b0ff0cf2cd3f0879d64e4c30bd9fe51d130ada1e3ac9fa76ce8bb85dd0f0adaeea58cfb0ec48625fd362b29750b30b31868787f889aeea5b3a296d08a79e55f5494442ee878bba3e04f57728e6596e0879c6bb871b3654ccf087aee6186e9b6758a490f28e21e6da2633a1cd33c6d8a59868886910a33a8f8598bb07bb1221ecb99e30e2dcc30c3166bda9219e36c44d492c630cbd3fd1b)
(k 9 20 0x1571762225241fdb12ac2dc12e2dc59a22674ff1572229d89d946cc85957913b67428c5e4ab1662dd115a41a42dcc31893a4674710b327e27e5788798644cd5028a224e4444bb1aa2926591219d0e7444bb1964093a1791b127e52d89734157735894f427644c8f8f75ac2dd570cf46c1d6658c73a5490b709a9fe678d505dd4b3fcc304ed7743c5e54f32c33c33cb73ac2eecc8bdaf20ff29e68b120c31a2c497b524e74441965b84698617529661887a263cb025a8888d89573a44dcc39a54e452d8930209209ab16678cb4e45e51127e858cbb125dcf09a52fa302e4941071684bc85bda12f25fcbea721895f426abe9895fc276cd9a12824e59719b32e2dca397762cbcb6274b9a336306bc97d03866c5972f255dcd18425c596240678c742d794e4d8969205e51120d8a22604abbca5e51903bc85b025e41858979419b6c5892fa0c2bc834b022f2302c497719e38b9a236444895241f922630b12189445693a25e420423438ad2d082164ec81112d0a7217960cbb80e69f88993b28c7166c2765ddaf13b15ecd90213b70c890aba7619e898c20abb165dcbfb369c851cff0892f69d8690e2b4b6221e33c9f8389893ad81674bd))
(k 9 16 0x13f2ac349f53420678eb28d0f0af4fc3ac9f84299e4d8e221e0ef6b4c31d61d6e28738ef12e1113bcc49353ac53c758f70b72d665aee1965985786d9d69f8d8a46fa839c77a9619639a5e5573ac7b8a7a36d09320b58b7675ed11b2220eb674cb7344445191b113276ab844438d1b33c2dc1c4b197933c5d4e732ceb18922246c46ceb30da10d09c50d89967159d55c33c758c346c65c4eca593f675115a4a911111308d30ccb10b16e1e4e906596e33c618e22222225d4cb2a4b50aba7644c2dc558618d55dc17428a464fcb51392347d4624cc8a2234d117a1de3ea5b8276c0bea9f8bc9e51fe2223fdf55dc2ee2163bcd510b14b3bccb0559a25bbea4e52313f19948c7f8eb1449904fcff6241d6ab96e3122aea497932cba86d88d96e13544c9d996ce8624bfb3a62c3ace6b3219973486aee19d734a393b605112a42263c85b85baae16e8d9113022164e4bd9896746243fce33921fe5b89ca762ce12e2ae9ca762ce4e5892ee5d59d09da7e1c6918b311123675b0e3023ac4e5230eb17548c48c9b12432c778b725c7f2f49913911b17b445fd21a1812ee62cb9a2217955ccb0c49fe3ac1fc5599e8d861cc597a9cb9a2264ec55ccf0ff4fc32cba8cf5dc57c9a8cb2960e333d7727675b3a54b421566644449d0e74e45e82f68db426645dd9d11b196c481ce51d7b674cca2233a34a5846259d2dc6757b4e4990b719633c62cbd02dcbd3ac594c48bbb3a7fa36549ba13238a8888897b444c3977524b393d624222c48a4b32bf86251b5d42fe51cbba922e6ba9961fe2f45dcc30bd0cf2a461ca39d61d6bba2221e9d846c9d9d65d4cb6742f419ebb82f4cf1867f8b385e8cb37461a76cea721772264ed4933a6a84c8ff1394ec6757513b28ed282f57b26ad0835e888cb1aa3090d62561225d1)))
(br 52
(br 222
(k 9 12 0xc752d1f26e17b1528d8d509d4450f0aa9ca1a1d4b109c9125e8225110c119e5184e5352f48d08921a48c21e889ba4e89c91b21a5486e8d50dd304cf43cdd302304e92221ba9c848c88aee604db4ccc11d21ce88923624182ab9111d2bea1a57a9e304d52fc9c8b59967b848cf755c35455ce90f728d3f0e910d1d2ab8cea2287887851a721573745e9d213a2a4cb08b1a26a839d392ae6095e2d265c3542c45484b91a88a1e3163bc6d887a162bd571ce61a76073ad28891b1d2302ab92326a9c8e686eb3a0e726d0d44434d1b2c45a48d19d0bf1662a64da362f2674cb0db2767497a19e4dc27a67867a9e4dc9b13d33a4dd35177316444ef30443455c11e5f55739c2ae8699e658bf98b0beb128689b8bea1abc85d33a9c8678350ef0658cf52c9da1e27660d3f67511043cbeaee678baaa636d1b2a4eb10d11a13a3bc9a88d16b17b604bd14b304e90bd1ce5945bcbf967362cea721760a314b2bc8d13b2ccbc9821ba1362a96227e43418e30d891895acdd2740cf2cd9d09d30c2d69f9a254a220a952430408d33cb319d374a965c2a4152a493f2963459d62467461ccb8999835dd890bba9e5057b1894f49b46cff)
(k 9 14 0x1024d4434b296226a4686e94f1964e89d8ad93f09d374e95ac3ac2f4e921aba8598134204dd26cbd1a21ba1ba4d93a17729e5ec33cf726cb146c1de23452c9b48cad9aa2484e84484e84797d434e71131d6b9877aca1aa9d96203579422457912bd8a318e3ac6b4b28759123fc4c86ace8674894f4bd11b09d9d232c9d0d309f936599321322244ea6a0ff2746591a19613634c9a9322f67497a6ea720851963a431c658b591b30c993746a8f21fe1ce9c93b2d613f3fc3ac498479fe39cb10ff0b31fc970ff1ce46867cbda7216b48d3f13f4ccaf57c33a3fd391394ec4fc5ec61a76b59de22653c9d8a7a7e85836cbd14b5f446cff17d2bc2be918bb95f2d68985e9fece89b93f14b1754fcff10d53d650519fe5dd1f19f16b3dcbd83dd6b4fd3b26cc11690cead233aab99627a6751b0ed39a196ce93d0651da22c52d7d0654eca90ce9321de2a53d1d435a9e85989b27a7686387b9b633c42cab434850ff09b8e96fceb2760c32cc33caf07b8fe28cab1343dcab8e69b15e46513f6a427ed4a1a4698214b2d66583127f96b7d44fcc13a411e59c74b627146084786099618274b9a39a9e844c9d8c132c74b3aab89e8b31d227a6087bb3a8d97a1cd236134869822f621a48d576746749e82693d30486b125d4794ce81864da961d69f93a18286a220ff0d44fc499825f4e92c581))
(br 192
(k 9 16 0xbd0ad962468468858b66a48d26caf10632c9d9461e42f4a708d2c4c10b10bb98248c46d5b21e5e8878c13b499088a325e4a915715717932c26d1b26432d611791c4264e918905b936296659822a461cad8659824c91ae68ca026caf0e442c791990c36a48d3042cc4d87b8c21d2182b09111e4b51690b33045255b15b1824d9621a11c44fc24c588f21ee9d87530419e1667f8b73042d47916246b9a2681fe2e828cc113b43c1fe9fa22226ab836cff1868d8e25487f8269821829d8608ff2f48501362cc9b9fe2693b3042c8a923432c89865913157074a1e9d93f684bd15b246618c10c71827f93210f1112367f97a4ec3dc26d6918210f48cbd98626962ce8ab9110b70a952c2dc67a7e6083883cac2444b50a90cf1ee6086099616a8891a0a59fe2dcc13a50d05b8ff2141ee5ec7354f21a5bac2264ba87585791b34c1327592330d5714f2462f62359d09d6f44fd0d39a888878638b728e30dbd0d34fce90a4a1e15b36c67432caf2dc1964c986ab85f8eb1fe30d1b01d6ce8ba65aea5480e26c42dc62cef445a137a1b12a44c84ca22f28ad9d22322c5691942c44d1111d216b2f63dc99152d0843c58a22918ad923054a26d08739861d22a4eb32c2361d6659523a5bd075952b4b3a1576748d9611f53a4b4a7a5e81ee54c859363a41233acb1bca4eccb04c8a952cc319446c9f8f72462321965487391a7584695e08d52cc307589a98ea5a2617b3dd3b6741234fcff1d632c2c4f70b17340b33fc618aaf28658f72344d0a92361d67b93f1de9e85ec4fc5babe42c851522350d30441)
(k 8 11 0x1aa21eb08a4a362c29b8c10c139c9c88f8d8aca2b6579653a42bc73982bf8bb8e71861ba21e61a92b08678c146c2bc434e74e54f0d095b10f3745dcc4a7e1364fcc15843a4c348ccb0b52246ea1e0dd32c48cd53dc23e4d93f0f73ec15e7b9de60ad61c60af28cf709b15e7386757b33e77a729d85e8679620e72d426e6e9622f25ea7211a17a4ec739654e4c10d89622f44c89d982b089f85893f57ca981c4408749325e83053f67454ccb09fb3ab2aee8d9d612352c8d8c1137272578182a58b39774e54f33c5846085990d4e4e703882691a1025e892362434ce93207f6c4b10e91aa6759908696a2c47943d13))))))))
(br 178
(br 141
(br 102
(k 8 15 0xa48a4831cb3694525632dc18ea487fa7ebd82e6bb96b1a5166aca7e54c3fd4b0c3a261d6c5959524a194e1d60ff5ec2b67f96eb594322c32e2dc56b7ab785bac631623eb1b0ea4866458db15255f2b255c58c57cb323ea9826d5f1a6a58b39771571111750ee7faee678b717747d4330c1a57345ac5b8ff6a4de8fa1622a4dd0549bac585acc78599febb95a0fa32e5682acff50c57ca18a93743758b58d411c130232237612237654a22305812c6cb8c0abe15a5dc6ea8618f50cc09870d319721d6f14314357d6318d14358c50d6f375b107d1ba2ee374891b12e4c08136a19ba608a96954f)
(br 127
(k 9 17 0x56c56d8716b30661d3f29e30e60cc7a9627e30e1b633c618fa71cdb82f4db1660b325c539862de2824f56329e4fc6755b33d976f44f5810ad0c34f4b92a42ea9f8baab656430cd884486e8de98654b4aa4af633a6042a42d4c31f42d42ccc31529e8b18931662b6619810c3564ad18127a2b4bf13d15a302488b131c2ce9e97214933c2e55b27e3ac5997a29e4fcc10b489f9525e939374b71391872f2a58bba9e1735dd412d22e660c1825eb526053f57c04b96f65dbd1a511f25dbd2fa17ad48d8922b78c18a70d1afab78b797a9c8c58b552c1b46c47d15aba83b85e94e5bd7b1c1322674be85eb52c6aee13d33a17a3eaee2eea797f1775bcac89e972b484e57759cc30c30bd3ac634b927e186b48b38c3304db0bd89125c244b4abe3045e96e27e2fe5bc25c25d39097694b78b1956cb8b789129c1f45596ede8d8852dbf2445e45e54b17d66cba8ba956de8af8ab2dd7709b1ee09b30c2c4ab0c32cd7716e1225382f4a72d5a90b52f253d5933d43)
(k 9 15 0xbb8b72b653c4fd8117914f27e2dd816f42865a47c9ee0f92d2d6a9e2b61f2a7b9a5e866cad27eac831e9f96314f5dcad2b2c685ac36d3f5653d0bca1e16e292292638b72965dc9ea1e14333c87aae31697ac63225fcbc9772fa1bac38b7ac60b73e45bd7763437a5f4c697952cacad22ee5a41f4ac836982be81846c4992d23e9bad287c9770a933d8153cc30a08e0b0e5b98106197950c2d53f33c1772dd3f57c61c619410b72822dea4b1656461d812f28785a8beaf22826d8b78db286c18a1aa627a19ea18a1a82bb9ee1d20e92d46194114130e5999d1f6bb86e98f0dd17aa48a0abe186abb1627a61c7db0297855db71635bc30c6d9e332261cc596e16ef4860854a5e61c4bb1e5e8b79bd1babe8beab2d284a96f34a3758d0c797a17abeb02a79d60b5ade57cc78deb0e0db61d3d1876045e54b43c33c5dcc714b1a619eaf9d234abc96753c61c9e85f4cf18ea4833ca95ac6047486795259d4f4bd13)))
(br 159
(br 167
(k 9 17 0x1c11ba35286866d89734d685bcd7b1266c6ed871a963cd6b6e1634c44c56f644774f69cd1874c43759137a54874816e888fa6685b8d781cc7f0db25c31cab3a43a56108f304bd222e6863c8898918731e222a58d18aba4660d9b705bd2c26441833a4e09de24668c55d8f32260d0b123091b7e246cd98f55c33d1165c65ca598312366cd1b12e68b09116b4ad0a919e31232e6096e19e858624c795a584b58b734d0d60450c0a9735436c4c48644d55acab86a5cd584734e91cd1d2c08e69a92b2608bf86aa8655c734c0ac24446099a17a264548a198f30661cbf96b1f5b103e95750d8907d584b70cd4440731f43097a748669590ab88d2dca1a62609ba0d1b62585870b763c16ed8b06624244bf8698cf2a42dca19821822dc63c88952c4a622863046a8bf8738eb1a6ab8c1a8616eb5b625c8b099a0244b7222579a2222584cd1b11d25c867833c6891a264b7305a90ab15208d3046998319a5b8b96050d694091b2e889431aa3041a52966ab1219a5b8c12f5b508899ad686c54314332288815298b7ac48a19826e8a198f14308599ad286ccaf2dd7f30e2621522e5b72de0b72e5a5624624609116050d5a44c434ac49912b203056b6c4e90e9625a91a5584304cd3740b72d67485c8e913219e60a861d235e42cc1625a90a198218e50d892ae1726046096e3a46a8a199ae08d2842cc16a4ac8fc8d4b4a669815850d05addd6045493131216f6c460c55b021721726049898755ca90c09723869898218250ccd704172d8ac25688682344a842d6f5acc1091182b085aa86d48748b79b1245bd1832ae5aca1a6234a52c60860a1a5c8c78d78df98f68c3059b376ab868cb71bb246609830b734d6b034899156568950ad11a609d2c08312de860a62a18de9310c1605572a4604245611a9304cd7358d)
(br 181
(k 9 15 0x31a31ad48d4b22302056b7ac0b46302cd89cb521692bd910b79b75a59d0b08991d23046da7a0c7ac22c2c88c14f430660b3a21e21e6097a57b4a1b96745c8dc8dd9c3366d2b220bd2bc374c16a58d5641836a46d4d2b1e6742d257b2233abd9ee19e28d0b34abd987322718bd85d59d28cef5dc36cbd836c6795a858ef6047d19b31e183695592ea609771595a59d1590ceaeebd8c1aead48ac9696445dc112acb3a2b2d48b08bbb52d9b1a2b2644b0b025382ee7b828d773bc6996e6883546986aa16c89a918f524a1ac66685b8bd86bc9b09b5ecbb1492fc47cd786bda5524b396e7b8fb0b736c43c2e48796e698ce8abb122c2c69810c15ec5d8d3087334ef4ec2dc31a3023348719158cd318e163624db43c5dc2a58f38c16edd9de3027da6216e05bb4a6049b31c16e6394612335e31cb72cc2d2428bd19a7182b45a8bd182334b72ec38c5d8719520b33346e8c10d12ecb70b3056cc16949b0b7292bd98e16ea185d89198e7795618f18f6742c6d2b225b8bb8f72cea186f5a931a31ab389b9772ceceaf61824c46a4f736e59d890b70e329d8133c2a429d4336cff)
(k 9 19 0x26230223e9d85d8879a638d3109dbbaac95a1fe18e3acac8fa1d247d3b0a92de2aec098d4c4bd0e7123286758bf8c0aae988a1ab225e50cc49fe9e8ab863c7799a38d770b727619a889d61222e42cc5593b334ff03bc7596e8897f0374b31c6afa5e13b0cd191695b334c518d29c61d6c7aae2227fa620fa182868b90d507d55c434b94ec9911131e3fc7194b3361311d6498ff15f19a5b8af9612cc6d86d85ea5e1b65b93910d584e36cc44452d2f60c73475932c082b4910fa2e44bc3025baae31a88a6216e7f96ac38644a196e182b082bcb74bc2bcab2220c12ea66855c8899ac8866ad221ac4850cb76c416e66b1ab18b08b4a5e31248c67569167635571d103eb3a635b11616a4635bd2d22c26696e9d8c48d89692dc77848860cb72de48a1a2b46a5636c46a58d18d05b9362ada9304334dead2a1830e63cb7694c48305a96356110d03eb5230edeb621bab48305a963431c2ed69335110d48d48b96c4c3a1a1561765b99aba9fe18218218266b4a19a0b7334c15d45dcab97f33a444baad2ac9a21fe15eac8b917f05cac29d8aca626a8c49311893ac60451a761d64ed7f17f2eaac8c09fe748cb98f1723ac31cff1874ed3907b886ab22b2c6972246758354e74c4304ff50c0bb3fd771723ac2e65fdb34ecc0a5e7d89d85ed7f58c434baa620f22ea2ea5b8b18eb63db10b73fce90cd0c6b527f93b5842d26953b1d65dc3341aad2a62c788586a58f31a5b99158c19a19ad296e3bc5d5973fd2f0cd4e541)))
(br 135
(br 165
(k 7 11 0x7f9866057b068aee5ed9d17722653c5ed8155c604604ff15b57d610d10ab98168cc32f2196a7b122ee302c494f0d298d53c37a65a2618653ccd0c329ec0aae0c30c33ada3282979521773a429e74b1239e32ec48c4946888c78c4b2e2f22f55f5d5630b0b1ec095918916157d4f1115dccb196deb7a2d4eb1bd30c6683ad79604bb861ab218948c366c49ce5dd4f55c9b0c10cb222618abaee2c22f2658bbaaea785583057917955cc3564ef)
(br 183
(k 8 14 0x30c0c34bd5f1595853d0ce8d2b2eac8c0ac29d83755919a3ac89830c9886dafe16eb0b6234a1a6ce869b5e2b26f498b2eb5a7618f1d69e898986d1aae2bea9833ade862cc33747cad6152d1888875a5ec3868d9d4c433c2ee346de9c1675111d230e68c5dc67ad6978488eb1bac4b321b93325699d5d40eb1fe448669f2ce85ecd199b31e31eb5b3a9886753b2c61a930d770c32d6989ba1d22f688885a5e1decb9750ad1bac4b7ad8a921861a55acd51d22c613139ab19bd5adb11771b16a4694cd5845dc988734bd21a33475b62362de9694bc2b575504304312658db55c625111890c1b12e88c899758c7f983246bf8374609d2d8866a222eeab84a8c1246b58374c3585a52dc5dc6582dd6b3a4346ef8d292aab8bbac2698d28e93121d233456b820b598921cbd4c4ef0d30d51826c4c49572c20b75acdd30c7346e8549c12b4cd42d4f)
(k 9 15 0x56d2f4ec4bd3d0d525ea0865c4c46a8de982db9a55ac3051153c1a54ed6b10d1a55ac88a9e504cd09dad6ac86f5772621c310b6dc33a66b4aaca6e216a985e99d0d305ac91162345b52dc5dc6956b30e3459d33456a92ba821a9bab2222a793d60429e304c589ea5ede91112f4c4222a79752d6564a992f088b2e9b897a7ac08bf92f0222a79826ea620eb2b6374b712f2a53703acb72f419e5ead639abf8deaea25e5ad0d504374749115241814bca09d21d24c8bf9829e83756b222acb4a28205ba62a786d8bab1ea09aa3226a8ad504c582b54165c565372a60dd694cba9e177664ba86eb4aa4ad630216e0c1234dd1312925698605bb2ea78baa923e85b8375b134aa49a28880fa2b4b75045050b18b57ca9a5e66ac632e1b6ce8759134dc6254f0c48fa5e56914f63431a2c6a793d6242f66196b6742b4ceaf29884dd8b1991b632c698c35ac5eda36f53b0b4b7aa78618ba9b12d64385fdb17442d2c48e8b62a798f1975e53102dd6b1a64286356953d596dc4edb52f23e9cd08d26ece83e9ba0a91f41b4914f444c61d3b0bd13b21a549d616e16e9daeee885485e5bd75cc8a9e0699525e4a70c127a11a5498618231a54a9e27a2a4b54c4316be9770bd13b3756b2f24f5596940c130c5e45acc333c3046f56b56489a6e18d2fac8a9e1861d2635591595f486a7618206996e9885bb0e33cb50c1131182265a31a362468d6130d3d6040dd16333c58cb75ac36c375592222dcc30b7345370cb1b63bc32c7585b9a65385b8a30b734cd107d1aa2b458c2a5a54c42faceac23465ad8b30d3b065db14dcc08cbac617a1d6489111aa1ba434c10b096e354d3152d28c891f16162cb38c142d4f33557)))
(br 165
(br 167
(k 8 13 0xef304312d79774bc37a6bd892b21af6243129192a2465dd0d6a543063dd118f172e0b12ab8565af352b0831c2b4ef65c0e73055f1de1968cac2033ceb2a5bb065b76af8be9de1a95f589444444305892be46462cef4bc1bb3126d5231bb2f2e5b2e19e35e4652363c37ac78619236ed9b048cc787799ae095a0d33129199b18d63dcd18f6d486b46abb021d231a19628c5aab631ce919a32c609d61966eac22d463a223bd112ee518bc97732c444d518d6245dce96ec33c4447f97d30c31cdd1d61de66a5e1892a4c68bb8bb9461fe29c29ccf1ee39ceb30412a564c11725a821abb8c10cd17a7585dce9635a917d584c4922a18b08de9823125c8cd38219a0c16d57d0c1375591bd5e4734bc952246634be86099a4358155da518b2f219e39c7784358b10d5f4bc98d50cc11a52ae634bc9aa37a705890be982634c78d997d6246aa5e086b02da8da8a19d965d7d1bd624d697944569)
(k 9 15 0x2de0cf26e39caf5e432e674ad2fa0cf0ad98e28d3730c30d5768cef1773ec2ee7b8bb9de6687d87389c91f3dc9b88fabe5c8444a1a3e0c139d5f0e74dcc30af85ca86738c49ee978a191f335630bc95e5bc1812655736c35e564c5aae0bc96aabb1e1115e57733c5e55f15708f196c78cf05aa222e4c0abe7388ca6e0c362c19e88aee5645dccb8604beaf24c8c0b0e919de18e2fa5a80ef61cd4b162fac08cd444c31f65052f3ac3365ec578bcaee0a333d8f4dc464ab98e1ba2ae2b647b1e2f2678b48c0aae1226a4679814446045c996af9ce8986dd2f2de2c66f43ad8161cb38bc99d187444608304504cf17706759c9b98629dbb0a72ee5191a0c3977234c34bc4dcc3936bd830c9c8d1a22dd868cc3a2216a9c91e2ee26ce957c5e4c48c3a72182b0829cc70a32de302c38568b9946bb9860ad634d144456c759692ee0c130c75b0e30e5dcc74bcef16f07712e0eebc9865045a4fb19d15abc95e1865187197a18655830cfb2825e4a70d2af267aee1bf5a42bc60aee182759ce1795dcf70fb2825e56750cff))
(k 9 16 0x2b5232d60a958c6093d2e430e434c110d5e42dd3d3ac54c33a54af29889b99a2622b2688689232ec2e4759315e43ad6f0b7335430bc95e0d5182bd86896b2dca18bd97e5d85ba5e17e182c589895e5486bd6b17e4bccd0c10b72fc3052f6042465b96b5bc77a7626235e66cbe9436c43467585ad6332c21ad199e2c66d8e36045f41b675a1a21a678c49593741523046da1a98b4a262276a1ade02dcdb19ed2a8638c2dd633354f0f72be2a65e53725e0d8a8628655d11172618ce97d35655d795dc2f630c30cceaae15730d8718b286444a75dca099a2f238259ccd1cd54c10b1d63bc7d3355b27ac085bceb0c31d65b8bf0e32bc2f23e85e45ad0b55cc333c15455c758fa2be5c9ce26e668186bba1662c73a5e2d63ecf758c1235bc19d50d7b2de2f6b5aee7792f0c30c3182778e70ad2e43bccd55c2ceab8bf1de5bcf74ecb7335a931e5a42fab5aee1a95dd631a36dcb1861b46bb8b185eafebc98f3ac7b86a4cf0518b30b35dd230b35a4c30d4ad666ade18619d5ed7916918ec38d48b92d55b2c21236a4638dd1523e9d627ab18b91795ecc39811873355f2827f831c69b0e26e56cc3ac65ecb789186e82a5bd16760459cb95fce72de15e36d8f0c79ce5382ee4dafe5bcc70a90a939c31d0b4bc23c4bd8b2fd5744c19a2b5772fe39c50cb79633fc2de778b74dc3bd5710b0c599eab83babb9695ecef06e9775ec6a4d2ac67f8a18ef3dd6b1a30b93345e85eccf2b44a82b5a33046e94e16f2d66a42d677b4a9e97d2643fc9b8b7aee55d9d0ab8ff69416e9b85b9433fda32d41ba3dcb1afe5ec5ed6731e33a33a2bdc15bcfb56539)))))
(br 158
(br 141
(k 8 15 0x87986549430d28d2b1a5c8abafa52430e878c3604b70c092f58416e61ab618134ab0a8e0c3b12c082f6304ed6057d55c6255313912f6945f5470b0a8e6583b57d17aad85a54735e34ced21e61d5b60456d7318154c34ab48d08b76040a934c342ceaf6c09da1521eec0b0eabaee2e633cc0953076b4a5f4c0aae302c1860462d572dd2f58ceb02ae61aee54d0f10f0a995743d8917733cb495218156cab9a60d3604b4a8e89805eaeed2ac215b2f4c7ad22a46645bdbd5258914b0c318e61c7b93659c186adb2ec08604302d2ac2b98634b4ac2604bd0d297a5cd6316f2c25acb1a925b8b08b3848b1a31ab197a1720b39867d97ab4a867f85e8b9182344658c30cf16b2dc61af61ee2725a4b99fe0c333c30cff68d43067b463466a96b16f172a98c334d59)
(br 156
(k 8 14 0x1874bcab85ed8139c57c3556b2ee39c2f69f8b498b55cbdb220b7265815ac6047d96a2be302b59573050b05bade1a313ab7857a6e2f65ad773bc2d4e70cf55cc35640b5b025f4c716e8585a4be9860c15f46b4bead25a8549da738b59ee0bb87189f96e85ad62fa73857ce72ae61bba16a76ab25c85f4e70b98e75f4ab96130c39c3bcc360439c61ab20b5172604e729c2b25792f1ce14a1f42dce757c2b2b795f5ccfb0a52b26444fc33d7716e1722a4e725ec0866d570698e755d772de1ce1ce2f5772b2af92f5f4ed3ac17757d7d0d4abe15f3ecc3ad230eb0b3a16b2f5590b796b2b677868c7d95b2dd9714b62417aad96b2a5810b599e5a46db1e16e0b731cc39722fc57cb385bad258456d81089132ac986739fe15b3fc172c4aae26e0e361d2f42c5ec2944798f15e62c4d8bf55d6b15730e17e2d6578c39ce2967f8cf604a915734d13)
(br 159
(k 8 14 0x17b2e61c5612ae5ac5498910b0b506996ab08d692f33a7696e2b658468d592c6608b086394915e5a9d21d62c23a46087590b624b51872642f6ce9daab82dd0b05b8c142c1612dc6bce91828595e66d592623fd6b60439cc081b32dcb558416eb09dabb874961085977584b92d6b185bcc08b9abe4bd731ce2f5770a550d612d67f8ab852ac206896eb09fec48ad8304b555c74a623023027fa920c12867d8a1b4606095e33a5b8578bd96ec7a1631a63d77057857aee5b85dce938d815ac16e644ce8b51723056b346abab2d2839cb716158c5842e4a19a22c64c4d50e71a2ab82c255cb52dc6a94ed1850ce714316e758d10609613acb512f3fd8712f12f67450d891aa584fb0b08c160416eac96106a85b982ac931674c095e262b9835460ab24c5575ad69)
(k 9 17 0x1693125d8d18b4952346a1ade1a35ec63cb5b12312c3b021873ac196bba7630e98b4a0ff50c5f5570bea26c487f8bd8d30c1695132c6b08624528b91deb0857ce71fea18d18c495f44d575a4624768739862ee4c4608ef61c3fc779d231234c77ac2c0a96189163302be9412d42622be4b9592c652cb7afe6a8c49630cb0c397d25c598dd63c7457f0ac8c2245772dc184bb996b1858d4b30e564c16945f44d58f0c134a768694b761c6254b6044ec13b6a4bb96e304294cb694ac8264ed30e30c608cb6056f09d8c4b166d4316af96763468d9d05b8cb63c16ea0aeed2bf2316c3824541794c0ad2b080c790a52ac257c54b4a0adafaa482957d32c1732dc608c7996b08adafad2ade10b34a34a6256f5858d0b196e2b67681da678cb56ca930ec08b185493161c58c9d89da161834ecc58c69a558cb70b75bc54a82b4a5e16158cbe93b1635a4172b0821ab4b7a4c4a90b532236c2dceb07596a2625689934c2d4c1605871770c10ad33a19ebb8bb9821a532d8930c26456d892ee26a608758d33a4b560426ac08605af3166184d5812e41f444c9d8c32945dcb913b2ee63d81695611810af97732cc8832da5624c3061a2636e9d9a2b4b460990e8af6b08678a998234c5ecc8986ceb020b716ab0999322186ac833a6196e2e44cb023022d430d7b177434c1694ed55d0f))))
(br 154
(br 153
(k 8 17 0x4442be899775d4b58af8eb674cb3525e41fece82759d5d51119d2f21febfb1a18d5d58919d0bc9fe19673a22bea960a3a2275aa617939c34a58d793ac304ff50c286c69a553c2dec8852b3aab85dca506f4bd1f42b67fb3a22656aea0ed5d4b91cd0fa1fe2c457c2ce88a9e6eb521ee52853d772e43ad575f53905bceb6f42b43525ad772aebeb322b65f4ce8dd6942fa3e8bb8a3a2617a7fb3a14a56aea07fb32694a52fabca921fe17743caf99621e3bd6b0f71fe3ac6e9990bb305430f703dd9d634c109d3ac6eaae3221ce6e8bb8e72ae59d9d4e559)
(br 135
(k 8 16 0x529bad297d09db3a53cacade2fa2b2ceb020c0afa375612b22c22f2674b0ab22f2a9ade52cc10ed1596745e417a2d6c0b3aa994b305750b7ad633a5d4b183125498158c0cf65c63a2635e2dc5398619b5dd315bd6b52463460d6117d62414ae68bca625856f53c33a19d5649895abca9665837ada9755240ed62c2f476b02758ba9812b5b15d46045d57b57c2eabdaee618b782a47a4ad6ecf2b02b5a62ce8769311311316c59d6440a91a22c65b987525bd1a5674675816246446745ac5a98736256a62c68a79815f433a1da5cb4a2c6ba8ba9a55bc6ecc896f19d30e68db51dac0ac229e1826e8c58ad1827682d6e2b6a302c8b1a1820cb5bc262b798215a19e5dca508f305815ad9d56557058c3756f30e5adbd0dd6945ad9d19937abe86eac2a4816298ade5f46754b34abc85dd3163417752ca9af22aebeb020ab953292de8fa63430e5e4eb2964c59d5d511)
(k 9 16 0x3022fa584eb2764c461c98aea29e5bcc082cecda4654d6b564286ce81823fc8d0cb5dc56b328882f4e93124447face1827499d0a99d617757cff444a51720ad1fe31ea1ace98b1a0b798b262abb122bece8c48de97956c56d772becea2250c4c557665491b51530d357cbbb3a15aabb020ad68c608bba9e1a3071b6ac699d5fce90c318d5e4738bcaeea1ab22ce2b6dd9676a45e57744431a7fafe0bcb32d4b3a624ab8aba9e6057d0d4b1a17d7f4bc8fa3b460ab26a430d313020bd444184c10eb1fe4cb0e2f23e8d11f630e4dcab8f71ce5f5a30759962b2609dace8ac8618ff67498848caf1863fcc59315e43fced98744cad5d54b1751756345d4cb1bd2eabf82b4634c4b9abc9754443fc39d8d50c3020faba97a0a96f4ac961374c69ee29e2f2a5afab181fe3564edcd2f5790d48d49da3eb7a1dac08dd0352ad9fec387fb4606197a7f9da22654cbb8a9ade0c11ce758528294eb7d4ff57c61c638d0b52adaf255d9d01f5a57341fe5295767561187177276ab96b187068d7750c7d8d4af218ec39fe3dc5ad5758cb08ab85c95730c48c3fc9d986d48f90cf0d4b3a7faee6043ace757c0cf42dcd1cd0eb2a51113a1ba17a2a5cd18234836874826567162889ba2ee5a8758749ba07f33c6e83f9d63e97ad4833d8f1b531e8594a2ae2b4758c12e43cab383e5676d46d58b6054f5f434a4c9ed06a45bcd1b225e8b91f5bd15a2ce0a368cab986ce8ed56539)))
(br 186
(br 134
(k 9 16 0x764694266a5b2ebb99f14b2ae6958b13f6446d4b198b4fc99b922ce5d89f9476941fe998afb46a586595757cc798b52cd29475e5f90a3a6650c16e5a8ff0dbbaa63cab91158d3f04da662fe34ccbb462263fc2e5a15e468ccea86a5b7a18b16b1f40b734d773453f2a627e2d6b1a8614ea58898a195358c42c2dcaf0eb4443dc8799630c694d55dd333343545689f96a03fda526c34ceb52c1d63fd4b50c2debb8688710d1694609fe1feb1a7e488588a59861626885b85dcb734461b4a286d899ab08738d2abe0eb57c66a7ec0868c3ec3fda326c39cd352c6696b3020ff2864fd691da16ac08fb13f286b584fda31a31a61fea1a962ae668d1b021572229fad6fc872296056abe34d4b302fcaf2ac834662450db12d65a97955c1fe5b826cab0f716f1ecb7038b4a16e1ee669366a8bb9522c5472b69985a839cb550c0d539cc78c350cfb0a94cc2a5871770c751c57cd19ce2ee61cff1a343c9b07faf62ae2a46a8878e732d5f5e42ae32d7934d4b087aae15a354e73020c726c29cb7444718438b115616638c66cbb9a65a826c4b8910d3286539ce38cd561c0a933cff0d534c71ad62be3ac6246996e38c28eab9ee18e7fa662be31ea196b25e304fb4fd3107590b3042f2759522743fc16ebc9d6588ad8fb2d63ac304304a93b456d791430c8873af26189b15eb18214a918f2a6bc9d6de8758990ed153265770ff153624b10c14fc4eb52348bc96b0549ce1528898619ed482a4eb0a909b95275986c08dc9730ad604c703dca93ac899962266a8fa2c62ce4bc4bcf75a425ec491356c0af63cfb2d63b53f031da339c39cd30e732c7baee15e56c56ca18a90c72dce73fc3fc3fcc7a8607d10ad28c0af2af8739a34fc302af97756c57d530c0ab64fcb73acb91a31b52d439c4c89f9371327d89b93f2bed1bf22e6604dc8b7352b5ab230e072538448448721ee2dc618cf2a47d33539)
(br 86
(br 152
(k 7 12 0x28ebc9890fb2d69f85aa8650455d630ff1ce9986056b1a62b2998b517712f31e2de2de69ad6cb8cc8ac96b7257b1872f2c4a9216e5bc668b5a92a08668ce897191282669814fd5f43c19e39cc78c355c55c6cd7955d8d19634656c43d5717732c9b1636b5890ab99e0cb43c7b8fb1fe4daf607390f5e49b0a90aba1e2a57930e19699b3aaf87b8ff50c28e63855cdb24651d1f16719655ce734d4b)
(br 172
(k 9 16 0x1a352c9c98119a32e14b55c73b16346b0b1a0d31de19aaf869a96998fb13f1de57da3157266a18c0ad6ce937286db8c799752cdc939060b16e883ed7f68422460b3223662c62d6b604266cc8638ed2669c8d0999392d18185331333447d9a3304216d184fcc73ec3ecc160426ec0ad6ce8272999c96746756b76411252c62dc91f44cd9d16b604125431333a54977452c33c6115b10f48d8118112333a6f4617e412355cc31576f4790618e752c85982bc834c778e7286a59392ee4fc55c57cce8ef2163e8bd90b62c3fc71861afa2dce91611772ae39db533a6654368c19d6045dc216dab025bd4943c8d8d7842ccdb02ce95b18d33ac5a7e37a9c89f99d50d6b1232362169f97d3ec2facc8292f08b3334608bba964e5b514b2de764de93f19956c6093967426e26e9cb3a56da14cc14b6bd8d07f93714b43cc31b3286a98e71491374cd0b6f4304305f9675790e41ce68ced0ed31ac58738f750c3dc33cd1a963469fb3a3ec6741a2ce99a46c17755ca999a7bad631a392ce8c789bbaad08b796e1772a67b86393742c23cc683eb3a7799a998998aba9618212352c8b2bc4dcb75e446c4cd575f519)
(k 8 14 0x3bccb33a9c9570cb0cf0a343d57141246a580fad199d5ac689414fc99a9207bb0e46ca71a25056118f0cb1f24e4272a5b42da89f84fd412d69cb222721ce60af21a136660d8d18d465611612964fd810bba92292302c09b937aa4885b223ead622c2925b9a213f42c32d0f504cd073a964cc3123343346bd972deb5a92312a994b43c4bc52465a1e39d410e74e4c358c173334b785acadaf68da924cc2c223ebba36a1866cbbad658c1ee2d463cbbaf6fcac29f85dd631635854b15f17752c669bd2c64cc19a6f45b99e19abba361632dc719670bda9266a7ea088796113f46ca38afa96c08af8ad9430a567461caf9435842957917917950c691725e8da99d17917931c5aab61523bd4b2c2c08e74e4ff034d812de0698cb6050f55c1a68799a1fe32e5bcc799e8da9232e4ccafa8e2c21ce5484db1233aaf9190b09ce69a962ce177266adb3a1a6b09534e513)))
(br 218
(br 118
(k 8 14 0x5dc878bbaae21eb18146668a52d6bb8ff2c69f8898ff0de86794aab8ab8a9335772c6a5854838a5e2d465b0229228616e23ea1aee286a9a362c60eb08918266b3a2e5774fc3fc4656352c2d452ccb605610e70b943c5cd1b19627e2e657d1b3fc2e4548a50c198f58ca5b7a75a8217957cb18739fe9c8b58ff2ae57c28e8d8ab982cd86790f54c52d5333650d5721e4dc54d473ac0cb52d9b6842ae8d8c14fc222d194311118250d4b21e14b3acd085da7e999ce0e71de888b718b55c658a4ad633a2f6c5a360eb4448d8ceaaed1831cd290f10f62d111ce316ab8c589b30465a6616e236678e750d770e74e559)
(br 102
(k 9 16 0xaf9b732ea58afaae0cb292abaa623623655c7d50c2a47790f4dc584878a194955ca9b621534bccb9372be9c85845854b13f55c52d590f754c4453768c25e5dd3f112294d8a926885dd472865dd3f30251c50d7d13f635612a6226085a7e53aeeab8be97711b54c44cc0861b7a294bbaae1fe9fa9219d51cb481fe8891f5dd3f157524d11570eb29c605610ff2ee68a96054a7e7f9534e418614ebbaae59c1d12865eb3a33a9fabe98b0e2ee0c89491c650d771f43bd3103bd773363e8c599d42d5912f216316525593453f1491a1191774c6a7eb18b383053709faeec59315646849b8c5b4a6055712f2ee0cf244c314a3e432c891a2a4869aa6878cd858cf90b7152de88f9661fe9fa9219ea9869a8e8d8ee863d4331659c7d4e56b1530879c61967b865a16bb8a3a262be54ca1ac616b1ee2dc87aee3365dceb0bb9d6a9854c5dd8f7756352451c5ad492be50cff02cd1108ca9247859a36d783bc790e89a16f4354f7244354892d2ce95343c7590b1fe27e778a3af614a3acb496e2367bb161d6216b99961662324782bcef1fe2327b8bbaf642d8b30427e3ea86ac83bc598619d63ea722d663ca188798f52c5dd491771774fd1111151c30d574c533)
(k 9 15 0x37a2e4548888a59432725cad22d2acc1a2364e439c1ceafa72ac9370e71595cc8fa962b2a38acaae368d49c9152a4861d3929211b34636ab2c0afa1a3266ac8d1933182296d4a862fe16aa1979143304e4855c698ab9dea5943157286c4a6214358c62531131565691672c6236286b19d6a0b7a077a9646dbd604286d187d9813425a454a966c4392c0ad61822d25ca6652ce4981564d08d18d0ad21a168d5976c6446954918b322b48e49596056b0699431dea583e8612d2d2a662fa5acd08a4b02d886856318f1672c6cba622c6bba82de83fd432be43c6c4ac93155c5fc9b95f52c5dc7190f5dca98c091b30d5910f44c1f21b75a5774fd315ac51c9785a5432927f93f0eb52cac9313ec5aca9860844b4aac81f5770c356439cff5a472443c30a9698a66cec1a2f25a417958d6952c16a9f94b60457ca18b18bd9f629cc08d557c214c12d259d7914317b6258752c2ee57cb3a9699a6217231e6858913167c58ceb316a0b5a312504312529766dc5a4b193f2a42d6ab9434c476d591d13722d26a4bc8bca621575e45e4999a33bc5e54315727e698bb8d357d591792a5f90a5152a0863d571675a44c57715744c4c4d1ac631e5dd416254b634bd)))
(br 206
(br 102
(k 9 15 0x16eaba922928d88daa621e5245dcab86054b58455d5908913f1feac95346c3bc3fd432f69cbb676851cab8aba92d88a3a26236ac9a20fa46c54d2f11b50c5bd4921e292ab81f5394dc6dc56d370c726eb786cd5355c5655f52c2ee9f84bd3f55cac829cff18e44d4b087aee56d4934443c372b0a9615363d571495dc34230444ac29f84457714346d5913728657c77a7276b460d2a36a38584ff3023446e5a31da34d61161345774fc10b2363ddd12d2bba8617743c56d1b18f1235dd3f2de2361f29f8f71772256110f54d4907595218f55dd10d2b52b08deb02a587f87f94e0a938c2a4ff1de3e82a4ff1773bced4e412f52c48cc3286af93f13f28e186bb98f55d3161c48c216538ac8fa2162aebbb021de1a6858f73444bcff0ef4c53f053a6214a13134c30c3e4a72dc910a534432c8952462cbb8bb8bb96ea4ab210b564bba6e1a6a9a1e2ee18e5643e5b117b16e7f8d2b02a4a36b58b48afa262be7f87b96914721e29657cff44431c7baae13f57c3fd4b2ae5787b90f32d771132d610f2ac618ff16ebb85dcff56c3ad535240a55dda51221963bca51e44085dc73244244f706a9a657ca1912fc8244449aa5dd6927216e60857ca99de4dc5dc244b72a67ba3221e2ae77860a6e31d0b5642b22eea495f1492dca5a1e55c2be898c71dea38f74c533)
(k 9 16 0xb484cd49272564a50d19d6c089c952065b02ee8605530fb266bb89195344dd10898fa1fe6f4bc8a5a2652ad235244c4dc7f87f986528444659a330d770af9fec0a7226e55c8d8a596f19913f745a52d24e533087a922ae9b94327e236c0ad65e5590af94e0b11aa2a5790d561c57cfb52c30cc3aae16eb5848d573dc4fc525a50ef52d0f043cd518632d4b10f196bb95f28e6a99b1f22ee6186a96ed282c4ff1de5d83fcc32a5334c49d077a7e43c68c8d869a1e618fb05dcc30ef304610c326533052885304c0af21612641c4548911592964e499362618245612d252c46d593ec2de444914cc182acaf27585289111b296b083bd6b2c2c08dead20ef26429660af250d591791329c9fe14a46c10f32cdeb0215728e699332162a49110b295491532b69c87457908793269ab289815f68c7246152cd89863ecb581854b042a96608e8952bc821d6b1f69f8d8943040af2a58bb0a3b622dc739792a40ef7454b2de0e732ce8952644614cd311c915325e6f5690fb2445dca927216b16b5a4bc844a66ac9392bc2d277843cef26650d591522ee5653930c30c1a448cb0939264af9d637a3ac91152c083ec2dd330cf286b5aee39c97852cef272272af88d93950cc317d1c6549fe1d137abd90b15957d130b596e38c52457d8143c3bcb7a662ae0cb4cd0f3523464ccbc9813bd4b16950c52c32d332a5311f4bd17726650cab85ba1e21e8d87799617a9c82250f30443cab8a393f5840abba23c94a0d297a48ac230454aee12352d8113f1972eead95f4e416e6f46594a1964c86f4b73042dc9b8e71829cab27581772f53956c6a55f14b2bec088d868a7e52cc08c1272b086091b564ff0bd0bd56452c32d592942bea5982296a48a944ced))
(br 62
(k 9 17 0x2be56c2454b2865e42723f90b1de2dcb92322224c5a910f2723224e4eb1fe2168985e4eb6a45e5591870916243bc71286988d49a1282352ac8d0a6228e694a087596b2669cb23068c8816e30b12113262c49a932e489c952428654d912ce9c86254928216e98952f689c9a11476c44c4ad8184b3a62a5b1216329698a8237a27e1963bd4b286989775a42229c8fb30e5e5a9071585ad2f42ee2828f82f5412aec7855d3f0cb504a91414e59111f2ae8c84e4a94442c6a08cd977316d8855ca9744565a952455cbd8b3b1e296549111a9524525a528698861c31ea59474cca1a624e447d4118f282b09196b458cb58b5aee2ae51db11775045ddd10b591221e6c4bb941665491a55644cc47d4132215630855cb76c4d09912f48f85ea5e1aa2dc979c934aa48afa224885b911204448978a493332c88952988b19770b759d39774cd15719a0eb3425dd396a468cb0ab2272c88ac8cc9c96a5495f46f498898b02302d48644e916350cb388793313355c3bc54a9650d310b91d64c5410bd8bdb46d49435643a57915f22628252ca1ac60c7b4a1f6bbba22bec0ac20a1a72605a32f261da90a0abe56ca393309b52ca1a62d697a1116b45ad7725e35ac38a593330c47d4115719b4c4a99390b1952a089993127e2664c5431432c64c54113f60450c50d774e5dd64444458d432826051917b26250ca99811432669c8a19396b5a91471a1504605a3584cd0d0ac60bd2ee8db7a17a15f6a473967286b18b38dca86bba720ff4e5791371bd4e49f97928637a5e5195642c65dccd0bbaf650dd13520b1bf2dc8282b1b4ae89a113f6a4acbda0eb7b42f5a54e5613b615)
(k 7 12 0x2c24e4bc8b493909c952c89496f4d48c6ab25e8a08c89392e46b45049c8c6972deaf25241a5a91412924885e5dd232ac93a2c255ca48d3136d88ef322ee90b0a497755ca90689332a458cbb8a4ab28c8b1949504524524b59331a2504a962c8f1411414644656159c5a44cdb12c22364cc68a922c63fc63d775054305053f644b08ff0de87750f5ddb13525f54947ccd))))))
(br 198
(br 160
(k 8 12 0x66863ca797332e9786e996c4858832952312262a5b126e868d8953c8690a29e38b820cb0e210aa794a0dba9e6e4b9ad6262e282ee8fa36434ff625b50a7a1a29eda9aa14f1335dcc49633a40cb5a50f262b58bb9312d2a185ad4f1725dc0c2a794a1967588f9693fd1b5e42e430d6f2d20428f2b78db90d5a4a50469963160f2599694ec8f99a11f2942dcdd0dd3343341846694a15a4886697226856866bca16234431ca51bad4856972428488e31d60b4b4aa797223e6687382cce71b747cb71ee9d88c8b919ab197a9f8979a55ec25d8f2d232c2946599a27e17ab4a3ea78684c382f4a5172334f763d6314315f35233457cb70cd50c58d895ccff46c4bc1ee9784bd1963c50ce758c07bb1e4897a0db34cc1a3e14a65850c9139d4f0c38f763c286b4a3e39cff52d61)
(br 172
(br 210
(k 8 13 0x5e85ed4f2f2ab8aba360bd5dca1ad61de2ae879370352953362cc15e45ba869997a6094a3c88913276aee28673a2218250c26644891444d509b8ab9de2dca197a748768da8ed55c3226a93a4a8768ab8768bd17b17acd9814fc5ecbc97d6bdb55840d54fc8d8e4a1eb58b4a664491b21e122ab8b795730c12250d6b2d26889b9910af50d77065aee4c4e48a19111aa5dd694cccd07794abc850c55c9b94330c9f94a3a20c25e4e4981295770fb0fb6044fd6b14b2aebc850d6b5dcc11111e950c50d915a4bd1af1961ce9f8b7a62286bb83bd6f2d613374577224c89dace8286448e71a25dd110cb2ae3165dc62d6b286889323a44fc2aea1ad260cb78b489991118f5adc95dd9d13f0f23ec2654f1a2b089f8fb0a1ac23a54f10b2eeb5862d6b13153d57304dd)
(br 140
(k 7 10 0x50c738355232be286354bc99e2c2af9de679791deab93730c6a463c669a96757752c5bcbb9791574442aeb7b3a2ae53c2ed5f19d5dd430db1ee3bd6b4cc19b55cc794333c53cf714b29ebba3628616e33a6da668d8d52865854f0d53ec2e41aa778f73356b0b705bad61a633d4f55c9d82759d19d18123d570cf50c53cb58cd584af42c185330af2642bcd11da3ed9d19d355770aba661437247d92e0b92ee59d336dc68d8139d3f)
(br 42
(k 8 14 0x224c31ce584c11721022c225c9105b88125c60891136308308a18cd97726cc11433421776a4b09824c832c611325a4b90611ce408ca5e85b99677943294791020c70833bc7b94a6889989b93f236b59121f60c1214184815ac18439c814cc68c4293312e184911a313f5ac30533264bd0ab93220452cab933143214c15e42be0c21e4ef286528a18398cb1de529821821cc659912641665e9221662361de9f94b304893b59d0ce96116133a8d9da4a84446a54352c52cd0ac215f52cc096f14b1a2b4b3a2ae16e6a8e92c2878584a1b463a48882e5a33541ceb08d51d2a78ce888aee2ae85ad69fa1a2c2079674b083ca2233a3494a2f44a8c104c4b084db524284d943224c1114286c882dd5716950c2dcc167428652a2218639d61344dd)
(k 9 13 0x1574c45ecb58445996d5b713f58457c0b5445b55a478c73873b1e2aecdaf610f6d57752c1a3266888bbaae15f4456b16746db53342a68887399b585810a58d7a225690d131057d4b6cc30452d3163d116d40c22be6097ae286d54b6057908dabe26665cc78fb5a4c19671572b4d087fa8628642db94cc769815dc9fa7eaf8f723634299b6e176b4899877a7e216d09693344fd815ac15a9986787fa8624677856a1e1825dd5f52d79674296073a96d0af660460468ce74fd610ddba226646db70919cb37a0c355c0f2a1aeeea87399b2bee295aa5af215a14f5ecc114b26435eab93f5845ecaf96146c13f2b463cc12c2669815ac38aa58cd10a17925c63c73a964c96150c1cebd96914b2864cd771372a6b5863c5dd4352c2aebbabebc8d186087794abc96b605116d44cc9f8a58739774fcd30d7a6e3465ad3f15711b5e54b0a5af2bbabe10f27e88830d7955c26266ad67784cd7713f5ac57c3054b5e410a5e8d10d13344ead2a1b3a0e8ab8abb3a1794ed1115729e4dd6b2862be8d853cd31de352302ceabea5852d4f0c795752d790bb5ac50d3316b14b5e58114b061aaebc8ab8fb50c1de9f9435ac34caf9434cd9d5dc0c0b22e28d9af2ab8bc9435fc50cc0860af226630ca1aeece87797b0a5a66a180ad5e55752c9b899a7ed989fabe889ce0879de888bc877a96bc99133a6993355c43d6b2361eea1aa6067af24eca7aae276ce8ce85ad9d3047b4ceaae1812bce94fc1ba5d85db3a28632c645573353342ddd))))
(br 180
(br 165
(k 8 15 0xe71fd0a538231234a60b02355b52c2a78608f70c3182bb8d51ce7d839d571aa26239d114cc10d30c911aa312584b91434c446c6a847c9899648c50d0d08b55cc368c63c79430531123305311221165cb6ac48588f28cd21a63cc1172b08da9aaa78988c4a229988a3821c521ae09826d4302e098615f1af63d4f14f6cd6114f1aa50c88a6638a25e54c5ccc7b6e39d61161604fb06093357c62cfb30263d9d7a4131302c49c504897ab0bca2c2304244c497a2621b5c56d460460a1a21a6a843439c7fb6ad1a225a889889b422367f87f9630ce91a488ce9572945cb1211a6a81bd624af886aee7fb3a226376624ff6d511073a1a1fe53ccd08d19ac78c591b18258c8994f2942acb9584d116133a0ff67463d613042be3bcc11b52c511181181444690ff19d2be3bd5719d46c18230c33ccb23477ac219d5dc5dd9b0eb29e3fd5f50ca517731e0cb31e186a99de88830511123675434c450c609612e579)
(k 9 15 0xb38d183bc3e4d31eeb598762cb0833af2b02bc83dd8b065aeebc9894c50f16a1de172739762a4b78cd1333dc9daae4bc1a261d111815e4335612665ac97a1e46d5318f0b51a2c48d98e09b30a94c58932c5e4704704cd4ccda858d8936666cc7a62608c78b927636a2e486aae10d31ee099136a669aa131065dc136e98b122ae5e5c543c6aad6302978162c0a1e2e44bc3050f3356104a8b59c56d58111f302e496f46d4f16316f177694ff1721771b68fa9e0cf30c5c8cda9e336624bb867577312d29eeab87399d2ae3dc988bbb1619a2dc59c7f95f39c3fcf758c6ac694e753d3350c18953d311bd5bc434b91610b09822e56b0b5923624e290d53d8109116b3343fd8116b4c42e479450d3130231e5398219a434d553c4342e4674bd7942c26091b604989f62629988a15f1572fe5853b29c50caf9333fc3fd810c8a22b187144357f63ca186058f5843ca335c51b75843345c9aa38ac08c75ad4f15f2862be5ac9d8dd3043752f13b354fb7a40b31c58118106af2853cc71b5304a50daa22988950a5075a22989810a7b02608c0ac23550d16713a584b92d423653cd998b29453dbd14322253d77052ac2b182dd571aa14a889614ec5c87782fca530442c122ab8aba76ce8b194f10b4ed612dc2ac2ecff444cd3453f))
(br 159
(k 9 15 0xc792f0ed57c162678db25e66cc494a0e7694c78afade66cc49220b988563cad03ed8f2d6b197a5c8ab9632d66686d98f0a51725a80e34bd5f0950952cc5c9ce1cecd9d6768cd0cd26eb5b0234ad4afe738d31c609139cab1a52dc66834ce76042c6c09b6c7852839cabb4ad986945c92e2f6668b19a334ac0b1e8582f4a53021a66058f66c34a1a65799b60442c5c88594a5e8c099a3665bcc09a547d6b53c2342f416a48a222e58917b39c0f7724c494a2863bcc4b52b985b97b1a90fb29e5290d6258117331210f6258166c50c2c468cc3b1239da918716a624c08b99812346059b2942c45b85ad816242dc689ce86abe2e658c3465cda530258cb70b997b2ddb309b16e1a2488b9302c483345dae616ed9871b02af8738b750d8f3fcb18d11c668c86b426246fc3b5a329ebd834ccd16659d9b2d61a6b78d999b34635e68d8f2d6c08698698b72ceb584bd6716e718bdb46af8c49671624bc59cd51ce3dc5bc294689762d6668b5b025bae61a62946a8738a53042dc2dcd318233a6a9221821127696b3340c25e97229e39cab8f70c1435816953b)
(k 8 14 0x1e70e932c8f853c59c5998f3fdaf50cc095303066256f6bd4f43c04657d34a97953306d78c796f19ad0a9e0f73fd4358c44cb18d2842d810d79a14bccd5f45f59b0718428cd3ddaf63d4f0b18c7a9ed7a863023e4434a510d3343b452866afa6243b4b91a3605af0c090a5bc5d86899a7b8608b91ee59da14ed57073b0657c34d7d14a0f234457c7794a30e668b90c7b4a19e53d5f14f166c4863d9d21a75922244d4abe2f63358f07fb3a528c78898ff6a452b121a357c47d7b183226c7936346778c7a3230e46563305a10a51436a46a4374a53fc58cb90b3a86186b199a17f57ca187398758c57d0d3ac2fe2cc6a57957c57cab9a6465130b51573d21ce869d6c0b96061a3e8c87bb1e50c19e4bd571eec586d96315757c3bd83312c08cd9b316360c2866791f25ec78bc96757d4f18f16718726d890c357c5ecef0f750cff6bd4b)))))
(br 156
(br 171
(k 9 17 0x179067b2210d5a5b553c9d8c742c2ee769333122eebc92f3ac25e2a897b12898b594f3dc64425e89b422f27582eebc9ee685232d20dab1e2d2cfb6236ad09610eb34248d910d89a16d5a5834b901f5cd21abc991039d793222d65e50d624d282e4e750c5e4c8a16b18366bc8ed3ac33d0b62c2c59b1435dceb0eb2dc0c13ad8936c3acc30e31869783e90d39c29408f2c4c30af0fa4d86d4b192e1fd79116d994a6784349b3422e4569828583e8bb8b1644f953c0b153c53db10f71cec38739da0c13bc73986348304619de0d273af22f252a761ce25e31c73a1634d136f425e5ad7329e0c394f42c759136d58b2c21d25dd9118b19736aa78ed79448c39cd359c6d4cb8b994f3ac6d444d976f453d771bd6450d1771b112f44cc31233b59d60414f33c77a8618226658a1a30e2ee99b3a19137442ca1b9a17286840b3a322674a51770d09912c24099d2f47d15436ad886d50b62c16285885aee3ad0d0d9b165dd9113330ece9521520cf5ed233b4cd0b49ce66c8597702d2cbb66da8bbb22a78b394f30442cb0933694ce839ceb3b559)
(br 165
(k 8 11 0xbb8cb53cc48f70bf963624e70c330e33c30e5fcff31c16abf9ceaf8bc96708f31e32c39ccf0c72ee21a73b02a79a619b2bc9183524a98f3ad1153ccf17703ead22ee305a953c5dc6a4b49a553d59075b521d65a5a52e4e7063cbd624ce8d4b4a5e5115dc444678a715eb386186195a2c45a8bd0c32e4e73fd430daad2060abe7f861a9ed48b4b022be5c8bb99a2465dd593bc1ee3167f8daa9e604bb9795a4b985c8cc99d33432ce714f6055f18726e1f67b8de98139c39d7958ca9)
(k 9 18 0x34c18231d5f16f4dcc317b39c39d0b15f69416e7f9773363bc764de9ce7683ad5f16f04457b2dd7717757cff1ee66c3accd97715f5ecb79de1de858132bb8c8abe374b4a1a1d6ce9ced18bb8d32f6073b52bb8c357ccd8bb9371ced28ef17742d33085ac62c45e4eb18b0d359cac9ba37a1eeb18b19d65781a6858bd5ed77042c97869764f8a1a2f4bcad239a316684b399e2de13631da12bc2dc6d87497a30c979d60d33ec34c7b83e8ad2bd8b0d316eb39f2059c85af661db532e57ad21973ac5ec898b5b46d085ca5e226608b5b4661db55a433c979f22be5ed8318742c9303ace979438caf5dd811771cd6046e869ace5e4cb0eaaf26a4ac865ace60426c858a908f34c4c8bd96e869ce1ce3ac2dcf70f761c3bd6f0eb34d3b0b7b2e36ac485a5b56045ac5b875abed483aca92be668608519ba36cbb8b199e1ba33ce31a52c632eaf9d607d3acc39dec58b798b2f66955916916957c3045bb42266bbace0b133c2c4eb182bca22a78858b795f1622eec79d62d218753c15e75b1eb18bb93b1d62f658d4f6a45a40d2aeea795ebd8366bb95e998bb94f3ad5917b15f15e5a5631822be7597273835267d7757c2debba9e2eeac8e70c78cd5dd873bc5bc4cc48d9f09da9e48d6f2f65ac4446f54f5a43acbdab2cb85e59d2661692de564c7a365e83355f2f62beb786784b986b18695331a568d59445770bf91130c1f6b195e15e36d6f59c2d2998759771823756316909989730d775ece73fc67cc385dd3b30e5cc73ac65644ed4f3dd43)))
(br 164
(k 9 15 0x1110e93743e86e8978dd4442447d33a668e48af897ab6a58ceade0fa33452c9143c374ada66d4866d1b0a795f30c32ce752c6756f0dd55d591891a66742263167054f55cad076aae65877ac24bc17761d571775acf7051aee0b7a9ec49d219d18630e598d19d2b7a5e18f264f6865ccdb8a684ad0bbad661d9d14f62417aa78ad3a557052aae3e56143c5eccb8af8ff1613ac7bb0e1f215a978d29d21d63e4adb8a2b66bd611cd18f15b68c7d6254f15f15f61ca38f714f31cfb1a52b60fa334cf066af659ad68db022ee0e957c68d9d4bcbf98914318938288b3a2bebf8af9d250d77056ca94bd8118944d4b0bbb4619a69833d1111332cc35ac30c30c7397752d5906f4ff44416b3fd115dc39cbbab250d330bd9bd5ac898df889ad66682cd6b60425e8986199a0bd932d4856b020fac49fead95946c61c1da7586199a25e42ca5058a1e91a2630233444c66b5e5fc335731d230219ae0b3a42c295795dc3755955d99)
(br 172
(k 8 14 0x11126ea593328646c4cc5854b28646c5e56f69457ccc92355c3fc65ccf9a553d6917f23655c55c7499d15750c33d1b6944cc30c1de61a9eab91b5a59b05854f15715b5854b30c57ccda36c082f6658d299d6051b0ed55c0f7694674ff39229e66a36a18a197f1a555ca1982c5b4a36665d11088b4ac798153c7d83bc69aae50d790ed2863ed9d52c3ac7b87fa221576951b0a59fe09933a7fb4aa1a66bb8b4887b0258c6745fcd194f2f229e68cbc9de88855cbc9866086955b5854b0608d28d2af6bb9bd52c29e6754b5a5430a18bb97614f50c50d5f52d111431116942eea1ad2ce8b4888b4aaba667385a4c0a9e182998d28ef50d0b)
(k 9 14 0xbb8ff3354306087685ca9e8c86591957ccd1432765daae23623650ccd07689b986232a799aabaf617a29e17a31e5ed4346c57c39d4f2b61a66e9d952da90bd55c23e58c5dcc78c394f5ed4346c344a7aae3c224413686982a599ad28d2863d5f0f769438cd19bb15b232b19a553d1b0bd9192166954f0d79ee9b8d2a8eab8ab8c498710d6955b1a53127c87c86791f56c739a629e3acef52d81047cc5a9e61cbc853ccd1a3605610b722212a6095b312b592f4ec3926f4ce9fe11f3fd4718f14331e47c54b926944456f53c58cd2a9e65cb3b6a31634aa3ac267451d5b6051b062da51a5187335b507d70430cc396b674bca1e0869521b558d811633354f0cba9e42d131869786693b302a386781626894f2ee668334d1066982a7b4a7ba86ab83fc39d6350c51cb1a362ee2c6a19962ee39d1117f1bd44c6958b10b1d644ccd0cd58d570ef1e52a4304cd1bd19a1d634a334ff5dd1110b222658549ce1573358f53d331770cd28644c6ccbc9635846954f32c17a7d839d435852f02bcff674674bd0eb434a18ef53c89aae10d2a4778fb4bc14a868a799a6945cac260855cc10c36751b0ce9a558453dc5604302305b50da84eb3a48829e8fa860c6978c12e468d816b5891a102a5971f4eca1a0b530c0c32d4a94344e8a797a0c3435bd24453c34cd11970d14bcab82c4d15dca93340dd952695b553cceb025e51152d69)))))))))))
(br 141
(br 156
(br 123
(k 9 13 0x3542c6574cf17932d4f0508fb53c7a9ba33a53c9e8cd1535744f4ce87a94f614be8558cd29eae9ba14a2ba668a79fe19ab185e5533accf0b49654bce30b194f1772c63045caba75832cbd3d45f49e95d1ea31629e5085098b2e454ca79ea2ba3d59d2f4db1852c653cbe96507d574dd624a90d52d60bcad6bbaca5845dc6aab20992829797758c2546e86e9ea3045646145dd8b5a4b095d18b5f4bd53c2c6ae84e98f614be9672f46e8d1b1a5754f6241aa2e6ae95916b33c87aee4bc58d8f17705ead22c26eb1e32c5a4b19eaa7b661aa163335410375775ccb585dcd504aad66e8f95943fcb58d516b63d670cf31e3fc7cac6a28604579aac78bc9961aa7aad25bcae87fac61eab5a9ecb96e29e28a196196c6a9e3ac53d5954c2b2a993e2b2c18c39591a10a5494355590dd53ccf1255f424a678e327d770eb19a2ee5bcaf0b9a4a6787aa9e5b825cbd1892fa594595413743ac3ad65334ff16305e58b28ab28a2aa658c67c759695657f0ff5bc0f567cacb363fd6714531a5f54f36d43)
(br 131
(br 118
(k 8 11 0xad1baa285b94333418e36d45057cc71526d9d630ca99b630cc1172678a99522dc3acc5604930a919e2ee2b2af9862b2136c082d55f33c31cdd3fcb196e2fabd8b30529bace8b72fa59abe2b25d4bea8619d574be98a758574a906189f26c26cb198154d5f05cc7b5dcb71630cf5dcb38c597d584675590c389b6757550ccd2f42de2beba8c18c759cb186055f18aa99b62b231e09f57dad33615f674b38c3a86bb827d5f54d75334f517b2b22de2eebd96615d2dd790d2ab22febe98a2ba1febd8c559c2ea30d5b2ba5f4c6ae660cae8b35dc5dc27ceb54c5e56317330630c2f59b19d5755957ccb)
(k 9 17 0x16316333414e66a8a05fcce97357cc719a92833463abe186a1b0e18ebc8565531671595bd7727e04aaee4784d8b790e16959cc2a665e44c91ebb8ac95e558595872dc2b2929b6c78bc83356530c1812b2ce93a2b466a4a0b75dcb557cd33d45f45f5452c614515e618618c3ac666aca0c35945954516554c61d5f063cbb595890619535a5853d4594b1a8257431c2843045098ebd85947914228a6096e07d28aae9632a418e618a957c30e63c8d15257ccd145165335433fcdd033abc87faba6091a1f43055f04095d234c505baca5641fe09356cb71f4a9b3a1522855f05aabe2dc60966314bd15d15b2a65489b153314564ae8c8ab65f460d732dc2b25e8c796f5f4b9a8619d5ccc58beb62af99a0c106b2861225997a2be668504bd19ac796e12618163c5bd592f55315f15909362cbd0acabeb785e8f50bd23466aee619a62662c6ae87f94160c5742dd415dc31e498a554c63431658cbd5755f15f05b942ce8afb162be6285f55f50c2f42f57d14a2dc3147718ebb9866e84fd8315d5cc3156333e18154c2c662c6e8c5575895bc5cd431630d354c2c65e945504a197963c2865e8930ceb163754117f18d62d5d2f2af9b67587f8678c32babb98f0759595743ac5e87f98e1d6528b286397a5ca8216531c2b45eb02618245651725aabe19e46836cdd0579ba2ca5e9862f2504cf50c2826d8ae95344c594c7ac65dc6756116533abc8618d9aa631e2bd776145958119d1864cd590b55f4c5049b1644c59cc7a8a28a1b633d135cc09d2ac61aee578a989e986c085cd5d0c34cd5934ce9))
(br 127
(br 110
(k 9 13 0xbf0cbaba678ae996548aeaf614a18657abe0cb1f45796e1520ad99654b2ea28539363696b594be97a2be0fb6a5895745485a4b299d2cebda8a14525c53a8617d514ae8aa18f0af5954517a5b98209710a598a31820ee0ee599861662a4cb1770bd33e26d5f17717aa18ae8beaee514a929c574b2842b522fa2f429ebe952528a7977514b715f2d2222ae8a2860aba29e549961822be618a18fb2baa2aca0fa5941f55d17d2bad48614a9294bd65ceb0c685eabace80e2508bd6a5651ea2ba57cad83e9962847a81a5bd19733aa28a28cf3ec284bd0a73d5652a4152b496117b57451428a0faad952cbaca1651f44c8ad9422947ab120c10a0aca5089d6a4528f557c9b0bd1656746755d0b0b3a528af8bd2ba595670cb15b595451653d4b731c33a5488896533aae8888590aeac2468a29412b662caeaca2ba29ebe952bd82cd9d0679662dd65199322549610a95f55f1770cf30c6657d0ceaca5496150ccd)
(k 9 15 0x2b657ca915f15f2ee54b0216e5e85b99705a91e28cb18b30b550c5b97a6782be604b32a42ccbc84a86197ace99e638bb8b316756c2ac5996e16618ead8b39822f230c31d63166bbabe1025bc09e96a5e94a16f20451966bb8cf0d0afa584265773054332c57c5e5432be538a196e3b429c5baba15b30cc73041c4a18a1abe2ca5b85392614e5197a14330425c50cc32f4518609e6bb87685dd4317e5eac614327a5a84698530411a60aba2a415224a50ab653cb195f15f16e598584beabe5d4ac96507f20d432f4cb1592fa584b28ac9650b35f42cca725c594141336b2aee57453af6468b286c57d50ca78638a2b2eb18cbaba548478a71431632ba56d9710f62cb317e5b8549770b756463d61302196ba8c5aba282b28659b105494e9985dd655042fe59abace8cb859aee31ca7942af99a7585f417aa195b5942c643abe7584a8bd14321cc10950ee2b450c6094214326c30caf82556550c77166574af0b322658c214594c150cbd5dc6f43ada130a56c18658d5f0b550c17a2d457abe13d1d65e8c150c775dc2bcaf8bb15f3041fc2f4b550d6732c182658be85e85e956bbb0217a5fc57aca2ee26658c61b0218658cbd0adb6658d65181186186b285dd831865e9362ba594594ac97d2f43b4674bd6047157cc73a419aaf84cc508bf84e8fe7497957cc70624b29ea54b0e30630d67092ace2ca2a4cd50cdb))
(br 135
(k 9 17 0xc4aa62cea286057d53c2cc5493f17d3142cc2b25984f8b75dc27c439361665399a22216710ebb97a619a62b253c514d331c172c585c96616e1360ceaea4d8fa2fa5d4ae8ce87d444b318abb86757718ac099a2b62ee2eecbae6a299e768b2966284b3a8a1f42a48994a16b514af16b3341a6a298628acf82ce698b296ea2b160c316ea282caa2ad63b4cf5dc2be65a9e6e860418e578b982bcb333d775655f15f19705997b56489aee679363022ba18e6d85947d33c2d57d44cc51770898af93f2bd6713317333aae8ed5dd590f9196a78cb8b28cb0ab2bc3b49f5dc66ca996b59d4534ce909f0cf5dc6a8294c716aa78bb9721776045a431c5aaeeac9863345dcaf95d17d5942ee888575772ca66b161653358116b16b5946755d44c2fab28c32d6a29520bbad619aad8ad8b5a8acb99e16733407733ccd5dc564b929eaf9a67185155b2de0ceacac595d57ca78c486997b2a6314cf15330c30d830cf15d564a7abe2b22b2c7863db356c56d2f15957ca796edb897824ca717d30d5f15f18156ca294f2dd971830b917a2b657cb515f3b4504c52f29784f4d354c196af86691e34c6286e8c1b4a38c970e32ccbc9860579752be5e8cd1f42a6af8ae9a67482f6ce9972e6ae9532be5084b97362c1a63b9975e434c25d132e630c57553314cf0505131c667831e67b12a98c30c30c32f4669b30c32ccb995357c16a6795319b3023b8c334c87021c7d1a615d6ccb37dc56c34a60d5b6746755f1452cae0b8e22632c30cdd28432c674cd23c2e66795f11e304618d3047abe66b160b334aae8478a1166ad876abecb82cd5d14119d494c28cbaba2f55b0b330cc5113346a78768cf5e4b75dceb)
(br 151
(k 8 12 0x6297d14f2d67c8a58beac60f531d5b05f4c76254f2262d4bbab658c58ccba8a16a694c697d53cb705e59f31c5946697d5dc186beac63023342d2638c095e3358d53d5f38c33c1525b8bb374718a7b027d83b4594dd059d45234d55ec548a78b53145d45dcb3af62fa6299a2ca2a4c498e7982956f28a5a433d4f2b62a60c333c9757c30ca094f14129e718bc862a82282cd8bea9e36628271abe67aee2fc316a78b799665d5b29e28253ccf17d33497312b1866b1e5ec58ce3b065e4334c32fc2c2a79f61795dc62cbcaca1da635812c617731671a9e5f55f2dc624668ed2f2ad9632a653ca9061aee58c5dd4f2dc614be98a2823b4a785dd8d5e431abcaea5f55f31ceb)
(k 9 16 0x30a628beabe312222af96b0b1afa2f2c694530ac796e1a11cb62d7d16b5142dd8d0d3615810f32d60fb5ac2c43ed635f4bdb1e5bc5acb797b16f2f6614ae98a382c094329dc718f07598d6146ead23162f58105ad8d615790b4b02a28af8c48b163c72cb4b021a6b78c4ad6be8a985e51157d5d65c304634be8ed2d461431a695850609d262d5d6ac3157d2f415f2d2366ae9592f271b565783b4be9d63342f46298534d8115d0a1afa758f330a888668dd1da15e6984b8628af34ceb63d7703b4b75dca982f4d09691c157c4ab1a2be5ddad24a694314758609f63b4684bb9d21d61827497abe834ce918a1d63a4bd61581034c6297a2b46eb0a2d21da5dd79514af9ea09515a1d65e8cd18a19a6eafa2d6354c4862aa630ebb8508c137585444c717b197574504504e324a5ac7699e16538cc70e30d359c57466aee30a5fc594d313657c38c66aee6387196e07495d34c629e61a6316af96b38c2fe678e33ecaf56458433c5b9113021a538cbd61433c5b87197a0af34c34cc705e9a66d8cd34638d816344455d53c30e6d8dd19a2b25dca798f0bbaeaaf85ad7730eb29a61a65646154f3cc59427ca90ed1aa79856ce305a9c6ac94f2dc1522e4629e657c59c9f34c32233eb9abe1daac94f36cc73d42beae8b9b022be18d57cb295d5cc2e65d4b2abe53d9729c18aae9971da53c773cc57462ae657c1ece317350c31ea08a729e18a769a6bb8679832be5f8d98acb3624cb98b98931753b4aeabe16556cb99970ae9a62ca2caaeb3615d315735dcf307698a15d27d5f60c5ccdb31c3062c2b995b2ca2b6c794f2b2db95f0b996957c57d8118f53d97028cbd15d57c57ced33c3b4ae98a15d57cdd17331c2cccd1c11411dace818c6b11e29d8b1412ccd35dcb73ad3f))))))
(br 162
(br 161
(br 127
(k 8 15 0x2d208553cdd0cf2ee2cc489a2177344254ac92e5e43456d0768c3374731b68f86e88532c1ba8f92e12a1b425cdb595a51672ee2ee748539ba33c5fcc79b6a59821ba0dfaee429a234a1d2a58d119d59cc79772c6be96d0fb5943eca5ae26e982578d2867a961967496a067a9e2eeb18609867684b90736ca90619ba1960ed32cb52142e65b8429ee648bb8e916a31e594c925c1960e6b2b4a60814ebfaca5dc5956329e0dd25cb9b1e549d62c64fc608cf20e0c359cbb85fcd12ee30d712da18f5c42a56d53c30d65374186b28b2b1e31e5954f1595cceb17d14f5c42dd591775b42dd673b4cd)
(k 9 16 0xc38694d31a261d771692e661c55c1da548d2b9669aee053aaebb965334eb0c8aae5d4b69832b25a4b29b61530335b366cbe8cd9b6b2b2e14b3962dd651a50d5685712dac787587595e1522faa5aca0a91d6c799a15252c3ac9732d7714f19b2a6768cd0bb9b1122214294a90c92f23162bc52b1ea596a1da2eea78bb9b11da2ee5ab1e669c60d1aee53c1862faa7aeed7853ccd63c970548ed5dc66876b1e698549775cceb55c1593ed652e60d2b2e34ab88b2aeea7b1e12e0b29b6378334689c64bb1e5cd5717712e2a43b4cd66d3f33c2ae6e8cd0579aaa78658dd0c11ba6785b9a216e6685a5af3442554f2dc33d593541f62bcd51c633c6693e0fb19e5baea07db5e5794f0cd33ca55dc59c15e1767dace61daf60c33ccf8b89672d2564b9afe2ae2aeb8a9e19e30466aca0b2b361a2b98b4a96bf98760cdb14f0cb374334eb0eb12e334db0cd27c2d24f9762ee29e5dc9719a67aa67b86680a7b4a4d8b53545d8cd5dcb70a915733c538c196e0c155c539832bc6843754b3dc61cbb1653421593b53f33433e53cf730eb49b68f8c7855d9b3b4618182688c30c31da66b3631ebc8c789717631e55cb199ac38186abb36549b60bb3443d459cb2956698eb0d519a4f85a89f0ac9ea5785d8af55cb2827ce919a19a768a947cc30dd1d22e67682445aae63b4559761573b4a933d770759660c119ac79b623e6988f8cd30c3b45cccd0cd63ccf54d07))
(br 105
(br 143
(k 9 15 0xc309b3046689a2b255cad9531771526195a15319a30dc52eab6854cc315e63c16e12a619f6bb9ba1860e6598dd15a6d83eccf14b19117965cc0aa6618574c0acea398f0950ad33c5f4c30af2f64faee16751c41c38986488ad90731e296182c095d51c141254cf1862f64faee4d84a85c5ad31a568e6aba5c9d21672a663c344668b515ea39560af5dcb715b15254cb398620e2aec5841d5761cb493f31e5cc2bca59bf13e316c7ace0b75a54f16729e5a5470b398653ccf8dd54cdb3d42ca3a8ad96531e5b96d0be9ba1b32b6bb98f076aaec58d1af64bb920c113f36c1866093e568254c123415ab89da2e21864a8bd92e4e82b4619d23d430cc1192368678ce98216e15a6189b3b4a960463c5b4be84ba7e12eadb0e3623b43a57d0af3625b8608a9675770af11a13616a57aee2e54705f4dd2746484d982182688b51722ca5f46c46eaee67426cc12a5576945646941d5b30af2dcb6aee2aebe8694b71a55f5772caab9bf2e6c58d997733abd84d8af0c12da374ceb16a386b54737e136bb860972186beb0e2ee1ba57aceae833c55c9f8cf27c2b6be9752a4b52ba27e15b2ee4f936768768b71770b72b4a90c961cc31772ba59c56d7d15b5d4d1334f3)
(br 135
(k 8 13 0x504cd8cd8b51d2ab99e292594639972e62ba3b4688c333a62d57068aae5e4b69690eb59462d3f63c65c13e76b1eb39b616a5042bcb7141574c1264a796e16e5a9d6091574e905baae768718ed27c13d2bc6755d3a4574cb2ac37476986bb8b9867aae13a334b68ed36cce82e4db59c2dc55cabb4ac597730e35861ace34ab298f3745e4549c604e956d28a330215a5c85699e14633c5caba74ad61765242ed572ca0da234304ed604594758ed3342e2a49652f260441d8f1730e9644bcaae2f2644604855ddb315733667cc78abaee1da605675b553)
(br 131
(k 8 14 0x16555c0bf36d570635a5674c5a7eb582e46ead6b38578c5aaea38c0aa62cebb8538c7a7e16224c57a8e09951c538b52dc16e57aee0b363c304669b6a98c33ac1bf0bb302b3ad633ecdad616ab295763c334c7a8e1521a266aa60850bb2d454ca90b52ce594cd2ac564c316ebb91e1aa152565332cebb95624c5b85b8b4a8e176665671652ce2dd8f0f96056b0c0ace19a31c8f30caf1813161666a86881ad7b1bf62c2ed67302b585ab1e5b85acb294e336689b69f9ea1330db264bb0b2aee0af2758f16b36da509eb4a5a84b8ab8b595e5d9861792b42acbda661792b4c360455c2d6b3b2e5dcbd86eafaae9d205caba3782bcab9d26186e94e2d4cf)
(br 159
(k 9 16 0x1b31b32d63ec8708f63c2d674aae2ae4b9e62d6176ab8a736c0bb36cc0ad6b38b597b0c892627c5ad7b6042bd8f0db0f93ac2d4e91c612666aaea382d6ab95b2d2594f31b35ad871472cc51d9770430eb58ad997322a3b5e2ba2e65ac5acaf3445382a54114e75b3a06358738c1c6ab9f2b582d67c8b111eab8af1593d54762c5743d4d10d10ad53c152dd9b1644b6868b3a4787a86cca7132b29661a263c564a79ea08f38c5d8a71a5575572e6c5aee2d63d4a78b595e31651cdb14f3cc376c0aeeb396e2f6644c683cae25b41e5650bdaca2cab68ceaee608b28bbb3a2eeb9ad216214e4cc450a393e7d85ad3d2641b4ed60455c4d94908f2ee2ccb39ea1723d476b024b82aed1aee1675dd9b1652ee6056b16b2ee2dcb3ae633651c6757719d5acb3b0eae85b8594b70f35dc2ca5dcb76746b1472cc3ccfb05996e24ce32a4c719b28e5cc3258b0c75acc78a396e1411f6b28b298153caeb2e1590cea3a5b96b2eab2aee1821f238d8b1da2bace8429d2ab8c58ac94f0c965cfb0fb5ac5954118b1d23555d0dd1aa2b4a70852d4af1571572e616ac79772ea1c6b5b1611e768bb96b047acaa0b3a1da5dcb3334cf)
(k 9 16 0xdf9af0af0931c62f27cb161727596a1f22f2df94e17b26ced0bb9c63222f219ace9af5dc2d58b0548cd2d46bd5d66c3b58f3ac8f0be9863b4e9063caf0a916aa4b2e1a315ebb852c5495ebc8d9b1615331eb88c7ad231eb28c098f5dd976c462cbd8749812f65b43a46348f5f59b35e3a571171684c89651af5f456d812da0ed52d7963c604c88b689515a358d88ad1d247863dab15d6cd795dd570d298f0e9525970af5dc5dd810f91652a4bc88f1d2abad62f66cc5955b0ab9b615727ceb0873743cd6966c302bd82e25b48f55c3b5812f2cd99e2fa3745f5b11b32dc3b434abc9915f4d0aae2ae5787599615216e479673d40ddafa799820da748ed6057719715d61c65d812ee59d530ab9822d26bc679772b6c08678ab982374a95acc753c644bd8d79d616a598ad87aaee3ac9f047ab613e32cc167c3ac13a254eb604302a989f1aa7a87595ea7826c5c9f22b6748cd14f2d215d3cd7b0f92bab38b48f90db2cd6b2bc3747c8eb17b3a4cb05caf21d2c08548d29f2334b506f06f3ac5ecdd15b2d55d0dfaf2538608f91ba68aae5f85b5411af5743162d2bd9f65ac538af1da15a2f242857b622ee3e56b53d8103a54f14b5e4af1dac7816ac5b5e35ebc8e90b523d5733d47)))))
(br 140
(br 117
(k 8 13 0xb285a467afa18633d6566c5fc18ecbb02142c3aa663c3346c4cf5dc14f19d574c905491a2f23695d304304ce97515d5cccd33d570aeaee17331e3357758c32c668c095d0cf3ecbcafea98648cd18d2d469579067ab21e6be860aee33aa9abaab8a53025e464867b1ea99771772dc574648dd3cc10acd95308563c594c79826da9e7b8b980c96bd7316d674b70a115d09f33ab996e63b061b62d26e85b99ac785755933c62cb98b999ebba7e0da2742143695d5b456cb292a0fa0955f49d2ca2caae9921925a8aeb3a39a10a3e860ada2daba8aeb3a668a48b314163c2cd771832eece965374ff)
(br 113
(k 7 10 0x6e8b517d3343356b16b1a2c78d16755d0d15b46e86e95e638638af33c3743555b0855dc15eae96b19d1746a99e66a8e19a28e316c786696a31e5797e36660cc70cd09f09f6744c8a519e63aee1ea2ee374c715e2ba5a96e9f8594ab9e617ec186eb7e374cb95e6bd6b0f91812f2d7862d5d2da6e82bd9d5a5470dd0ce95e6884f8a53357704faee5a42bc529ba28e5accd63c5dc5dcb519a15e2da5c8b53e42d25ac5ac6b2bcdd5fcf7)
(k 9 17 0x8f9672b41522cc68868ace56afa1a25b5911676742cecc8d16341125ec65b3aae830d670c32da8f8ae9961671b4578c3594c117d2e6196bb85745756766d8309d0f2304c315d5042a4599675945a45dcbdaba59434461acece98e7f8a094f2ba2da2dacc9912ba5a55305297e33457857966b585056315d2c6c18b3aca1af31d730cb2cebb8505632e62babb96606697359cb35acff0c12da2da59d99322182b4865957575471412fa17359c335570c15a4aeaee0855dc60aca2ce5a4aea8e2baa78af33a7c9412d20d12bd7717359c63c5745190a2fcb3079182b2ad61fe17eb38b3a3ec196e0a495d6745699a679ee6e829eb489731c2cd1f0c6a3e55c638af06d5b4c10469822d4cf09f29253cab82941f4b32145dc2cc852b4f7085085634a495d2d42b42b4be98e548ce862d9d57434259d6d08989b18646af20dabeaae126569826882cc990a5344574b296e2ca648be93a5a43c85f86197731a372b6a3e0b58da7faca29e5fcc58a5859abab395e609ba798678594cf30462c4ccbc95d18f5acaf0b2b1a18f3357d1692d6c081b44a8ad305790c7b36182b2b16a7816e7ca9e2ca608a7ad227d870196b694a608c907d2e41a2de95a1732a65acf93342bc33442b3a30416b2bcf962cdd5fcf716b0ad304182a797333c305690574cd182b59730bf17331c6087a986b3830567594594b59632e6599ba7f8c396914f2d2608cf1692da57459d651650cd5f4c7a9e5cc5fd533751f0b59672dad08f92d210a2da63842aba2a4dd06d23e15e6e87cb0267437436afa1814cc6895a1baae98214f5b415e7cace574ac99aa387c82dd6b31eb99831672b204196e66ad653cf54fcdb)))
(br 182
(br 84
(br 96
(k 8 12 0xb28a123e0af2ca639f629e3fc9796e2c4594db374334f90d11a25f4668dd55cb28d62ca7d83fc6daca2bcb31870dd2dc458cf19a8f9e60ba1bc619423ec51cab9724685f8b3045284db0a11f61b4c71b941cbb8bba1e14223d5719e468a532c2bcab8c58b359414e5b9422ca7d9ba0a73162cc9308b26630c539421062cc4799629eb286195d266ce99a7585e485177336dc8cb99f3426946859b60415355cdb28433654cdb16e16e16e6d9d619a7f8508cdaae54ccf63c21e11a08252b4a6786d98e3726e8285a11576e4cd47ced)
(k 9 16 0x6785991f3cc2d66789f38c6f44bc53d9b68428443c374a15943cd490c72144fc4fcc725e7a8bfa3e2f265b32ed8382ad859a7e1a127e38dc123e7a85993f23e7999a19e26661cb30cdafa282c88c8b0ee08505a147cdd0b334423e6e9f6f680fb7b5911496847a9a23b42ae5f45247db4a1a52ae42b22f69ba4c8e8862ccd6e419ae8977372c8831cbb9da3445accd0d119b33431e54d733b5dd6643e43d4ab9a23eda15d4524428ad19a19e5a4ad9770af4fca389f86790f1414fc97b4215d33ca38aeb42bb82e94a669c61a27a8838a987cb0e68455cc3199342ae8d09755045299a7582aed08d095d33c284eb14a41ccd0a73e47a9b61766dc0b729d4731e60d913345db0e061db7705993726856b12f19a1a15f4cd8ab953645b712f61ce89a20a516e5d9f60cd56cb296912f20e5da82595993365f4c3be2ee9bd17d7a4dc832d475a41f6bb9877445a4abb422ca51c638b2a5e1f28391f505db0366f4b32f88306c394731ef4b221694bcbb9a2266525d1694336f485ddd168428ebb96b6655d3759d015a51cc738c55c569e60c716e20ca39c636c853442b4f51491ea0d233664468a5e54c6454121454c7a95a1ea2657d1a10a50fb344a78e08d166c851f2d286898715350454cc7ad20d1215a50a0b427455d18734ac8b3a6e823ed2ae215731619ec7868b2ede99b157695791a514156ca984bccdb7aabb222ae23ea09d125ed08cd8cb99f34a644cd99e36cd0b020a12b41d4f523e619da0ba5d454c30c68ab62b64fd756440751c6ce8ed1245745d68419ead93f0f334441c9f9b60c88d2a09ba27e56c839a13d4ad335c5))
(br 91
(k 9 15 0xba8bb33a6886897214938c6d95a2ea7687d87d0b2176689492ba6a83b55d08faba3ecd5046aba6e86a8db3e41d4468af344c10990409496747c92e3b42bc4b9aa1f26086e8e31f236c3e4c10593b4bb0f96043546099d04d8b9354f71c61ba6d86e9daae8f20cc9ba0b2524d50d28c234acc891344f70ce9ba2e655cd10d114112f664dd204288c2a48c26894a3324c8b91aad285c8d15a4c70184a128238a4c9ba3b45c9d6292c082eeabb4a0dd1a2d2ae26085a4b10c59833dcd519d50410f3dcd55ac354354c70913457716930247c5dd5730e60aba0559ba7b8c11ea1ba688688cf3b458c5058f1ea6d8a48d138cbb214604d686d975343008a4879902344ad0d130455cc0b8a2ba2b4ba8d5165304b31991817b41ea6054f7146086087591eab8bb8b3355c10d6a9e2aea48e2aba102a08665753b51f14f2ea2d61eac198f0d5594ccb0e1a23057d59c1f2bb86e8eb1b630ca4b0e12f2cc7a8cc9c11640ff1f4dd204605495ac525331472d65dcd0973574a085dcbe94731ecc891085304d1674cd)
(br 77
(k 8 16 0x7b9aa07c91a658769a21422345946d37422c508f9354c10cf1650a5132639652d63ed992e260887aee6e8b90979ba3dcd10c10c1344ed1471470dd284c70689ee3ecc1354850bc9823b45e4f9053cc11f63b4eb33d81033c31c5dccf1e4284c13dcd50a39162841773dca131c3065dcd0b3a55cc117743cdd0990bb996608cf3ac14219e8f98276aba0b5afe678b9a5e60cbb821441cc12ea678839967686a9ea05957f5acc78ce8fb5dc58d5733c33c930429ee2ee61cfb4bc3ecc10ad1aa304c3374bb0768a999623e3d4c341c2045d48508793e608baae66780cf5acc395d6659d15a304dd06e8b31f2978b99632ba53ccf1330dd60c59a8e07c8a5675731665d5773dc25c478c312f27e598af081166292316ab9a25f85994118653c61d5d47cf318b28260421c54ca52eae28a095d15d6659d17129e4ccae8a38f361cc13accd)
(k 9 18 0x2ba508bb0dd2c44886e94a33a688ba8792e438c33ced302568cc86584c98e66436cbb284664638af07a9762bcce922688308b8863ad26e9990892ecc08ed294204638508813746895a2c43dc7a8eb2e4850579ba1967685085ad710dd344850ea2942846e84c8dd214214cf1573446d0bb9963325c5573b5a50a51da1b47c833c6d1f275b0214232c51c3fd6b0a127c5a5530ed1b6658ab9a24282a65090a6786756b3755d30457429234a7c867aba579ee37268424cb5b4a644cc8d098f322489760c38abb72db98166431ee98cb10f33c3a66584599eb8b4a14259c67aba2ce342ab9a219e354689f2608a486a8c798774c3b51f1b930eb3b3260452455cb5aba3e466455d5d1a260981684c899a0f26841e59912216b57433d7117919e3e42e45c4a133417eababa7583b4b30cd34a3686656b5745acc7ae26e86e9770c31e614a7b88f19eab9a260855cf32a611f3043c856db35dda119a1821ee38cbb0f733453ccf0c119a798d29a2c7879879b42ae9ab008d28c68568d5684790b30c26682bad0ae20fb53cb5b4a3447c8c38a3b4a31e6acd2b42e0836b7260835468b421f2dc922107245910d0976182d2ad22ba7047c8e3605ed0c102ecf90f7574af0f73d4d50d10d13042d66a879aee684f70d53d4cd0ae8f21962cc618688bb214214ae95ecc842ad22d215d2bc574ff6643fcd13042ee2bccf1763cd6b18722c5aca71863459916b2ba60868b222bad099a6e8ae85acdd5247c8911a22d6292cc8d096b5746899a71865830d993023e44099a1332f2658ae99e1f67c9821822a65dc2c88131e57599374eb6748d))))
(br 189
(br 91
(k 9 18 0xb5828c9533c4b84a98212ab48c68b593314726d9d3e451cc196b34241c58ccf3342bc61d47306ae812e3d5a328c64563266bb9ee1672c633ab49651824b8428c118619d2146a84a99d304610fa265a504e90a2642cc3c8408b32749b182ae8099574b59163c8a49712ba4283fc7daba0ff6944b92a608ce8b5b4a7c95e15e33a7f9522ae2fa6447d952152b498d157674354b4ad660c205770bba66b8965214184c116526453c998fb13254b4a352152beb6e28e15eb5977226141674ff14f30d5d31c4bc7f8ce9492e299830a9e1c159ccead630c594cea8230467460aba152382b295d1652147d334dd07f8dd0dd574c715d33c704ba99a2ba6081fe6e8b91ea638c9186304669527685e4f50b53b410a4fd870f355c316b18bc8ed30eaba5e11d5e4ae8fb51c1527695d28ea79920852ba1475759d324214ed0ed5d455c5f95d33a3ecc133c67434acead20ad9524bcab94f5f4990d29415c4675692146946959d5941f6b295730433aab8ce9fe53d5d37456cab959181574595d918b18b61d7518228e12657587186316a0b3a669d61920fa5a8214c91962d457a8e08512aa3834a4292a122294a92d4cf015ed799d694c0a7e27e51ccf0f518751c30ed9aae5ad4f31c0d2aca5c4dd1772cc3546e9f242859daf31e53c970af166ae84b9812923e4913dce3)
(br 77
(k 9 14 0x1f667a823a43a4c30e933c30cfb31c28e7b87b9f6504d50ff1862b655cf32d453cab9da0fb32267455ced0dd3d4c72a43247d818eab952768b1a8219e2a41f65498d3754f3ac0ad33dc517d1c55e4324fb1c53b4eb33a1590cf55cb5b5e06d3fc4b861aaead8ada8e18e838ab96b33abb9d2c08658638993b4714ab8fa758759ea1d69e8b2b3a648bc8fb27a2f24a8ed30425c3fccb19e2d4ff25e4f4bb96b31c5f44e92a182ce9d20f72d28e98d0c10c114725cf767431cf535441c5942feb298232cff19e1d22ccbf0c11f6578428b314f32c2ccbf0b3304f71712ee1feb282854f14f5f52f12f60c56c6756951c2cae0957085524cead6639bad28d48a3a7a2ae648a39832eece88f8c59871e660c33ccead627abb9ee6a8d48679074f4ed0dfa0e47ca78634f355ca38d2aee0a131c60b3a74833ab5afe060afed48c3b3a7f94f0f355c55c5059d51c674abaee6eaba17333c30cb5a0e23e1f45acb3292798b29496742e6678ab9472ee79aba1ee51cf90598b13dc165284f733a558c30850f72ccf30b2ad653ccf0bb99e6755d1826e86085dc9f41c1f4cf027d073d5753b424c306a393e17531c5f99d4bc2842843e92e5cccf3accd)
(k 9 14 0x165375d90659325a82bcdd35415e6ab3a2d61d616b7044a9bab29712f26083046a860b3abcb6e29216934233cd5065b4260a7a051ceb684c11c6ce85ad4933a1d62bcd0ad217e674c13755d0ae9ed1572ba2c59d3ac71b020d55c43754932229230e31ea096b5946855d6740cf2d6aeb3a6099a0c71feba8284ad3025f4c88509574f42b57533c3fc4fc8394725ea48cd32219ace8d2971284644594adb3a2657d3fcc70b99650b352447d9115d2d6ce9fe5f8ce847da3334f30b8b8a1f62fa6695a2ca5ad9d0cd574cf37413e6684f97709314f27cbb8af51cc70a70af51c292a798e17914f28c970cd2fd571d9147674674fb1575d57733c1da638529ba18e648bf0b58b5acace99a9f9c638a38a604b297d7041bae09652ba4c8ab8fb3042e2e28cf157302594c14f437433ced0639da4cb220ed6444fcc39eaba84a8648cf3b42c655ced34ade95d5e432c33c33d5d2f2608b995d27e648574ff1f61fea092f3741a355cc328228e3fd5d3359d3aca9)))
(br 91
(br 210
(k 9 17 0x1121775743e565224cd12a2842ba5cccd2740b266952758e31730a95dc362664d88faae8fb32254819eb58c31f4cd5940a956d992922cad8afa31e51c2a5775a4dd07d0ae912669a22ae2aebb8b4b1e2ae25581046952b2861ceb157574574ed0dd47c47cd156c23e6d8ae8fb17147cdd53c1c16c5571775645dcceaba23eb48a7b025958b06d895274165674cf234344ed5e4c106e86e8ed1f4374952a41f67048d1da4e83cc7a9a23ac3d4ed2d25a85a47d16916b5742a5653743cc6e9a2ce8768bb8a798623e6888fae22a4b28953743b4cf13d12a67455cb89ba63cc09d6608e212a2ae604b2a7a1a2e09790aeaee1ad6444f46eb06b481f6c398b061322bb89f96b60cdd5941527aaf2ec81c668d2f282c78ad95911f5747db0662cc398117109f2e2ae98f2b2b98e098112a3826e8f527a5256b0344ed1f24747d1eabcb8a0c22d6574790f92925748902856b1f6b28bb98b5a4234b2aba6e8b484fd990fab29912a47a8ae8db07faba6e9821473ec3756b2ba64818246af25a4c78eeaee13e0f7294e3564d16748515d05c8fb324325cd12a1da5f4f53ac10a6384f92f2ee1ea549da68855cf70cb36255d77076aee1f2b587aac6192b2a5e1521526384a96aa78b59812ba5953f38c27a2a4d11f23b4db0bc9e63b4b2827c7caf2594db30456cb997716507913a2a4a7b5ebe8a49733ec664d894962c2a5911656342d64698b0d7b9abbaba6e93216b2744fc7d18b12f3ec47cc709d1425788f9826e8b29912f20664a11f4b513a1e4608f973416926c9d0fa4a8b58a7aca5748e8508ae8fb1e4609365a4dd1592ba1f2b28b5aae316b484d8aca666ccc1aee2ca5646bd830d163cbbae6ce9ee18f25c1ba5797625e2546747c8284af374f721409f5747d2d4e304499a19ab881857127431c2249d5a4235793d4d5)
(k 9 16 0x5acc79a118f1635ad796bc58d413062f2c385d56b5cc1a2ba98364431ea79676343543fc60cb595e6e8c398219230e609d61ba474f959460c5f5470eb28e63d5705e4eb51d751470eb63d5b08fb1eb1860c7f8c3374718c18b53ac53cdb1f2b28d798d0c6b225d4beaae5dc5f55b0bab1e21ec197758c4f4ce8af1ea47ca7ad2e492e0f556c685572ea2aeb99630beab631eb1b220ed17d3ac71aae5ccb1af21fe3ec678c39912fa5d4bc99d3ac1ba979c6b285d4b487aafa5a8ad97517d31e5dc43d6b5e447cc7ad2de81d6bcaae5cc56d7d15b5a463d6332c5e4c38bcb625f4b4a9e07d0ff44cdd1f63d429e33d7d38c664bc99d2e65f4eb595db0ceaea0ed5f5570ed58c37acc8a4aeab58659571b153c715910ad5f45f5755c45d4282de8d167569724a9053cc71773b4e31821911da30ca7ab65cc6bc32d472fa5c4b9aae29e608cead2182324ba8bb9f2b29d61da304a79b6c08285771820a313667577344458126d795eb585e4d11734f4ed1732ee2f22e69e9da678578b59723b4db063a9e4fc5489f95e2ca52433d572d44fd9d38c30c5247f93d2ae362b2947165674c915716560cc12ee7585acbb9832742d6d09772825959d060daf13a7b9aa0a4b425f49d26433a5a5650b995e1ee4d9aa1eea08ce9a15dc851bf11f33abb94119d06cd69674de90ab29522d22ee5a51f2ae594c13755d0c59673e43dcc716610763c5ccb5a1e51c63d6716753c5951f14f4fcdb19932216731ad896517432c504f72e646b62b58c308150436246aba2a565165634224c39331a22a57d674204598409a22e65f51f152568599826e8ba88515d3025f421591794305cd0bbaea7a9da2ea67455c24d5b29e30e998524ab9756bc7aac64782c6b895d10ad78d894f2cac58d79915d459430d5b17355d9d1f458ca383b55b2e6bb965177574b33accd))
(k 9 15 0x10a20e6090f0a7a7e5682d6839ea1f2ce99a0a10c747c879b619a32c54cc741c29e6d8574cb6748f8658ad9632d25adbd2ccbeb7a2b665865ae214132c5cd9d5a456d910a123ea798e0a732c6083e94f0b3574a098eb29fe11232c5dd5d177674a785750f5a45c59105759d2145699119d23ed8aca2e62b459afa67859464450565284c73ecdd0b295d33cbe8599653022b6be95a5dcba99d33c33d3f33430c2f22faab8b2ad6cd99e5dc9f827e58aae6040fa589eaa398e0dd53c9f85c4b59652c65697514f1c44293f33caf0c7a82594594a08c595766cb199e2ca25d830b298e15d2f2509410af594cf5ac55cb88214cf5ac19253ad29783345799e33a52aee0a55dcb48b599e61a1e71860455c61a1e7190715319a47c30d0f36c604ff0b88a7af22f25a99155c55c60afa2ae58cc895d1575f51f02d5796c4d28bcb322f2c889eaba5f5730f6a9ec0856aea67854c24cb515b2eec8ae618653c6c4baaee20ea99ea2a6ab8a9861aae5cc5c5632ba306ba97d47cc73b43046e8cd19630c21c21ca782846f29e49a8e09953cc314f14f51cdb31c2ba6d82baa39732cacd97714760cc74fc6448393f29e3366d95e30663cbba1e0bc996ab9690cb29e3ecaf0af30d2f19d0b990a284644af0214b317565196648b88b30a1324db1da15e2baa49730c90fb14e60aca177574cb3745d4608aeb3a346b299a7f84a86bd3d23c23d9d0c91733b42caa795d0e23b5b117919a525750cd10a5e59d1f4214ae876af227a5945e4953043b57515d19ace94230254c54d652c65ccfb33ceb)))))))
(br 102
(br 174
(br 117
(k 9 16 0x16361c87887aee3365dc6597f17f674b29fe2ee2da5ccce90a2dabaabe33616561ccb8ba9615f5d33062ea7fafa1fed9861cff60cac855d1966daf0bd8c196eb79970cdadec38c399b53c66d5762c17d244c1ac2628678f31972f660cd084659b5656f18156d9d1a13621b162cd7a222261d92f444b16342b69810c75659d57d4910f54c3cca98d2aee2fe3cc675532ee29e5b9ee41c29e5b8a4865d8b302a795219d524c53fc65cbb97f14f3fd5f4cc2e259587159674c58c5b065dc3fc604ceae22e60dd62d832dc2ccceaca079b36ce9735dc2dc2dcf326d97099aee0ce99ec5b3619e5cc798b70cf16ebbb660b366c3cc67aeecb9a62b233ab28acb0224a1596959d60c60c5958165c21e34cb999e3fc5baee628c18cb864b020eebb8bbab236c5996e1715ccc18c1b0233abb9fe2e634c2e6cb9570a15dd9b33d191830ff0bfb064f9b36940f36955717abb862c61cb9b3abb90e1b33fcb35b46bc60860cc13b2c582c44f97762d1109f16631a5f8a70812dc356b698e0b723431c5fb564449b17333c38e29c9f5dc5dd656745b57557d3f17f33661cc18bb9a619b21caf9bb08717ec3ada2aebd8bf8a0b0666cbd85b84097a305770d897a44b4a29257c0bd93e6595235e61c9b0a91622f55f67457c56cc3b5e5b8fa136306199235875b43055f1491a53366656d2a43025dd9704baee66ca085fb0eb68638cf1622da46abece9421e56043665f85f9e62dd8705e97e34a61caf93617e27c678a734c5b8a967416e29d11033c9b674b697a33a5b4a13b413e3745392619e2da55c9b2842c45dca913e8884d8b70a129cbd3058b0ce8bba22d2888abe1fe2fc8897f5ec3fc3fcbd65c18b336b0860b4217e2b260b3a5eada1fe658ad8adafe61d4909b061c9f26d5f32e5ec8eb025982fc6390e2c43fc6792616e33cbe96f2fe19e5a97b19d57c1166097eab8b08b15243fccb31547)
(br 121
(k 9 14 0x61cab94b2ee187474ac8bf9735dd3f18b2fe1fec386298735ebba8e08f9a6bb9870bf98a61cac98d5f54f149316214b08444d30b7305cd18b1a92ee53cc596e6e88f8a398218e2d54917f09faeeb0aae628a389f99e2dd5728e4cc2dcc71eebb85b98b0d118abb9fe1825dd59675a511f15751c33d490a3b0e30ebb8c3b8631661cc6a8215733d9b21c13ee187b977634b30a4a82292c3b761770d0aee5fd3f55c674bf977316998664b8b3a28e53c9f942314c706aa7e5dd8d0bbaae2aea3982d2ada6754128e1b151ccf1112929f9811b147c4fd570bb99e23a9f8bba3e2ee51c6f5493fc5d0a4a8e55c3fd3f09fa22bb8bb8d4a7e8f96a0ddb669f97713f47c4fc2cd493fd650b72da3428f85097d55cb28b286eafaa4837e66d3f182dd834dbb29667b02a7853cb69ba3045b4cf0b75dc5dc598cf182549eecb8c596d0ed1a35acb28ff5dc146bbb3a2b6b983058153cab83159b33a19ead8ad92e30e59851854ada152a79baa48bb860ada14953cce86954f11f5dd6d30217e7f8a09872fa116d0b16519250d2aee6855951d7b)
(br 113
(k 8 13 0x5ac55c6757b13f16d56c6e97ea3855d6b1412f6bb8ab8ceaf6a399e0a0966d08bf2ee17e62c579774fc4fcb8849b3a33aa396b1813b4cf57c24c51c9f09f4fc24d6b14932e15f62d3f17d3025ec5c4ab8b51573b4bdb16a38302a395734ac5a9e678888ed2f45797b29611eab9410ce96662d3f29e67aee69856cc70870f6bb813e8895952ccd88944c57b5ebf857af63026757714b33616ad785a9622aebbb16a38bbabe678ce9830cf166af96b15709f15eceaee2be33a33d775645dd814fc5dcf74646bcba8bb97562ca78baa922be4fcc5ada2ee2be2eea39491475b4cf4445dccc85989fb16c0a4a14733c6e8b597f2ae0cf5fd472beb6857a7e28e52c2c53f0ab99e6eb1619e56c9f96b60417b35eba8bf8cf31c57a8e2b65050f1ee08f146678af4fd77674a9)
(k 9 15 0xf25ec999411464e9021a2314b10a32243d8b7196224518871f4689522822fc6184fd65146598598a932c8d0a494f30cbb89f95b1b1464b119728e19cb58d890246a220b35ec196316519120b36c4b146460c5bcc3a824fcb38b3a9e5b8558790409965898ab08224b296e2e62ca5b99208166432c79234850c50b3196a38cea664fcc11412ee5f44fc8fb522ee142abae22322f6b0b02302cc85dc5edab6a4305811341721a4608d088cb52428d8999444464a1195fd161048ac2564bba3e1fe27e5851f30458cd8ae62c2ab8bd860b8a2c2166a3b62c098a1470c766d3f13f5dc17b51d7741c232bfa1e9fb7a37aa097313ebb81669f9415dc5dd4762c57c464cbb7ac08a0af667819728d471970c52eaa3aee28ea097b17b57ccf1a526657d0744c28c5cd410b9aee2e62f53f2cc2cd7b15f2829989f98a18e2f5470bda8e28ccb0a72be34a628cb52cff6740611a12456107f91f685750ff23ecea8255c15f27ccb0d2a0e8f8bf98b30232e51828c9f55cbd99e2f632cff0b32ee63a8e2b633cbba9e0bd2e67f85cc9f36c5cccf0ce9b610eb98ff5043fc3fcb35dc5aca39b32ee69a7eb69da14709333d6d16d5ac5b45cccf1475dc9b05e92e41c24ccf1825b8152d09995b42f65b5411472dd771d90ccbb25b85dcb71995b59d214224504b70b72c56113328e2dcc137454cba863ada1ba998baa822da19ea4899a8e53cb70c70dd1af53d3315333d1936cf7))))
(br 204
(br 160
(k 7 10 0xce9630cbabe8e86ab4a19d316af8b9ac6c6ae20bba86a983fc76875a3ace9ab2e6759af286cfabe1ee32cb9ac62c6a4aea1ba2be7587cb0e1ba1734fcc796f3ada90a1b3a33ce316e50d8f17319d19d3ad431e67f96b5dc2b6af98716b1fe16eafaee18b57d2f44c56c1ba7fb2e62cd28c5abe1eea18c558d65)
(br 164
(k 8 14 0x65d652be19b5b45659d0ceade1ee11f5ed974bc9faca3662dacd96514b60d750b512f222464ceade1075bc3fd9728eadafad186757f2b219752c28d575f465c19b68cdb41c9faea6884f8b7afa63c9799b186b697355c222d485ecff30d5b2a631eb18de85b9d633a4fd6d0ff2f619d5bceb62c1fe47cc358d650eb31650c6283aca720e4fcbeb3a8e8de8af96d2face8f760587031cb33d45cccf05a9664fcd30aba7e1535d4be96d0b75950711933cdb0b532e55c51cb30ab85fb0e42a7e27e638b2ab67186a865db333a678a517523a5953f17d2caad9e6111186b684bd1162c444a9ac60bd9575b5116945b59d0d88c761cb78de96d2c6bdaca34a6751d3756b)
(k 9 16 0x16b0d35dcb381866e92531447cd352c3766759107c986a5abe24a3029f9871815ad5b2a60ff5c46cccf1562be33c6f4a595f2ce7f8c5a3e2fa47c5b8ff5dcc30cf0e331ebb819ebb9d636d3f0bb92e2e2b98db3fd2550c366c3973494978dd9ad61c3b55f63c61d6715f5c43b4b9aee2b62b697857cf53e4bbad631e2d6c395f5940e0b66af8bb9e63a66cd8f61c2ea7696568c744b285baee9281f279b4a4bc3043cd8f594594871650a336c979ea0cf3cc33ce35dd6b55c5942ae3fcc35dc63c2dd5f0db47c7bb0e27e19ec786d9ee1653acff495430cd879a2228665b4a1823dc888ad97767433a444e31b62ae444eb29d87079a3e444d298106795f38c698db0f91b635474ce369438ccf9eeab88f97b302444b35ac60459ccb0a92ea8f88f97555c34676c33cd311f61d771876b425cc3a5ece827ccf0628b333cc38c75dc61d2f444ed0af1966043dc758f315ee1850b0e13e2eec38d555c1d619e7b8bf18eab98166d2551c494838ab859ad61d69285c4509576443026097566ced51d535b468c68c8f9a61115b46757d01c6abada4f888868d6d1a6ceaee0d327d753b5470cd97b18a2ea6983556d67547494b586982aec8adaa3aa608f8d12b66996d3cc56ceb0cf38c2ee798d50c536c344e35ac304c68b686989f16eceaee16e33a2dd775d4cd9da9f87b8bb9d606bceb55ccf2ce0cf3ad47027cff3ac55ce35dc55cba8ab94b674b29ee928bb883a3e19e1fe539d638cc307b9b638cd150d59)))
(br 192
(br 164
(k 8 12 0xd31970cf55c3ad071075acc30a38c927d5f3ac6d8e31eec3b3a33a071b0666d9d61c2a6684cdb3a9987ca9e19d1ee6d8f319d38d6b0619873ac53d3f5856d1a12b668c55c3fd5b33e99857c4cd5736c684ad9c6568e0a9e3461eece8f319d38d6b0ad8629d6a796b16b29e7c87c871ab66bd875857d0eb1ee28ede9531830e31d68c96d19732c55c5f58732e66dbd30c46451cd31bd1f267d9d0a39533ac799361e6c5a661b61bd674eb0d341cd78cf6c40cf1f2699b16f46f4e35ad75)
(k 9 17 0xcf18b3ac62831ceb2eeaf853cdb2ee38257d5b14f3142ae56ccf2ee69836d4f3e54b0af9d6a985aca79b624a15231431ec6859cad55cd353cf30306644a92f6928a7a22e08152c3a4a629d614f2a434c65ca9494ba9c69f87683fc979da34a71ab625ed0834a25e508bfb767f8a5704eb1f20c7a0e998f9063d0729ee099d3ad530f51e624a53ceb16720e684913d46082859d694a9a662b6bd8eb41c769a11d64887598259853ceb1a65897a0839b618a758e36b46d0674eb0c59d6674c1444928b31826746744958b3acc1b7a2d6674a7b42f495216663c6b55f15f744d29875c41b6b594f3e5470b118f594595b325e5acc1861d6557c30e759471b657ca7b5a31624ae09c61874bc56c67cc39ab57c9f1c533ade8b5af61874956518753d7115f04f95f2aee8a4a32224a55d8759455c58858abe99871ad62ae60c5d52f2be7685958f2d6a7952af98716231630eceb5a1da60d672ae18b33a26659b5aa3857ced4bc4cc2ae92b16c796b29e24ab297a3061eab58af9a63ccd194f3e53f5b41d65dd4f28e0c512627e6da4a1c6645470d78c53ac6d8e353c24a8c8c118d234304c53b46d04d9d62cc214ed075b5e28e35e9f9c608d2ccc10d42ccc58468a38b6a7ec59d619e11a2c5af38c38d671b43b41225b9d638ca52f417d28ec39d627e53cdb1862c6b59f2b089291d2fa0bb9daa5862d331675ad3f19d2faa38bba4ab88b28be9824945f5711cd6354f0999d64746187593f29e0915dced2dc4944d8a39d638d7b0c31da244595251ea182ce9a61b56345dd9d14f5f5192f559))
(br 198
(br 160
(k 8 13 0x19633ac8aee67d5f06bd971c95dd8f1775cc57d9d5c42bebaaa61431b15cd7158c3823e55f0612dd8f7055f07947df90e0abe2be5ebc20b31426755f07cabe8f9221713fd430c78a118f47c5e8c20d547c9153c0f7684bd2e66e5635b4494c7b1e234f962d252ddbb1255fc2b56b1632daf685e8f93543dcb8a865d450c166719432e2bb8929d616647cf91bad882e27fa86ceaca0b33ac8c8d7860daf0eb63c6bd1f18b29e58da171c9f96e33a27e1a23e4b75cc3e45baca16d4fc9797a16e166768f347c1665b91f31db705985c4b33fd730bd63c62d650f917ace94316d47d870a78bdac6d09a51a1464166a196318f2c68c9a56bc6856d3dd61)
(k 9 17 0xc3abe6a40c123e59cd30c16953f2bea79530e30d498f23ea79a6a58758d88e30cf182759861b138c63ceb1baa78678c793f38c2eeb89913ad2550c0eb2d41b67b8c79fe998e30e3182688ab88f96e39a6750715f2ae6786797533abb9daa18ce8b88b397a1fec59914cc60caf91d19d66cbb8d29e668866ced11938d6b0bd0c73b43ccd11c6d1a7e1da5fc2ae7687faeea18d18bb8f3304d152c34a609c50d12b4fe8e28b8b4adaa9eac859d8f2ca1828f8718dd1c6678db18f1666eabe0cf464f90c3a3231c7bb661c62e23e5196944d8d352c465590ac88c96753d71075a9e5e8af9a212f53cf955c296afaa62ce31eb787699e47c5bc30c2dced33c3746dace61c0e363c6daae1967fa9e47c60c60cd13ddaf0ababe1dacd85bc53b6e31ea786e8db59cff1cd0ff6751f19b0d127cf76841666183044897a122ac9713b47b8564ed36c3b4d107f9a26e875b0e2e661cd9ac683a8618757c27c66da356438d6b0f30b5a225998f28618f5ecaf919286b983acb31a25ac6d97a1871ba5b943594ff18f1435c447d6b1435941e6cd9651bad2a9e9fac21a25c47c8ab8ab8b8a5e5084bcc159c3e51f122d089291f5dc136998d354c41c7b83682f4ff04297a839da14f57cb89873ac30c2ee6e99b3fcd113317149455cd130e7b9822e21713fd3310761c3fd250abae241ced1e41ee3447186783389b19e839da5e922a182ca408f23041d6488508ed3046d86786114e7197a18f16ebb8b334421cf903cd8730470463cc10c15946d1250c2408284c12f4688439f2f68b292f30657c0eb57cb097a59468b1eb78b08ce87c9711a2b08c21e66a8355712c23e47903ad711f236c79b0e25e5dced17709f55cd11711aa5dd4f305a54fd6d))
(br 84
(k 8 13 0x1eea183dc3fc7bae2a198b23eda852cbbae2ce875b2233a9f8bb94714734433a9f9774cc4ccbba8618666cbb92f3b4286ab861d575dcb58a193357c674a1aa654cc398b3443448b0f529c156589534cc675251531a231ced51d915b45acad8d799f3d45ac9fb1658c27e71ada20e7b85accf2da2d69f9e62ca54c61c8387f8cf25e3e9861bd30c54d9d6c4694675d13362c6da9533722ae54db14cc1af2a650d872c630ec5850d533361ea97b46de96a75a9223e1b62927195a1bd644bb86954962dfd06bd636446f5433169286795307ba86bb94b19f0ed5dd5f1bd0eb5dd656743227b8dca3e23e322386e8b3a6955f0c71433dd6317b18e3361c6c7b7a3ad495b541)
(br 140
(k 7 11 0xf227ece9bd1411bd1dabbb622be2eeb09432a6362b8847d6d316a0b5a2c25c4590e31b615738d3f1ee6884fca09d6122b69f212f4fd5718e718c793f33c7f89f8c736c36cf90488c736cf70ff0ff30c33c9f8c5a5e5a89fa661fe63cb1a822a655c54d2f1633fdb13ad49)
(br 105
(k 9 21 0x13a224688b09571475258b16b28e504a5883a3a0cf524a5b1616151c87aee598b78cf2be20ebb8b0a8ea1887ace1b1594b08590a996626c38c4f9dabb89f9d62eea98ac9533d48917750419d50489274348678e32c4bd0a39121ea839c90b32c57102f4b536220e7a912a48498b10a1912618c5a66504f904f8a09493ccad05aa0e47cf51413b48104482cccf23e7697a1e638cb1292b6883847ca35dc41d1d1774447a88390f5b45b553344491132ee31eac836cbba1e1593d50705b4f9224408bd9975c47699ec58878f910f15e16d3ccbf14e1123447c91e9f854cf541c1da4082f5b1224cf67441cb6ace1ea1ea689410d13b51f1843b4758a71665247c86754119d51cab8cead62da7699e147292558c31b616e186494db3ad071411413ac3accba923b45056d1492a6504f943c35a5b4f547c790bf16619e718ed1ea1da5046d16134436a675653e423c2ca75b16a4838c51cc5a4a5e8da99d525590b998b5645651f0eb19d3e565071ab23ad4919108f27ea49ea1c8a38a4887907114644614cc2f56b0a19d6618d08d09616b479a4a14938d410cf1532be19ea3b5a7689f89fa1e2a6839a22a65aca48a4a827c91f5b491)
(br 91
(k 8 13 0xbd2827b850ca09eeb887b84594133d491412da7c8bb8ada925b42cd411b317723a5b4614fcf31652da2d6ac833d4755d6f28e63cab8c30cf1f2b5843cf961d4916b11f30e538b2a4a9f87ca6614744c4fd6d2be1eeb1a826d8a384f94713f5dc979432f430c4f97719d1e5710b18448c22c636c912f54108914114642844b622861729f8b6a82488838bba7e309a27682eeb2a86286af840ac255c584afa8e0896754907259d2da4084494930c1023ea6631650c3e8408c39127a96a0fa17a449da2486d4f909f9f2ce89290236a3466c4a0b3a28e65ca1a4ab88a18b9a82b68c38b517d1f41622247d362ce8c198f5b458cb6a82a48f21020b62ee62c7d0ba282598392f450c675413e45eccb98f1870e5491472822860faa097a306504c7a923e56d244eb)
(k 9 15 0x2c2d68569251eab883acb530e505490a09027c8bb9073440a15b4b09656b5252acb51073b4c38ac9914cc47d412f43d4f914116aa483fd7f14668bc20db3e452427d6509d32c838cf3ac20441d713b4504e31e41ee68c68cd130e504db1070893226d8284bd33ced0a099e2ee9f9c60c30cf4945253325c4cd5f165292675410f761ceb0ed18636c57ceb1471b633cb79ee20e1da67b221b68fada488838c59633b47b85dccf38c15f2cd070f7186bb8659fe0b925ccf0ff28c11e679072c4eb6c42ccbb8584811722c47b9d6171292758db41c494ce99e17a1b11fea49ea1a29287aafa0eb224e4830ceb5243fc4f8973459d12533cb689229233a16629c61cc313e839d633c2663fc3accf362ceae22da7c8f22a8a584f9132eea383092515f6754128620e1426b4838c214133c915b427e799a22825b4a49aa2da7c8524c3362286768b69e62be659ea048ada2662dab5a8e2c6a0943354f70c1b0e51c58d410bf3cc1f4b29631473b4cf12526625ec39410b0a8e5644ccc3a92c5ada097b0ea4b2e0d5aeea0987063b3a4fd3357c2be67857ccf51c57c57ccf27c2825cccf3dd433ac9b)))))))))
(br 96
(br 174
(br 159
(k 8 12 0xc5564679d21a55b435559177374f316d36c3ec678638314e9564db185624cf314314c75dcb38b398ec28b753c11a698a798a65d811872d230e624b3aae6056d3ccb90639b633c2ce5b99e31c6d8b71772feab8bf967604c5062acac28c08a12ceb69e68e857c2cd6531c3a45c8c536c3a4cf1a23025b42ee5e89f674ed1a916d112ce9110c518eb29ba7f8bb8dd11a2b25b44693eb695933633a5b58904f9a633d7705dd3367413ece8d596e59abe15f564b6b065e8ad99e3cd7f18961c6cd470cf1a661d770d3266af85b49f192c1b021815c46054704fb02af9831811e62cd772b2888b88d7b0e6245646d879ae227d9b17f31665c6856d51c2dd770f317e16e6999e316afaae30e0db6259b1b330e19e6059b11d60cbb869b52cb82dd7733a1b35fcbbb52565a50cb966674cd859b8660d5f594eb)
(br 163
(k 9 15 0x18154c18a748509dacd8cd8e92bc3a42bcf35dc17a5b8f31112e4d502da7ba66578638679e68886d85ecc52da5c879b0e8f8888af2441b6798bc88d3a43cc7b95ec0a9e0c52be17a2da6595f41c5b9da1da6984f9611571d25a48518e6d86bc8899e222a786395e2dc1aaac97e798b69ba8982cc6e9561ba5e8cf11f0bd966344679da16659cdd2341962f48d3a42b224c598b6a222bcd10b3146768c0831d7b2bce91ec5b46059b36c3b43b56d1ee34466ce927c2be19662b0215e32cdd19e589fe08d3fc6382cd6d2c42e4a90e91664f81ec5b49f16254da91221225084f9772a6ac97a0cb5dc4f8a1374cb2a444832cc721432c8d08d2856d08d24469432cc517717710acdada04e9964fabeac834c166bfabed497b1595b433c912f59d1772be664bc8bcad233ac38679721a65b4ce9222a61a6bbab2888af9970b90b966d8b0cf2f6bb8cd8bfb325e43156930e34266d5f5b41a64f9530d318a2feceb36acaae16230e66d7919719e2bc162cd9b332cc50b129e27c679a62fe5a4bc9850ff2fece97d5ec66c5e54f0bcb36bf86db0eb687948d0c52c42359d0b15b4c282c463b365ecc59873064fabec09d62ae2ae6149b0b736c659810bf8bd6a43ec5b8cb142c285ecaf8c5614c5b02316ab869ac217a28410a3159955cd48d6b02b69d630a1a65eccb0c2b02628bd97a2c2665573a51d)
(k 9 16 0xdb6057f19741c2da61ade57c2dc36c6ea2215f3a45098916d0b69e6cb8ac9771775f4afb0a88827d5f1b654ccb31c36c65c54caf9a61423146bc62b2e6d8fb16d15f314ed19b24c5e8af1421925885e986af9d206ace936d5f59c31274aee63b021af3fca986d98519626d813dd4f0c30bbb5e1af624beb2e2dad09e636c3dd530f70628e936c2a48c9e65b54f66cafaae16e34c6185f8c59a62b2d78b6aa65dceb0ab99b2ee54ceb0284469e6ab8b32a65c8c5875b02b19ee1e6b386d866d7b34a196b69da1866e834d593a45bc60cdb16d32ea98618619da2dd773ad074f4050a3a629e61cd0931422bcb298a614f30638be8c5b3634abfaae79829c628a12fa798ed65c5f4768799d22fa55cd35dccf17708b1ba638ed57c2bc2be63b5219e799b6a7836da90c30c757d631835651f15f0973a45dc30c57cc50c56943144db127498e2be314604af9da6781dce93cc31c62831ced674d10aface6d86a4c39672be14e6a4c51a4dd3fc1bac48c0879952a786dab21422cd1d0f32e43fc9b3dd4b)))
(br 180
(br 117
(k 9 16 0x3fd4310757cab92f0fb4fc34cbca8e16e3dc2f5770bd51d4f05c9596347d8564fb4f427a7da3a05b9f629cbd5b45b5792141365e865855cdd14332c8508544421c4297ab686597d27433c5296d0fb2f2a385b54754c14abe9652daa7b7a31e5c8ad96d16d13aab86756d2fa6154716d54d1d0b914329450c50cbd5b457ca7a7e0889f6b697951c306a3a3ad28ab8c31f62ca60d254f4a9031cbd1a55b52f1f65e4c7b1a0db274b689997a7b8d697d2dac397753c61c9e90756c5dd5913d0a914f4bc63d3323cbc8b698aab833d2515f19e5385dc6d96d27c474c94cc2ae66cbbb1a34ab6a9e9f85e98d23a674b6aa60b6a66598c516d53c34a4988504a9924e85b8cf0b734c418b314e5e9f633a2757951d810564bd2ca61c7da7a2da99861d6118d57cb286ea9e1a633d7723a17a4f5590bd1ba3145982f4fb6956d4fc4f42a49791e5e46293355c1863253354c0cd9bb6742f4b34cd6d29e1a62da6589d2fabc8999533067da8e17a20e1f67f83897933dbd15710a4442cc4597a2be65ada18a29c31ad795f32ca550d6f)
(k 9 14 0x16f59459c6294353c50c619872661436954f5b451c998c329e8e88e8c352c16d2ed5713d29e52c2b2a3a86578a1854a9e0bd1432de57a9e4cd6d37452c674b72da14e6e85bace2cd1d3dc69852c5b97a0b72eeb685e8b73fc5b4a79861fe3dc52cc718f2dc9e87baa616ea3a3a6e8619a67d85c9f214b4742da7f9a22da998a59862da4742de604a511f1812fc6d23a23e4e9f2a7813aac9721725285c9335b416352cac9a251c999fe16e4ccb6a3a3022a4b69a50b1952a58152658c22fa5b4d131a528be8b7adaa1a9e7b9b61812da16d5dcc296533aaca7e1ba14e2f2694d116a8985bd6d56436c57afa605471652262e4bb9812b2a588f9792ce2dd5715e47d8d0c52b21b6c09110db27457afa2fab285486da3e2ee5f48fb4a1a53451106d8d12a58f01b4bf18a6db02b6855ca930a222688bf1ee5589d13629c688af08b2a4693754f16b1f62ce6896d4f459cb282d55916553d3f0af0c2acaa7a9616f4cc52cd296d314694698c50c552d8b2ceab8ab96713f34d81474f3))
(br 192
(br 109
(k 8 13 0xc7ada1855b55f16d2cebe866d6d5c443c7f8c18a796557cc706195a2f48eb2e23ec388e8494ad464f752c24aa597d23a1f2b088eaca5b5570c326637ab6838ab6b0aa7aa6057ced56457d6d27c1fe92aca1721da7998d2da18f5b53353c4951d4fc5b45b45b8e616d494f71bd3b4614266cd8cdb4a57d6d19b5f54f132b68b6a9e5689d2be9283688f9527681b56d5f41dab694f24ab883b46d5849f17d0bca9eb69f207c8999576f59b386b6aa62da494b0a3aa380eb51d6d11d34d2516d5ac2dc699da1a62dcc30b6aae5943b5631322ae6196b2a53d)
(k 9 17 0x13d1862b20c2b6856aca30c2b57d53c0c3ada564c54fd1d0898af97aa38af94b0afa962f56114717ab69fe16d41d710b705ea26af8a78bd5ec1a52f5472a630aa7ada12f12566caba9e54ca91535c418627d5f1475ed5933c18614244cbd8b92a4226bd8da67a7a28e0bba7a8791f30c30d6d14b0cf44d4f34ced0678da51c9291d09563434aa3b0a34a2cc2ccd30a3b16a797a30a635530d184f8b734cbd02ccbd614ed0cd99e57d8d4fc1a615f1f6678ad98e5e462a5ea78af8c515311abc844c51b36768fb24a336214d28b30a91f2bc99616e5497e24a6784298e10a2cc9f0468fb694f904998a3ec598e2af2368678c72f4d351c15727c79899abe28ebd9a619e3cd4f4fd6d0ce9f64cc9284753f067a7ebb8698494d366c1964eabe6954761453c66c8e9774fd8d092a3a29ebb8af8a7b82675335f55918f0cf2342cc29e67ada2da7da7e12abe8c3a3a18ea98538c58fb1a6a78b32a65eaca0a90a933c638b72845985dd8719e51ca708f04f91e5497b0cf28423c4f9a62f6598cb3b433c698bb9862ccb18698b3386a39834945dc0b351c5397ab08ac9835bcb2851d6f30ea99633ed3d3ac0c73fd3f19647459c1e6bd8eb4fd850ed51cbe8af836b12336312d795f63431eaf98d61418ec2b4aa78628474c52cea58d30635850619febba96af85e87f90f52d5b079a96ab88eaa60bd3ac234af8c53fc4951d4fd650c6a7e55cbe94706792a6945f46d3141da4f84cd9b634494a7aee24a24a65b3a29661899892a8e8e97d57c5dca989f18647428e8ea4a12ab287d8c329ebe9a6ac8618fb0cb0c320e3ac3b46199e5eaf634c19e28e7daf634c27cbda4a09b4bc26d0730c6d4f4e9))
(k 9 17 0xdd3fc57ceb29e20eb1853da50f73ed771631f65d8c79771a623a3ad5f0cf18f474fb5bd4308ea86a982e4eb0b934aa787f81d6d297aa7b520d31d2b78c3869a9e6e8929b62ec1baa7b4a8ea7e1b618f3a46e8579e6122286d49b6a7850c748d20c36a4db0cf30a489fe1d236c7c97209b31c2cec494337458cc494333c1723a4cf34c6da3aa5837457ce925c295a50b7abe0eb1b683a3a20eb18aba9e47c7b853d7b2be25c33d5f2ca83841d9d6bc7bade1af5bc2dd5f6dc2ded7ace7fa86286a9855cdd14f0cb44c2f4748639967f87f91d3746dabe0659da36cff1ba1ba7b8c799ea18618b94642e489867a3a69a9619b05ba866d8d282dda547cc79e616eb5a9e1e650c31ea197a1b61bad4aca7fa7eb088f9b92ee3acd08ab8689574cc18f685331893425dd672f47cb6e5bc3ac5d94f14f5bd53083abe0f766c3b46d9fe1feafb6e17a2aec78c3ae260c1f6bdaee20e5dcd169461c1a372da50f70dd3fcfb2f4cc87d8ff1ee688e59a134a30641da90ff16edbabeb7a862c255c624c78c7b0e5dd4f0db1e93ad5f03ad7155c2e2768b29f6af863d2f0eb595611613445c44744b8b763c31c7dad61f6bba9e0bd3acf9694694bb06887fb0eb0860d6518363d5f29eb7a7eb68748db0619f653cc71a61da2ae69aee1e68c8689ee19e0a7aee5e4e93fc68d0711f0bb996344ff0bb41ced06db365dcf70cb17719e429d6a186bd4354c1aaa791d2ee54c53caf87ba864b8ab9765bd33076a8616e798af8c295f3a4c709523a69853ccf2de2de66cbb8a7aca699d60a50b966c7f9da5dc6751d34466c50c55c9f53c9996b05ba9e8e8a78bd594db050a3a6aa7eac863cbd2a63464fc1f6bdb4a1a32dc69ade31e3dd6b564694a1ac60bd66cd28c48d797a1eec3ac223a6657d16d1ee688bd8a116e1d266c69ad6acaae1574747b96352d3d))))
(br 90
(br 180
(k 9 15 0x2ec3e57d054a8e6b45d8bbafa5e8928b728e38a5d57947451c61a7a83821c4747d11d244b70af5642b2ae89ea3a52c9b09b2e42ee52d5928e19633c57972a19aa28e53c5788892f18e5c91105cae64991f3fc6342455d53cd111909b354494c55642dc62c47cc55742957d0b74f4cf062836aba57823e4ea9e488c691f2ca5649e8ac8cf574b934c0cbaca27aab99e18a9f9a68e811e9e854a3a9f82dd3d34414b27a9f9a6639ea7985b85b82dd4f57c29e5ba5e8e88e98634a34a8e94a1774fc7bab20cf0ae92eaf8af87d2dd4f13d23aa38528a7a3a4f52f32c2f49e825caf0bb2f4a5a3a25eb182a457a8e8983e94b0a523a11a5792e1252f45c952a7b1e2b658cbb8a5a3a1972cd3f0bba7eac852c7d0af2f48e95d1596954f5945744f52f14358c2f450cd28d297a5295d05eb1e488b953c4945d4be8c32f4ae98d0d34f55955c51c50c9e8698bb97a9f96e29e4fca581ecbaa8e52d7d0bd6b457c2dd471a54fc57d4b4745ecd29894f4c73d4e314713d2ea614bd0678ff50c32c5e8f525ea793d5f42ae5e5751474f44f5654741111f4ac8548a1a8e7aafa1962fa4d829e7aafa54848b5a5e8a09471525f51d07fa4a50cb09894f432c88b1ae4862db313f1652e42e5573141f4594c56f45049f9474742bec2ab20b953c4fd1d2b25ecaf992ae82f4ae82f4a54f5f90bd0bd1f49e9116f42f455d3d18aac8a38c88c4a7a5e851c9e90a648c54745dcaf8d685d579474bea8e0a92f53f04e8bd31d4f1894f4f569412f2f4ac99615f29e51cb710732cf515328e32cac97e0a52b2658be9ea6187a98a0c318b34c62d732a650cbd17d2ca28eae959314cf0b2b16196315bd17d2942954f1ad27a16ebe9ea564c95bceb)
(br 186
(br 122
(k 7 12 0x2be5babe4bc9710a16eb78a985ba8e4bccb14925e6185249731c5f44bcbe996549d62be2be2b259cf34fc5bcaf9530cfad6a494741c5dcaca3e698518a198b2ce698f7159296524c70b718529263a8e1795252f38c47420e5e91d34cd1)
(k 9 18 0x2e62dc8997d23a34aa4aba4d8a9a863528c8a49522ba5c9d6648548bd0bd524a199616e1f668ca09792ba7582f4eb1528e99e177504ad95715751c33d430a923a9f9c623a143474e30cf44c474f33546b42f5492fa35257d5d3a42ba2f5591862ba2f5130bd47410a47c5f511344f315f27e5042dc648b9b524655d05eac2a18a93ac2c2d697d1a92beae9d30a82be2a4e3051ca509133ce344c7f825c910a094a549d637a286c6ab25e85c4b90eeb32ac8a097a244549da25e0b72f58739218f2f43445eab257c2f5570d99d62869facad28699412865d833cd316557ca1a962a51d0bd1a252ca4959044c75a82564bd2e22b2688be8e9525bd0d486d2f5ad0970bd35a1b4b89c6354688a94747d6d457c5b949163179594a4b7a1fe3b4504226718e9524c8b7a488c69bd2ee20433ca19a256c2bd3f06199ea4876b32ac87e5710d3286688ad8cf27e8c8b18b19227c8b29525c8594e30971963ccd10658a138c7b9aa8e95a2b227e32427e6397a7f8d315932c6788e9593440bb93e57ab21654fc56d4747455cc338c464a996f2ba56cac9570574cf2f65bcd30acaf65b8bd95223acba8e2ca58462c60d735753f0649fe2ee679471b355ca985eab2a19d692858ce30dc9da3c99905ad491da5e9520a3a260eb2f549155a9063ca494744ce30a094928e5bcb19530fb57cbd0bbaba54c9d3ac15f51ca994b08997aa08a09426785dd5d14744c8f9a67686984ea9274844d5d354910ad19628252cb39da316b98a10cf1962855d13f28e8881415cccf18e769525c85dd5d14915d51d7b07197a6345aca388f90f5dd5d34c4fd190ae93f1b351ce91d6af833da514734c5dc69a7e27e8c8a3abe2322be638d352ced56585))
(br 142
(k 7 10 0x2b62ee678a49654fc51c5ba0e6a8cf3dc4fca49a231451cd31993625843fd8939a28e5ec624bd494504594b9a7e0cf4fd491b32c2a389fb0e629d61a219e4fc6aa9227e27eb28698eb15914f24c6253f33d490cf27e578a1314f3)
(br 92
(k 7 15 0xd1166269121662e89d0e90a798e6987590718e27c7f98a0cb314ed2641744451918a3e8b2902067a227687f859abe41cc29d22be58cac9aa0f3564d30bc9852ee5949f9d2628f214731230c7698e30c4d89f3a4678d51c63b55f07698e8c8ac8c334c594810d506490a269a2308624d11c62b26a44458535433ceb1070c30d318a4c98e27c51c7f9662ace911131a769221793443454f09338c624eb1113b4a9)
(k 9 14 0x748fb1a633c33cbb94738c2ee628cf3cc21e41d6523e29ea498629e51c1b3614bd6c451d99067aee54d7313f5942be594c4857d8b6cdb1099665493ac54c6cc878cb5dc3ad5f10f2dc3a476a0e16553ccf0eb1da30a638cf51d130cd8d52bc7f87698631439a3146652552c694d499951c34c3a5a53329eaee0e31d23669e8c52bd3f0d4af66642ae9e89eaeed28d49a546462ccd99957c52466d572ca17f265993144f58d3ac1d2d19a51da16616657cd50ed1aa67b920af354618f21d23545b8224e91da6987698acc8a393f1bb57c464cc95f5fceb6155908998e14941cc319613f13f2f62cac493663831c9f314659fe0c331c5b82b25ba7e5782bc5955f53c2bc2bd575648999e7181593557715933caf3dc27c49847c42851cb3444ff3443a4c90af38c5ecd50974444991314747cab9493446a8c533cf31891772ae312d2ab661c6299909b04fdcd624a097a1d2a48c4879947524c51475e5bd088b32524b08a39496c444579161694222cc89eaca2a651d791196c43cccda92de9921622044fc4fd772a6b98b99421d227e62aca1472a66249b2b661cbd0cf2be325496a4eb1f41662c65ccff15f5653f07692ec288989f9fe30cb30ff1da8398e748314a08c347c50973222c28445994f4ed33c2828f9a220e34c564679e66a855d7713f59433cc69aa30c28e4b8a399e8986194958c33caf9772fa2ee5b95928e30a76a9e71851cbf13614c51c298b334c524b08a995f6a4c4b0e0c719e2846c5736146653d2ae76853cd995f31ce90678c18bbaca6253f2a651db318946424d871613b4c53ac91)))))
(br 174
(br 78
(br 117
(k 9 14 0x498a3abe21e6181855b2dc28e5b8ff0acb3a2eec2abe5982dc5fb1629e7d86ccfb33aa386ccb71b351cb314f54cd303786906f1fca105096ece862cbf34c53c6345b8c72855f1e514734c674e98f76345b9666d849887aee28e2bc878a48a929e366a39fe658f30a795f0833fcbd0933cc504b731c3fc3fd692fe9f9472be6387313f3cc2a6624c71e6a79b66282a430251ca934c284cb6745c8af97305ea1e69869b0231c54ca085ca8e65b0a768bb8afa1e51c5dcbd94f1471475ec4cca9a9e1621fc9f57cc70afa8e1851a4ce97a2c55f0fe6397e1fe09f9fe53c5fcbd97d51ca997a638499e66284485ea9e1e6181174c715f53cc536c17253cdb0b924c29e6396227cd33a42dc0e91f58107d5f4c295931c314564549fe20e23ac388c9eec1842842b0210ace8c08c2a3a2c4e9222afa9209b60c66ca92b22b2d2a7a07fb36b88f303989f1625b8c560c2245a51d0b91d24fabe9f87b90f29e464afaa61e618e15331c9b15ecb8a78cb9620c76949f1b3474b719b3060c72e47493e32e60d1d1832c55f0c723a27c5b9a60e924a6749b2a662a8e6484f55713f27a888c5b3a27e32d850db52446472462d69362ce82dc58b926c4c4a9216e3245895218b152152bbb3a444a4841cc1987525897447d1c5069264748af947674f098903fc6757f32c196af8cdaf6b9a8253c624624995241ee53ccb54db16a4dd)
(k 9 19 0xaf374ff0971ba33a549962be2ac5ec9b03f92617711d5ecc497a23a64936bf8bd0ab1743da8e5057b17b2926049913f09325d4f17f17228c9f31428c264ce91f5040d2d4a9211f0c31a4a4b7a17b1a5a911c1f430cc4a923123491153cdd3fc3520d22a4bd88e09b5ec4fc598ba0ba156bd887314e913e7f8374375774cc1fe6eac654c61a9e17a31459a3a7d81566282dd411492646344c8930bf8a094b265a95cc69374ff32cc7044c8e9770c557d0731c474fb35428e13e578d50d555c27ec0a9e629e60cb15f0a3af67f883996302a7b0a638196349fe30cdd3b44fc352af9ba2a4628a78ed23a62425cb488e8ff1692fea7a7e62832cff2c653d5f0504cb06953caf8a79527f8c30ab973315133742e4b731cdb05b88399676883832cc498e7f857cc72ee2ce4fcbb9fe31257c99a0e1fe6598a74841d13374bb06a89298a30c3151d08fa7e5c9e620e122a382bc489aa54d5930215627d771591b62ccb90bb8890db25caf04992e5ca9e14f2ae6389297d51c17d07474e91133b40ee23e5254f1a4dd34c29c508b30508b5a3a23abb857a9e5b85b9591e651ca78284c75dc9b3542d66a9920548faa38db1e614909b6a42fcb3196348d49490bba82ce84cb123065cccb1f4ff0a49892e67fac66e8448b72e4f7))
(br 84
(br 118
(k 8 15 0x4449e855d3d09f4fca38c0860d814fc615476f46056306053f6f4504a3af6bb9d618141c0cf52c9e8696750f44c27e5e8bc9850cf29651d9d27ac09fe1856054f0dea7a6843029f947062a1e898d09d65e850b0227e43c63a22bb883ac609ea22879862ea7f91f29ec289f8cf302302af863a8e332232e89a118a5eca0aee15f33c57ca0859b2e282bda1e898b98bd071604ff674910cf14143c2cc4fc4fc9f2be6388798a3365e8428bd18a679d61d6075a1e4fcafb3aa0b42087ae6678bd10f344ff0a9b8a342cda9e0c747c33aa097a444ab93d29e61ada10f2f4628638614cf18e5e91f2f2ba8a38a38db614678c29a51776853d444b9)
(br 110
(k 8 12 0x99362051a3e7f93f625cd1a118b3ac61cc5b121e63124ca9ea4841d1308793f3ad8b0b2b16624bd82f4468922dc6249fa1ebb9fece811f2f589071595cd10a0cbb1262cff1631e6214eb52443c5dc5dd473ac5fcaf28e7593f23e33c3ad0f0eb2bd8b043d4b5dc31d412920f728cbd90f62cff67424c2824fd8b36c214c4a9e0ceae24288f8bd8eb0b343c8d624389fe34b7a34221e53cb995744c66c89b120685412dc87b3a1417149914f14158d893fc2be2a6c492617e1c6132675a12f5471e60b110f2f59d19733a61c87b127f8a78f721e6d8504c1b3a366c48ce9575dcb73ad6d)
(k 9 18 0x2ccbb85b48990a10a5247d149474c709734c23a4954f0f70b92143fc8d3441f4c933c3241b34743698e0a394f24cc711d284ab99e628214ff06788fad2214ff07d2d2a79a21653fc58cb92f419662c4948f0cf284bd1668e9ee6d844444ccb09f2bca78fa22253cb910f1115dcaf95728e4fc5e54f5b46486795f0b69122ee1ecb90284c72e4cf53c0fa142638a728e53ccf44c53c5a4b18be91133abba1e6197a7188e8a99a10dea927958b1b117d524bca9e39a39a51c9b14733cbc8d0a9228e9eb0234a1b4b4a3a30218362cafa7e524a9819e58b0227ca9a8ece8fa16f62466d6d0cdb12a78b695b68417e19ec48a3af629c57c9b60424ae88b715f27e719a11d16956d0d189b04fb02639222925049f9475b43494237a34aa3851d691d15045ecc1b4215f744c3b12b684d8c915333ca3b023e8928a386f27ca389290f33c9b05b2dc26cc71f424a6794e0fa51ce31890b760430c51ccb14114157ccf684a15dd9d09b1576ec51ce334a34a0a7977744911c45251d0cb0e899e38b0250857d81324b18215a50a3a26388c32a658c284db15b1a51fc13e3784f90639a3f8e21a15256332c57c659533242dc679c63eb5e15f1416746cd9b6ec53cb298331250424d9b744b1853cab9b61b67fb4651c26c4fc4d83e9c629ca793d0a3b3a5cc5ba826787f986bb8595a33258b17f2de5dc4fd5f15f504a994f1493026746cc675a15b54707ba8e2be53c26d4704b89b18e3e8ceada474a10972e4cf14c53c7f8d21a618e9f88e992c39f65e82c65057f0c3a92b79773fc5b42c4c3a9287838867a9219e63abe312196afaae4cc50553061cff1e6c48deaca54c2c4614d098e61d5f2ee4954f0991e667432cb1050b3a53cbd87f99663860ccb19ebb8b68b6b3a5e45dd8149547019e6db12798324f30c729e604db594624ff19b51c5955f0c714e3258306999e1e67f9475dd3f314eb)))
(k 9 16 0x19752ca4ac632e898bb9662fc2c66782f5771aa33667ada1622e42246a8b11666182cc9f3455f38c10acd8748bd57c5b9b606194231441c679727685889b11d2ce41cc53a417a58ced3443144fcdb3541b62da61a1e7197619d08913f2ae678af8a795733dd12f423a9f9a22ee474b338c4fcbb827cc520edd889867907474b30b90c553c8d14f28e4fcb119d1560b923a9f9b66a9d20bf4fc6784b8cf2e42bc6798a11d4fcd13cc23e6187184f98a678b33b4d3042957055c7107153c53c3ec3d21ccf0af1b41421feb28bb98753c8715e15e38a7e628b3833d4f15923a9f98a6a82e9667984d8599a6087166699623fc6dac62cd4b08b5256519d0cf5257b0388871349f087055ccf6844b89aa789f85d92e1c47d15914f6cc6d31434c44c9b11317b53cc505798a26d770c529e57d6309b18a8e9aa74821cb115709f51c0fe67a9e4fcbd0af10a6883e966718ab833c9b2f44fca094f13e62827cbd05eb0a4f41c658cbd5b45d09753c53c53ce913e629727698e0a99472c4b99a616267450abe18e2e47d058cb933c166589a646843cc31112c25d4cf0b736ced14f10f2ae6194716e33a2e42e4b70af8b738c895b4d98abaa6624af844d5f2a6f38afac64d8af8a9aae2be5ed472fccf00e2bd8fe6783893613e43c5f8ab97728e33a6389733d5f0e31413b4b72840fe25c57abe2be5b9b604b8b2a0eaf9b651c5b9660b720e2be5fb160bf51c43cdb14727c51cb72cc27ca794716e7d833d8b10f1c62dd7710754c222c58b757c4fcaf9f62be27e5b8c3aa659ba26997a19e2dc33cc197a2dea49632ae54c33d4710f18933643c31cff52434c6eccf51d7b13f2ae5042be878ff524a38e61853060b33cd7f29257db32ae312c38c38c49594fcaf957674a99415945845ecafb6255c30e7fb1236228e57d492aef3829c5fcc717d55d9b16e1d2af97718751dbb15f1892f5631895954f314eb)))
(br 84
(br 186
(k 9 17 0xf95a547186186a484958f54c57ca496e8385ba3e0cf0b73d4d30f50f73456d0898a49575b47a91d344c7192798294c90a393f4742a652ca3ad25e850d695f447c50d0727eb684753f594f50a393f4742b48fada7c8b28a5ad22a6594f51496043127aac628e28651cf55b42b454ca3ada5c8539412a62da5a547474f736c2b40bd5252f1bd17aa3a265f431c33cbd05e98e978b90a4a5e61ada17a5241f25dcbd51c2f52f1472b40bd674c74fc13f31c9797a5243dd435b4f538c31c898c7ac634c36c51c38d3f31c27c6391f18669831d0728e2ae9f9a233e58c2f4c728656ca98bda7e51cab99eb69da1962868e89993a27e0faa394311d1815257d1431b424a5283e8a3af2495bd23a4e9921423ec0faabad22caaf83ed9d1774cd472a63220d8aeeb4b3a0cf1ee3fd65494c3a863023622c67d9876f46057d52431eb199130a52450d5333a33ab28bf88eb0a6455f504bd0c38c3b162b662d33157142928998302a4a6661c7d1b94959d0a98dbabece98b50428e17f51cc795f675410cb4cc3726459d4946cd6330ea18bf8c8aa6678c718f2fecea8e5bc7f93f14157c33ca9a5e2bec39f65eada13f28254ca1851ca116308aa18c592f50454ca398725e7dada594bd13a5c8b195f12516e2b655c38caba8e54cc718618e69851caf95366466cd099115f504bd33d6d3b4eb)
(br 182
(k 9 17 0x2a63d2d99a1061bd2dc8d08b70a39f623ac38e2e08c398f5042bc7a9a2332674d08dcb6631e18763c7b94f21c31468aaee08e08d13d5890a09c1314c08f50d118adca4a03e97ac783ea4a3d5c50a3b3a6843d4628bd6e41a23e8c5715110302e2b82928a785e8f50f547ca1b0e41c53cf762453c38d474440e351c38d4f28688836cc51c6372504dd11134438cf562431438cbd1431a27aa4af68da18756ca99570fb63ceb31e2bc5e4c3ab650ca98bcaae2b641c63d4f14f14f2f5770838db2f58716331eabb1227e53cf515728e6247ab8a0eb29ebb99b17754c43c9f94f63d2576c0db1f638ddb2f468a2218619e32ceb03698a6985f8db0db3146587588730c18a3eceb34c7a97a1b63ccd11411f653c61ca79ea6eade30619b6254f27a54c1f2bc87aa22a3b02de83cc5b9a624a6d8639c628e29e7d833ca71c62be51ca79570fb38cc5871a86dd838c7d1f662d8f2c67597a11315753ce31fe1a67a87a8d33ccd10ff17608e8fa99828eedb3aa08ce9f630ec48c4a9e1766896e25e5dca798938c54cc499d43cdd21405ba3a998a3a9e6e9790e32f451cd10d12f297941177286266af8af83adc15dcc7a820eb1c634cbd0d34743743ac69a3a3365e85f471bae645774cc3b66e6015e417b3ac8058f2f54105dc9794a6e88d345476742aea181f6718d15dd47445a5)
(k 9 16 0x494e09a50a78a79867186d9eac48718f534c604d298b3ad650ff0ab9d6bb838c8d5942dc688a19532f4a582f54b27eb28658db274f5674192192c093a3d44954b2a651c538c336ca0818e97a9e5044bd4b28e7183d4db1c61b62be4fce31fec0b3a31e6246747da7e54c6043edbd29ea39413acbd6146f43acfb07fb3aa083d43eb126954f18b2c653c51ca58d88d8b12a7862471505bd0a78e2624f5614dd15f0f51fec58afac61c63ac3adbd14abb87a8eb0638d33d57751cc08bb8688dd3fc7aa960694c724a24a34c9d3d488c1a1a23d4275250929113446d0f33140c730c4bcaf222718db1d65e86c5b530a6eb7a1c63247a8d8b824941e66998ac0818a1c581704445850c53d42ca30ac49b61ea50c1743898a7583e8710c71f6c29c65e85e8cb9a3336a18798eb315251a23126ebdaa7afa0b5865986649c62c610a2ae9284947d90a5e94a6f42f42f5871f62ae92b027582fe63cc3b3a898ab8ff62c55d770e358cd104e9a53ac2f4598c492562ca19c65c8504850d138ade8b298f2ae1fe52b126e8a38a38c49ee688388ff30c34c6d8d117733a429c50f76256b0c71ee34c63c9f9b61a656d071fe929ea9e851cbd0b708f4946489297217a30a5c8214f51f4bc98ecb81ee9289e96e5eb123141962e8a7b1234a29ec48e219e41c674f71f65d82dc8508516ece84914f5f4504a7b12639ba13d15f504a3862ca736cbd1410bd51ccb099a7e57c3ecbc8bcb3aa3953324674674c597d4cc6746758930aa08a994718e7d830aa389f96e99b4a6e8be8998998aba4a9f941674c53ac56c3ec5e55724a2ae9e9411652fa694c795753ccf0ad97905d10acea8e13ec385e4f553c53cbcaee1d6af98e2ae504505472a68383d58534a1721b65e91e17a16e504dd11ece8325252cc674675253153f34d1d)))
(k 9 15 0x7b8659bd31cff0a544c3dc63a9e09106584497a5ba3a2f62dd593dcd509e9863fc1762de2ed4335429e6e8bd32cf703dcbb34a52cd5196639ea07a8b352c4b98e14a6e9e62ae2dc3d42cea59412fa494c510723ea19760c33d46e94f1472b252cbe9410d547452c4b97d53c9298a1332a630cf52b258ca7abe638282b794b24a5e8bb08e9412f4a78a79ea5b8ac91d14329e7a9aa3245d49298d1a52dcb93dcdb05c9962862aea798a08130a528619ea6e8a194f143494c90c317e5dc6d8b71c4bd15720e51cc515728e8886384497a17a5647a9960696f47a9ba28653d1125c5c8c28492226484749e9923d40cb4cca0b3a4f4bd1ba42b4a06594729e3d58531450c2fc538b32dc53ccb0ce9b66297a29e23a62862b7a24aac99214a14a9e852b3a5f46f58522230a7a9bab78c693d18532c23a5b8cb2f40cb6758524a5f4c519d0b74f43ec6185d61433a2e98a64b0275835429e5798a7991314f1e65c86249289f9472e4588bd3e47da3a12e12a618c08b93e45882dcfb09f8c2998c2a9e4f4928638a092541c9705b8614cc2dcfb18533aa08c36942fc878a092541c1f6ce94f51d6f2f42b24b91d11d5bc41c67454cfb31d81324eb0c2a9e5dc619ba17a1724285c92e52c2dc5c85ea6617a374615ad18ea785c8d518a53a7e1aa3145d49e98618151ca98c32fa99835547286bc89f95913d63c2f55f2a692a0e19d296619790bd53d1f3d4d3))))))))
(br 135
(br 156
(br 162
(br 154
(k 7 14 0x2ee0af2765cd8b18f59d7d16f1a15dc5dd7d0c32bab39730d4abac3b3a16b55c55cb5ae6cc8b9850ad60da2644eabaac8ac82664e94f5f5676441795f4951792b223436c46acece8998bc9de30e5d4ce97d0c261af2564ab94f39cad17d2ce6e9821c12fa574e71c65a82ce7395a5c8c08a939a30459cac8cc8305c13927358d1735e5770abb9ad08bcaea568c895d374ed)
(br 133
(k 7 10 0x61c52ab653c14266ad616b33cadaae704bc8b33544d86097273856ccd0c139cdb0b495e1865a4ad8ad98f2dcbb857b0eb4b3a669572ee6194f0c35e453d531694ccc13bc2ae6d8cb1a615b674ab8c58be85bb163e9773bccd1690cd594d53e414f2543e4678fabe856c9d6749e82bc4a9aa0815dcd31822826795a15e2d42bccf574e9)
(br 119
(k 8 13 0x18715d5ccc885dcac9651f461c76a7a17f3023ead60cc99a0dac08d51f4a116b2e6142c884f57731ab28548668dac095ae0813a6d9823b4254d515d0d530c7d0e08594f90f95ddcd1f4cd0af17d334768c31a619a30c3b4db41c0c336ca1304ad62c2fa4e8be8fa065aee3eaba1735753d0c70a9a668385ddc1304664baab6569d21653e41426198239c2ae5ccb79869d839d331333342a54163c39c6585b99abb8a09d215305bab2bb99aaeb3a030d9d2746748d3043a4bb8c716e748cb1c136c9b16b1566195a31e3a4594b4afa588568952fa5c8d503e9aaae830c7d02e952204ad3b579)
(k 9 16 0x4f43e8cf0bc965304304cf39c7187585dce316cc7875966274cd13329e2fa6855d0599963043fcc75942cccf0b2b3262d6b374166ad8bcaae574ed0b30618a115b4cc2855d67412aac8c3aca2ca4ed5d2cc2d6678c362cdd15d12a3e4bc9aa3862b6999731592ee594ae9732cc13aae8574999ba63b3a2d23057939c574e898b15d0a73346196663cbc9d604e996574af0b53ac5bcb98ba89d306ad8274dd5acc70c7ad6504bc95d33c2d66e9827485acdd0dd1aa3e86d8898b59f26e86e9aac5837476ab662cae966054aca5a4ac861aae4cc22633cc1952ae9bace89e8b50d518e5747d09d2546e8c13a43b4ceaf2d296e19b59cb7ad2152c797767419a408a96441bab98ed31655cb38bb98f5ad9931a0b227a11e2cced2a47cb0230e1aa4685ac8d37429c504891ba66830459b322a4ad59420415abbb1a15a76af22ca30e9e97d33a27aae83e49504aaae63ce90e96749d1733b42765dc9931e5ac5dc2aec5ad65a4be98f27453cb58abb326089d867aee63c5dd6b2a4dd6940e741d530c897354c302998ceaf257476ab6bb8768b2b161774cc769d22e65dc3b5535e58f07358762cbcad61823b43e42ec2c4a737459059674152254c11793ac7c95b0719523e57723c2b43e4b50cf5ac1166eaba136769d2ab8b598b0a95e54f0e71875941f247849987266838c0aaea986e8cf0cf30c73afa1995745a4be9914cca78ed5dc2ee568ed33abc8d486eb32332bcad619a33a2c8749022f24a8999ba3b58f59db31411da5e43a4bc8b39dac784f4cb17219a1d265868ccb3665cceb2dc1123e4ab2bc2f2b28af33d7706e95e55cc31cd0c6b822e6595792b413a33ce90c359cdd5ac2ba2bab38b2b0e9e82347597718660b3a38259420599152569ce0b99baae8b795d0eb5e55715d1e35bd770f90e93756b1811b31875ccb356d3b65cd3))))
(br 172
(br 118
(k 9 15 0xba85e9fe34ac18c1af6306b9857ccd05e9fe638ab05c90e2ce41cababe172304ef36c2f438c63abe0cd5cc779b62e657d5727c2ea5cc59abe67853823d6733430433c6093eab9a60c117e758cd06eaae69a76cd8059334b744467833d5738c2745f42755d3357305a96e30455ccd066b32889a60749465cc5598e27e758cf15f0cf5d4e30b334c11e59c6524a2ea3e83bc4dabe2dc2dcd30893059d334bd5dc1e46ad571572742b4d315760419d55cd28abb029a9822ba694ba8d35cc316434ceaea2ea19a83851aee2ea26ccf09710e22dab2441126693a11e698568b30c2244604c697533a388ce9121b62ee6991e6097a17f0b365d7329e0c15fc5cd0718123c1bab99832dd5f15f336ab82dcbf966bd96b0c10bb15730260a6a1823f8cdaf618233cd359c9317d2f6574b582f62ce6997a698ef2f6305995f4d285e97b634675751a5575770952bac1a226186395718d59c31ac8aee2ee0c697a838c7977304cd2b6778304b92ee20e1ba349770bb93a5e9860b9b36ab96f0ceae6645771070a724d8f16675a6aa986082ee9a966638bb0609665b86d8c117d34d3b06396634c9b06795a15abb8ba84496a598bb93a1762b4dd0c716a34cbd034d6766423c5ec5fd7732e598c098d59d350a718d37a568b317f2ee4797a6098616637426c538429663044897a17732e4796a7585d53516a2ea2d49b0ad98e1fc9d167304304ef0c713a304b72e4e7)
(br 153
(k 8 14 0x34d9b5dc66d7b2be33ab381a5851351855dd9d2741b57d0af97723c31d7716e57cc1284674cb9a618ec697d33a608ce85c8ad6ccd30d32bd67060a6a19d2bcd30c12dcb32f44d44d436c6597a73859cbd34c669ee0cd34c2f4e72ba2ce069972738b76158d3541421867395a274574d518d1825c8ce8ceade1f42ea41cc328454d8b2f4674c78a9a0e28465c5e90762c3165e99d304ad99a778ae8778d333464465d8b1662d2b38af94a16ac28698cbaeaad86596b2bebb97a718638d582f58d30459cbe8c16646655d57c31a4a8bd04e9422f660b0a32e57c59857942ae8bb8ae8bd3dd8b2dc334d30568a318f2646d0c7b0a6081e57767415e5cd9d17b1ab5cce730a4ea6a6e812a568cc9bac68ccb3a056b3accaea13a3161de57d9d1bd356c8b1a0b7675752f41ce6f4ad04e96e6e8698c114a38256b3a2ee5d45dda516b3bc2e57b2f5850bbae6374c284e8579532f59d1851855ccb9574e9)
(br 146
(k 9 17 0x27caf1752d42ea5a84295e9a8baaf62d657cd338c31c30c31c910c318e4ea6ab995a9a8679c66849a8e2599830e35ecaf05a9862ccbd8af26c2bcb708f0c359c599a6738e68244ba9854d4bda1a13609163d0d34c34c3885b86990d26c9167432c5bcd32cc509d61d62bc34c5d58b18b38c910e709104528434d8b30c9d3bc16f2e662cbd9a621a16e6588693623c50b2e7585d45dd9d57c10a69b2e166bd85fd6515d6745758b42ce318b0cb98b2feae8918cdabe63c5fcc7aa61233dc4eaee5eb3a197284ceb827799a2ea3dc10d5d45990a7589d02dceb5d4cd135216718c082cce72cec78ba8275352f59b0bd62c10d39cb399b2f59734cb918f0ab09d31ed996e2165dc5ddc10d365c2cd7b2be718598614d32e42e4b739c2bac58a115d334ef3543545e8cda6a2460bd0da2b44e8348bd55c8f19615a509861120d25086d332669de1652fa36836a7a3025d459859b16142ce97a7586149d077b7a56836afa15b3fc578bf983166618ce9351a6b38ba9425e9ce608638d513a16e2ea75870c75aea6acde9365e83689d0ba9de19d2eaaf9fe1febd97a608274c12942ea1fc60abe42c304b715d0d0a1a6f575154b907596a3045748512a1ce4e9a617757c7782547d19d2bab9a162e6bd859857cb339c33d0b0bd16a718d56cc2eeaf8c28ceaee85b06172354d32bce9)
(br 167
(k 8 15 0x3a41cedca1a32ed998b0bdaeed487790b67c42c5a4d32f6cd8ea85085a9d2284749de1826995f7345dc4e93f316c8830469b52b397a16b2d25ecd31cd2d21a96ad7757c6cd974358d0cd1821c43ac6eafada81d24aafa1fd0eaaeee6b1a5eb4a1d23744dcbd81b66a8bb9ce5e8734c1375a52dc2ee1a55ddbd06ab16c69422a6749de16e2d25ed3b0c597ad28bb9960cb2745685e9822d4e70c59a52f456b0269816a7495a1d2bea16c28182de97a1822eee690d15a2d41b65e93ac28b38698e35dc36c59ce73042f4eb63469469585375351a1197342e68d99bd3360bd62dc9342c2865d7730ac684ec88b0ad282e57b2ce62cbf875afa32e6ecbdaee3924ed856a55d)
(k 9 15 0x2ce62d8d0d34342eede8af9975d4132bb8b3aa66997a19942cd2aca2be2dc3165baca17a698c282dd8d62cb2b4a4d4dd0bd1353742f4b73dc08734a7197a1c68690b0c7b2e0c58fa5eb4a304b704c9a66e9aa2be2dc4c89a9ee2beb39b619a302694c297a31a2f45c85e9853040fa30d65334a1027469b1a0bb30d852f42b41b634d8d2f4c119ac59de21a39a16e6ab0a17a55c2bc5c9aa1aac7b1a15a859530ad0bd6346eaca10d5d47d0c2a1a18e57c8586396ec685dcada1a6996a7486989d0bbb42634c28aa6943e88584f9a62dc16ece9de112244ce8e30448691751e448b3a779863523bc42c18b2fee89125a4ef6747d33438c07d32cb713e0d3594ab0ab16e639d25a81c613a508e9734650e71d217f6f5cd1f4306d097f0685cd6958b0d08e26958d18b6a53d0e70e91cf62cef16b1775cda52f608f166bb8d9ace69b0a1ce38c65c991671bb65c890669d634c7396e27e38c758bfaea11238cd31d2af86186ccdb0af31c336479a64884884494e1f4cd3bc634c1b4a3a2764de9a14d59d2f4684bf85cda162c5cd9f1a165cb4865da16f4685751770bfba2685cd27ac68d993d6642765589b8284af42cbd83c8891972444e9a639a5cd770cbb163a4ef6cd8503eb160b962c748a1615a53543329a8b71a60fe3ac618af9662be5d8c31b49b06d4d4154b7284284694694996a48505dabe4d4264264bf96e42b3a3526841d24fd5f26a368d0b3a34cbd0a12f626e5b99a0c31c439c619361320fe508cb9a5674b70a99d2698b998b1463a26a57f4d49d3755d)))))
(br 157
(br 174
(k 9 18 0x2dcb11b61ce2cc50ab66743889936c32ce92f42b6c29aa17b2d665c3ad892faf698a11a0f22c451830c8d2759d2b66e85bd8b2be30aad8af8cbad6d9bae17a3145a8a33b45bc3b57754c107314e70bb1ee6e8508c515e6d86cc9b3b5870735790d31a336d850eb1a63a46db3a5e8614cb9361d2698a9374674bc9da1162f2619aa0b114632c838eb5e45e56931427ed29351773164695f2de1da374d996b2fac38758f71a63664e8af30e13a6cc579850d51bab291a07ba46374af1761ba61ad60599a65e87598a354a375c34c759071ee14641d8754da91a43dc224e90bd0a96f4eb1bd0de9662345e5532d2738578eb3bc6f4e931428c7459d1bd32c32c32caf16ed48578549d6628758a313a618d48c198b67461d5b2ec135675a934ab09ba2e63a45a4e70b73dcd51f431483862aae61c1d62d2478cb96632e5cc65cb741c68499314e7067599314ed15315e1466d8b517e74855d8b166177674ed19d16a868cb92319b3ac1663ada12645dccb8cc9da5198a1121627585a9971622dcb33a4d31731a639c3bc5dd23314314db1a93a4d52443ac44cb998339c18a7393a0c198a73a7e13a27e838b70e72bcab9b61bb16e39a8398a36d870971de1d6354cb04e942434db3dc2cccd95b2d65ccc598705b966cb8eb0b32f256c2cd971853dc5ccbc9d61664fce96cc3a42250d30a308478c29d230a598598589d68695e6997215b17730ecb8d0afa342b9b9a1da3758b0768af84daee7796562c1baafade0ed62d9710b60c3b587077a0e20e768f730e65d730839da3bc758759a6bdb3a316166bd90b584cd)
(k 9 15 0x19d68cc32e61866d43546eb82c586698b50430cc3b2218b0cd6d5c153c5dc34c6aaa653c1533adf50db41cb91d30bbabe5c85caa66086a8f297ab48b58cb34cc13ac7382f54f36c34ced14f21a6a8d2deaf20db5ac34c3ac3ac919a636d572bebc8698eb09536ab4a9ec086e8224a099a7c8ed3056b3346e8d30cd3b433457d5716e6d8f762c3b43b466a82598568ed5e45ac528254d360455c55ceb17f2dc73abe27e1aa73af686ac218f5a4bb8bbade1a642d8705eaf239cc38dd052b3e5bce91aade86d8d318a355a907493a5ca821d639cc096aad86dccb8f730eb785b9792222ded0aee13a17ad287bb1a177305795ac1aac68694db2f45ad7918d62c62ad23754f1810628d29a6c0a1a302c686358116a568dd5858506d8e754cb586083ad9d314658759a6af8608ed0ed1721da60b4a1b61da698c5674294dd5853507bad24341ceb498a3a45ac75af232e5a434cf75dc2dc69869b2e39cbb873b0e2ee5fcb4986af8778dd9d63126d86150d3526e8d4af20b765ce95bc62c34c34d7717f67434d970c30d35dd8b3b4644c49775ac62c6e8e761c5fc1a6334dd1d6cb8b4b6a316c8a9e1961d6274609a631e366ea90d3326285e8cb97731aea9a52e57955c31455c5c9a61dad58f70bbb52604c110d35a3bc8597b335615f41b65685698a1aa3522de1a636d8173429c54cc3282de97a182ce97d15430c30cc10504cb2f4eb0d3314ef1a657c33a4c9821852f4a918a37a569b617a504e90af14e18236cc335429cd48de9866e8d208b2f42f42dcbe98a18a2dcc339c32c5a9d237a30c6f56b37439c7785b9ee2d4d51f4204be85e9410bd30c2f43bcad132609b63a461cc59412d66982f5bd354910858eb1de438b30d31d63bc858b329c6742cceb1fe31a62c62d8736d412d63662ccb533565))
(br 127
(br 154
(k 6 8 0x19d5f4c58d8ace18e39c304cb07398235676acebc8bb97d2f27398218275861cb09ce768305673754f0bb9ce3755d)
(k 9 16 0xb09820599d2578bb8dd304cb0a595e2d46095d33c594cd05999d3165e565282186a78cb8c1aeead95d3ac768375610c0b0aad9692ca1baae9ce14b29e5e8b49652ba56cc39b61d6678ad8b339c53c2f4274b107d2655d15d594dd15b067aee2ca18eaeb2e748eb17d16b5942bd5d14a6e82b6bf98e2b659831d4f30ce70a594f2b67483a54f2b6cb8eb15b39ccb5ec9b0b2a6e06259d28d774fc3756f2d630a37abc85fcdd11165c32c5fc60ccb37466b3aae83ac718b365d650459c632c6d8999ce165494cd1dac0ab630a574a096b15b5957b1850e717f4cca09795a42f6758ed1bab785a94118f2eebcacaa58c08c0b4a0cb5a42e4e7302c684458b5f432c5a4e7302bc8c59795754f2a42f69f8375a55ac5e99d1d660d9d0cd6ccdd1ce1ce76aee61c4dd7f1895bc3a57b2d6ae8678c086394218e2ba5d4b532c2d4678c72f4e90c73b42f42ea599d66682b4c70c72d4768639722262ccbd1827384e8ce9652a431da914a266669baad85e4bd1da3ac32c6086397d604e90a52fa2fa3e9ba1ba66a9e5b82f4a714f2dc2d45b9412ba282598538b330ccd04d97a1520eb30c1a4c10852ccbd0c12e4cb39c48c5b99e21a2744883064cd8139c53c53c9995d5fcb59225e8a50e71525c8cd36c2f4334b30b32b42d66697611e2d66695e2c45fc1eccd0db1662ec8f2a45942cc39c8f2f4b50bd07b2a4b902d466aea5e8a932ce307b2465ac2bcb59c62ec4988d2d42d4bd0e72ec3025e9821665782e4b32464e8b594f2825299615e1165a86597a17a5d8c12dc17f2bce714f266609b624630259839cb32ee6042f533246346b293613f2ead498115d2447131ce90598cf30c23d9b0c70e30b73357708f30c15a618baafe5ac3348f16ec097a17a33d8f04d85497f0b7604b331c609ce7685acaf18213a2f4274a515235660afa18e33a54ad23526755d07d59453c53d7d2ca574cd3755f))
(br 137
(br 115
(k 9 15 0x26a3c8a795a264c513d2fa2b4c113d08f15a62952175575752c218ab295d10d17d3158705998aad96a0cf52c61d4f15d234af0bb987574b08adace2ba5f44ea9e698b09821852d4674c114f3145d4548c543459cab9532b653cbd60455175161189574af0dd26a6381e55d3142ee54d5d15d13531d851355d49d04ea9e2baad9a630a5d4c798218d15a0ad6753527a608a989aaea1b6ad89eaae5e8c298ac082d262a96574abafa3482d56518a2745b8bd9a5312ae856cb75d41ba5b9522ba5d5350e915231c4d4c508b15e5e874aeac08458dd0793141aa5b8b38abaca102ae98a4d4af01e55b2dc5f4b2836aba6298e0b75944d4c51655e4a90be9ba354548c5275bd1f414f34ce905696a6782dd692ae2fe6cccd953306ae8b388d15ab28a79575f441c67ae66282dd7719e6a8a79692a655cc11572ea30eb28c2aba2ce5754f0c131e4d5532f49105a8b3a6a274790b331c33c55c9b14f2ae628ab94f2dc575352bc2b6bc9690ab95eae9522a62ba839772d255cad88961c2f4ae816663ab65b9355d4099aeed999b18563d5b0eb1075f441d7755c5f4cd8beaeea79a618a15a9a8b49524f453d7d304b9)
(k 9 16 0x14b0b755cc30cd594c38bead60af30ccf16b34ca7861c578a796ec482ce60ac29a8609a62a41a4489aa2d215ab28abafa6286999a6d81a155d2f32c14a63d410af5accf16b16b50419eb5832c9d5dd5d065ad62eeaeaae2d65dc6da9e5b85cd5d30217a19d2e64eaba604db2fa18e2d5651410578f22455d33c53c504beace574574bcaae16ab29966285dccbad659c5acc0a9e2caad8a78c08b95e41225b96a5755734ce90a79962f25e8ce8dd172ae8b5b022b65dc458b59bab284dd65197574cd065d5b2ce678b28cf2ac0bc97a59c8f56c2f56b0bc9625f44395d1322ce5e4bd15d27d5748cd3019ebcace5aca795d2f53538c2eeab8abac254c2dd7d12334c6daae5d455d6f1575a415e5d46997ab2860ac217a54c0af2f4a733c33cc152c2ca5d4bd56d7906d8bb96ead8458b9b32a98b29890d35dca9aaeae82b669aee3366d95353c60c979531532b6c78658ba97abb867834d5b15b334b718f36d65504eb))
(br 117
(br 167
(k 7 12 0x7b855cd317f13555da33066d8b08b0b061692fe60d9b5740bd694c198abe8315835e4e705b8c168c1465bb06182614ae95e5f4711836949b860af26185bde304797955cc308f0b95e4629ce69aee32e31a39c44473afa2dcc105dd8363460d7d2ba5784787396e2f265870cb72fac09a6af8c09690e71e76048f1464dc5dd790c15fd53)
(br 187
(k 9 17 0x2b66984d455d8d2345e90d3045f4c50d30e686598ab299a2c26150d0d32ca3053d0d35f4182c68c69a65f42f4c68658bd4345510d6043147d5e4b517d06f58b5f42a4cd34a635571a526e22259aca1ba335610b51a51814f43356955c39c434cb585a3073ac25d5530332abafa1a65e90d3142f4868b930455d615e4c3055c2ccd32a69e8abb1ac0857c609991a65ec6f5a50b95e5575f4182d68abafa34a9aac22a621aadaea768594c30bd0c530ccb0c30c560ce70e333c30c67ae624660d6f0b32f62f4658629ce33c65d7556c56d6105eafa26a186ce98a19a2dcef0c35ed57199182182b489a8e75d55349457cc18434ad95334d8f18531e2bec68ba97a528628bc97a3345d55f18556da10afaea76a820d356c6cce915b374132d998a0a13759d04c9ce7684d8589a632c748428993745083b4d32a40d3196548af6f4c51a42c4724374a11c62dccf62cbc95b33a5e89f8bd9ba548ba96a2fa7486ccce95e16e9f98a3e8204cf0d32dc794de9972ea1c6598718fa19e5097a27e0fe2cab799734cd98d28b32dc0d2519b316e6798a1c62cc34cc53b4910cb0bd162698718d32a61573a454b662dccf04895e2e617f33d576ccc50cd9a62dccbab627e769721112e69f97f2ea3bc3166755f34c6a46a4b70d356cbab660b334d7b0cf0b30774fc6996e30d973355d)
(k 9 15 0x3b4b9a7aaf8b4a820cea8241ccbabeb285a597092b2eb497a2bd8f1974449b8c1ae626e4bc39e918c312f5e5975942f2b49732ca7ba9618919d60d3f19d5bc3341a6838b72f465caf57c0dd41d5f2fa19957c9a9b332ec1ae62222de6d923366b2aba0a117563c5e4baa6eb985fc629b6182af86649799ac7aca15d4dc4d4bc9ee34c4dcc792f5d4bd1072ea2beae883af288aa60ed28c5bc769a62ca34a6257d33c34c6798618d2fa6185cb3616e588cd34c5cd3f08b6655d0bd17366ced0635d12e57957c5a4b28b517d3b430c71af2978494be9651bd5e4d3097acad1b1e2e6664336c68e5b3a63d610aeb7abc86f58f222b28888a519d63d6954d570e70a5b1e9f8b298331e18a73ab60cd59557063d5734c668c554c2aebe98d13517a468b0a1a2fa594d599a17554c5fccbaca1ceb08b28b299a1829e99d55c22c2de6d982584baa6ed19861850585533058d234594ba89a8d354cbd95f0d32f6ad8b28c7b7a675572f40af1b4bd26a6284d5530c1584af95718a86af2137594182918c365c2f4b28c539c165314db30631e5b8598c1172314e756c3365cd7d24632e26ecdaca2462f2dd97d322c7aae123306bd8cd18a4d5614944fc52cbe97557cb78698e713541c62aa61a63465e57518aad8869a526a4f454d9d0d321abe8d19b32e654cc518f5e5573b581)))
(br 167
(k 9 16 0x434434dd0dd4d4c686858d2fab08b3b0a57460d6942d834d4ae98a3063057d39c3144cce90db374cb0c19d25186a85ad3f2f44d4dd1527185e8c29f22ae9f8af9ba698d21115741c6be873aba5e85a4e7314374c70d51d23747c9963e86d98316915d60c638c118a738c194630a5f4ae873ad2224d30869aa30a224bd2fa719220ab39c32d830568af9694ccc10c130a5a4bd36c1f2748bd34c17a9f9c6c087486089d5f428cf718e2c25a4614c68ed6041ee28c6587495ec08c490b2f57d1a355cdb0cb1ba0a91696945ab0a2d2c68b59692bebe8458af42cbd38ca50c10be9825689d0d51f22fa36d111962f4abaf2608609421a6629de0b49160b5912bb8478895a4af2f4294b538c2ae9a8b75f4629612ba578a318e34cdd0dd1572c21792f4889815f4c13b418aae85749d15d6142ba578aa18a30e7c96ad485e8c5152b48b08628dd574315691f45f4b49820bead25e84b869912bb8f917d2d2609220ed5dcb48c2982bc8614be9821827c83e88d1620da62ad2c09ce618b39770cb18256d792c231a1b63bc614e32f5690869821a6778d2860b1a5f4e90c297a4d4be9c60c12b66d8e33b5811531da15271a2213542c2d2304d0b1a4d56b0e31a6be87187198616e69aeeab8b08d9ace15234d5b06a8c52bc26cf706298616e4d4cb274434d35dc57458466d5d5dcc1a7e31a30a549822ce1862bc7b92e2f259cc2982be832e5eb1a21aae9850af31434c9298518abe854982b49ce5c81b638d690c12ee5c8a317b1910c542db3071a16cbaae0c11b6374c513a65871a22be8f285ad692be2bee08afa1a2beb3977604508b484eace658d985b8b4a1630c7cad610d5f57755d8d0c683757d68557574cd)
(k 8 13 0x65c27e678b99a6ce85faae14662aba58467467433c9b16e5e86ccbd34d750698cc98a17aceaaebe9da16e0c5aeab58d485789196e24651b3aae8b5afa3e842d5718d2ca54caead6296918ab8cb2dcc30b998f54c304675732dc16e2f49b29618ea9a4617a52c55d6b1532ae608ab96e61a4a0a998b5d411247aba5e8be8be98616eaeaae769de1862f661ca5afa574dd1330bd4942cced0a52223b4cf17d09790a2b43d9665a811e32d5f2f6b48ce9232d6b2857d4b2f6be865d110af9dace857af6ae9522d64cc15327c5591e55c21ca33b42ccb29572d4d30811252fe24a4783e9969196b1570a321ced08730c246618b5aba509de24a17a2843d97f19655d2312531a528c315d5f462d6b42ce3))))))))
(br 162
(br 151
(br 133
(k 6 11 0x28c658679410dd19eb59d22ae2445785795712a5796b14a37464b4a31c85060cc707316ab5957324518af60429464864ac6548bb96b0618b561ca096b59cb18c5aae16562ca9334e3)
(br 182
(k 9 16 0x1e47b81b47c8d12ec910f92bc1491e448976604ad1ce3ac67af230c39cd1061b0e6e96b0b31123024f9da608374c31a11824c8ad1720b58dae08d2ae26a85d873982688758f9605ed0499aa38c7584f8d13b4cd0dd0dd3e41649119934414e2ccf709f0b3524e30a5344374f91d666b3a14e344344b58c1694618d29da60420e768cb16b3dc6899a05db66ab826476aae5dda30c119ab18abaa6758374639da2c6688b939c9b05d84f9865acdd1722d66481fe599ba608608e71ee688518851ba2e40a32bc5d85d9225a485179694d11750c393e54ca72d613e6185697510a6899a71837499099304a08c38e730ceb0cd1991a2ba82cc730916444f97637a2ce4f982768fe18634441c448dd0d55c4a48519a27b832c5dd57354f91810f21aa48868aae2ec55cc10d558ce70c91ba1713245c90a304618cd3ac2442c8c0a927696e0a307f32c4c828d8729cdd0de9a12d21569f96319e739a2065b3a6e9f230627e26218e9faca1a20ba538993756b03253f21430e4c83b94e344dd19734662c6897933d57045b7aa983356b18617e5ac990a5345770dd0e72b56338c0b1996458a994e11a619ce2f2688f930413133a64b0e19d19610a67af245823579304619413ac18b191292de9a155dc50c8b7aa98738d0999305633b4a9)
(k 8 14 0xc39ba5dc1c660d650cf5dd3f06eaca2ca2d2c798339c3b4594e35dd4b2e216939d730cb19e30c76ade04999628ceb09330c1867599e19e76868876986226b297339c604375712fa1d63b57938d570374a308b324e31da30c38c7699eb58374cd17d5bc2bc304e919a0a35ac619ba0b35cce716f0dd61c619793ad6506e8c139c374f70bc95e26ccf0dd30c61cbc8c096f2ea19ebcb4630e192bc946126619d6ab830ebe9ba3347b82cd3f4f4469a21ee634d513d3a46c4b58599a23046184c96b2a4dd068881374cd13d13d3a430ccd182099304dd3ad650b5073afe608cd1aa1326e8b98e75cc76899594dd6a43625cd65734214594c14f4264634d5645af18f18339c3ac73acac58322b896a374a08ed3a45f476af2b185a85f4d139c182739aa33c33a6a8cd3dc7687489e89d3244f4c119a3b42fc65986758be87b8549961964cad616b5cc33ca329c7683dca30a326c898cb34427cc337557694b7)))
(br 171
(br 133
(k 8 13 0xb199a264264b92f22f2a79b61b613a608cd30c374cf14f0b71866e9a60b897516b594c318d53c2ed8736cbc9aa15a30c6e99915256856b3a5d4bb85690a142674a333410a25cae8b599e5789f99a6a9c60a32e66a85298b0970af1469f8f91f43e4a73344fcc90669f2354c302a4b79b61426698654cc13bc27e1166795e2ec6085e4b88a9304b91ba738d89772ca64439ac69915c45f5811cd173254b916a294bb8c107d33d7d09d14ace85d8a51c13046795a16e294dd5ac2d42d47d33a2b633cad5e4316de8cda7e15ebb8dd574e9)
(br 105
(k 9 16 0x1629d86786a8b53e4c3068b3a5b4679220b53a4254dd0cb324eb0568dd7042485b8b11c12d429c569863c8c89220e0afa4f4b513d15a5c84fcb53b427e5693d2a664b020950e94f4b50913544f466c618cb374648489723549d6947308d17e2dc490af344dd1da4f448848ada31a674ac876af21361b468ada4f4c102659d3044d4ce8e9192568569da171304324ad1493b45cada182254a4a7ac08768b6af212a2fc569b61773acb70749d66785bad62b6244bc8f91793ad3b5bc850ed13d2da4287c9326745dc9d96b33616e679ba0b939cb599633c4991a5f46749d11f11e768345654f4594dd3047343e4f2b1a6742e46748d5b40d4ed0ed4f5810609da63cbc8b90ed33c6495a0ed5ac20e568ed1f216227c7c9babe8688dd056afa7699d5dc47cc59816343757172429e29c5a9d62768985dcb715a7687692211f3b4c35bca91790ed3a4c58b7035ec7af21725e431ab2a6226d876cc2cac38b298f5e58b39c39c172778dd30c0d261b461d25a85a8c32fa2b42e56d5e430c4389f344322c09dabb85bc6c58b1b361c8f0c39825bcc79775e462cbb9d29d89d8af19e19e4d8608cf30c11ac09671965cad61f21da7486195a177604d79821826eaa65d8618b90bb9d62d65dc5dcb1374b70dd32c684cc9cd1074f441d9d2ee56c1e4dd1075e4d506a9722ee5b99e3363025f5971cd27ac685a9cd06496a9eb32172245a50de93ace85f4cc93a13ad29ba74aba27627c5b827c4d0e32b4b50930dd2dc6d87199eb585a8b706794e6aaba53c14e7c8ad09d09d304304ad1927783c9ba6182b44f8a336c54c519861f25b88d3447341a22a4b898228d6d3b4cd)
(br 154
(k 8 14 0x36c2e4618b53b428c3b4c30ed11a5d839c7d2bc5a9a215d2bc34a5bcc32ba4e85f8a32a41161e59d31e274bb3743bc718e70911da6185482bcd16440f27693e0c33b4be96a3dccf0bb1a233c989b618633cc90af0538ed1863c976332684be9526e95a13b0ed1862ea30cd15dc36c6e8c35ada30eb0cf1d66e8619ce3166dac61d639c33d915ccb70249a22d42b4c90c92d65747915d0ae95e619ba0d8afa5b47d11a1715fcc786c47d5f41f4a7b226e8618e72b4a90e72ba5ac374c3274cb05893b026ca336d9b19b1f2b58d2aeed1839c8d181234e71d6388b785bdaf21cdd0c09ce21cad1711a1302b69da33a2e26e97d6943ac769921ba5f43a6be9596749d30c39ac69811b9302b6aa618b6946856d58cc1)
(br 119
(k 8 13 0xd09da344355a12e227e396bbaca5b8db0bc92636d8f05d8a31aa6d81f2c58d2aee5196eb5b462d61f219a14614a7b9a21a265aee3acb705c976354bb8cb39d73015e569a21716ccbb9aa7386aad6718668c904e866b3abb96d5d4344738e20d119abb95a0af2dcd50bb0cb16f74cd18cd74cc08cb27c2954f5dc136bbae20b719236db3594c10a306ab4a15a2a4c0af2b28c599731a28d4f06f0f92dccb16f0d12ec71aeeb586ad6f1795ac684be96b65c2b46a85d9823e58b18b0c1342bc97d07cb16b5b862fe1aabb8bc977304b586d8b7192b2b469d9861d23543445bca59651065d464b5e4f98614e4d86894636cc1019cd12a45bcc10c3191274c78ce98b36ccd41c5ac498bc84e9866d9f214e13a324c33ad53)
(br 182
(k 9 12 0xaf0e72b43b4568569ce5d8678db18628ccd06e8cd36c618f91ce6583b4689b614a7c913344658c31761a2769ce0bb19acc971374c10cb3322ba3e4cd17233a6882ecdd199344ad32c618bc99e0cf5c4ed065916738739a219e5acf93040bb39ca99260e761d8f0bb19e1f2658c30c319e71ad66a91a19e066a0e619823021a27b858cad186304cd36c3345686d9960a136ca998230cdd04f96536c575533ac176569ce4d87c828cd12ba22c176b59f26a87c8b58f92445acc116363cdb0c33b430c5dc851922ea668b89827587586895e0f9344910d13045d9ce5b847ce09963246887189f9d63362647a55d32c678b7342b59ba1ba2ba75992046a26684e714a1ce6e9a2ceaa63253b5e4eb32c3accf18613f1722e9b619b63ce315316e13ec393f1867685b8b91ba32ce77141a253cdb2d654c619770a79ba7386d85c9ce30c6793f3b4ad07599e18f2eebc96b32c5acdb0b930c6882e8a111311339c619532eebc8a9a3e76854ceb0a139cdd304a9)
(k 9 15 0xd196332ceb1ba9d8e32d60c13ac30c519da1422b4e30eb0ad14671b1e6787c82bb3633c2e6be93e182b8860aca146b58c596b2f23b58f36c33c5c4c31792e26586eaca33a2657d17913b58cad09d1da5f4898b8ac6608be9710c13b419689af2c79ce0db5944f8689aa2fe17f63d633025e4ac8c8861d9118d5e5b31b35fd710a71593dd7339c27c5e4748dd31e1bace8c139d7d0cf1ee1966186585f4dd6745f4e91aa3221d67bb62b987b8e71d62f26c4cb0ed3a5635dc594668ed1d239c61836c95304574d50cb0cb1aa61aee0d8b0eb297d2c612a619ba9d858ccb1a30f95ccc58c10a338267463579354f702fcf962cbc99d36c7686d86d9f233ce95ac2448b1ba899962bcb189b39c3e4519ee2c675826ca32c6678344e70c1374c301f23ad7913a739656cc518548d2ad6b18b59866d80c144d5b39c39cdd0a33dc56c5196336c39cc30c33661d2b19d69d83046e8cb44c6d8a305197968c899d62d662c7493158d8f65cb7))))))
(br 131
(br 181
(k 8 13 0x34a2ec2ec9d05dcaf2dc4d8b78bb30cd306589d2dc678c333432c678a12a45a44ed8d0b2982be84e83e9526e85b826c69b3ad299a1222a4608b28cb3356d36c2e42b56f056afac095d04e95616a13a6a85c85796a698c12dc34ccf0d30d326cb29bad2858ccf17315d594c715d0cf5bcd365ce90930d529253895085374d531e65ccb5cc68cb99262f2b196e17616e16e558b99766aada19a06890a6696e21c4889b34c7c8911cc3f8932a62f2b185ccb934c9a86e8c12c64d9b67b8498c31b62c6638a489d98616ab996e2e65d4c693b1492e6bc8bbb1e9a8618bca925cd6d3027684ecc31a61b61b6668d51a62e86182d9b60d130cbb0d13046a85d819c4e9422bcc3334674b9866a92699121532ac24cdb14934cf70669a6c086a8af0af34c3546895a1a66085d860b4a5bcc30c331e34ccd59415e6a8574852e466469952186608574d52742665b8db09d30ccd32cef)
(br 191
(k 8 13 0x63d690bb9425f55b0e757456c5258f2ba28231ebeac631e31e6a8dd19a2c660aca2ba1cd47c988e6af22ba74ac6bb85f55b1775e43ac748dd594375694ec58c2b6998ce95b5751f18618e599791d2b1aee2c61d6b28bcab29d866ac6b29712b21a2b4868ab64cd8f65cb70684853445dcdd0b91ba1ba668609a27c85b9aa18171437ab195227654cc11bd5d4ed0cd2a6172504b29b630ceb0cf1ba2ec1ccb91aa1630e6549a210a2c6b295330470cb19412ba659ceb687c8b39820c359cae9533741862d42d4bb59cb98c08a954c54d5d39c0b5605672de57439c664609b61916fcbb98e18263c5199ea99da9a85cce71592ca68d3b17317356d770b90a934436c13a50986668284c33541426189331c284b298218231ce954cef)
(k 9 15 0x1872621a2a49de1da9a9790c7b3616363ce716f5044cd770d12de30463d8119aa9ada2ee316688c882d4e952436cd134c524a99de2fa2a676a6a1de30e738b398b1672eced5b466ca98a998f605792b45cc59425c26cbb226344e72a4374609d61a266ab60d136d6f63c31e738bc98f4d436c302d99ce69ace2ca6d8cf18f2a4689b63ac36cc334d6f1654fc2a444c2649b34c678609d61d61d66989b39d5b068ada61c2d2244d357461ace0c159c3755d4d59b17333e122304be8738eb2e6b693561c33656d5d15b61d971591995b450468ad2c7a761d63a43acc30ad9a216eae9de4d42ba5645653530dd31352cc30db30d509119a2a4d113557461ae60e91565747393219a689410dd1ce619a62ce31e694618ac9692ba4d96e16e6a834cd51a5344608cb0d1152304c339c1a67385b98e574e94cd7708d15a2144e9b32ba2a43ad8f0db3342a46e8549a23343ad6f14a26615abcace1d6295775b41b62758716f644c098b35e5e4bb86889999a3b6c396f63cef0c10a939c6d8eb16f30e574dd4d5536742bab983755d5dc3b46eae219eb7858ce71b6b485cd651332e6ae8c7ade2760d51ba66830daf2e6ae96f5dc354374a90db5bcb898b63d630aeae60d511f37466ae6b28c7ade2ee5958f37498aee5f57318f524c58bb97d1da2e2684b29b3735790ed1bac8ac6d296e0ad58c1b6b786956f5959b0b799e57415a605b339d6706d98119ab393f06eace60466aca1521526e8cd58c3ad6f63c2ac59cab2b4ae9d23ac6e81673e4dd5f4c316315a234ae9ce173574b28e48cba621d7575491a55e4254688a9645632dd770cd0cd59cae861ade0dd2a58f15d24d5334c2e6ae96f0beaee2eeb7aca31e31ec58e0b222eed78c7ae615a1da66b0e186b7aa67782b5b730209d374a9aba17954c1d6a9aee63d6f1ab11f54c375770bb8ad2ec634b50be95ac08bbaba738768dd63d674d5b1)))
(br 181
(br 116
(k 8 12 0x1de374cb06aa1621c2bc5c86090e172ae9566985ccbb0ad12a698c133d770c78cb17333c6997631a6758119d216aeace0af2ac594b3867aee698b79771ded285785595d0af15a678b934d970182558c099ebb9a62e25759726cc71a51811a531c65ae632cd993306e95e69976bb8518c713b34d6f0cf0d55dc1af5dc8593a6e8bb96aae84e95d2ca2ba2ba4887c95d2746e95e09d4c46e97731c31cb56dc1ba3555d17716f1962ba309ba2947c93a2ca4886596acb837495304b7)
(k 9 18 0xcf214f713a05b9f2ce8a1262668c7067a6ab38668a918e13a26a1f25b9ee34a54863d656659d18f0639ee146578275a56659d5dc362cbae20a35dcbb0610f717626a578f26644e8cd0c716e26628d772a4a11993624cc51952334b18d32de2ed7714e31d3115d17642c69ace6e8b38429ba2d45d8d31310cf374a90dd3dc2a48598e16a19e548b907d1dc63aee1b6234548579772ea85898ac634ccd38c16e26231d0b1330933dcf9063a165284c4b763c29577186668234851772a45685494a688c93bc26c26c658a32ca30cff0334b713a7c8c713530234d671350d30a334565066ada274f916d1a6a99ee6d861815267b1e36ca106d8d353d813b430c604db0ab16e1366d8688a73345dcc3594146b282eeb299a61866b1e1865dca7b02578234698ad0c9335654ec3dc558c318e659de608375b92e6176335650214dd13ad2848ada2e42143e4592e2668578a109333ad7aba7b83447c8950b91a21a248858ccd1767cada7b8ae8d10d1244669c64684e89116d0b715e6e90a2da3742cac39ee32c32cb9ace15ec78694b29f2bb97619d2ca73429d6d0ab5dcf933432c9dade2ceae9a631e254ae8cd0af14232c19a7c987594c79b60bb196619733750b0b90ae9864e89d863aba4882759d30431c5953f2bc2e42dab295e15ece85dd9d1775b55d2143325b53b06598b2ee3e8bb942b98bb868cad91261c9f977342ae85b9f2ce8578a70c12dc61cc698b0b765c1f461aee858b68ceaba64aca0ad15e3697163ccd3bcd5))
(k 9 18 0x29e0cb5cd5d09d1462e45745dd3326c275130a0abab198e2c61121e46eaba604af0ae9b633c910bc93a3065dd4f2ca0fa1325dcdd575a509998e2624fc4ab4a3e43fc639925a8255a51f26081cc489ce2dc574af0ae8f229e4cc9d32c5f8b28275832dca99921312b6c182dca35dc6655331c54c76933304ef0c785d9ce3787c8e724c2c6488488b9214724af0b90dd2bc28c658b3266bbaba30cb787c99a2ba2ca2e25955d19ae68335650e91ceaeb3a15e2ee7c913074aba63cb893a304dd69415d58ce70d6ac6574b4b064ecbb8cf5b4b714f1b654c5a58f2ee266638b29772e636eb29b639d5d4fcac9692e62d2a586954f5dd8313363c1ccb9a765784c4c70af5dcc315b0c704e8e64cc694a32dc4ccae8b2a9e30cdb31ec18adaa64ec30d7733415e68851a9e165334a59860af63d33304ef3543bc2dc2de5b9861de689411a62824cd0b33426666866aee504334c15b44d43acb513a34442ccd9830ef344bbada28213a2d2c79773bc31e7796d2dc3bcb8a16668fa21636c10a36d351a6176b69a217716e5a8d30ff304618609725b4e70c30d128268d77179266ad9de568262d69de2d227454c29c5b8c3a1650454cef334f90cd0f92dc334d309d42d991a2ce8335991a256831e5dccd4cc7c87cb0e504bc866b3216e68ada6a868c0e752d331336c4d1b3a33aa093a5f43bced0813323624cc2a66996a2b66f579524ad3a575)))))
(br 102
(br 174
(br 136
(k 8 15 0x2d657d4905249f966bb99e29233d6d0bbb3a2c648936234598a15b45b85b4bd89d4ec67952618658274c32dc59c6191a13a1024693f2cc2dc5899728cdd1aa19930265de50488a94fc2b659a76ce89d95319e1874ecb3a465dd6d34c32e57c6f4d08de9234eca7ada769b62466ccd09590ce8b32dc2fa6757b2a432cd31755b5770bb9575ed4b06ecd8b16694d0a9214e386a49876755f17732e2eec396d2be60c62d6353c675530cb95b2cc1665b8d32f6d7859ac22ee32e332bb93a32e5b45485babe0cebdb0e14e69b3a9d8c589d9650b314ec18ce9755dd970dd1652eeceb4a14e55c1625388f0b726c29ca9674508b32eaafa7e75861cbb8a5aceaf97b14f15f2e260ccb97733258d4b0bf2f62f6b584f8bd3422cd5f5248d0af8af52ca78af8af0b361c5dd6d5242eea594958ca90bb8bb8b5a4633d8b15f2cd4934ce3)
(br 146
(k 8 13 0x2f627e5b85956309fb025cc5cd575b4db14f34c59436d5719632cff18ab29b660cbb854986cb84fd7713f1375dc30d4f18160d972dc594d306059d60c6ccce9735dd6d0c313e4dd7b3ac306316bb9810c0b163522eebab3a306bfab2a58ab8a153c16ebb8a98cc9735dd591076042a66d8b72ee75a6e16b0bf1627b849b0e31c26d7708728d2305d8a35dc5dceb29e2ae17a5197362c2a5812dc3543145eb36594db4fcef14b11a2be5acaf96611aa596b5dcac9532f456537047847abe28d4b0b696607b2cd5f4fc5653713f5ad810a32be4fc6bcc5a9e085b3a65ca34dc4fcceafe27e6756b59453ccb057d3f62c4dd810c92d6b695913f18b6857755ce3)
(br 131
(k 8 11 0x4ecb1a7658cbb8a9694b719626c2a69d9b65d56d0bb96e33c4f85fa76bd89189d853b3a5b49996e6a82354927e6985b860d9d57c65cc32dabb82cd7f57d490c34dcbd9832ee386afb3a58467430cc55b53b0ceadaa99d60d0a92428276bdac64fd612ea66cb5a9269461c70d974ec0895dd491874ed7b0c0b0e276cc9752a6af8b593b2be9fb3a61dbd5ac6653b67430ea4ac2336ba9531754cc57cb5a7eb69da0b760cceabe60c37ea4ad6b6861b3660d9d1aaac8a4a662d630d370b584dab611a30dd312328c30cd32e6a4aee18b4dcbbaa63622da6a8136bba4615b1e4cbae613a15f665c330c36c70cc354d9d0539ee2bd614ecef)
(k 9 15 0x1ee3b47583b57752442ca486190b5acb2848ab20eb1dea4aee31628c6055b0eb5a53b0ef4dd9d1b115b1da0eb2443acb129c68b3a19d5dd4910b0d15dda1214604c59771af2465f45dd6b52442cbbada4dd7509faee2f630eb6a92186b593b1412d66d90b0b134c112bb96b08961c524bb9a62ee9d8ce8308915b4c0a7e7685cd7726e5042dabb97d5241eebda76758918c59774ec30c27691aeeb584fd1f2ee30e4fcc55ccef0674f72c69db06b084484e89f169246539a61a616e5c8a12ac5a4bf85faae468c591f142bb8b9b162ee8f8c6a76b597513b27e186bbaae1cd5dd610584b58d34fd1f16131a6653b1992d256d5709194630cba942b689f85fad20b5a76918a0ad2618a09371334fc5ed3b24c5045ad3b27e55cd305ba7e2d62dc61aee14b5dc29d6d48ca3674ef0891a619216e4885b89f1464483e93b07d55cb93bc33a10ebf9572d6779422ccdb1cd21a10b5fc5fd7717f26e52d59674b08565cd0bd26e4fc2f42ac775dd9d050a7e57ad629e0afb0e5c56d4fc5b55b0d290b4fd7755ce3354564a0877aee53c57ca48bb8186bba46a59de29257c52cc317f2dceb07fa92a08919415b5750292af9d6c083ad2319d2dd770baa9210b2859d564302af8ccaeeb68578d31aa3dd4f16d19d3ac6055b4ed570524619de38d7705ba923fd5b17712313a2d2ce84eab677a7616e30c524853756b071ada0b7694f716d5d434a5bac62da3acc5075a766982dc4f9ba11a718ba9633ac2eea493b2cd7b044b3a2468f8c53bc4ed0b584cb))))
(br 186
(br 119
(k 8 14 0x1530cb52ca49860b296952c52d5327ec5a4a2a6a085ad3f13f1dab095b2a60b75ac5bcb095717b146b584e996618a98c316e16eb59daa4891848c5a4c362ccb97f494494d11daa5823eb096e1862dd5f18f54c2dd6b505770ab91f6d46d5370bd2e23459d17754c2d654cc1a0e31e7585eaee18b344ce83459d6645ccbf8eeb165ea9692863d5362c62c7d2b65e8c598f08914b3459d2bc62d730838a324a5e8619820d567463d0724ab894232d33107091a3e3ae54daf3163026959d5ad495644fca994917f31ea995b4ccc38605495acab8998afb5a5ac5ac689f25dc3450b4fc54d4167461c146a4ad64cca0863d33292a9b160d2a7e42c619772a6b5854cd5196a0a3eb6855d4b15729252ca705eabe55db10a305eabe539770c955cc096529210e324c35ac564a586094b57cc7865a929986596d16b0cb1b629467d6b57d9d1460659a371cbb96d57cb750531)
(k 9 15 0x2965b457c60d6316d65c6756750427e524d161c196988b5a92292b1865aae2c657cabada54ca598617335433aa094932d330b70524b758c54d6d34432d330d6ada9285b4b71a50cb5b5631634954118b2e65b4999a30b596a4ccd305b5632dd41354f7036d9d4fc4954157cac9572ee292a989face17a4bd4114147d6d059d6d16667af61775b436a5b4112b6b3a83a9210725ea48bbada52ccf14b57c2f45252f5049b057cbd23eb69770b998634abb8bba7eac86daae12558c8fa8203ca0e33c9b1660c2688674795ec6748909f99219e4484d8f2b6a925b8585770b5ab2ce822577524928ab8ab9495dd6d14954c2da92977504d33b46c4768af95361c58cbd8cb504435250b6844b62a48918ed2a6c3868c3ea5e29241d871a336aaf90d2d41965b4b195f4bd4118b2465dca08c79415b448d4b32e54d2526c33abb96d0bb97a196d282f58f5b5635cd615bc68d630b1af6a0835ecbac6bb96d524196bb8658bd4c55f18756cac8978bb83e96a1966186752329d4924aab89189194e57cbb85ab0618f2d41f253abe5dc4c43023e96ab2b46181079524b8b0e768b096350425eb6977282302b2a4a9f96e16e2eea482cd493b430e63c13ec39111daafa7e5382dd9d5045dcaf95730c2c227c605652829fa4a16d23d5334ceb0495652ee2c697a7e59c23c978ad12532cd18929a319ece8bbacea58cea8219d5acab86795a32c5dd414c45dc2aebb8c38cead668d2f4fc32ccea822d64fcbb9815241a32d697828d2f63cbba7e868c38a4a66292b5977177505315b430eaf89faee19e14e1aa2be589262be4f89299e9f8524b51dabbaae2ca5dc4953f0a73556b1491672ee4789994655d5316b17732d4134c57c5dcb5a7e1af65cbb8a0aceb18b1ab65642e2634bbad62d668aae1711aab586ab4650465a622ee2d65dd6530255d370b6a8255d5342ce3))
(br 198
(br 160
(k 8 13 0xc71ee5dc2fec38bf94f5a40f2284ab16327eb5ada5c4d505dd7f0895b4d567447c354b30659a68699d16f09f8f26a96323c3dc6aad213f354b49462b433ab48c3886ad2758c396f2d660cf918713b68c5ecb34fc4ecd798b58cb758458cb081665bbcaaf9cd2da2965a59d1610b4ac2b69c62be5b4ad0931ee2dcd51613b52f0b30f721ab683fcb1a7e2da758d34fc58ccf1b611275a1a2c63565fd6d2cc0f275b1639e704a78e0afeb4aca16d062cb338d3f57ca5b3a16e15f4356914b21a58d770b19d6599960eb594bb96d28525)
(br 172
(k 8 13 0x6d457dcd2da888b793f6740f2608b7050b3ae688899d6d44ed6d55c06910a68982b08698dd06a9a614e6e8858d538d3f1aa2dd3f17f2d26197113f344ef19b1074eced16521630c5aa6254c62c62cce9de26c58d972169bad616e4fc2f4b09aa0b7a3e1a2c5967584c106aa76182b28daad21825c486b02b58cd8b695a33642d611aa17e18648ca53055753c1372f4659822a6c78ce98b6045acbb85eaa6838c78a98b4ad6ce9aa16e2ee7685b9b638c3056d44533)
(br 178
(k 8 15 0xc30e334438c7785ed9d32e759634940f932d5f1deb08665770599d6d89614bd4b26225e5fcb0a760b73dc9b89b9de38c44d4b0be8c38d548c3acb74eca706aa763e4778d10d14dd6b0b185088f3ad370f22a4c10c1234568a10ef354b0a762c2604bba966186a84c4e32b4758c0ac25a8bb834660b0258d37495570ab98f674bf92f2223fc68d610e31de2dad98ff0874ed6b1070c11771b638cb6b3aab85b93b1feb091134439a7585acbf95a584e32d436c1fe598868ce9612fe59ada7185982a4e343563050a1a2da4f8db01dccf55c5b9520ff1b666d612cceb0a12da5dcef4953f18b1f2434304a58c397f4fc4dcb758434ab786aa7e58c2c66d8d30b19a67b830ca13bcb0982b583e4989521710bf0eb434beb826e4c18043056106eb4a16e9b963216d8aae0698a9434c5ac60ef4fc7597716e9b90b4954f)
(k 9 17 0x2d6ab830d4f2d66099d22252c6746ccc5aae33a316aba7e17f57c77aae1d6c3a7609d1aaab91152cc3077a760f94ed5f0f930ca9ad622252d330c106e982b589d9572d66d4869aaa78af95309f875a7653b0e0ef262ab87fa7eb58a9a662221aa4bc88986a588f8f29b53044ecd519b1aa1aab89770eb1de60aaea78c208fb8aa795320e38a2eece842836d8b674da885b2258d3b55c2a671a22688b58cb0c59c653d5f06da9e31e57d632eeab8a7aa61772a663cef17733a2ae7796357c32e549d6a5a4ab4865c6094f0c3a76402a7aaeb4afa2a634658c1a2ce868b162d458ced21aaba7618b1da0f72aec59821ee8f8bda1a9d8d78f92d2c0a9e3c229e7b855cc114f6ad5f0c329e77a9614f1a25b8698f95acb88b193b18b166b896b18f2e2718599dabd89d85b97148cb59de2e23449d8a742c3bc6d86d8d33b43b462cb53acd48434eb67c2dcc396b3fc3b58157d3f584444495690ef1da838584839a22ee769630af1a631e7b96309194e19b31e539a636d870689ee3bd6b0cd9a168cb588708761c8596330c33a5482a468b3acc84799930436ca13b5574ec55c3824355730455cad0c10d0aaee0afe2d26a8b38b4b029296153c1aa928718f95ac31eb5973344674b98b9b16b883e43ac9f41c15e61d611da5b8838f9216b585ace31a14ccd50b30b33ac508a70ed38d2f076ae60e32cd8131e92abe0b5971345611dab188597723e354285252c2a7859d711770db3e4778e334415f6cd870f91aa1de85ad62d6c78778e3344a70b709f2ee5c4c11a133297868ac2768c789f1aa31e3ad2f1232e66cd712be0e363d770509773ac69862c9f2ee768db21c4bd63495574fd6d))))
(br 180
(k 9 17 0x58cc3a225acab830d6b22255cc10bb9bf674344779820cb57c344c50cb3bd610c50c59312ee674a938c30ceb4441d61a2718a76c52f52c1a25acc3aae1a2ad8ab83ad573043ad1153c6b457cd15853b13b15707caae7589796138d5f09795771468c5dd9118f6856117a2ae20ec79770c39c697b3a25e5fc1ee34d9d1a33055731ed099134662c12f6fdb73b6ceac225ec3a76444d10bbb4661c1bac383041e4c390e9d8c92c6d1aae61859c34c608559eeceaa69988f98710d18abf818a9d9823543557755c88a9e1c630e4bc17abfb3a6a854c7c87bb1e344c3b721776746ecdc9ee27647cce8d56dda1068b4233ac7b8a1ee1121727c8659a2dcb4a16e5fcc198f0cb3ddad585415b453cb5834a9d87c89d94e276688689865baae077ab61a2afa7627eac864aa6839416743ac63c374a0ad630c3fcd10ba2e638cf7061b0e174eb6752f13b27e20e19d4ed570e34bca59a219641c41d870e34bca70db1de2d658ccb53c4bd412142b6564979a214b27668aae27627653ad60eeaaece8dd2a652cc315b0b72fc48c6da1a34ab5a9e6089d8c30e353c36c674bd0e34356b18f1a62dd410913e42b2538bb953296618ab9872e25acc5a9e504ef35452c296619d61a557c3adb50eb6454f054a9e71853ce33451159463ca98abb8253c53c57c356bba9e356a097a2b64fc4fcbd63c8897313f18a25ec5aaed0838d8f0e34bc25e71abe684a7b0215763d99038d5718b30263d5f5b44bccd9810db25e62cb8aae7582dc5f9d657c77aee1c61c6ad98b2eea08bb8c59d6a9877ab20ef1eec797b32e6042fe31ecb9c61860a52f52331e77862ca92f6196629d6bb82244897a0db63cd10ef57d5952d9d0c08b1b463cac79990c0c1a302f6b229f9532821775059d058d8133acb8ceae61d633a7b8ef062b3aab99962d4b59525)
(br 192
(k 9 16 0xaf8ef52c7c876ab21f233aacaae18258c3044356155cb58b0a22a78a5ae20f95ac2d661877b0e1775ad5716b4cc76b3a34a29461cf95854913f19b19b715572c2444336ab8ef0f90f958c2b6ab8b73bd6b1113ac0854bd3f12f31ca796138c7d0b0a7e53c4fc839113ac235233ac858f91ee5ac0c14eceb53d5715f13f2d6ab89fac253ce329c2c2b18276ce9d6276778e3149585571071572b4888c12c6a98aba9e61854d6b1823dc5acbf9c699827c57d2f2d69f89f84fd6b41d4913354c5245b85e9824bc4bc8fa7eab883860a7e10a4fd570608a94fd2f71454c62d570bd2c6a7a22584ed5b413b3e4989b61522c26d9114fc36cb09ee1372b49f9de10b4bcab832e4c4eb1f2ab94b6c43ac6287c9a6b084d8a930e8896a1d65842ae7589fac2c38abad613f5ac5acc12c27794e16154c30413660a6e346b0aae2c21a33055752c54c166bd8c552d1130c1f24fcd89b63627784f8ef0ef2fa608d199b10d304db0c11d65b82b4e30ef3e42dceb0c51b63bcc16c55706d0869d6608f95841825b4eb098ac61827595288a9eb2832e62c9198f38c6db9e3165ec39e548c118f4bd973ac18f305a32c638c18f366cb8cc98a758ef52d570b71b638c698ef53c37a5484f8cf16e10d2dcc53ac6455f17b1c67b848ceb34c2a4628549a657cdb0873bd3f01de36a7e1771de57d3f235ad17b2bea5ac21c618f52cef56424660cb585eaee7795f1a62969990b67459c6ed5b0db0eb4bc48c3064f9da57c698919de13e6d860c919d64cc698ed63c4516b0bb1deaf84f9b659428c69b1e2ae18b55d8f10d584eb21c61c97829ce31b626c63abe2bec79651ab35ab09663322e2d68c1a5e57c4356558d3f5b525)
(k 9 16 0xbb8e69822aeceab215b37654d6f3b4838ada5e5fc1d65dcc31cd3a6182c58d1b3a768674eb1365dc304ed61d570c5a22304c32ee3bc7c82c9aaabad69d85dd6b0ce95e688688b58d35aca91a2ce96e3b434476858cf95ad070dd0374a755c688ed0bb9c63ad5f6752f08f9da15e6887588f9da15e68aae6081467787794e5dc3bcc75acd54fd6d15b1da2b697897b3a33a2d62b50719d1da978b98afb461bab5a22b781deb599d1a222276aeeab871907071a5eb581f56b0dd14a2eee89a230c5dced55c1a2d18ed30eb784bcd11871ed3455712f1ed1eeab97b2c6b595a1da61c31ec38619c654952628a12e627d77744dd98f3b4374d155c1c6b58d10a995220e4685994a76ac688ada02856f4441b62eece8ad55d6b5b559524a08564a993f2f62924fd876741ba0a71baceadea4818abbb623454b27e888b697734631e4fc9db3a2da16ed19824444445696a1134dc9db620cea7631660b462c6d88276bdb62182d19114dcc317705b8c13ad3b0ad2229bb0eab83fc5b8c30a49fe539ba2962ee9f96313f5b4e30a4a222ae2dc598a930ceb4bc17734d49149374a987195955c15aa485198a62cab95358c1a53047caae1f2b1a7618731eb693b19d5dc3bcb68b69a6838518bb9c69789d8f90ef564d50c558c3bc6e9824453f5ac35421656a5e2ee2b46a94b675415940a13ad8f0cf1da63c71aee1425cd5b18f2c61fe12326ceb2ee58d3f1971ee1c6c78c799725e2f6888c78c35dceb0c12ee77862ac6a58c594b54d6519d055d6d26cbba7eb883bd77028459675572c6177052aee3169198331ece9dea596d5645dc0bbad6cbacab199d50525))))))
(br 96
(br 198
(br 165
(k 8 15 0xb099e32c5c5571614f43fd650cb0bf9fe55ce90ff25e32ceb0ed18667858c6894f3dc7c8bb8a7aae748ab8b51615e4eb6249b0b1b2e2d2928ceaca13165d2f16914f5f41cea7aca5ec39d3155c39c39c998daa9e3456927a29eb28dd624a90e72b2768ac9a23546e8c7067a260ff584c32b273afe0e75655707394f5fc7f8abab26d8142ab9da30ca78ab94e758618ed2c69782e48994f0bf9572f5593a424c5d4345632e4a785494f2ee58cc31613fc5e55939c44c618ff3744345984e8bd5e4234b529e75996af856498aea444565570b1a224c42ee5c925262658bcafe2c65e498aea18653d57179564e706dab25d4ed0e72223462a6c594f55c57cab94f17949415f4344eaf24957532ceb4d40d548c6cd535e42ea585231962f6584ed17955cc30d51862f265a661d249460d612ca2c265873aaea785197f12555c6584f95753c4dcc314e75839d7929e30c36d574c4ef)
(br 169
(k 8 14 0x1611da3bc748698529de39c3024d8528ed55cdb4ec5e45ac999ce8584b9de2ea55c76a6aac8db89daaeb683453b5a44cd810a9302a786784dd0d152302ab87c90a6d8c08d33dc1a62be498479b6c085fd812ac5b49a96673839d0b1a662460535725632e40cf1a6ac855ada584ed0c093627a5487c97509f56535083a76af82de838972ae294f92c2b69b62da0b0ada4b9121125d88392f2fec08b189aab225cb51595945fd4f39c8391f5bc73883a7a3029d8c0a664dc34c34d6f2caab8ab8aba6e39cbb16913b594b6952779861521ce53c76ada15729cc08c313b2ae6d8cf57c25c18676ade19eb5a6a898b69792ea29eb4855cc329e26a768bb8aba6a4f4a79a619d4d4cf14f5a5810538ccada4f4b49710ed604bcaae3025e5632a457c7796d1754d44dd810c35a4bb13d15757c4941254f59b55d6d09d16d43455c36d1123c599794d43752f5bceb)
(br 167
(br 84
(k 7 11 0x16d1a6595811965a432cb28b78d30f75a44fca30f758cdb16d23e4c4dd1813b56b1ce739ba36d3135e4dc2c65786d9813ac618435b138298aca1815945cafa0bd625316d46d4dd05fa62295e524a1ba86ad23ca0e71b6b8a62bc9772767587c9b63bc36cc31a21b6658509ba22624ce75b557)
(k 9 15 0x55c4c8b48795a355c68c49ac660ca50b695f58cad36c4945b95739c594af89d8935ac5acb716b6245ace916b2ca929a60ef2b4cb0b0963093095594508e7494336758c308f346519131232d6b1aae6d8284c70e725418e5dc9b2b4469d21d25dc29c638b71ceb0875a4a12a10e5f8990e729c4d84d8e72b422c86972ab9a60e723499839c8d1c44c85e96a1ce568a532c6106da763120ff5fd653a41426d8e913132c8f8c08dbad236e65d594ec3bc262778db30d651653fd6b0cb2ca928069a1a53b6e3625b8519ee9d8cb23eb081b6d184f8d18cd93e9185dc612dc132cd9b6699d619636c48da32943546e97b1a336c2dc6e8cb3ac1c4d30cb1aa3748b30c11e6996d44d575bc1a637531047a76898529961967f8b09130a55b47f9b62ae0aca6223d3b34cb287f93532ceb1bf16f1614fd651612e4b48d494a1652eeb58bc9a155c47d710b299b435615b41a64ec2e59b0d35dc91aae13f2eeeb8b95ac55d6956416e1ba73869a46ab97f4c5a50bfb52564594d317f16b1feb2ade5e45ad6d0758a548c2e4d3226b09330989de37475ad21d624c48ccb06d97224c1bca70eb2dc3ad6d0b74c4439a644d576dc44c4d43acf917a658659592c27484fd832dc7f90b17f5ac5acb92beb18bf9570b76ad231ab2c689886ad22d25fd3336c36a5e4b688593b2eee08b185eb8ab4aae12a3e44ecafa1ab08cd8b949421a5c97712a5943bd312d2b59a6c090a1fe1cd5c5312f21aa1b69d8126578ff1366d8c359458ce7196bf857d6912362cb797b11f60c39d63196b08748859ce1832be30657d63604b49b61d265a4a16d1362dc859b63bc29c49898ac644ce755c97))
(br 171
(k 9 15 0x14e32c1ceb19721422ecc307596b6e5b70b5acec0ada05dada3165b5cd3b41da618d3246ceab21132942be89875ad25dcb90a92fa6956366c479b70d169423cc30c3284b3ada1632d42c65dceb495812b29e8d199b30e31217734d874f42b49e96a5e4b5a621a61deb58b5854869b022d66d972b183b5810d12d63b5a55b458c2e4d30b93455903b5812ee302b6a46165604988499235b5a30cf58c5c468cb51da9e96d2c65dcac9310b6a462daaf97723c604acb1642823c86ada6049898b2a4d33ad3f0d15ed13186ce8d51132c668cdb1796045fc595a336c699a55e468cbc96a61cb5a6214e374768f70bc9d665875b021da6da1a30e5ac768234eb18f1da6d8519aabc832ca912e1dac098650bf60a917661829ce71b689839c7b8a74c4d30f71da37434c619ce32e3dc869b6d28698e76058b0f930cb59b61a6778ed0b51867382d50d32c21629ccb163344778ed25c2f2758ed045af229cb58b690d3b4d31b73443b4db2142c66d8d30eb226538b19a221a7695216b1ee6987b96513e6d86d9aa32cbb23d3b1650d199b494bc8db19b30d811613465e468c61b029d85acc35646944d4c48a936c2a4c316b0e92d667b02b1875a269b89a876b3626ad197b13505298633630d6d74c594c7861abed1865a46758618768e69a69a92356409a96a75b465ac32c7793d1ba61a6227a8981a211e29cd33bc769860a111e61865af27586894a1865e45b4ed2d6918b58234d33b5134ed6f)
(k 8 12 0x5bc30c6aad630ab08bcafe1791eeb79633442d62d4cdade186bd8e73b45dc67535444519de374c30c33ac89ade16e60460488aee354b2ac62d616f65cb721699a6e0eb675694bc4357f30c5a82e57f3449295957c3ac63d6d1a32de9d959302b08bf8d130e494b0ac69e85e8bb98f2ec5dd9d22239a2daba87fb3a5fced1651b634cef2ca2eeb68918d3694bb17760434cbdb363543bd0b5ac34663c48d7b3ac2cab5837523302bd9fe0ed5fc2465d8db5ad3b0b9083b024eceb34c5ec68c1fe739a2d2863c869dac0868b1237e63c8f8604f74ed6b58d6109b13b1675acaf036d6b4cc9d8b306396636d630b19ce6042dd3b34cb902c25b9ce598bb13336c36c5dad67f84bcbaada346b085396d1a3585871812d4eb57d3f)))))
(br 180
(k 9 15 0xac93b2f45649d8f96745fc6054f2b255c2ae2754b3e46253b5f453ca5a1a2c24ec30da30c361c92a7a24a276d19872f230c998b08cdaaea7ada17217229d3b0bb29657821a4ec5e9a24884290d2e41225d96f10ab69b66a85ac60d3d16f1762fa2754b2d661854cbd4cd590af2ae2fa6296d16d1575f57953c2ae41c5b88b5e433a5f4c35ac5acbc94e0d33154f035ebf91e9e8bd05d97a2b236afa33a122628839a323d6d0b7adabc9a29d86145bd3d276618a5af25ac52cdb0bd2faa7828c6d97a998ac9570abb0e9e82f4b2ad6a79a6989de16d55c5e8b709341ca98c096d27a4eca98ab855c9f274cb14b33ca704c49d14b17aabafa2ca869610bc97a4344eb0a10d2f2428bd0a93156d53c27432c2758704e92a2f5574f4ac84eaa62c255cb6a9e1770cb2346710e0a932ca752cc31770c0b1e60cbba1a53c604a797a54c13a36cef19d17a548c511a19748c6da1aa582ee4298163cc192f2a6b68bb98b03d12a478b30bbaae4e8bd4f5253ac314488b90d127e55cde89fa4a5498618a7f91352c9d08d4ec495811574c59d1b51224c45fd4f15329653d8514b37aba867483a66ac82cd3f0af186a58c2a9e9297a1571b42ae5e94f1573153b04bcff2266295917929e30c97a622f218658c8f2622ccbd52c4ecac81a4c51de0ff314489856f40d677ab2a586194f2965c93abe868d571b7344c38c316334608517659a4a61d3f1252ea99811261a66a985e8a91616946948553d6d1610cb172ab8578618d2186c0836ada2e52505ca4ac38348b68b085b88d23d632e42cd130b9564d14f4e7068ab654c5f54b30a2d6a7868a7a0bb1525bcab93b61c30c898b095b3fcd11112ae47cb3a9e20e445335b41852da88a66176b5ab22ae14b6c4c3022cc355da30a32c630cbf8d2aaea7861ad605889513abea225ad334c4dd)
(br 192
(br 115
(k 9 14 0x10a9f8629112aea78215572eabc8a79534cc2b24a8a5a4a55c52c9a8a7aca6289289aaae2ae9d89d8c354c10a928b3aaea7ada3686e53b55ca793f2662ce0da16642a7e92ada17952ca98ceaae4953507cada4d5612344fc31ec2ac214b276b0afa14f5f452d251855d45e46189567559055cdb4ec2f2a5862a7e7f9591574c42c655c54b7a5f54f59454cbe94f17d55caca6a29e2f226a619251c12ce68d4f55c30ca7aa618953c83a660ff49453c42b0e9f8a993f5d56d2b41570eb1729f952b68ab94b5f4142369a516ac289f877a96ba85a8bdac65d56114f0b90b95b53f296b8830c758b6a9e928de9535d453d610565bd6d4794ba9675b41d667b3aaba6a768bc93f1252c653c4c55717554d350b1a6a4c4ad8659574ec57caba7e14ea7ada1a65d436c9fac60db4ed570eb2c6a58698db1575f54f0db54d6518520e33a5e5570d59534cd751570bc9862cd4b495592f41323dd6309955c09517a1b55730c284eb058ccb30cb968c55ca714b095262b18368b926a2f5570b0ac6172abb0e564b50eb0548e92cd630eb186ab8759572c24f83a854b7a5c85c96a2b24ec3a56322616675af67685842d557296758af04587155cc34953d)
(br 109
(k 9 16 0x1ee1d62469f8b59574ed875b45645ad6d05b53b5ad652f458d3d1bd0712b61856526a2ae1f2b186116b3822b5231a6ab8628e928c564b2a2236afa10a47c1a355dc123e368b58b1aae62860d1f18a59c56cf92b56d0d69a658d6b16b624296e69bd55d6516b6149a855ca12ceb697a2fe1462ae5c97f48cb18b1ad618a3a4b5b0654c1a6ab961066c9b55d3517d34a5956b1575b4614354f051a1a2f45957f2da2c6b58b28b6b4a684b5aae1351b12eab297a4caf212a55c4d8b315916555c6588895753cbd09189f1969a827ca554c2f54f5b45846f5572ca09f2a69a9375d44dd5905daae58d3b043ac6a789b95752cad1532d6868c3868d57594b38abac62c65bd5313752c12a595a51af2ce368cb21ab0a7a618b1859421a9ab36758b913730d570cdb4648c42c619ad58d4f031e759de57c1b4c55945f45eab215f5956305d95a1de57cbd21a61a9607589f1b56d0b2ada5ea7e085ac630d5905f5572b2cd96130652cb184a8a917ab29d69ea4a1750f72f55921a2b2be8a994f4d41eebf9672ea5acb195f2b64fd6d4cc2dc0f6a78b0a7e29eac863a9608753c28c4d5a324675aaecd85d58508398f66c4d5571352eac3b7a083a6a8984d5573ad2318553d5313d29630e52d5313508f14258d251112aeb6836ac2a78b19530478ba95a9a867535285572962c652d3d48c0dab097514f5ad0d30c05ca6a6189a9233ac89aae1675d4c38cd93555d532660adb0657cab96124675a7e2b22a6ab8ac986a5852d352fa3a488824d9b2ce2e266d572be296c18854954f27ced)
(k 9 15 0x5185cac69f9570c7ac255d4b0bd9864f5592a609b172a994b16355c54c5094b0a155c55d1f14b08d55c9330d353b42eeb595713d13b55c5ad4f4c429e5e898aae14e9d88895913155d3d30c2c6ab9614d455d5915319b2eeaba7a17a2d64995753cc3061ad654cbb821ae6aeeb08b099d0c51534356d0cea1a9eaae9d9da2ae4c4f70ad11a5c84ec8d17a7c9a61570c35b455d7916153c6d09b0ab93653d3108b29e508b32f42cc2ae478a116661a7a0851532a4b303a8852cc4796e26c11e4daae284ed0372b6a764944d4c355c4942cd352aebc9591a35d4bd2fa0b555c68d751864950d52c1364d4b515730d3d09896d55cbea9e65857c2be86aca08f08f55cc5a46b68a79615dd3f2a630e5e4b782dd4f58c20ea9abe0ed21ab08ddada5d46e4a9adeab8a9ab29a8bb891ac22dea9861c29d8b54d574f42fa3b4435855842ae86aca30e9e8376a7862b0eab8a7b12b68c29651b95b57909a96d27aab95967455cac8abada17b5b5794453b34c52cab853aa62ca2ea585352fa21aabaee54c979614f46289aaf25a8585370b9262285571772ae54d7930c55c55d612962ae4f55914b54c6745850d1422da62a7e31631eb095f2962aea98abaea2c2bba6a76856cb2a7e2c64fd570a921a2ca62a6e2ca2ca62a963165dc5dd6f2c62eea5a6a9299e7585a96b01b4255a553cb5afa3b45d4a7a1a15a2d45aca7852ccb1a65aa1a15324c5dd3b3b58558453d711750b5b9a39a27d252f410a928ad0bd4cd9d1c10bd4957d0cd97731c44c4f97733c699533b5590b5afa0d34ed0d1310baa9655c9daf227e4eca9ad65e82be638af9965e834a5eafed68b1afa434234b58ab95a69a9e2be53c698699d61fe53c7597a17abea4ab2836832ceb2f42f4368244d31962e4b50cb4eda30488ef4eced4f4e9)))
(k 9 15 0x34ab19130cd886b1e21a989d619e4c461b3a21a17276aee342342db999061b6e5adb95b44943ac5ca1a5b5634d42da9a8dc96d1354dcbb2de1de1765bcbc8b7a66b69860cf4d43ad6d5dc3ac2e44d5617256301ce6785e9b6db8bb0e73ad350759792f56f44d530cd8bb16b60c2ed530b7b2e19d5ada52dc2bc77a169b8b08e4b0a5b45b58b18b2ec5b56f2f23362a6db9a50a110a2244f823d5703d14a215532f45bc3ad53275256740cb6745e56f3bc176619532ee76ad69a8b798f0b7b2e17677a6e99ab20bd5b48682f5872d64353114a1d65c83ac6dabe7f868ab221a2da2dab09fe2e43b55910d4c5a51312b24944e8928d12b25690d1da1da4cd6d25c60cab95f1da3fc48c7fac216d3fca516d2e44cc4cc6656d57cb5a621aa5dc998b5ada19d5acd11333b5592ed3f05f5310569fe44c2f5310cb2759d39c2f4bc865a667490d19d2f275830d591fe3ac5c9da2f2869964949984945e4a721a659d61d6494cf1f21312c6659ee24a262999b63442feac8564cf5eced26c2f432c56839cc327585494be8618284c3494bd0d798b494d10a126676817a4eb3a37a1726895a30a344ed5e5590ab98626619630ce72ae1ce5397a5f5310bd24a186688ed5dcef02a661b3a4cc62da32f42f58506d87397aac8ce8bd3ad2519d2b419675a1a07395aac87390d4c5791591d61723ad5706f4bd9862e43ac5caee9297939ced4d54b))))
(br 174
(br 78
(br 172
(k 9 14 0x1072220c71b334c9102cce72a64d8cc88909f2ccd31d60cc932bb9965a9d2264ef0ef55c2d283b3a16675889675110c326a2a675a4a222768928785772a6748ed31c67434c9aa4a55c4fce939c2aecd8c2af27859b184d499d4d44959b72466c9119b5a43ac83935037a0e7782250757cc31bd41d7f2ea55c4d525107244b49ce6d86f4d0b9a4f492865dd917533ac29e11843bc1c4509d630a73b9227a0e2ce842972b49965e869833a69a0e4c8c2aea2ae34d251ee13e4945c557065ccb27d9d1751734944d55730c6746cd5754ceb1073b42f2308af95313f42d993a4c91491a109a892ce8618e218d33a664b71a64caae0af8bf9994d449674694332cea6a4c87108533ab4a0e34269432c8588596e34d993a4376bb8ab9861576bcc5b4a6741662bcc709b2ed5f2f62a6332619a6889ba15e2441ce24a1cebf966578c342c1ce0e29e9332bc2bd370748a12bc488dd53c33a889572d63753b1865b85dc2bd3f3a412274b3a2cc224599ce374d30c185d4976142d663a0e5dc53c4454b48c52d7f13f13f1f4a30710716753d08f19d1f5692bc6745d4b597f16e5dd231371af4f5070bd224c33bcd5)
(br 92
(k 8 13 0x32d3b0cb03e9633dd072ea4941f51136c4d45b97719618abf93b1531b14ed0706594219662866cc534c6c4d08bcad264aae1222a5113ac1a62b63acd096932d5718b13f3141853513f3fc3143ac910d318ab4a9e928548bd9a626a6589a9132c6628658c55dc32c62a768391139c18536c64a0e55ced13f1221969d99b1226d8cb3ac59922489d62e9b6162658c926c32c2ee659d639c244759b63f88d0588913ac6584882e92e6396e1660e71736ccabb62342615c92b60c98a1621d616e488b36cc1ce778c71b62ccaf192698bc8b891a0c75ec3246d96e3bc324469a6d086389da0e4fc5fcb33142e64ec6911ac28f213b17ac29411772b661469af21b161589184e9)
(br 72
(k 7 11 0x1251251113b423ca79073bc1362ccbd3ac589a609b3fca788389f9854ec4fd4f0675572c42c4b73acd33a42842693d075942ab85d88f41c33a8890747c599b602ed9d1a1264e704ca7658cdb41c39d250db13526455ca988388f39d2503129fa4a264e72ae5b9d607fb125fcb30cea76838a789916e759d2628738c51a636c48c315a12d2614d4a9e30c5dc69889674624b4a7a1a6c29a93bc68cdb0b72d2614e74ecd5)
(br 62
(k 8 13 0x13233a2653b09955c929ce22220e18688a7658c7f99210e2044c8a99b12a65a53b67429665aea15e28465a4a30661c12e61b2e2be26cb744433a9d8e8b16ab9922225a9d6065aee5ac32ca3674624cea0e312a485d8ce89db125b85baf62769aa2217f2a6c48cc94944454c4d43ad8b0c35dd112261b12f6839894ed9d7440a3524ff13b0ce94657ca98d8b121b6bf9d683b526e817f5ccc91967584fd73196674ff0b195314644a761731febf94f0a34ecc495337452460c60c9f13b1d6cd90b324674c50c513b2ec690778eb3243747599631cb16f4e90222c4b9a2aebca9e2ae6249e86e8f76753b08918a8985b8e70bc888aee2f2b89692bd4f11130c16ee683dcb71d2bc8c49772d63159d21616b48c619de9db7a1662766e8c36a4d5)
(k 9 14 0x6250739c3b51111107397a92a9e0bd55c6e85f4e701c4bd30cdb0e7314374ed41c375114ec39c39d250c7444ff0a795e1ba3145c4793127f86297b1fec48cfafa1fecd96b10b1ba315830ff06298e998a096634d772bc3fd6306e9a61ba57a76d89d224a26a658dd1071252f56905e996588bd9d21892d29298a1232f4618629351b15f46c4dd17b3b5070a999d2f525222549d60c30c295e315b153c30d3b3542a641cbd153196748a99073743a454d073141ce18a759963b4264dd0db494314ce9d2bf8a993b3541a61666d97a3b43a4c51aa5186197509d996b595f36c624dd13b5f43742f4eb4d43acc50c33b46aa0e1ce17336c23c629ce5e8d549432c628af8dd13f314ff0e71feb1824d7f53c5cc659d615e2ed3b3a44903689da0e20e7398a1d2658ed061a0e276749ba49418a8993b3547917729e20e898758618d9ac62e26751339cb9865a92bf83ad9d0c5524a302dd6b3a4675074ec5cc34c648d54ec41cbf9cea987680baaf97741c674bb9d2192929d633a3143bc74ad69d86299d44d990ed0624bb41c74a7624aa781466aa763a43a54f2bc2dcbb85257532c4ecc495f0cb5dca98c541c32c73a4a7582f4db1ba32c296738cea821769d9d216e314d544c49155a9)))))
(br 84
(br 131
(k 9 14 0x8d045933344e71922f46983b5533143b4db08d0fa5e4648a0b16314ef068a221a2504e719236c3b4bd18a0bfa7a888166c1a7e504e71ee5c8dd04f57739caf58c27c5795306489b664db0624a097a6d8c93dc4daa6cc98a18a618b18b498a6586296a19f674b69a22bc0f6c493f15e5c9ce10a32c1f43156d26cdd17d2f2186136664bdb3ab68c284c98a488ce83891127a54cdb192c08b93b53b04783159919c2a6628f258c5c9b62c667867823cd32f21a6b188b15e5e80ce6d9351f44ec5dd495e45e4a48cf33a5fcb33445a4665532ee2a69a941314e709db7a2ae33a9d8ab93b312c5ada6ea2619626e4fca089b26a6d81bd3b13217454d350d089b1753f39c55cb18b19ee9d95f32ca113630e2a8c1a7e0fab184fc9b314db09b141314315531495e4d32f42824eccb0891ee0ba629b618a699721324d458c61d6d36c10a6346756d36d3f3b40adb063e93e09a95e3e98626aa9834c7baa61532f47687d27c314c35b4c90af1630a33dccb030c5bade16e7b95b2f4d31dabb8b994909aaa65249fb3a10a2ae52458ca98d2c48c5977276276c185dd3554d9d6f427e4ecc51572763129f9496756d374eb)
(k 9 16 0x48c69a761ce618cf1ba0bb36c69a2617e36c33ced1791773b4479a617e1f4c915f17774c1c48126e6e9d617a18936c6885e9a62e87390a5c83156d0f72da186b187faee44d490dd2b66146256d0dd5dd3b13b1230fa2f22bc5e43e9d69d875986de85dcbf891b1232ebcb7aa78b48de9d65dc6ea262264ec276cd95f2e2758af93b39c6845b9355dc57c33d9b2f2c4862986b6aae2761860fa33a679d61862f27585e4eb3dcbd13b2261ee7596a19e19b15e679991a675969315576041ee9d85e43acd3624428af0eb3dd572e4cb09f97a17aa781f4cb0cb1927f8458244b6b3a7f97a0678fa5e8aba9e579c614f55cb902bd8b53cef0ab8855b432ed8aca1222fa1f4db18728d65157675bd1962a6b682bccb5dcc50214c91962847d2d423c659720cbb7ac487443e9bd6246256d674594ce8bbaaebc81eea58fa31452d9d19d18a9fb625e9d612e18762c3fc8f33a5e4e31a63bc62433c6d8fa196c183eb3a19e1ee6d9422c638c65aee0f752d793ac1fe19b4fcdb3065dc659d662b029282a861865cff30e718bf8ce8ceb0e26acc96e0af30c6f56565c664c5aae758fa27627a32eb194f19d1865dcef1f433a71ada0cf166b183e8b1ab64fc26cb33fc6bd4f39c4ec3fd8b29e19e48d6d04b8fa27e4f4b69ceb182e83e95b39cb32e4d10524cb1f4598c58b309eac65c9ce5a83166799d1f427e679420aa30e30c8b0ab8cf1f4af2ee2ee31d6338c22ccb0b71c62e4d31631533ac284c336c1d6a486d8a79c65786da7e1495b421caba762e4d33bcbd1771b63441a14f467ac630219e9fb0a5c8b6a9e3021cec2839cbbb166789fb3a19eb68a98b8ada33ac097734ceb0c58d33ac4ed810eb0ccaae919875b4a7869aee1ce2dc8fac62ccc33b511))
(br 72
(br 116
(k 9 16 0x8b2bcff10a0399665b86048591aab9a60b73ac1fec4ac644c7d09f1361d6214ef0eb2dc21a2dd632342ea7e15f27654c8d3ac1564296613b1ce9fa9e698ed17b0c0a7a55c2e91a3b43b49f33cb9039c175812dc5242dd3f2c44d8fa1662c47785ad0d26c8531c03f8a2c48fa1743ac8d1da50855d3b2d62dc5c84eced2cc1ce24c4516244859a0e27e2dc8382e8ed2cc2cd5f14f1666998e3667582b2598b5a7e3acd338c34c2dc7f2fcb50a499e5fc4ec1f4eb0b33fd9d09db3a33a6987f9d64686d1a93b22fa604b58da6743fc8d1a46f46045f47f96b2fe2bc691b42cc3acb18d35ec4fc75a9e0eb53ca30d3177276578579fe4f88396a26b920ff1d631c5b8db1443ac578da1a626c5acaf2ae2dc3ac8b33c3acc48af0bb4fc3ad5725c4943fd8917f2349d8928da59b661460a34ed0716327e4b8cf14b0ff4fc5853b2cced31441c27e698cf18e36c2e4b758c2e5770bfb6615ebb836c88b125842e5a14fd4f0bb0d3224c28558bb14634c6da7e9d86cda11b3734342d9b0a32e684c2b7a352342c2aea0fad2855b321762dd9d564d5)
(br 118
(k 7 11 0x13f27a6989b30c4d9d6ce9a14f4a7ada5e8c285dcd32f53b0cf1865083026d8b3b429e89e99e16e1de638469c627e67b0a5c8664b52da1a15b4bd0d11b634c6796eab82ee9d9a633d6b0ef1875b4698698bf98a13f25c34cb319e6896eb0837acc9612fe758478bd0b7284284bb1831612ecc536c264b50a11632d458cb933c16d47cb918a638618ce84edbd5b4bb34507)
(k 9 16 0x1feb28678c355c186316c08c7494444bb0ac96d67442d8b08529659859ca7ada11eafa225acaf057a4a2da5daae29e1728895734c166699465e8ac8acaee21633c4fd5f1132c6564b517621a44ca79a61a6558b4b0eb284685c9a688819e69a262f62969184fc69aee2ee8594b5643a29fada57b3a6a8858c70af2cc69860ca789fac6b08b09665b8b187f94f494b5042cb72bd5705b88513b4d4af13b2d50713f13323caf1862166389a99e34c52cb30b71fe9fa4a1130b52ccd105995e618db13b2ec136618b395e2265985797269a0e5e853c8f27e1630af25d612dc27e5baae05a932a095327e33a5845a8bb4ed0731434c57cb72ae18aa58578d32d26145b45b8d34fd4f0b50b534434c34cbd2e42bc8398ab185d85bac21a6aba7627e2ea55cd30b76744fc9da16ac9aa738ab888888b3a55c316d288741cbd23e28447cb90cea826a89195731420e578838c7068a0e33a38d252222ca48c41c6d8fa2ae71b1647caf10719d10730aba888ad62de9289faae4791f34cbd09e9a652c9b88f9722ee0bd063b7a3eb3a9f828d774dc6142e65fcc1b3a3ea9617f48cbb89747caf355590688c51112ca342ab9aa07d354a12bc3543146ab1669a9e0c1a7e6d830cc50ab1772d2618bb9611775ac83a466a95e13510a2d647cd50d558441d572bcd108f0cb97723c29d6b3543555734d3b3bc33c6747d16d28428cd31661420fa6d8ab9a65b86d9af1571b62dd8b19e32e2ee678e30db61d9d0db2cc2cc5b95734d1118733a2be0fe3789b2846982240fa42aca6d966838618c489d9327389199e30e2fe9f8af5842f4a984fd7f15323ce71832dc55cbb85dd9d2ca5199e9285e8b99ce30e4fc4c81244cb3ab29b618336c6756524c1bd11c4c9ce1cebd8db6843069f85959d3066253b2dd07314eb)))
(br 92
(k 8 13 0xeb0993a439c748ed57c1ce9f94f0e71d29d88134c19655c739326282465ac8891a6a8469c60ba23435483abe08d41cd309d9a69f82e88d614e926a0c70e72cce9185584c513f17541c51957222768f219626c8384d9d235426c1266389f3a46aaf60344cb39c9b62438c564e71d613431ce934c39c76a6a308618b323c4fc992ae7383ad7d26a8384f9921d667853d250af584ab96b192698f71c62224d4629da0b327e738de89f5ec58c69b121a6af85acd32346f411ade96627cc50d30b22ee2964fd5f0e74ec7905d285853a581)
(k 9 15 0x9d862b0e839611613b46a89d8c53a429e73a4a15339c4fd4f0659d29da4a354524e31133a49f874a76d9827e74a9eb88594e9086a96192928bb9d2d99d60c541c44ce93b5b10524ed41c44ce92ea35432e4d4eb1ce928b5a76cc8354e70ad9262dce91611c66186a8e92c29d8628e93b47901367f9530ff44cc70ff13b56c4b99606d1669d9a67487f99e3dc24a444790c50cb2343fc56d1315e3c87f9667485987698a4c85b935284e71130af3a43a4ff14f494e360418539d751853ac15e1ce57ceb27ecb98d0eb66cccaae0b716b26cc70ff07131c0e263b02c285b8bd10d27a55860471112c299608689f2bd3f166698bb9532e2759d20c696e34d0d34a66430c5acaf14b5d45acab17f725850af18655d3d3542ee658af86196e73815e74a7a614d31da19e26c62ccb96e27a698e4b0a664eb4445e465ce4b0a1bd3a58101e57730a73b521ce18b38c74a1634c9ab3232e5dc4d8ab9814d44d4d33ad255642825b85e8892b66585dccb27e7f848ccb0cb3a4ab9c61fe32cc50e927617638c888cb3fcc905e99655c5199e34432c5642d68994f2b2b29c66a832c4ecd119e578ff3dc18a83865ac2354ab84ccaf1c616e9f95b53c10b354749112bd590889a2166628ad8b332c9f9fe2b619e658508c5135345072c209731ce90ad9632ee5b9aa89832c8397a619ce030283a6a598e90ff2a60b341d5f26c5944f8459622ca3fc55d5f26cb732415e5b91127a5b85b8e216e468aba6a57c8b10226a598725771793dc2ddbd05b98958cbaab61ee2eaad839d5b58d812f4cb0af96e196284ad97a678619531251625848b0dea4a584810b73a4c53ac7d)))))
(br 90
(br 186
(k 9 18 0x86a6221629612552d35292be8858910ad2e5ad05c95ac689789a996262aba1a15a262af84353134cd514b28234c5282bcd356432c69a622c61315258142c1794c46199652460492ab254c495574d4bd38c1861532f430a30adea6a26d4b49452c6195b5e55963ca495f2b655cc0953065936a5858d492a69a8ad9330d56155944c136ad9410d14fcff04095926a604ad13a1774d50d2e4122296c298d1572963085082a9221c5812f43023466aa7e52c4d5b12f2868604cb292bea627385f41a648a262e454cb1a6a2be2c615aab8ababe9a82be65897b46a5afa34d31181058cbd32c56a625b9ce7c8a082bd0d17a31a4356b18d17a998a58b95e5590c28f9292568da8e494b302c297a2d62bea5afa9887187398e03fabe91824c9b2b2738ab32c2d618ebb8cb9cea48b5a825b85aca095a69a2619218e2d6a09360c70c72f53f2825b84d8c6a82659fe748634325252741366485f4c92dc9a8fa0fa14b2920cb63cafa8230e9a8fa248a52b208952d310e30e3494679222b22c6988524b71f452d252be2f29a838898922c2b025e827ed196e5e428c6455726e4fca5a4a15f0988b968d572b29a95b32c2dd87434eb09fac214a27e5055f05bad65e559136da9350488eb6d4d30a490d2665e5591722b29a95a0c344418e7f8d33a4302b08d3067aa69a888ab24882dccf15f16e6394a1ce1425cc4bc749ceaf84da224d4b9614ed)
(br 116
(k 8 13 0x5c8a51feaf852a1617a5b84d826d652dc4c44d95f5f4eb0b19d655cbd90b4f42ae296b18be9492b492898b0a0b1b0ab09da738b09573acc517e296564b714b59c5f5491254f43fc4d9ce4582354b1f25248693d2bc3469eb3229e58415f2f54b5945953b2b217a16ed1a7a27aa4ac629617a4c4bd58ccc8af594928294bd2e252453cf95f486822da33322bd3d55ccb0ff0ed06d5f4c50a498a98858d310b1a26a487fa7a20e578578ff4fcb711325c5fcb3246a593326230aa98c28af0bd2fa98a922c65fcc4a7a266266b596316648d3f26cc705ad4f0af5653f0ed2d632e39d592ae2c2bea762d65f5490eb2b29e8634beac24344953d13f5c47c972048d4f5c58d2fa2ae6253d4c4d3)
(k 9 15 0x914ec4d9a614926a6798619e5b8b1a0e1135852f13d14b33caca2229214b2f42f5352924349e85493d2fa2629a95a17276aae14b312b2898abe13157d4916329285a5e1352beab8b199619669ac22ae246a78aba7a1a6aca4a7186589e9923b42dcd30ed3144f58710d1da2e22e22f4cb1dac684c463d89366254b76c4bd18ab2818aa79963b4c3afa2ee31265a7aab852d6118755ca48a995f2f4524ed1616340fa152988992f4b083eb1230e62aca1af5ec61d891da9ea5e262312658a48d36c432d7918a3b46145257d1ed5945256113f3b45ec5b8c1a6a9e99283869869b0a15734d3d0b1a9e584ab94b15b2c661ca59530b955c54cb34f4c907d1574c4bc97a888284c499e4d433d5913d2ca5644d49932c55ca79a60da434c5494eb0b18c2a2263858cc74bcab857cab95a2268391133c2b427e75a226982dc9e94919e978b19631f4679772b626a98aae14955c9eb122624c99614932c4c4d327a2ae9aa0e13d091132a5ab253d252f40ad32d4917d59455cb726a26a2c634d7d1632dd613e41574c44454f2962456524a25ea4827eb0b0a868dea6a058c69a7e52c911850674fcb9584ab9da2ca52433d5716e29653ca499641c53c9a93144492858cf95857d314e7)))
(br 180
(br 78
(k 9 15 0x2ae1852453b15e0a597262c2faaba9e2829d9592f4db0b73244ec0d26a89114a6d841c9e90a5c9f224a4cc266648c54c44f41769e94b564c32ee18655c5acab9a69d834d572224954f07d12214b49431a57a6653d590c28acade618914ec30ad689d93313352c30aa5986ce8c3a7a989aa778698839570cb282ce8ce8ce9969298a2c42be98a0e1a658cb750455ca70ab996a78434cb16656525107107159444ba95732c20e55ca91a6929860cb55c5052f24a62866ca9a4a30c56430d3144430cbc93141c58c4287b10728c57cb7504db2f422261857d1153c9e8ab89eb7a2b255ca98aca96ce8a5afa92865c92a9654d75324eb0979111a4928a7862a0e4bc659252e412529ebe9853145d9222c4ac89294f1410c5153615071572dc2f26594118a978488ff14b53d256f44cc4f4851855d45dca594f1fe9297219638238223c59a9654c99a4a53d592f42cca78aca7612256513354e716b1860b729c6354f13d25e61aae14f55c53d6b32c6c4ac87d266838ac87d15730c989aa14635aa79bd19d564674644a514b4c58d444dd)
(br 136
(k 6 8 0x1de52b1a68837a3ea623457d1531a253d6d04cce71b413158ce753c4ec39d4f5b4c5064a6229e30cef16332c678d31bd4c4b6a9e56cab89899d1316354b38cbd)
(k 9 17 0x6984ecdd29c3756b0c930c1de9d85c93f2da22630c488c69725b53b39cd102e45f9b65e8c91a21894c4262b2b4a6e873a1a17a34c6eafa1894ecbbadaa78344ceb1a31a4699d2f442adabc8de8ceafa19222668ada3e838abcada5acc516318a6e86351352c2f4468d198f31a595792d6988b1834d9d0c3625a34f5571650c491a4358d5043622c6375896f431c7b88d6144c4375575f45f4b58989ba065704988ab9ba1ce8fb12c68cd9b35b54f32c2a6b28c393129c32e52cff3442765e8b698a1ba54c62b0e22616e30e89ada37a58cbc94b3fc5b4214b1a7a5c9a215f44c62842972306b68bd18958d410b198a2f458cb730ce713d17a296504cb0ff2266e856ca59fe5b4375311862486187f8bd2c6a085ea7e27a648dd2a63883744fca99a2c3868b622626356b2f2429c6061b3a5e85f4c36c40d29ceb6a8262861b0e09b1531412f59d5b4468a9b1a0b18cf22cbd16d324855e4eb4bc4ec61858cbd5049e82a655c32cdeb12b681756d674c531a4f41636254113b56c29c4f4c355c36d532f414127e378a093f36c234b75b4be9a2738c4862855cc327e1a6a097a988ab857cc336c648ab9a29d8b699d56c069b1261adaa99de0bd1874f4a99860cb4ec714c55e41315b58918a4f4c686d8c52b6cea8227a649d62262264cd6d16d3acdd41c58ca58b285eafa634b6a9e1962be4fc32d413fc2ae468c92da4354f042abe2ee9f83dca508514ab68911771232da5ac852bd4f1630da6197a16610a5e972718594bd0af18abe8a094f2a6b69de0ceada196868c91541f43143159d5b430d0d6f437260457ada5c8a793d33a428868594c7aae52ca78db2bc282658a71c654c2daab99e4582dd4134c2ee504a58cb43463ca5af21e83498a5e98d3ad25)))
(k 0 0 0x0))))))))
(br 123
(br 156
(br 154
(k 9 16 0x46a9e9d8c5aae58454d7909316ea7a1a1635e48d0cb574eb055ca19a6574bca7677855ca29a663819b3fd252745145f4aea76368b18c3a7686827d3b2b2514ad0c68bea1a3d8196604a513abe9f254d4f36c564564ad11a7389283024a8ad53d7d2d6574cf05e4c4b0a54cdb17d32c678564e30a792366c59ca79572c6739b633caf1850c11632cce719e29e48cbb9c67f8518c10e72a66d853c609772442d648a4669a7614358c5e45e57754c0c2b02a9af25856f02cd6f0c118e33d772c692ab22fa1774944cd7d6445dd8b2c2ab84358f34a3165bd7d086b1e60d631635e4694bb8d2b0ab0a9e758678738cb1a69d86d9fe3125f432c678fa2eed49d62ee33a7346758d352cd9a55655d2f46a4264a583acb5aae14616f21ca9182a78a7853ca91f5636f57d00fa5195762ccb9611a959d3b0b7a7659cbf9771feceaba30e29630eab94f5f44e94a176264638ae97a2b453cb595d1332fece93a1772ba2759d18534a528ad09d1a45acae9423c862c599675742bca130559057857b0eb38bf8c5aee59d5d514dd03689d5642ae5bd9d16b69409d5656329e2cea5b0a09d565913122a6565812f4f5)
(br 161
(br 102
(k 8 13 0x4ec4ecb1afa2d25dc0eb5f53b53ca28bbaea538246c6a76177635732fab5853c7f9635f4ba855d7d5dcac96b4cc53d4107358d2ea6c429da90c16656b116b2850462d9b2d660c2aee08f18e0bba5059d0e09d521aceb42bb96317734258d755a42feba9832de19924419eb79d62deb495762c31a5a56f4ec316b797f58c3ae5a4b717ad497518d6c45d5ad1c16742359948c58c5a4eb3fc6656b5dd651750abacacc8c585a59f1de33d772ce2ee2ee678b71b6bf8cd8665c15dc9f0bd5959d56525)
(k 9 19 0x6b4b297512a2ea5495a1a6468c4a7a5c8494b90d697253cad33c3fc52ca905956f1bc53cb72a629653cff3ac3d4429de27454cb58a98bba465ad6f16b58cac8ce8f51252ae779874ec9f85ac9d96ea79a60ff32c32d4f39c53c2bcb497d0eb1fe58d751755641feb29632f219b595772b24287f963052d752ca5f4eb5dca91771b3336b28baab21d6be8758c8997336ac94f39c6d4942ea635a114aa087aad6678cf8aba7624a4cd5913b58c0a759cb7ad27f892a7e2f22ca9d85d525266ac8ff092963276266ac9d624a7f8d2bf96517f58c41d8d33e2f25955730e4fcb90ff0fe25c3fc7594e5290a24a0692bd3b1653fc52c9e84caca0b1b5a92aea2d2c39ea1653369285d4be98d5fda3266ac83d579282494a51b41253d45cb163fc5bcc3a7630e39ca096558c529522c62c6c396b2664883ad8d2d2694624494e70e712a759875f54f36cbd0679ce17a17a73899a1a2342de1ce0a51bd4b5dc5dd6305097aaca4a24aa799e758a284eaf21874ec7f9632b25e90d0cf96f4ecfb07f93f594b38bc97d55c2ae3685fd6917d55ccf97aac89dac69285c85a5653fca293b5ac5653312519b10d17a348f91cebea9e6d85bd572f25acb39870beade7582f4eb5dc3ad6317717d1a92553b53c5dcb193b10d53cb90bd29eac8aba8a6998214133cb296b0cca7a16b4357534a635590b48b4ab221a5cb1aa78ab9772b25a42d2c6a4a0bd2bc48cb4adeb2a762c617f2ae9193f2eeb293d2b227a6b56916b5d4f528a6a85058d0bb8ff29ec694a0bd13b5ad8d3326942fe7db3aac89d899ab23fca7819ea795216b2ec6d17a274c38e6959305bd5f45ac5ac634bd5643eaca2ca7a89996f514dd))
(br 119
(k 9 14 0x5e4ae9b619624c3025e9b6a99d60cb54c3acd35dc55cb48605531775d430aa9ad25e854cbd594f50a997a2a62c255d7936c36d5d4ec27654c2f577172aeab21a6276ae8ae8c59b6a9827d594cccd0c114f0bd55d8f366316b980dac797a7a8564d314f2b224d8f334302b98f506697f63d590b29ea304674cd0cf15e334181316b297a75b1eab855cc7b16a79b61c62b21c62ae519ea6a8518b99ea6785d8ae96e66aee0cd19e35433462cd3305590ab97a2ca669ea1421a666a9eb586696b1aa316a78be85ba9e30217ebb97d2f2ab8c59795ace306a8c599aae9595cc5bc5a4478b49820cd5a56b62c7d8abaf269a7692817ac58c0af2a58c5aca16f2fe5eaa65741a6ae8c109297f52ca998b136584bd2e6ae84dad66685fccd2bc62c1f5872d65e4b95dc62cc48b7aca61c17ab4aee2d2bc8316b597a18b61ca707597a62cbbaf2a99ea05accd62d5d18b0e316e2fc5e8b904daf262cd51a6aeaee0bc9aa3355d5bd3b0c294267cc68634bd62c5ac608608518f533d6f2ee2ee5bc5098b354332b28408bb96f2f59d3352519d0b9942bb89f8c6ade34abbb1619a77431ae8b66bfaba276304fb56523)
(br 105
(br 122
(k 8 16 0x1570c5aca27a1574958b5a454d7505eaa6c296b1452ca67454d8527a282514b299abb91e27648c6e9770dcaea62499b7252cb592362c372b1b0a30a9d8a0aee47ace0c596359c2f45949555d252ee2ce5dd4133c2ce2d25dd5763c9f052cbd63cc096b2ee594c29752b25053f0519452642d2c78c5aae4ecaca4a17aa08c5ad617a6b419ac38a959415292b3a2a6c29457056f02e49d177157274bd63c2ae5e85d48f2a56f1772de514ab8cf2b5790b397a6b54f)
(k 9 15 0x2c29f860aba2ba2aec78ab8c6ad69f8d21855acbc97d2d2a78a78478a79612c686982c086e93f29eac862d250aca4a53c6b4c6ace6a8b5925304564fb13f1591b3161695853547c829ed296b584c143491073a7e21aab88688515a6782d6869aac78b989faca12a2a43050d19eabac60a921a2fc67ac62c69fb020b356467839cabac686aee21a59c31aa995963c152c790d17d48d570abb1a30aae8c2a1a9fa760468e7605850bba765a45a55743454982c697d0434c14ec304bb8cf55c4eabaa78504b599e19e59d5916316355c2c2b18b192222d6763c59c5f95919ebb8b190d18f62cb397718b5ad3f1230c591e2b286a7e18b4fcbb9232fd3b18b12e316679691330cf36cbea1aa797a5c8bb84a97237545027e19eb79772153d0bcb1e2ae42842ade10a2dd774342c6c28c2aba31e2cab7b162464cd770548a292a4355713b246bbaf246816e9d85b90a31e4ecbe95324d0d53cc102dd410bf4cd77092ac65dcc58ceaba9f8ae89193f15d33cc78d6435571232b224465ade19b31e9f9772cc09f63c302c797eab8c7848c852fd7704a8cb1a4c0adebc816ec5855c9b36d0d53cbd05f46963cac82157315d5dc132aeab29f8ae9852fa5654f17d1b62fa594aeb52564c29235bc5bd45374eb1250c5a4aab8ab82d2acace33a2cac5aae928ab847ace62d3363c5cc675812ce1254ec5a4abb1ec597715d31a2c6928ab94eb5a7e30e24a16f31eb2b16b4863cb2aaec08a0aee18b595591332eea2b8217a316b59872fa2fac78abaee1415acb79770b598f282c6a4a515c153c2d627c9f94e0cf5f463569302a78a98cf0d0a7614eab9734355d0c0a9e31ea98a7aee27d3309dabaa08b785cd5d2ea5650d33a2b20ad1a58f0933cc594aca462ca9d8ab94f5ad8b16b27619eac96359d2565ccd))
(br 91
(k 9 16 0x145145276ae8374c7aeeac8c59871615e56316b0d562c19d0fa6e83e9aaae9795dcc381ba75ababf8bc98d1876746755d55d230beaae2ae3fd5d09f9575ac5dc4fcd55753b1411ce1692442a88538c678c1161374050972b5b0a584d51831aa3045dc73972aea9e8686b5250b5a76604c585e93b5e4b1aae0c117a7589db169f96b0ff59cc397f0bd30eb19572e417f374ff0cb4ec5c89d9aa3eaba1ad5d4ab9ea31e0bd5f5252f25a4305a51831bd13ab48c5ac614ad2b0a2f25bcb3838d6b346be892ad2c68558d530e172608b497aaea9ec48cd1630679772f456458d5d14e2cc9999a17a2ee6698eb9833499ab217aae94f0f932c971f61593352304cccb2f4609ce0eb13f14a48cc72f418e5e97271834aa7afa0a519aa7ad23522ad7331655ccd18b2ee60ceb29e2ae3ac518bbb4a9daba59459d631651f2575450bb8ae9ce86965564564b2a466e831abca9e0912bc634cd1ea266bbad2246b285a4bd2ae664122c2a1a2d6ba9a50b5a46c68c1266ac8d289f8b94ec5cd7719a2d2acaba27a29e15638cbaace5e4bd2ba19a48cc71f2b194535597)
(k 9 21 0x4ec9197d1eabc93355c55d6b10d2c63d56919d2f2b285dcb1b523fc4fcaba7619d35258cdb2f42f4b10ff2d6316ab891ac627e58cbb9574ecdd18717955cd508508d0852ae4ecdb30455c429aa5caba17a1775a4b29573d458c6e8c12ca55ceb1fea5872d7d2ae0cf55d7907c8eb19637473afa614bcac60d562c39c2fa614c136c6e8d5435690dd1aa09937460b521963e86a8bb982508608d52c4304b918b2f55d53c3fc7a8b90ab8aba762f2575531fe4bca799675863d2519d3325a4d0aba29e33abb963055ad261d5d3027187594b0e353d7d0b194152d7512533a33a71892b16b299a17231ce70246ab97718b2e6b2a4a31eb18fb2a62ca2e6bb953574eb1251531cec6873afa5754f33c29eb5963060a9e31a668ff2c6b48b58fb5941fe3e88687fb3a66aba30a7a9ba0db3d458c508b912e7f94e1fe478d220e5682248f2e454c4958105d2e4a114a282489b61362e4839560a528cbf1632ca55ca79ea20e1fe508ab1073acc70ae94f18f24d3b1b331ea992f1fe1426d8ab32c54ca79ce1562a653d0d38cbd02b4b958cc094f27613710d2e55d15d29c54caba662ba7d87f8f32a6a79d639cc117d31a30afc89d8fb2d630aa082ae4dc4fb165dceb2c62fe674ff5740a37357d2ba6154f6f433aae94f15d1f452ba23d4dd624a9))))))
(br 162
(br 131
(br 105
(br 181
(k 8 14 0x29216e21cbb12a5d8dd1a22d466c33cbb2b4f513613f36c6786d8cf59cb908f1562dcb79671963986a8399220dd3d49d1a22d432c4e97227e5bcc10d508f2ac2d4cf0f52dc498cb0f5264bb69433c3448d1675042dd1d0f53d44a9aa3445a8c5982d286793d34a4885a8bb23c5d8ef17e6a8ad04c8f9694c119e4d8d298d2ca1a25956d165254b90d2a925e4254f55bc850b90d797259cc5aca09d182ce8abb162cc9b57416d27a4d86795a23a4a9823d4254e693d1712b4b695d2e58103d48f0fe558871661aa16650c4fcc0b160d22148f36c2ac8d29c1f25396e1f22acb29530b911e7984291a31621c4d8f31566a9160ab15a204f316e1567a96a0812b423c62c8b2ac2cc9b33c36c2145b94e16e5688d344cd)
(k 9 16 0x15716f63cbc96a2cea085aaba0d9aca564aea7e62cc382e58104eb166cccd59c61d712da594ac90a2ce594c5aba2ce254274f96045757d0d116a66aae0b53342c45a9d60eb10e3444a96e55c9a97d6fd6f0bcaae5ccb396f0ad26610e6899ac79e630e1725385e42c6c3aca4cb1e05a49163ccd3445955d16f31e58d4108faca264b78b99570996755d16f5e459d410214b308529c5699a68b366d8679692f2558be96a19ea08d15bc1ea5a85a96714e5597616a265810ab0ab3555d0ac8812accd1332861652ac4d55d6c4ab97521c61c2044a840846b62254f52d41ea5a8c0b0e4c8214bf4cc2eab7a821ea102669a21d63355d2dc564ab83057d12ab785c8b3902ae8b38f960473440840a666682b44799a689e6bb8c58aeb2e59c4d57730e63c36cb186d90e1b6759771791a2ac82c4eb2c612a6fd771a2c7ade12a5745a88e8b52741268e9623d4244ad0b698215d16a4eb622e2569752e5811990568ab61cdb0cea66ac82b4539b61b6438b1344cd54c59c5b425cc08c1674204674cb0b7156b999a998b50cd16732c2d25b8b53d4d116d3021a2304305816757917104e9f2c08275810f507a9a2ce99ab486597318b59d6f065ade23ac086599aa9b622f26055d1810f91a522c5a86749d15ac0af2344344cd0be9822d55d55d47))
(br 106
(k 9 17 0x1632665ac51c999562665ac6357909d33428e578b9574f30af0cf0af3042bccd3cc2ba608910852ac2acaf163334bf08b0ae9165784599a65ada0935cc6742bc935ac24d6316b5ecbb16b0c107d244998b5976498334910cd3044b860aba7986695928e15925c61ccd14919ab59e62ec5645fd330f35ad5d5ec5ac5ac9d98f5b42e4db58c9b05b53f5ac62d4706390a2d44e8458a733451d6f0731bc5f8c5ae22f2a48af22c15e13a66ad67c8b296f254ab0d11065bc1a2d28e62d6669b63325a4122345652b2d28bcaf65d86bcb399d5acbd96d0b54ed5d5cc1f2658d296d504ae83e4cb5ac4a8468b51822442456d3445bc28241b1e6dac617e0c75dc9f8578c712abf956196a3819a57956c7a665b82e55318225c3465ed472ae5bcbb899ad60972144e8cd54ccb066942142578574a1274334ae9b61f21b619666ad22b250850abace85bb1609d08d10e57996bcae613f2140fa42842af2b995317728232eb588b5bc4b8a999d07d1422e573574ab3bc2e661c9304596f2bc4dad61332bd5909529c2ca5b85258719930e635730cf59d6b0b717330e59d6b4ec16a19e2e6b59a25d4b75dc2eebcab25d8122b596e169334a70688952143c97225c2644b9821735acbb36d43)
(br 110
(k 9 19 0x852bc9919d294214ad08515a668758af30461caea3e0eb2645289d0792ba274cb1a216d214ae99e16b1245b485362668bd8931735acbb0bd94757468982468ac85b49933a3448516b1f56526428cd12f6266bbab22d6b2b4a5b4850ac90a5acb6892cc847cb390a13ad2b620e2b48d28c5ac62cab78b1b222cab88b289d59c205690cc9712142ca4cb4ab58a48d15b4611770579e624c5d9870db9962ed735ac5aca70cb4cc790c599d09f1a25790a081362bb8af2755d05fcd136261c4583e8b69e6b58a70d8aee9990a09d14eb5933133224ae8b108b085196999020a5214469a2ce8538d12665699a2ba2542bd33147344c12dc5acb185ad9d5fc2d25ad9d5ec65cbdaba17626666b1613233a6695d5b4574b598b18b58c998675872ba0a3abace96b4ccb1ada0ce9565ad335ec6b05baba2ba99818e9996eb59424d8564bb9716945d85f56b5bc2bc336ce8992755d0c3aae11a2ae4f97f2eeae8578a15ac4cd672a660a6a0a496b334af05ac993cc4f8a73045bc669b625e61c304579a25d8538448a708922c58899902668cc8491632ca519692d6688538d1304b7085043ad65d8cd33d43)
(k 9 14 0x11f1652b25ac850a55bc21c9719e29c2344b9872de694ae8674852925944fcb791f16f16d43334b70d294a14a0e62e45991a6085bcc78b32144b810aab982d29220b296e4b84896b2cc2dcad13e08555c9d8cb294cd5b419d634be8b7ada16f304336ac9225694a5753502ca429165c85ccb12a6a095d18215a2e63e8a994615ac689d9475b4ae8468ad24433a5b49102456d2147d05b922569761472bc2dcbb08d32cc13444bd4325e4ec5cc9f34419e2dd735ac5ad5d0d12d665851cb74cc295530b726ccd3bc2e65a8468a53041532148d0b9aa65a49d19d5b4609622862dc1e6bd8b98bd9e658cb70f316eb6aba2ea14aa184589f1025b96a2da28e5ccc796e29279851cc793e28e468a554d33334eb07d09d136284ab1761f25b8a16742e454cef19d2dd5d1495d4cd0f32c613561d53304a081f4b690a2e616b2cc2d6b698754c7f04fb0ea189b0b328620cb7334a70f913a35a2da7c9225742865ad3d0cda6a04d3e4a50dab689a93a09f2a6b689d574c126433454c33661ccd26c5b9355acbc8992b4132488a52ba0a50912e4851f42ca778b705bada4895a0da2b42b4a530420c0fe2dada1222145b94e2ca3bc4195a0cfa862867789d96e2d93e286106b69632a652854d43056aa6778c794727658cb725ccd344db))))
(br 143
(br 161
(k 8 13 0x5dcd51960669e6ab8bb873966b196961c16a6a86496611a12abb84e8ad29c5bcb53042da648c15a5790609aa324304304d539c6582bcc137422ccd16d2f22a634d6f0dd52c54ccd36d4f18d15a1772b4b50ff3740b5166bb93f2b4594dd06eafa362b29533344904497530ecead21263fc5b8a50b315e6e8f193b2b436d752b234828869214448798db1d41a4a516e2d24699a12e17210e5699627c294af0731a65b8bb19d26c3fc0e6334ff5945b9592cdaf3041752b4594ac99a608c18bf839b065d5b33421b6cd85bab29f97d02b45b2dc634568cd30e598469a60ad2e57d18d2fa518ba8ad11a54cbb5dc33428c2dc2dcc13346848d67569244d1)
(k 9 15 0x6d859cc10a995abb9a20811a26d99a182b685ed3109899a7a85b9312b45dca48d16742eed19411a29f8bbada2da608b295909f8609366db062dacd86db1e5dc2ba3444aac663c2bab98694d158d7704da7e65c345630d7b3a9f96357479344912ee3046eacad283c8c11225cd6d60cb707d9412ee77aa6bf9aa1a20ef5e53114a17e34c2c65ccd50d137453cae8d10cd4c4344dd1826996ebb99b1310d329e3459b0d14fcdb55c5bc574dd061cdd59c304304dd5bd1915d26c2ba67cdd0cd18226c489b63556d1671ba2ce689534d41bf574a09ba33426cd55ec059d192b5b71355bcd11795b46a86899aba8574569a22ce6e83044a8b4965374b7694464d316f2ea575356c42ba6a8ae9a24c44fc5a9771a26686d8cd29408eb024a9a630e6d8d11af5743446d895694344cd30432434460b4a61c34a6896d3345dc66aba6eaae0b6982182ae9b60aba6a5e4ae84c89b254c134c4ecb38c11351a6b783c83c9321922bc850db0ff2ccc15746644ea826e85bd87199122304a71995041824daba6a85a46e9161752054133426c3084685993f2b4911c92945dc6999a31656419abfaba33661d670cd5d411ad7af260834cc108d464464915a4d1674f30668cc90a6e83ecdd30408515a5d8409961a13ecc1374688304952da6a91a0ab9634c4bb9aa3449b16311219d25531095304638d10664852f615e2ec609f6b29572c6042b4a308cd1825a54f17d2ca5a4609a26e853cb19ba304b48638d15cc214b339cb70aba622e6bb9693bd2f))
(br 140
(br 161
(k 8 17 0x172698649961a52de3e84b95e688bb2445285d4d12e434c9d09f3257d05a4d119ece91a1ce32c0af1ce3992a12a60cb597617755c65adebe82d6ce9961ce68965234c116f1a22c4468304d167432c9d6340cb25c488a5966bb84f9a63245f4598d330416ab78d119b1a2a58bb33c2c66884fc599a21662bcc16dc5d9ce18253c27d6f16f2ce2caa799e2b29f9b6568608e484c982182b78b5976be826cd10bb5ad6519d0953045d83fc8d3442ca608dab48678b29820b726460b4a17f4cc970d30c161d6f0a995a5d8f20e4ab22b260b3a2d62bd9932263485374524ac8578f55dc5dc7cad630619eb582d6cd8f627cdb2a61a6bb95a0b71f254d752142fe5b8b5ade33654c5cd6b36c344b79773fca79960af196688a7304cd)
(br 121
(k 9 17 0xbc868aceb6834473b422f2678a498b2cebb95a29e1821821a2bb85dd99374855942bc65ade2da5bc5dcb7acac787f8af5cc5bc2da429baa4861ca4965374678b3982ae8d79692ee1a613a5f4b91825b4f96056b0609ba2b4b48c15acc089f19e2cac79261920d1192429baa48af09929e73825c7c9a21723445699e19e64862c853741a26eb823e8b285c8d11f44a96d0cf2b46491e18f15a658e704a9821f22356d15a325810f91a2b2af20d12b4ae8e72da07f982b29ba1921826e95e1bac7860b02b3afe1720f934c7398238c7345699213a22c2ba5f932304a79ba31e2942da528c12142b4b50b6b4a489a22ea3e42e4cf1ba1ba33cc91f40af5744f9822042fa6092a19e2da609f22ba214528a595a68af215e1a27c86899e1a2b78dd0dd5756755c2743ac7d0ac865aba3885acc9362428428a9965324610b115d32c678f26e8524598f2204204611921ba4e8912b4374cc856936332332bb94a0972b47c8468ad2cc529225a4d10f91fe1266886894a2bc29c68aba0e209b1348509b1740c26889f1f252828cd11361dcb391a275790b295d24c4284faae14e7c856852aae6884c8dd15a13e538d139c6b09b15e15a235790dd5ac3fc4d8af5742ce4289b344b33059d)
(k 9 16 0x1f2474468a989a89999a474ae8ad36d810db63c1566988e8852d26daca3321664d8ff04c966578ae9351a2ce826c57acac79ba1f23041b6609421f2a7850ade19a0db91a68af2bb8688cd1ba2c8214f9192344134779821ea5b4b90db5bc5dcb79a647831e3fc853746986d8dd1776756f2cc2b46bccd346166c886896b6746dd6d0b315a2d6ce854cad31abc8bcadab78998a987ca823459d09a9823e468af2bfaea65828c37a5a9a667869a7e13e33c518bb37433c6e8d139c2ba2ba5a862d5d0955e55319a758d10b3aa66e8ae9ce08f54c1d6a993e16a6789318b056b024797939c344cd2ce699821822d67c8758469f2bc8305791793e5470a518216a7c94218257458d4f39c2342ba609421425a99e658d19791a217d3e468859d632e66e81a64a8d163cc139c18d3164c8d129e3448519a172ae8cf6ccd31872f2575730b91ba33c34c6e9460ae946429a21a6668cb68c6943457958c374ae9c6bb82e6499760bf2e66e8c90bf2e668946146b186e8a319e698688579f271ad6033daf17e3588f34c5cc69af215d3445acc395d374699460f95b46e95d38d472dd57)))
(k 9 18 0xc10a0b3a668e70b1860a9e978b4b3a29eab8638ab19a304334b3176b59ba2d2644ce8c7866a8ebf9572d62d65a4c8aea18b63d7117f2d6ac8ab9a55e4ae9aa15a0fb29e979820cf3cc66b3a19a2ba608b89baab8674609ba1ba66ad64680fabf9693549e8184cc87919ab59ba2d6574c1062c853745c8cd18b304f30990851f20856c5495ac594ac99a3245acc10a4ad66ab3a2de1b121565374668c11aab58335655cc3046aad22d661cbc87cb16b1808137565524b8a9e9786583e992334608bcb3a1826d83e99d3542d6ce83c9422fa3e8c1375571c515a0c92f2758cd1713326eaae16630e575573041ba504bc9e63244ccc16740c1375870dd346538375653ec58d4f2f297832466b3aba81a5664b890a6e8c1192166668428cd1923059d5ac5c4608cf1494fc524b88955dc254bc85ac956744bd715a4ae9aabd85cd7714f2f2c78b2858daf0cd3e4cb31e1aa19a6ea921b619a6eae6b584cc7189999a19a6a96f5ad9d075ae62f23356355c3ac5acb30cd5cc738b99aa29e5ace34bc0cd3246a8b59f2ce8ad5d5972dc316668ad18f3545bc6a9ba1f2c08d498b1a553c604930c591e9d98214f3e4608b332cba86a8c11f21ba1824fcd55ac05f932bb96f2142d6bb96f3544cca099a2de609e6ce87c8668c09f217e6e8b22de2fcc598f0bb6bc305810cf0f92fc9f96a35e1bac7b0e5741f27058d53c192678f95e46b09929e2ba6642549e8ad6058b1772e25f54914b3022d466b82182ce87caf247aae69834ab59965d4215570eb05da7e5a4594eb4bc33a428428fa294b4996648ad14f08b19d29d2f1572dc4cc5dca115a6599a1595fcab96b2ea574196114b791225cb886d2ba255690aca9255caea7e2922bab98a795d55c53d8f1795d4cf354ef))))
(br 174
(br 102
(br 146
(k 9 17 0x10e79ae65ad3f30e302a385a4d7b0ea78c08cf59c5a428eab99e16e4ecab86a8cf5ad3f62c66c3561d6c0b0e246ab8509822c5571576742858103ad9d60433ec099955c6590e33add8c08c09d659b36a38c08df8bfb5a2d66a85b8b35dc3ad835cc33a91aae2eeb4a7e2462de59cc1ad224616eb4aee1c55a5731d12d2c386ed6909b1c6cdaae1422eece97330e759634ed6d1591525fc34cb8879aca60cbb8c596ea78b28b2b321b660c594b7604d0834c9d05cca93cca12c6b887f8b75dd3f09f09f6bcc38c096f2ee172b998721c6643365cdb1634c09a127461d634ec6cc2e2c0b361b61fe758798ff1af33a6d99eb296b4dd9714f14b0d89776749d09d53cb1846a6e6a8b30bf93e13e9d8ff19d2da62cbfa8e29653c9d9e62dceb05dd4b6ec51cbf9662469b96938d7b08d0db126d5836d715cc55cb999e3365a460c61cbda460870eb5fd812b235213a5faeecda8e0a15b4bbae62fe19ebba963022ae5dd6909f916b9a7627648cb58c0ab29bb3a0db2465ad8111d51c28ebfab2296bb82857313a9d85d8db13e33d376bc604a38cfa7617a4ccab867867982a393b66c3ac1a6abb364cdd7183157366a38aba76d78ac983057982a38918e35dc594ab99ea58bb899ad62dd731470b748c51d772d6c385cccf13e246578bb4dc2741dd23c692e22b8578b122d6962cef14b18313e39a2fe3aca5969674d4b36ac862cbfa4633d7706a5711a95dd731772e2ce82f5771b62dc336bf842b065dcb4ae2c0891891aeeab84757318d6043526db3631ace871aeeb5a7e2b260c5b8b89b6a78468d897a2fe057af66c57f48c5b85c9660b338d770d333c60b022ee6585fd9d33262d5751d19)
(br 106
(k 8 14 0x11f1a93423e855ccf43429cc110d5a42d23ea461a91f48d0a391a09b1e68393e19e11aa3846a46bbb3a19d51c0b645a461a12f56b091987055942cc8921962c68398e6390e58d6b2fe4cc48d571e4196448b916233a5ead22762d2999824dada39a12373429cdb62c61c7d05cca4a4636d8b5b47349987d6bc36ca9845a761475b4638acad21169da4616918e91aeece86d8538c72d691a3e778584b39571755241622358b7345d4b0a3e3288f9612d61822c55716b08555c8f8ab8c12f4a4b16b68c68608b155c29cabaee0b217a41c895a42f53367459c5d4b599d3429f8999820cf5ac44aee112b4a1a698bb8b98c22c64cc4908b21a5a891826d7f4fcb119e28e60cb597f3240b552499941067a464590d26c2924ed0732c790d995913b62cbbb3a33a32cb98cea7655d6d08943569165067a824ec5b1cd2dac68839732d6998b8aae5c82ce9d94e4cc4cd0d304b7)
(br 131
(k 8 15 0x6744fd8b18b2ea1655641d6a3aeece8c12dc58c6749daeeb080b5b5ed890a6bd772ca5ac67aea0f35dc5dd6b6754914955c66c5d4db17560d3f099952a98d886888b6753b65c26e7581665b9d66843ad9d5242fd3b0bba8e1a92fabba9208b1e62fd9d0bf5853b3757b1530ab62cc38336c090ae28c3ace1a254c55d3b0cdaae9998218b2aea394927609f36d1f5845fc28ebf9696fcd68345a5276bb89d8bbad6c389d88d5cc5ac2fc5fd470bd4cc9b19ecd8b493b266a9b3ab681777946a47d6bcb68b898762c850b684cc9f2fd8b35260830e3e83eaeed78b6b16ba8bb83053b62d611a524609b26e91b5234c5bcd4aa613e2d65ba6615927c918c909b2dc6797e3065dcd197317b18e292bba464cc4cd535d42dc2dd2317333c8b674ef)
(k 9 15 0x17e1b648c2a46488c972758ba31643434d9d0d32fc5c48c99d6bc5b4cea461a65dc6752361c474435775cc851230a4aee51ceb2daba8d093f2d616a3029f89fa3e2bc1d69f97abb8c08d09a55dd57177306a78d99a315762c1d6c3b3a60c5a458b02a38bb83249f09f694bbb561776948e8c95a43acb903fb1a674b14ec68cb585a56d2eeb98bbb063066353b18758d4158416947d3f1375942fcb4a7651c4dd5319b23a5dca9a6617e09f34c4ecef13b5b4d119d23e21a9d8c093b3aca758427613e5d52303ad75674b6aa65382a64f9473ac6da6613326e4f9751b66887595326613b2d6498be93e2d65b9a61a61a6998b736d0d55cc105bb3a0b7276d785ba1a16ece9d633a6d86d8b996e6e8a98db30416d504b70eb2967f8609b633a336b6a8e0ef5fcb6aa6ba80d32f4895dc5fcb69190ab16e4282ac852342ad533741415fd9d5a436ca9982b5822477aee1837645b859912304eb1af0b15dcdd077172d0869919156694b68695416746748690e28e34aa0966b4ac26582ee54b3a524524ce8ec8345776a48eafe2fea7899b164285cac21a2608bf9af15720c2ee9f8eb1775049dae612e20cc113b61c504999561334346888f8d098d30286b62276304bbb3a296296ce93f5d45d5492a59710d2922ae3627644dafe4286e861374b33acbb83c8b126db11a12e6c08a92d2ce8d488fa9219e5cd9d5d433a9998216626c5a8c1172b0af619b604524504d295212361d81332ba8324468c3942cc83ad872e6c08174cdb425496967428e31a5a53b344999823022e43eac2b68868998d1674b596d1730ccad6ec8b5b4a2d6a496d0810612fc6884088d2dc58b3a2da6490a21a5b44fd1f16d19eb3847d6d5241d66589997e3459d5d42fc604a913629e1722fc4faae32d330b716d27c47ca9344c101dc4d962d996d34a304694439723256134cf3))))
(br 96
(br 142
(k 9 16 0x15724c53cb72fa3122dc29c5fad65f53b18508553d654344ec5b95947c09f3cc9316b13e9d8b6ab22aea38abad653ca389d946d184ed6b58c55d332dc27613b2156b1772765ba1a18e8f88f93b27c1269d9472f4d335434c5099223e6584d84944955726c5b9aa678599651422ca1472ccbd34c3cca994716d2855705b9472342d43cc5a95355ca10479361e65090a1f614654ca12f4cf0d30fb5b4509614ec2f660d472c22da52d7f2ae2da5fd5310d35e9d9967582e4598a798b2fe548b71810eb296b2a3292829ec495726cd289996e8684ec50a4a30247cab821d8b30a5c9a623e4ecb7050b0a09b16eab86153f47c6bcc28fb4edcd14f16e86b124e81d68c8c59a6929cd0b3142c28ea20e4fd6d07510a284494b68c1a761425789d94b47c9b35407121d190a39876056d0c28e25d5891196a45d4146c5a4a306b08285a35fc18b34d3f5ac1bc69aae2fe604aba662761a54fd6b58c9b0a795708f4cdaf2da2968f96732c16e7d862d1919b5b5252ccbd36c166e68699195841a6a58d53122fe2dc6a98911a7985e8b75858502ddcd08f34c4d55c0b32dd7b09997d53c9f8998abb363365998b2f6a38a3b068c8ab8a3b162ccd34942c29d8c085f966302c38d99835d4b096934aa38d28f34fc2fc479670f3285575b4e7)
(br 127
(k 8 15 0x3523ca2feceab20d25c865ada4284cc4ccb72e42dd6d1664684e99654a7e4daca27c21a4289d23c4ccb360452c494a927e4d4690b2a32ac88c8a90a9274b919b17ab69b62ca16558c8509ba1a2345a9e66782f49b08d1811252f42356526c5f8a71ac33c584db23c4eca599619b4fca38db0c1a8e6581e6469969da1a16d2f66593f2cceb023da319611a1476cd6d2f65984fd1960c344b74942dab188cb062cd6139c5ec5ed6b3521694644656b16b2dd5916b18d19d5ecb4a76b6813b62dab2d259c5a56b1a44ed6d624564a78674738bd5b4aca8ebf86fd4727e196d48e7066d0d5b53b584dd)
(br 117
(br 172
(k 8 12 0x30a2f260450afe10a2764e8a16745dcb33cc5fc27cb297709f51c6dd5367460d3b41c27c53c5b9ce5dc5dccb0e713e9d89baca28e5bca58a59472759d05b9ce33d7f0bf97726c224fb14e32c0cf1c4ef16e5b4a117f2ccbd4942745384293617a5a8bd8bb9a31776bd9d17735ecd82dd9d5fc33c6d89f16e34abeb163585e57b32e3366956d06796a275190b717a7794209a36c918d327c6755316e5dc2dc9a9ce4e8268cd9771ce9289290a4f4b68da35e13ecb97f3165e4b523d57)
(k 9 16 0x1365497a1c4228928c20d623ca721a2cc7d93a0db26c4e95317f2a64784e9664c81dd251ce166658ea05b89f26cdb1f62cc54c7d8a989a4f411e4fa4a69836c9b43424abc87391e434cb214434658658b7494434659e64685783784959b604851470b321a798cf32c5089e95308d34a9f94f13f28e60ca9afe738868dd24a1ba5b8478dd1d412566d9d0b723c26cd2af230e8690a285570fb21a08d3759d14205f8d343447b363ec674c4b0e1f634a86987064854ec67448c9b15714e2a665af224a5984289b3ec5097ab68166a399628e2f46cc918a5a664fd77312ce865aa619b4fc3ccbba9e54d650234b3494e704357b3cc3bc65a4a20e34d8909f1deb0a760b10cb067af26a457a8e46b3a2ae14732c23d5766c33a55d476948513f1a5336675470c494766d5328423c508fb1667386856f0cb494838d0aae30e285890d2a1ab0a762f22cc5b87da766a45097ab68aa06d97d435570beaaebf84cc50b1653c5e53b3cc4d44d53b18736cbea0e17960cbb8d88bc9232f56517917abe8bbad29289289d84d9b68684949b0a90a33bca12f4be86997b09b11e42a4619d166494bd0bd4f5350ea0a136c36d2512527a9a8798d7aae5fd2307db9abe93a10d33c34c79a4616632d35235810f324627e19ea593b12553cd313b0d348d7b0f30f348c8d0db27654c5fc2f52548cef6a4690a90d22a60d2928378cf3cc9328e1524344783495e2cc1d4a136c1268c9ce1a6166434db10d594739321ce5b82a4f3086a8e6585496e049b422fe55d23494a38b71810a12a4f333c8d06391924c4c87991a2cc33c9f2d421aab85ba762ae2ae4f93b181276c489daa66d82dc8c8a79a6929ce09339ccb274b9))
(br 87
(k 8 17 0x27a39c55c4dc5baca1251b414b28ebdb524945b97a6a8919330a30d1132355230894ccbd3bc66c998d53cc1669a91916e5fc67d571e67386748f9e62fe51d0706b23e2dc28c99942ab8ab9651194dd6b375590f316d0d223e594f336c738b09aa1e61e6738d55fc10d374f319e39c4ccdb0f31b651aae306354738c1859cdb39c355774cc36d634954f0369ab06d2d22d4711760cb1c57b06e8e2354a30a91ce3bcbf0d5435830dd16d2a4354d118936c73ac61f613e624db1921b611e0f24fa0e5ad7b2ae28c28d1f26c10a5e96e0ef23c8d08d2e4509aa18916d16eb5b1a16b59cc596d5ec518b68b69f6b085096755cdd48c2f61a455cc6886af6b685ac692840aa8694623eac9ba09b434d50a111f142c483f90a354db3cd3b)
(k 9 16 0x60cab86a98b685571575dcc1b4a0cb55c316ab9a6cd85e5571576746a56b0f324641d8961c65cc39bf58c2f4a30dd19b34a20ebc9aabd846ad20bd1791e64689f0abaca6d882c08798498b18a30a348c18c832dcd506f10e21a234589e61e65949f34c34ccb0b58c49695b53f29e6e85196d0e69852f4d4aca27cdb15410d2fcdd1de1815acab8316498a3434f334c3743f8a332c2ca2f29180da9197e3daee126439aa19f5ac3f8b5b0e35634d573065a4b18c486111f594a336c3cc11a799a620e55cdd15736c9f1a41a2b28b29ba36c3cc36c284dd55c9f0c5aae32ebc9831575acb189296b5ecd55644f45953f11954c2964f56139c3446d86986daa627c9d2ca24a24a30a5fc92a324e9ceac87396a1571a4a985853f39c99ada2342ae16e50ab22b252d1f0ac8ba2345ad0d594d50e70b38699b61a6469ce9285b5673cc494799420b749565079b9a5b51f1652fe0db2fa2dd6523e7986a8d997d34c26cdb0db33c5b83ccb75dd574354f0db1aa3bc2dd571572341ce54cdb1fc344434d31de1b63f8c210d3543546128c234344d51ce27cb50d513f11a342ab846ad2688ab96b3bc34c7f10d13a13a7395313f3543cd6936c3cc34cd52d5b309b18930ac6848d572dc779690d35ec39c6d8fe16e518234d12d5654ecb9)))))
(br 90
(k 9 13 0x5b87d4942dd1d1232bce320e1fe1fe624892d28e8469667385987fb66759960565b3494eb0a119639d1d33c16f54cb313f1f4b71651967f94f0eb56416eb09574ece30cb05ac7d32ce3474c911d04ec54a4a8e8d98c9564eb34c46454c594429a67997205499ea78b19ce0919a6798cb20e1e6624658434bc9e632c5526c2dc5c8fa9d862d252ae2d25cab22b20552c27196e19e20cba8b332c2e49e85cae61f42e47d29e4fd652b24982a4cf1652ccb999624661c9fa762828f9e67f8584e319604b9c6b085b99641c125251545c85b89f1ceac95e68828433cab89720edea765a47d1071071f41f4bb91228e6783ea7e21ab4a3a27e19e579232d208fb0a57b4aac96e13e5a4b904ec8d16b0ba9569f85599e869726984b83c8a148c2b2b4a9e13e33eac93f0bb9891550d27a2b22b2b59896142dc2dd0731216e2bc2f24f91f5ed230b71569f8fa2b2b4a761422242acb8a7e0ee24abfa0e18d3125e5255a51d05e5655a44488685d1e4b926cd5)
(br 78
(k 9 17 0x2dc5a42d244a3a2664b8b318926a2ee55cb70acb3a3f99d2a6bcafe2cc1a4acade53ceb0b3092af2759fe12e0b3494494a13ac495192e428451cb98a12dc14292a76126285533bccb0eb1751573accb2d60b91691729da7e27651c972462cc4ecab9230b751c2e4a316f32c51cb33ad25092a3a12633aa385baee75a0e6984ed6912e0eb2dd570a907fb3660426c284eb624b48d2336ac8cd8c19d61d6c485389b1429f8b32d28e83ad971661422cd892e42f2758349669aa4a1891729d8624a123e16658c6993610a5c860d3f3121de6253b09b51d254742c64d8b91830ef54c4d9420fe599d6839b609736c1de5d4548699724d4db41c2bc5c9e608754c7f8bca8e1535cc5fd81153162ce9e60fe3cc5e53b30e13ece84fa6a32e5bcbfaa68386585fd590bf1dec098b54c4f83e9620b71f4465cd475573acc904957716341da906d1f40fa9194620e48d5717b24a674518bcaaeac83e95907d1475659d5a4063a8e2fea596b48cef04d8a148c9996e2b214e4d84d8fa1e64b85b89b2ae838a34ec1416747d5a40fa9184d96e5ac0a148cef0711425bab2bb82feac96eb18614b492ea795e0a4b320ab41d793bc5b9892d20b22d23885ad6922431c51a9218d312e4942c282a8590e229e34c9b050936c483125e9b60db60c6656b1696253b2ee352665473bc17a448a12dd25474d50ac84cd595dceb2762761630b36a4692e6276524b99891f45ec8cab27f89d8af55ccb0648920504a59fed494f2766584ed890716740ff624496a4bf1a454c7648503c8e2ce97f09f26a0f28c8d32655919d14f2fe658fa7985f82a44ed9d1af2dc7d1422f6ac85b83497ec59d61e65cc4f8c58a385ba763e8a13ac2a56309f33aac95e8382b2c296b2dc142ac87d26c1b65b82fc8b26d3b354dd)
(k 9 17 0x14f0cd9535b46742465baae5fc594a9aea19d59433a5093b54cf315332c7d3ac1f4675650b15b4659fe1965b40d890a36a0e1d6658605b15a47d47433a7f8a7a4a24641d3b09e8f32fe33cff18705d6353b5b41d41945945998d494b69a117432c33cf3434b916916632c1322146856b312798cca4ab68ab8c493310a79907169494b92343fca793b01a54919647cff19f4ecf30b91234ed5720e3e9a217233c8e83ad851a55b5750cf2762f2758cb17731a604ba8659691f45a56d475570ff14f13f474d312313b28e69869b3a27619d51c4ecff1775bd7917958ccb3ac4fcbb869a8e1b359458cb9aee3625e59b0d9aca51cbe9776045dd9d0bb94634cb1b127599e3360fa678eb2e58923a312c296d18967424633dbd06561475b021656046058919b5b460428585474711bb5a44ecab9475e447466db11b1594c4aea6da4a0678cb51c64a3a0d318b10ecd83eb121a64d8d58a360d1d09b276b184fd1d28251ca99892da4ecb936c66c61d8318d5ccb18bf8b906f2855316d0fa6486d95331c5bca98aba7630654d4732c36c675472ee699d68397a2ae53cce97f1b10ff276ce8524bf9fe17e7594f624f306db125f46253b2c683833c5ac33d8933a7f8eb2767984ed492fe53ccb1772f66241d6a48a495e9d96341c7d1c511f5c4cc89f9d1332276d088fad22f651ccf93f3ac3ad576742d25c4cc8998eb2d2ce9e6bf8664664cb3fc2768f9572eed0ad60f366c9196930e2923fc9d95655d890d09894ec2bc3246fc9b33e75b3a47d075b4dd)))))
(br 180
(br 165
(br 96
(k 9 14 0x1572e4a18434eb1433fc5c9962ae3549b0c690d2d43fc50d3159c2d57d5e4294578bd10d19a2956308cac60ea334be9670b29b6b1a865e4ff0cd2ea5f5593440eb58451cbfa3a31a23ab2a5edf82a41528e98160d2f5f45dd432ce7d84bc614a96248c83347c97d24c55d8918b21ab0b4638629470d651b616536d0d1655f5430c7a3a5f411e8e90d55ca19a618d5941a62a415ea18d35f5570a914eb282e4d36050d02755731e21a1264a94e32cd32322622ca869528e9e6a785fcb38ceaeeba82f2ce9192bc2322e4af0e729d8f0b917f675810af0eb23abf857aee53ccb3cc2b2ce831ac79a6868c68ce9a61e56358919d5d51d19d06995286afaab831a5f5570af32cf31fe39d434cc5f4b297d33c6752331e31e6d836d65334be9b61b6b298d234594cd33c7392f6045e42ca668e762d8317f16563c97ac675866829cbd0be8a550cc799e14a658a19ce75aee0bd21ab286d8b38739a64358f0a55dd8d12f19e16563cdb09d39d7d53c60c604ce9b61d6b28234cf14f2fe12a30635ec791ecb9b65486aaf62ae6cc73c26d570ab9362e4cf0a7166738cb63c316ab94f5f4d3474674368ceb320e75fc5eb0a0cd674d156525)
(br 121
(k 8 12 0x16a0dd1aa98853cc91a2ac8658d129453c9d15ebb8c691a65a4abe98d13a2a85a8f25ca8612553c2ee5c9810738cb2e54f2d498855cb90e753cb91965a8dd1628e9a60d31a214a344cb15e5aa320b934c34438c678689a64988e9593545796a488b282bd331332d45dc688b56c4a094f50c594564b98ce9962b253d6550d251251a226653c9297211e34465849a4a5a9a66685ca9e62c989815f45f51d0b561419299865d33316668d109d5e57502fe6599a9987f9a2ce86eb1231e19a5dcc59d61962e51d05c8b299a498af19631ac7a9e177334d1494a9)
(k 9 17 0x29e68817a7f9a2286649c628653c0bd6c57731653cd13347781126d8b1865c5955729e4d9b623a53ca72a4bd0db34419e7387a9a25a83bd650ef60c18b66d4319d5fc5fd8336c97850cbb05397a3d426ccf3ac558b35dccd053cdb1ea5c8a78369ea68834c6895939c344af063ce734c4749e99e27a689ea5a855d433121260c29ea6d8e72e4d30e731c9d0e3159344678c49b60e72e42e52316a474d30b19a618f53cc08a7ac6316312bf8bfb2e30aa7957474db14f33ca92f40bfaea17a55d8b564c683d4b7b1653d650bd2cac0b3633a3ac77815ec6a3a62c6cc27c8eb16ce831a69a9eb29b6232ce9b32ca65ceeb1658d2363c2dea18c78f55fd831630eb63c3ad431de9787a8918c599d4642954338c2f42bd2319e77aee6691e92833a928625252f4f529e56461417a6db1211e494d34740e728e8e9772c653c9195926c4c4d304d8479a6739650d355cb909192f26caf16329e21a98a865a89994119d55ca78b1ac213629e97af62347786954f14f4bc9197750c17a31e8e82f5235dcacb3a28633accb1a9299a6a853cc91752e450450d3319d30aba8c2a9e5e81cebb85ca5e5e8b11b69285659d3743d4ac869a3a6a86a96115629e9287591f5d44bc5dca78d317b63d2523449463cd362439c6a8d32ae4bc475610d349426273892a5ec48699a24d86792f12f58c53c294cf08114a97aee5645d4ff50c6b43d51d0bd63468a325a8c093123a6142f4a091d1b32ee998d16742f42d498a1a5dc2d4a0a3aba868d1d266c4868d7d30a36ac6a9e09729453c33a5e9d64752f05e9d667817ac7a9e6da4a5485dd4323a17a294ac8ab98f0db5fd33282ce8bb8b386dafe3bd331830db63ca9b462625dcb1a82ba8bea9e14358c53d815842e45a91d29e674d50b2a5e1af23c868b32ce6758f15632e1734bd8f60c63cb98ab5dd25334cb)))
(br 159
(br 102
(k 9 15 0x16e2dd5729c978f328614e50d6517b2863e85dcdf855dbf63d6d15717768ca192f1241b768d77594594a18495acd10b70bd1e61e65faae0d6a8eb6a0e999410d091f5fcc789d8931072f4d10f331ea782c6688b70b153d8f19b1f2b585b8b69e6a0b1ab083e87c8bd5ac17ab09b56347a829c449655aca0b3a141674122ce97a8e82ad3314e5056d0a185ac5aaae69858c911124d9261721f42e65d8b59a64497a28231aa7aca869aa1ad4746056d0c691f126b58b592355c53cbd14f33ab282acd50dd2ec498ef1d62d62d6499a6d194e27655cb282f56d6945dc106bb98b6fcb5b3a27656434d4f2ee594b1b1a6886b4bd302068b1eab8558d12f58d1470f31b61365ad812eeab85584d9a62cc55d8f2f59d4ccc111d1aa1a23d43451f5dcc18345610d523a5dd5763c5dc6d49896a6756505e96e21a6a8d129c64462c6a936644bb9a6ab96518b47c41c6a9ea316b986d5650d30d35959d0db47cb9a86b586a8ac96341ca18b1ae60f35c43cc69b1e1e6bb85e96e316b58db55c41cf54cc355415d45d4a196d0d198d2ee2c6675bd19d3d543302b286858f13b1eabb847591286b28b2b0218f31659d3b069854a1a50dc1143645656354f062cef4ec4ed6d0bb9b95b4bd3022f646437e1a62c5b92f42cdc51b93456d63d611631635ac32eb1b1e2fe63d1d06d869b1e21ab5b1aa7869a7609b5ac34d8f02c4d333c34cdb66d8b048dbf25ec7ada19d66c5c4a906d952b585fcb6952c786f4645c12a56519d2ca5e8b2a1ac085d8b98d0a46758919c619d464bf19d6057755d25)
(br 96
(k 9 16 0x4749d89e8ff2b26883cd1f036d574747511d2da7384756b16b5fc4758b11f1cebb96e16e262c6aca0b71a6b5a76a788f85caca2da9d9f614f262c68989750b9635c90b1a4a3ec36c86a9e344a514f1851255d4ce94f7251d0c4a9eb6853c8e8a7972b28e70c2a9e9d829d6d2f5ed0a506e9854754f08d27a1a28691d2e431ea78d15b46343751d1f698b4a5482e4fb0d10d14eda314353c2f53313b49458cd1868cff276276b69a22c692850d594cc5dc7f8c79b62c29da9edb83fcd10584e72865b8db53c4c4529f623a7c87d86a96a9db4a4b86989d9aa08d2765c9591fe68855cb927629462d1d2da286b2a4a1635b4989593ecbb12310d2662d47d824da324658c5ea4a7587d9330998b331d2539c634b68bf31e2558d4944949d09da4ace8b6933624276494bd58427aab9612d4838ab86850d2daa78ab94f274474b53cc4ec86ad66985acaba662da2f54f07c98f2748e8b697a929b6c083fc8f9431e6a785287d9812da29c928a1a9e758a7a3a11d5ad592f42da7d8c696d53c5b43cd9d344585254ed6f)
(k 9 15 0xf316e31c17a5b9c611d3e45ad0d12520e5e9a616e5948e869a7a6481a68e8c94ec354678d32f43fcd10c2a4a50cf55bc584a186893b3cc34a5b9ce33c09b4348e9ce5941124d97a6a92e1ea26c8c83d4a316e67850ce33242dc9d9a22c23d447423cf54942dd4320e6984f4624c7a1a1f45eac65dc1ce868bd56417aac8d2aae8e8244ac97a2ae8ea766a97616e189174928c49070ef3129297a1ea5bc5da866d86d8979de64850cf52ea2ea674c924a1925886049e9854943e5752e42d6a782e4b755c494a30b389751d070bb2de2d692a865e9a62de1072fc3d4ce96e31c711766e816e4b96f16224a5d9ea16b3d55929e2d6136928c2b3a19d2458d4ec14e7a84509b17134c5b91e1854c4952ce1a51b4d68951f51d3549d0ff2623d417a5b5251252dc21a5b45baea2d62d468b121a62d6624db495430b71b64ed0758c2ca1ba8eb6234a6354306ea1a47c5c85950d3442ca8696d1a539d4316d3665eb121264ec36cb69ea18e2ca6784788eb1650cdb0db5b4bd10d2da68a4aa787387d8d14bc4756b11d2daba864823cd32f423a5b59d374504db1a283a8e3123443458f1896c42e68e93b5ac322b5a4a18b13a435252ca5b4ce86785ba1a674738b19c62d653c929b65e87189299d34c2da5e9b67a8d899d325810dd1a2494674bd1894345acc69254746245ad251a29e824a5e9724c44951d19233a7a8d15d5c905cad63743d48e88e8f52d5750b92f4b68f534c718db1923753318d53c5d4d105f9ba1ce5b8f50eb1ea5ac5ac34d9d4741ba8ea661d92dd4f17729eb697a12a316b593311d53cb69921ea5b4d11c5a555ca9)))
(br 153
(br 102
(k 9 16 0xc09b32daa395916b5dc63d5315902a49b5b4bda8e838a38a3996a185b4a1a0e5ac475572dc31e5dc63c5ed7f51ccb16d17a3456d09b6054714756451d7709f55d070548bf54cf30b7177166bf8ff50c0ab9e6a78798bb996a1afad88ba21a17f286504ac95310763cbd1711221125ea3ace8a185b5472865dd9d6b429e50d6d2ae17f10d5b5470bd55d9d69453cab96d1416745dcac96350d8d3542da10d63d4f2b22eea99e6065ada19d166b697aa395941c51c798e0869b3a8e8549813823026750d0cb3456d077aa65dc54d8f6355718b5ac5645659d31a1b614f704ac9e6634ceaae068a8ece9575b54330437259c8c8d98e2adac8b1e1a64658b19d3bc2fe6bd771911ea98874dab31e0cb435b95b45b5670d2aee2ee5ec778d36cc5fc44a6235a31e694d15b59d0d55cd4716d0d1316a9ab21772a6cea822ae27c6d8d982f4af5dcaca8e1772625b5572e658c7aafe3bc5dcff50d75016e32d8d0af19679b1ea78c69431ea605770c7ada2eeceab20c6a9ecd89f31e5dc63cb755d25)
(k 9 14 0x5b4c131aab8798db18f17a634b69ce37a5c8bd182be96d31acd9774940bd3041827996abe98d2dac48658c1060a3aab8b68be96d34d0751c41cc696d33a6246245b4c13bd5311929e3ac73854ccd8e753c55cbd5b4778a38e71b6324499592fc2accb051d1d354b70cb39c5c85c8c29aa6d86a9921aa6eb4a4e8e606aa3abf94317f0ff50c58d412b25a9530cd860b1e92a9e2a633aa3830465a4aa78f692533a0bd53d8d50c62436d2515341c63c7aafe31aa193adb8658d528609d0cb1a2bbaea2fe6aa8e286ac85b94353da51071de1a62ee6585e9b6a7892ab220ea3b024b8ab93115719639c7a8ff5dc55d6d0bb94a32433a8e8cbb1a61441c305575b58f0c11812da839dea98b19311a55b54105ecbfa3ace834d1d5d46747257d07aafa3741c4bd06ea3a4c47ab3ad2aee33a3725dc63cbf83fcd9b72ba8e20c7aea5eb8ad28c7982b68ab8695c55b4be85e91d322ceb02a388e86e879a1a274c10c1634b68bbb4a16d55cc08ab98130455cb708f23a4c4cb5fc304868d118d23a694b6aaec48608c497d434b6a8631e06d13a15723c798cb6bd7d2da13ac68b6a866d8718d15dd2553ca9))
(br 102
(k 8 15 0x17e698499dec396d0d325e19e1d636d631a6608c7ac2086b4a5b468982798979aaa78be8be8c78af0b9b3a305a317a61d6d19d2ea7a9593445cd6b51c29c6749196e31631aa79a65b429ca7831e9194eb6b0e1a65a8478ef18b083bdaceada68a7610d63463d6d12312367417ece9c61b6b396331617e304152758c119b5b45b46d23cc59a617738c38d8f0e362c304d33bd3b49454c798b0b1a2e26a86a975594276538cd85b96a14e7cafa33ea985a85baea3cd7761c36c34ca997636d6d3045b85857d694ac8799cb1756c4dd879b7e61d7717d19f56462cb7a761e61e6beaee0d31e6bbb6261c8705d49f162ce8b29772dcf52c66882eebe99b5845f4635613cc4ec1e6be9a5344b6868b1a608d29aaa786784d99f2da9186d92359462ccd8d0ade1aac3a7621a5d420ccf3422ea9183ad6f2957749543)
(br 84
(k 8 13 0x3245b468d8151c4749d192ce96d31a5385e51d5ac1a65d4bea8e5a8ce9a24943126746ea3a16e33a6d92f06d8dd4756b29c2dc7396b3042fa182bb9d613a7a84e8b6b1a5ca4a18b6242d6c49ea5a836cf53453d15305e96abb8be93d2f22fa5d49e9a27a86085f4d13d4c3ada0dd187324a72f298867c6d9ea5dd250739a24956350c62c658c8a62f6b3ab698b2862d5870c916d33ac08d8879b3a32d6f5e40de624db0c5b126e8bc9a6b58be99d27a2deb69a226250c68853af260828638cef32c2d43688d34450cdb1430c7b02bc8b299b31ec885c85c982c59a61d631e698db1a2b6a4a9d86e8c0afa69425e2bd6543417a375a52fa8e98d18f1c96f4c0a1a3d57d23a2fa475a50dd1a2c6b1231e31ec4ada1a5434434434a55f42e4435810d129498b1a1061a51ba7995e3425e89db0236d6d0d28b74c44a8694dd4347056d474c10758d10bd38cb6a7618138d2f19e31a604db4954f)
(k 9 14 0x5ac2e4d1098a1a5b495276234528b71a2c684a86d94abe82dd0d2da8ea9e069a7a5381b4a71774346ea8619d4f56b09dad6d284ec9111a689762da29c34c34d4f4345e82343bc954ec4ecbd18d4f486a4ac089d84ecaf3444756b0a18d36346350d18934a8e8a1afa2eeb6a9e246276a182eea19967582ec8ea76276759a692ade2ee05ba1a608dd53c6a834cd519232c3d4dd07d36d6b0bd1960ef32cc10bd14f304db0eb3243242e421a9e9825394f13d13d2e40c29d9822c52534d8118d0c95f417a69ad62766e8758dd304474d513b1b631a798305435f54f028ca196e6a81225e8c131a2c53b34d255bc4f44ec7388e9aa4582dcb985ad7734d3d12317934d3b06aaee4ed4329c1a639c34cdb1aa2dd3b0674c6b425f53b2eea1a4a5d93a39c9516e1363d49f13b3e45e85b8e731c474c911d1ce2bccb08e9a6678b28a7afa16e17a434d34f419e5b8869963244f232758c590d27a0bd2dcaf38c21c3d49117d27a34a34ac596e65cc49190f550ceb13b3445cc9194317134cd55bc3545b88e93134c6243449b10712533cd34f417a635230d516ed986a96f13e1873558b4ec5dc3d5b333c27c32ccf39c634baaa6a19192ecb5))))))
(br 102
(br 153
(k 9 18 0x2da0f32a666d6d55cb59591ed1075b4ad36215329e1d621a798db28eab8a9ad6b69593043366d95316b5240f2ba266d571e6a396b19b1b341cb58b5b2267d535b413f5c51d2d61a6bbab2ce8336a78b9a7e28eab8abad6b68ab95915928eb59771595c59d49465cc796d2fa34a31e7597f0d33cd7717136c5dd6b0d31912ce3b8645573025c8ab9431debf8b3ae618f55cd48f08c79772a591302b6a8e2d650d6315717f5dcc7a962c65dcb885dcf328e177675711775f5570775ad490f319d3168387ca92232bbaa62a65acb694317f02951954d772ce658b696ea0827cd32323bc34a9f96e28655c5b57713e17762d1d0c1355ab18f30665cbd8be8609d56746748397a20eb6b3613f5c51d1dc684725b52da754608bb86089127cd12e2604b90839de2ee8c8c79775b55356575163177286342bfa9e19d6945b59b32e114d28cdada79852aee1e65bae20f316e9885baeec7aae0d555cbbad614f5c4694c78b69b65dcb5aaec097d14316d16d63cb5aaeba8ab90719d1823543bcbf898b1e83ada19f6457554c16e182b597528641c674d50bb9a618f41cef54cbd0ad2ea302302d5b3a19b27c5ed1d3042e5770b93545b469aa6b882f507153304d15645b45b57516d2fe5d5535058d)
(br 159
(br 204
(k 9 17 0x346c6a862eea49572b25c42b2bfaea31659c31e2ee235a355c37e7997341d9d1574bc18246a861775657f2eab682b5650a128658c644c0aae5645958d1b316548c50d9b1435dc8c8a4a5e232c1aead196a0d55d4ce8316d29494745dc3bd1d11d34d9d5646746993b23e28431d492ac5259d1825c4d51a52c67c8b9a5e1562ea18e6a8c148c55d730d134d775b466cbb8d5043aae63c354df92f22d6d16a2ae6896319f1fe58c67aea0d9aaeb6ae2c682b45a99210a2d4810d330441cd115729254834c324f32b4ba86e96d2ac2acd525e3042ee638bbaae0ab1a6e0af6ce8c22da176779430ab2c64ecd31dc2f650c2cd8d2aece8d51573048d0a49632dc608d533d655ac35459cb1aea2eeb292f50459c5d4cb97b58c09f34c744bf2ee31e6fc304d51522846e57748c744979775cd5716b58d6d063cb79832a4b1b2e5ec55c5dd9d644598a10bbb3a285730b759cb68bb8c6842aee598ba9a93d46456d0d1152b18b196d36d4359525)
(br 192
(k 7 11 0x2da5942da594d31610ad594b69e6ab8b18d31e60f334658d6555cc10db2ee66d7f0b71e631631e86855c8395223e41cd312319e5baea17538cad68cb51651c616d38d570e36341265d9231c6778474b29c6bd82b42b43f9e62448b0910ad1772dd57182539a62ea594b096ab588c863d570abb16674b397a4356d06097a5b40933050d0c15acd31de2da1cf6bc34c63daf55d9716635e75b2e5b47058d2f6609912a56500db6bd57305655c525)
(k 9 18 0x5ac1252a44bc2a48b24ad0892aee2ee33eb5ae217148d8f0d5182d28694f91a1244d155c1a2608245a53546452553c67453d2514f355415b47045b435e3691e52cd7b7658d4306d435a906d6442c4489a216b70434453cc8b82369520a11c1734f68a1ba254a115c4644b69c116d5c450c36d2525e06db8292ae25495a191244b8879354276689416742861431b5252d6d4829da91a27054f0b1a4a24a70470d4353d7130565157060aca688ce85b4d533a868ab99d5c46883bcbd0b9344c15ac244a185e94330435460aae182bfa9eac82dcb10779629285e9121a6464b517f3442d4435a514e49431e86ada13b6846845eada1aa2dda550433c5c8bfa1ab585957f09f2e4d105a92f2f519244564b2866d0d1f2b5834cb6a1a2ca5985b8f347d41077172504a718b1b3232b1877a765b45b49daca928f22e266c48ccda4a1a2a78868d14ec434b68d15942ca68ad62fe2e447c66cd2acab5869a7653982b0821a799a6136a187f09b4bc17458c758f55fcb70cf0f531e584a4bc24bc4905b8ad5251906a8f3564585b916e21ac8919184594a90b70d30d35dc55d6d3ccd104d8e31d6bf8345592c25c94e31e2daac99d2e22cac88b292f1aa1c6778354ab10e1222a4f334c770a90488c162d593520d51843550d0d32a4688c11633e497ada5c4b90d510d1523e8f916a31ea49772ca67ad62da584b18bb8b0ac65b88e8f52da58cd517b2da79a82062d475b4b5ae628e7a82c41a65eaf617ab69195858f16312f5b4bbaae5c435ec882cd635cc5cd612da32265d6733aa086091d1431433ac50cb70cf3bcbdaee08f21acb8c885a8916a54358d6549575)))
(br 171
(br 186
(k 8 15 0x50c6ccf31710d9aca3555948c66d2f02b4cf52c979312325258f066d7f50c8c8679a6bb8584a49a63366454354c0d32862a4db41c28658c9b92f68cc11435b43361e65ca863b6a394b14b54d7734428624d530759b64f8a9b1e0eb54c8706a9ea3acb6a46172286a9aee2a6978525232dc48c48cd516e1435dcf3050d235dc7c891a6269879823d7f2dc3ccbf25e7596a14728654c71aee3d4d161c15231677a6e1071f4684d15b42ee5b4f917748c67491aa611e4bc50848d8117e34d9d2ee62ccf5256b0c59a60b133c27c699d615271a8e09334c4f98b1524d8a952c589a6678b763c2e652cef067862d8f2ce60a966984fada6d96b14719d5b5230332549c6a3aee2da2c2a5a5e1de1b6316c799e4bc91836c8cb36232c7ab21deb5a6e2ee0a5b32bb8ce99966d5916d16d66c6c577684674ccae214b336678db19948d6550d25)
(br 204
(k 8 16 0x48d71091aee246c786d86ed2363c97a76b68b6afa2762469baca2765dc2465697751d9d0c150d6d1770a1982b6861c50d7731eb6b3ae08b6afa0bba8eceae633e5dcb9ae2382286276ceadac68c398b2e6a48ce8c5851d6f6745dd7f5b5593440ad362e08d559459456b1a23a6355929215abe96a32e30e2eea398b5b430419d5b460a464753b7047b4595c133ac089d8c12dabe9710979aa604187246b6beace856afaa4851d6d5cc2eeb693713b182b2ab216d16d1aa91a76c6ad60d359cce94b06d98f52d8b0c59a66783bccf033daf1de63d9736cbda6e2c65dd4318716329463cb7a46123126cd84d9aa6084f863c9f6740c166cc793ec58919aaa386d8b99d63166984d9aa678b2891b42246cda8618233d2f0a3a4650c294e31ea0bf48cd9b1ebbada1471c65ccef06aa7627ca59a617751cb70cf05794abba8616f4ec13e5fdd151c30433d4366c27ca3b1e5dd6d56525)
(k 9 22 0xe691d20eb28ad1655845c427683ada20e15a7caca15abb8bbac21313bd2f1772465b89183ad6554cc117d0704d32b4b0aca5ab0e14733a2c67cada25ebe8b6ae22da15336c7187c9a648d9d16d33d491910ef4dd65182b58b283ac34cb19f2b28cf2e2d89c51af2eeb082956169433cb0ada2ca34c0831b6b29a6868698db5b4c153c3bc8c8d319b14762c3369d86099d51cbd0b7a76e0ada2da868bb96d1af4dd712c20c78b72a44bcc78b7704838508cb9529181de9bb664bccf6f4316548ef0a5b1e6d89bae21af36d0d305654947346945696a1c52d4734c161c60473438cad171354b504346e90a2b4c7b622d46a8c153c3825684c4ad0c15c5cd0a964461d9d1aa1d632259d3b2ee30e98816269a1a2dd4f14f50db129c2a42b5911910b91072353b19158ca7b626884bceb2ee1372a4cf24631e434778d78a936cc11970b73ac838c168c63cd32ee48dc119b50c182e09433442a468b3a1b6b386bc34cdb2ee60a1ad8836daf28626e91ae2286c8a4ab28ce8a795a35453c322c39a14ec9195312363c53c91ad65389d9430c115248dc121a1435dd714941523053b3456d0911822a61c954c690852e441c91953244bb9a21aa5a89bad6ac85a94f0cf66c978cda762ca564b8897b0e0b93cc5a92f1b333667a9e2ca5c5250f327668b5e13b08b53c5ec8ca4ad78839a2c7850c9d9a253c4eceaa4ad0862cef0a550d5316319d564b694318f4ed235858d)))
(k 9 17 0xceae205dc913445aa862825dc68a5e0933cc67827c67b1ebb8759b60f3286bb96348d255941773bcbd867a869283ad255fd590eb0b2a5ec38699875845f54f0cba5e59c182a79670c599ee79b60d89a6678ef2f618b12f2a5bd0cf1b6609d6c797716748c2f419eb997f0ef5dd9d0d343559060b5ab0a4ac08ce80cb5dcff1a92eea78b550c2ee53a5e18319e6d831697b66759771722cceb086b2ed786d98259c2cdbb0699e6678bbb3ac78bb9bb06a48d5dd432ce91a4ab28b28b2a862eece8bba4a355410678b51a2a199d56434c3cc6949b684778d594f0c147d430bd0f94bc6d8cf4641814bceb1e633c53c6791629e21a5aa822863ccd117b23292b5e16a5fc3bcd124a91ac2c687c8b18c6ab260879aee0464eb4bca1869943355a32d45fc988989772d459454859a321c677875aa6978778d11d65ecc10569a6344bd9e650d870a50cb58c5845dccb47498a8202f58f3ad6114158c25e7587999e0bd3ac62ccf6cc33cb38c5b1e6d9235943bc8c8c5952c085eca18cf594bf9675dc1d633cbf9de1debb8b79a62ee33d431775ed5949575))))
(br 96
(br 198
(br 159
(k 9 20 0x34ac4863c8ea762f43751f2ee2e26aad623ea1b4a624b7ada2dac0a9e52c2d668416e3746a8e71b6a7ae2345a513b48c10a142549335c40d353d716053155c55d7514b18103cd1d6056b55d3d06a498a862b4c296a14312333ceb2c64ec6d8ff494122352d296f3fc1667fac65b458c7f97268858c3fda950d6b17f2d66242dc7fade1b63cc3bd3718f34d810c09572de7983ac6db02929436bc3446983550d73436d1d06a4d34346da6207fad6d49ba2016a450d317f410a8691d70450c63c689815ac6a9575b5a553c4944bca1ac624a50d4f1433fc3769292f4754b59434ab58d58869a634a518b79f64889d8db29417a1a62f4db4ed810d78b58fb6945ba76b183ec434428dd0fb39a34cbd14ad2a76b687392531e1a621a92a7609134c6796a24621a494cf1ce4ecfb3ac1235b4dd1d636c2cca19ce7f8464779431a65685acad31eb1877a765b4b958415a6d8d304d9426e88e9aa2d69d81a68e8d55ac4754f1814cd7106dd332d63ecb688acc8354b29323ec2654f2662965bcb51854ec6d06a9a51fe4756b0474599ba1aa5d8c71deb58e729c2da34d3b2fe50cfb0a30db60c3ac8e9a60d369451aae5fca1a9e16b60442a665e8b68b5ade2940be59cad2da5c8ff34559)
(br 153
(k 6 9 0x39ca994f29614b4c5570ff0a512530ac0a9e29e65cbc952ab859d8952c52d434c5710c796b66ca19b70d0b125fc928cdaaea78336928cdaaea78a7aa6c0ada33a50c50c9716b6044d5570ab9352865097d52d59)
(br 171
(br 165
(k 7 13 0x2e4509872f22c210d6056549463c528b96bc2f5a1584342b0afa1b6b884342e54324c35ec79a62fa6ccc79e6b2a9e16a286928b2a9e5e57718f25e29e738b0854a9e798929b60a791e67821ab0a9e7985854f36c62d7734c2d5534741b668c50ae259c5c4b394e2ceba8b3af219e5aa6215a5e4be89aa9e34559)
(k 9 17 0x16d2626e834d752e2e48b69b62760b2a3a6e8d32656b13b1af4c57911d27632c3366d94319e48ceb17d2e2e48d34943621b692ae2d78e6b12b28a516523abe9790e717b374678db5b461cb8a622622e45291d24ae4a9e2da2bc14ab6a762da4ec9e9726882d6d1ab25c42e48e959276b08be9631614ecb5a4a26e48c50c919531ce28636c36d61265870b68ef1b69d85eab230e48d430994c5791370b715e23450cb91de9d89193b1192e5593444ec5ddb32da4744eda30a18db6bd630eb48d2576cbb0db0b9354594b696161c5ac73923159354a709dada565791652b2b29592f298898a762dad097714f2da172b0979179564990b296d2b24c8d327ab58b6879a621a61a6988ee262bf8bfa8621a5c8aca7a48ca70acb6a4f4b521427a5c834cb753cd11652da5646889e9592f21a2b6ad62e22e22fa5c5d737ed799b2d62da5c5a105ba862b2799715dd4f0798e7246758798e725ea7861ccf98b7a4cd8cb4ec2b29b94f27a8e8ac96d05ba9eb8886af29894e3981ba624e0a3a29e705315944c46d498a9eb88a193b1a153d6d1cb2d614eb8af217268952d28a784d4b52a616e5e49a99e049a6e3369d93568c33cd7ac626a91a4a3460b1b1e66ca933cbb93b0c599e79a9e758bc814f2e52513d47498926d18538af23a2645a9e654ce7054a4a5ac33a928b0b5e2d686878d0d53c33e86af221ac58be85cb5eb3a762761d6b694f4d438aa79794c4d3047a6e3165849b8388cd9529e96d13b4d52516b2a6bc8146d1a761a6b58d798b2d67984d4b6a4acd8b5ac6a79b6c08286528678af3cd4f09110d34c28cf32a61a237411a488bc9255b4d51b69189195312336ca54ec2a6bc8bb8cf53d3109e94f1aa33cf31a52fa4ec4ed4f34c68cdb2a68e891869a7654c16e2865096ad1850d3b0d1b7e66cf30cf0cf50d7753c33ca189d89ab36698234cf48d253ad6f))
(k 8 14 0x2ca2cab197704dac27f8799bab29611a68e8baa621674c4b1875ac22e5790a197f196284bd26aac83126eaca5841d654ccb5e463c659432c2698ac9aa5388e8f319e0b934ce70cf09b23250ccb05e8cb5bcd33acb50a1aca59cb08b19612e43fcb0b160a1aca5caee1ba5f5593440c5985475654bc33a8e9315d46ec58d7f2a60d52326251d4bd6115950cfb01b62a4a16bd652e24c4594c18b2aee2cab397d2e23daaca8630a685435c459589165604bd8b2afa2e2bb97918958d2f1595fc1cea18ef1a6342678dd1d61812f46591f0678db6fcd4aca336b388c9671a6c7b5e2ce3bd855854f14314a1631b6b2856ac25c8b193d0e758406f0c79724999e468db14f435653ac0cf4656111960c2c66782151936c73aca14f594d347525))))
(br 186
(k 9 17 0xad21a1ce33c0b3a86489a26d9fe16ac08344ff5dc15a5f56721a9885697d17aac817b2bce756525069824d7b08f34cd53ec2a6698db61c2326d8d34951d18723a30e5e90d0b79a617a6594e30a2f4bc865a1a5a82a4698a1474869f60e70bd60486ac23021a68e96363cb78c098f1350d32f59d0a197f2f57d067a3234d1d56434c738db17217a6784746d2a486aca929d617a0ad2ca6d8e74944d56b16d2f217ace90d17d2da2f28694e21a5a8bf98b0acade29d4314262cbd6f42f4ac84eb02ce84d58143450cb78a3b02b6a4a7582a4ad0a59a2ac8a1ada10a2da5dd2516a26eb1a1a5c84d5870d54345b434d0d15a5383550d2d5310ad21a1ce34c6cd471b654d870a599e36c7386d8c599e698b6847b66a3a4a5ad1d55c2e416e6a8d34745848e96b15a434b51650d497a33ab29d61d6b68b6ab24c4fb06a50d3fc55d6d34418f0d2302b297a7585e9613fc33d0d0b1b2e34d1d0c0ac2302abada92a7e13119b5b431298a3aab8b691d54c6749b8bda8e057b3aac93150cb696711d54c970bfada2cea393f0bf9533ac6bc34d9b4c55707f8ad6744945b8d32f4464cba3a5f55960454c59d311850af2f42b59d0c79a68e97d5643ad7f0ab9b6778ff52d33)
(k 9 16 0x17116a1356757917f53c5f49e8c3a3a34a34c9187596a5e9850c3a3a7c8bda1ab081f6b296117a0b89f68eb0a5f4eb0a939d2f058cc71594d4db2f63bc53cac91d34c23ab08584d3232234b513a19d565350d6ac29e84a84a8b54741528e91a1233bc6997a435653ad2502a4b923a65865ac623a27a2448f29e2da31c5493d2e4989a617d53cb691d10d2b22f22da4ca6230e52c9e84353d5ad1d034ab297d20d0d53cd33cc4ec678cb1467785b8bd11a5b40952624351d0bd0b7434435894f42553568cb511d21462c9d19d264276428bd5b4bc84745ba1a27a2a6c589923cb534c4745a96d3258704d4be9e62fac79770934ec5ba1aa782d4658c789791e39c2156d66c5b58f21a67926d18bb93b31eb185ea461ce5b419e498b71cec58438712c663c4f49d23c6f42156d5e423a9da1a69a4a758548d1850b363e45857d31669842b362dc34da35950d0d2b46b69630b297a53c4e89da7a4c8b28434c7acaa7af20d2aca8699d27a29eb691d5ac15a36a674854f4be8b184d9a68e848db933a6856d04eca915e568a12f56527a4d42f4a38f95b434c34d65475bd06990a4d4b686fd3531edea1a17d4f429475b3a4ea4a6daae1460b09591f6d1848cb190a5b45aa4a67816eb2a1a5b54f3ac5b4a785b4c7494e708698f594b683129eaae172b096a2767d839d6516548c5854714f16155cb39632da9d8a796d27a10d3ad6163d250869724756b34c59463c9e9712c60eb4f465d1d59525055c854956d1652da4f48ead62c61892945cac27d9b69f832ea9b3a034d0d3cc36c7396721a92a9e0db5fcce96b11d37a2f55751c0de9b6cd9e619b3acdeaae5ad535b4187336b897d53c55c92892947187382ab8abaa675ada16d2c65fcdb3fd3517d23a1995f4e285ecb3b8a5ea4a0bd46436d3513532c54cef0bd23a69b3a0db4756b56533)))
(br 90
(br 192
(k 9 17 0xbe85251d2444d848c6782dccf4742dd7527a14948d7d55c23c4693d13e2ca2cab5a7e29659891a8e1574f42b49ea9667a4a18f52421c27a4a99e265571474fd073d452c23ccf1f22c241d3f0f955cb90a91e61e6ab93524a11d3e45493519e5dc5d5310a911d3e557266658296b98bb98558c5993332cbd13f1252cc62531099a7e5b93531c19e2e4988f955c798a58254b933c4ecf91672ca9fa4a1f22ae8eac2699ce19e4fc2cc4fd070ac96547459c98aea5f49eaae7a99224a4d44cc7a96e27a2344897a2143897e1ea4f48f0f521a4f4a714b5949eaae53c55d3b28e1b32f5594945245e5653cc2ee51d1d01225b97eab97ab0821cbd13f2dd0734c51c3fcb794f14cb88928928b197a4d8b291a9788ea3224a12f1f5af05eb464f4a107cb4686854d7125e988bea9e31a594929750a597a979195e5570a9aea232a48bfae25653332c2ea65846565065aca5495926a9296111d3cc2fa5b8284b70a132cbd0a90bd2dc8caf223217332cbd0a923250a4a19623c5b94726a24a2857d3e4464b955c1890b75d5b32e2ab96104a9a62a4382d9aca92854a5e4653f33c12a32c9a97a2aebe93d0d8aca29655c8391e152ba89796617955cba93332c25561474c93ac2dc2b2928ad2c23cd4b14917f54ca784bceb1252c24bca517d28e4d4f91754c54b32c2463d4b70b74bc8ca7e14a17a5ac529ea25e51ca99d648c9888684bcbd3ac16e758a51727c8bca6265aae2ae2b29296105ad470f94eca7a4a27e2ca1d69eaae5b92216e32c5ac55d4716553d253d4234b934c52c5d4f31754bcb588cac21fe4bcb596158c15a918eb55c6b4594bd0b74f4ba852a1a4753f324e3)
(k 9 20 0xb8ac212f2f4868b914ab18678d11727f8c6a622c68e8568bd21aac858d1d2b27a82c6739591ea688689c623a4c4d525c262474d3069a3a6a86992f3ac1a67a8d14656f0e70499aa5ad2f17f0e3324564d51a233cb713123a3d4d31496245c4978b1aca564594435a55dc5dd230d160c3d56b50c4747aa325d8a08bd0ad5941c656931524a911d36a0658d56c5314347a8434ac9d624a56577062d492f2de9ea47412350c9ab4698ade0979872f25e8fa0ad1c6a48a19495f4f507d29419e569720e32b53103e93130e758b94344dc39c5e4d34c51d2a43547385c4bca1a1cec386a95a988464cf2464c55914a1aa4dca9a3a0be9a691869ad654c6889f9ce33cf51350e725e2f2a992532c48c979c607d196494bd17d3d45c99e23a649d65daae15947486850ce31ce2866a89fab234aa39492ce54c971490f5262ab953073aae8e9529985dc7587c9726588e8d1979564d513f2c66893139c7f8f50cb2f47587f87f9a2718ac9310af48cd5098a1a648c68665255f4b899ea180c93fce319932c39ccf50c7f17d2463fc594ab93613f2464d9aac48a98ff0ff2627387f9c633c648ac9a29a82e50d09297a488434d528617265ac617a2e415a5c922ac8c690d4c42b25e84794326456833cad55c659ea11e1f233d570cf2ee4fcd51963cd1d34c4742e47a9a61233d47599212f1993251d38c2ee7a8928cb1f28e99e177564d146455c3ad7718d4c45f4f50d317f32d1d02f4eb1f45c8bb9ea1962b492a3ab28678738cf32c7c8659c617750d7d0cf4943d47189898532c688e74bd632a54b))
(k 9 16 0xf50a197a6343fd0d3024756505ea823ec3d4d110d1252f46256d31aa1ac632250cb68b6af209f9b69284c97924661d7934c5f8cb26497ada1475b45b4c0aee4bc26ec0943595253ac27e6d86957927eb6a3a5e8bca621c62fa75898a3a2a6474b28c7a62bc89fad6648658e309197a69861d231b62da47468cad324474cb2645e448d5329c24669848cd32dc658b690736d6b036d432f4644ccada28e65a4a7a833cb92ee0cf2e452ada68aae107286282bb93f292b18838c91721d6b68b69ea4755313f1531924348e851da50ee2eebf85eaa6b69d610734c6d8be99232c2f5773d463c38c474d351cbb8e71b6988529070db4fcd09311a12622fc9f9a65c8738f5345574cc32c3d412f3acbd1726358b0f560450433d791a27faca4c425e27e6d8c9594594f316532d1d11d0ad3d43ad79071979325310698cb4c53305e4bd3ac7aa4a345570679a24bc2f54117d0d14354306797236c63c758e31a61d66797a3452558d4b))))))))
(br 117
(br 159
(br 156
(br 174
(k 9 16 0x53c68d6333e306cd98d2ea27660d731231a6c58c1afe19e38c17a918ed3157705a98310d304284bd0e8b065dcc5244282c59830185773065eb0a5c8d198b56418b745832eebf8bb97f0c718ac18fa5b86383e9522fe1f4990911fe5ddab2aec58bf8c5b064ecbbb3a5e83cc3e9a9374488b72c45a8698699665c89e8cdb0a17a7459d18511a5c87f99b16e2fe62d236a4c10b1a7660c60ccd9b633a62d230aba46bf83e9235dcc56245dc868c29736a4434b92b211ac585dcdd1f46a42dcc70c29721e62464dcb76a4c118331616e5997ac4833c588b0ad266d770f316eb9829d5716ec59a6058aee5fc48d831b6638918db29c58cc5879aee2feb999e2b2306b19730ac9e630692892afebb9ce0ceab2bf97318362c39c4dc598cd16a3e8b9962bb96e62b660bb9a6234c11733364ec5dcb9a46628614918d35dc6159b2de336b98bb9235fc1a6bb99b0ceb36acb163664ec34d77624bd18b1b318ebb99a7782a4dd18333460cb996e07196e9b99b22234c31c6985999ab9aee0c1374166314c71772e65b99a2ee699e631262cb19730595631e69b99b0d4b66685731da142888cd9a6bb855d9b2eeac99e1ba314b98bb99a2e669a76cb8d4989030466a46ceaee20e2ee58cb70bbb3addb0631233abb9750c760d970b71690d896e3c66ecaf5dd9d19d19d5a507071aeeab8cb90719d5a441d8305f99a1626985899ebba22c58c58dd3523a41225b98a18b2dcc6842b525c8c590d0cf6742eed0a22668c59a90d4b160dd62ccd675075cd5f)
(br 167
(k 7 11 0x4eccd8634bdb36ac82d2cbb0a2c2bdb1e31ac18c7b1ac2991302584b4aee10d5a58902dd8d2eeb4866d8d585ad15b0c7a1a18f33450cc1635690c599b2eebd8c5585250dd0cd8698c296ec79775846241a65bb1e5dd69435a5)
(k 9 15 0x1990c56043d57539a39aad92f0e314334c669752f43d45a47d16514216359543334c2b5a30218256c4455f5d42dc638e75a41ceeeab28689185649b17a2466998e28414e2ee7a9a61a6ac96e2867385dcd338d3d0e90e956421a5b89b3045648698b34c25ec58638b74343fc5ba86284cd6342aebd9730c71b658d830ceaae2ae698d68ab8e70b72f5a5584ccaee30657c302d2aee66d5919b1ce5fc9db3aaf95915762d7b19b5cc2cc39d0d5fd610b75dc63c34d591733162c286abec0b1a2ee564a194b2b610d6a4da88697765d5f15f19d34c2e4698e343439d4368d753b443460c6957f31ab2886b1217f0e75ec2e683b16c6ac22ee674a5836c86815283b122dcdd4ed5b61458c17a6db16baa820dd29c698605692c213eac8768e918a43853aca678b19810b7b3a605591232beb29732fe6387f86eabe302564b299e9b8678c1286159304548c7374564c539cfb031ac49831bd342678c10e731433ccd6757719d19a6358f52d691970cbb12b1983032ece9631da678c752d775d431c1772866797a304628c752c18f33d4b3356f0c0b1227a6f46042f466a76cead232e17ac4aeaad8033d432f450cc11bb31577674286bbb1a2eecd8ce8c59a6c7ad2ab835217f33d81304304b96342fe142adb820b72059d15b0a118d5fc2855b704ce95209f5ec56cb72cc58c33c2058f1693fc5b9735dd433343a40f436867aee60850d9718e34c6096a9e82fe2c6c799e36c2b66d86d98f33d8116e6698a0e96145dc6f5b167431ecea8618f2fe19a2e667aee60d430c7182748428d891aceb520b71de234e960437a3698a3ca674a1b125eaca19a2f49d8d6b16166b2829c3cc9d96643426e62cb32dccd1c61662ae9d98b34d7b05eb16778c558525)))
(br 162
(k 8 15 0x6785ba5e16e2fd570c1284ba8594cf50c6042dd652e219d26c4c992b29574bc55d750b29ba2d4bd87d3cc5c4baa86c385b94306e85b99aab89e9432fe5a4c161ca70bb810a5bb22b1a865fc50c39d5b3cd330f350439a7481a660b9a1f55757416eb48b4ab213b2dcac8d88c0b3abb8acabaab8a18acaba342b6817f5655d55d9d30419a2ae5a96e2da60aea8c82cc7994716e0995944985395d39cc11472c463c548f328e574b534c26663869a8216e34d5d3a42e4539410595972da60aba18e2eab6862ca92dc63d433b4db0ed1521e63b45c4ae9590ae90a305652dc142b8952d286095d0c72a59703053363c2a5412ba20163d8b5b416e2cac3941674748b286db36ae9a61995b4c88abae25a4ac96550cdd0b2aea0abaeac78abae21fe2d436d9d595871431492dc468ba952768b98f32b205bae6b48a151d330ab98234216eb299b6755d33507)
(br 102
(br 174
(br 136
(k 8 12 0xdd2ee11a2059d1720c96744691e2ee868674b091a27cb29662b251cb899d0c5a66bb96510d10d5dc5982c4b762c234678b723db334c33cc08ff6fc9d9470c760c588284cf17f5cd772a46741f47710d3064d83e97221a5386991e2e6324081675732345dcd32ccb765c181734734bbb76c582fd771bf41c2c46fcf193e1872dd232ee4358b2cace8ce96505fb3abba92af85b8b10c73062e262cb748c678c19fe0b72aec5abe5642dc734998a92fcba839ac59a53325f94217531c678b70b719e2a4bf6743a65b8b50bf27cb35dd19)
(k 9 16 0x17f3165dc8f21aec8bb84091a21a548c91772c4b2b3a1232cace90d0d2aeec5aea0b333a292c5886b02bb8c3b4218b185715843369d8bd17f316c0abe68448d7117158418a91ada16957d0d0a11a5434b08ac8ed16e434d0b16bbaae2e2604ccaca045a4613e48d5f181435571614ecc1843491aaebb891acace85850d058aae332bbada28e0cf2be5859b55c266abaeece9655d4c10c39775843057f10d5d46045dd831a6ce8305570b7182ce849949276b0816ebbb3abab4a16543430286aae2b26859d65c162244508a9192ce8c108698218e2dc5fb3aab8c698130eb08ab8ceb025cd750bfae659ada7986082259b1590895c49d8b9b06cb823c508b365c9f1831974ed6567451c675a519b33acbafe2922e251c4fb3a32ec18ceacaba8d28b9ae2b08ab82f5ad13ea39591810e8b0ea497360c35a61d9d4ed6d17306049f6ac6ad832d20855cc9d8d097a4689dacace8b9aeaafa0e1a162c604c38c1b42302342c18d6b0ea386b4df9835cc285875c4284b499d15717ac385a4bd2cc31c598ff5cd775b42a448c46867aeeb684096e6286856d18b5c4b29a630e2fec182dd8b0f360c6a4c0afea38ce97f11d0a148c62cb5604abae20c0a8ebf829c63a8e48c604cf55c5cd3b66c2dcb983cd815fcceaca18a51c918ff0bf26e58cb70bd2845945b4a13cd776cc18748cbbae230e5fcbbae62eeab85dcbfb0219e674bbaaecd8b98bb96ec1a3235a5c4675830d7b02cd8c0a7615233a5baca37abb8152d7aca0cf605572ee4ec8f02dd8328ec09732aec58c08c115229c2dcb51a6868b28811774ec3cc3ccff17123a302b299e1e63fc8d08d2dc930a30a933c33ca71a4c50c699936c36c664f331c27da10b9ae25943ccb9aee6786d86d93e2ca3426759b33cbb947604a165d25))
(br 186
(k 9 15 0x1fd0a1ac2d68a92923164448385ba5e16e1dc97a862862dd196d411e5b92f1a657cad83e8a14642dc8391925ea19ea1a62a46455f28618f29c56c9b2dd0d0bd16e4345185b886a8e36c2dd2355c65c5b9190b0a1aafa222c260c6d86daca57d070db2be58aae91977073166b28b88bd24cb70db16e51865ca915f2dc5dd194447d09f0588fa5ba861577f4a49ad63d5723c4c5111812623e8699192be598b4b16da9d135a595111494bc2b65b95f41c2dcf33d457cbb8f314931e97a861612be2d25858f2dc79a1a5ab0e31e286ac85250766c97855d495dc1226047d0c1222ceac218b2c2292c093e292978ce9615dd8718f0afbb6d697705fbb697ada1ad6bca18a1ada66c2a4a1aee17755c63cbbada5646b56162c2b2304b09812f45dd990c0aeea48b6952ceb467680fabb85fb162da8696e33a18f2dd0d51c1692dd0d57c30e2ee172af8b8b1e428af97a524b70b73fd4309b1a6142638bf3cc51cd682ae5fc9f7458f1ad60c3fc3bd471a6cda0e2ee14727cbbb4a1472c456ca3b5a5dd970ce96e60d190bd1d12d28699157d114cc2da58d2f1e6a082223d5775a4b18d686b497adac199b56c62c8e8c7ada4bc634da8b6b72684c08b4b326457755c5b488881062d8f5ec778c5ada5e8a3977435610c5ac258cc08ce9af55d7116332217ab085eada18f5a59d50465ca185b99d1231a952cc8a8619118f52c91a862dd975dc5c43bc664a923c14ea59af1dd992e216e5dd9150c2dcc8a1a2f614ea196633a6e4744a92851d17b08750c33cd319717350cb758c34cd78da9912a58159525)
(br 198
(k 9 18 0x31eabad20a12a4ed2e25642be31ebb8b49713cd572b22ae83a6620eb28a79590b4a6214231e58ada336acaae0ed2b283831eb496e594564c78db2ee5b55f3020c2bb9592e25ba6614276aae5059d1712ca5b4a0a5e0bd5a4266b4b3a1692d4ceae2564b2a86428b298f0b2a8624c1874345e94e31661cb51da4396307c91e9b8595872ccb71714bc63ca088b1da2d4599e618b1dab885a8b32f507584246b68c7ac22be5b59d1615942cab0a0e276bf891a8615931e246b69771c159433d6355c1f24790d0b74ec435655843fc0a748d5733c48cb73065dd4353c6742eeb68b6abe32e5b57155c55c5eab22eebfa6617a53cbb8508bd2ee2a5570bd58417eab8b6942b884fab27698221a46463d6925e56410d57cb8ac22c257d6961c2c2b885dcb8b9aac9da2c631e322af850de5316675775a4316bbab29985aaca88858c5058f13b5dc2464ec9f0868811521e4508c721cc7aee30e2852f55d6d13b0bf31e23a66ca904e92308f63ca95dc23c8118f5c45dd430c79435dccda1aab821ccf05499e538c752c18b55c8f1774345c54358c59ad218b4640a558cb6888b163c8c15c42da5998b20434c61d6d43561060869972e084f8228875b4182228873bca109f0b92d20da6099e1826d84096ea184dcb92fe32232ea797f6bc4dcc78870cf30463d5728410ecc8b71c10b774571322a195212217e408645570b750ca90450638aa54860b82508b68e89cd5dd71674112284284a18a9304cf0870cf1fe21cc127c4dc4396e868498839b620e4f853a862e21b6409432dcb359525)
(br 180
(k 8 13 0x2dc4cc68cb98798538bf0c25ba66abb3a2d410d55d8f1615dc50cce83e55f55c2f47cac24bc30455d9d5dd8705fd472f457c5898f55c57d431573cc16eabaee99ada2220bf445a318a1572fec394329c4345fcab9821b62a4645434454f177675651652da31e2f56125ea087a8e29990bf4bcbbb1e0f55dce2b2260c5047053b1ea31eab8a097a2ae63c55cbd2e63d57768463c63ca70799b367ccb90717ec792f5b45ed810c517e41d3b56c20c29d111665cc7a98f5dc66c6057109184d8a734ccf11d2fc34cb763c63cc5a5e16e6ec14edda4613e2665ccb72462fc9d1ea2464cd8f5dd5767431e2a4435ed7045dd991971d92a41f4cc8817045eb7a332da8e0ae21077748eb2231e2cc7a815264b6616e3158f1b32cd1d1c12eede8c39774ed9d59525)
(k 9 14 0x20e1d163cbbaae25e55c61c41d5f18f2be5dc97aaece9dab694116305097351c5ccab84d95b1876b49f25ec78419231872fd771ad25eb1ada928ad92f18f30612332253aae4bc88b0e50438c549c63e97726c4ecab97e14b1f4a76742e655d770835b46d94215764452d970d356c6456d23c2f6ad8d32cc3fc52cb98ef5dc3fcbb94e55c2ee8e8549b65ba860ff0b5204771b618f5dc5ccc3ada508204772dc13763d5b30661c31d572964998a92aca2caac841c99855d715659d0ce95f41c304a398f14716e31e79a6615f27ced55c2becea5e1f20c12f4ed58431eab886ac2a7ada31e69455cf31af0d2982a7ac21af2a40fa5a8d7a62d190d14f29d1110d0bf16e29d1120e10d58468c88961246ddaae4bc4441b65ba46bfb0eb282d4c50b32f45ed8b06943430e48cd08c5a8e46861c8d60c5cd711910f361cb98b0a4631e9d8b9a8e28e61d8327c2fd2f5b41d135ab9ab66459d0b71de05bb2e2b65fdc115b0d9b7ae0aae548549af3048f06393724c2a424d8f33c33c418c10f21525c9b62dcc50ff0ff65cc393724cf30ef2da918314b69e66d833cc52f65b58f28431ca589b96e644bf866cc517ab09661823726456d036b6a5486096e1b331c1e4b719b33cc54356549581)))))
(br 96
(br 174
(br 171
(k 8 19 0x1922ea2855910d116c48629650cf66ce72ee1269d8b68b6a1a2d4b2abed18c0987346276cb95f0c533a3b4cf2be4ec494db28e32581181474acb3633a58577086abe5dc604c55b436c29cb71ce0d9b2e56466d8922c5b99e19ebb8929752da5dc2c4b713ea3b1669823ad78a933a624a10d31b316ec49d233ab68594bb9a637e56c4445b99ec48c094709bb02c4b2e34ab6a1a18956c312093624c0b66508d296ebf8c0ac21b3604acb3a2fe5c46cd6508719ecd95965c61cbb989302b698a7984f8d9826ebfb9a675892da564f319d18a5b418ab496d62ce716d316a383148699d2dab4aee16d4355f4cc1616245657f6bc312c097f2ee5659d0bf84691e5dc50b3ab68b69810d362457cc48c4ada67a1a2fe5b4bb85c8cf1ab5b58931523)
(br 131
(k 7 10 0x6049d8448d32345aabe5b94216e598c6abe599a60b5694c50c5187306ce8c1b16b69ce2daa395f2da60dab16d4ecc0a3a0b71b657c9dbfe0ff3145c8a10d31ba449cec4862d7133ab68b6b16b48604b6b06c399b0c18c1ab24ecb719d306b6b4a1b6276c18b698b375890c90dfadac19a357c9f09d87fb0658c88b121813cc604c3b062b22b26d8c19fecd93b65c56c5bda92c65fc16eb1b06565a51631636a4c299d13b2c6d198357d65)
(k 9 17 0x5b9471476041832be5b8db6041fe5baca0d32dd3b624266605896745bc6ccb6a8e61c2dd770b18dbb169198728e24651d9b0cf5dd811a93025b45b5772f466c62469aee9d8cd9b32c65dce7584584c296d0cdac22465885eaeece8e72caba861d472ee60cb28b8836d7165c738cb87fac65bd6528e60c28d7778c1b6c08c0ae261c39d831655dc67b66628d30c5b521235dd813bc0ce90a6d9ce8c8b8873b0631661d472eeb6b762ca36667853a4660cbb85dcef32e33a61d6d51c1266296d0b698ac19cebf851c605830d34ec28d7765c2f4246c0aee28e5dc8d2761722f462aca31618b2d4b298a738b89771772feb2a3ad9860ce709f246c0a3218368467448d8151c675710e75dd6d2dd250b723219ec48679895fc3bc8c89b1ce2dcdb18713b1852dd770e71335dca3b16698b79891bb312c297f16359439d830bf10d34d7779431c39c2e273b16142639b61b6bf85b8b8989214cf2e428cd795b067a1ad1851de362c78c62d5f61411e5dde3674166166c2b5e1856c4c4975166c583122093a24646b3a30e316afa1a5b83bc770c3a4657cc719e19ebb89d8cf29c3ece70bf09123c23cb90bb93e594b31870cf57d0d2ddbb0b898948cbbafec082fec699939ccb977039dcd62c9eb4a05996e7397f1755dd8509f1ba027c44b164e96e5fce767434c5bacaaca2221a21a8e8679721420cf26d9d0cb84da6e678c743423a54966c4826c5ca1a13a234e915910d122c48b917f47421ac4b025084f90d08511ab296617533aac8b2b521654351d172d296e2ee3a462461d8105ca22bb85fa76869a616a21a48d891890c3b665fd1d2ee5645fc625972eed4aca35243421ad9afec089dac21a961cbf84caee65cc0b3a6289d8bf96909f694bbb3a09195ece886a76c38e75b4f3)))
(br 180
(k 9 18 0x2e42de24da319e13130a31da32758d0ac841da3604954f43464aa3a0c099231c9b2f4172678604ababe2dcc743443424c5bd65474c50869a615734cc1a3a2aeb682f5612ae1cea18690c50a355d1d3741a659486923214598c293ac08c293d21a47416e86855c9521a8e88e9ce4ec24c8e9f214339c8893ad186797a5a94e16d302ab99e468c697a314286f293a1c12745eb8a091b125dd8d6d4584b6b4a2dad68dd0dd594c287f9230d35dc3fc5baca16e65cbb8b6aae2fe55c5b977594cf0499ba33cb68a763d0d53c6744e888a1a33a274e73022d456c214c0aae0a939d8b2fe6151d0b709f56455caf9810abb16bb9a62be3025b8ac94f5bcc719d2be1a65dd5718b16ea194f3027384c51119755ca794336c55c6d9f2c68ab96f17628631aab8ab8a398341ca19ce5484691d30ac08674af18d31260557434374418ab98126c31ca71665eada18736c51c435b12a45aaea998246b09430671f2bb99e51c2ee678bd13a5fcb098e0baa8e5e93d2da64858417a53a867f93b25e6e850cdd2da2f44e9ce7d87c8910d314336cb918127608f604cf234234a194a2ee2ae2f4a508d2eec08529810a556ca593ace827c604e763c39d770bd60d6d1712c6302b2858ca55dc5dd6d4f456cbb8152ab84f9a6c7834d575c4bb98323c13ec7b1658c29c73a962962b6c79772cc14b2dece9a616ae0831cb35ed6504ecb2ab652d9d3151d0c686d56318ac085c8b2b0232e8e8abadac799e60c58d7743525)
(br 192
(k 9 15 0x23a58cc68ce8c4a1aba8c6886aeaab8baab653c12355cadb7210d1f6dc8e753c33a5d4ed17556c39d4f6946246cc7058f55c3cd0d2462aea38628f318f55d4f61c3b499899b3a48cc49750ed13e83abeb68928699253e41ce92b5a1a6c289d8af91a3141b448d5f3e434a468856b56d13b0932be1b634d3b614ed31a3a49296d1252558b14e30ece83246793618e538d33ec1ccb32f42345f8c70c716e336695570d35dc29c7dabe67a1ab0813e5dc73b0a7684ecbbb0a5e8ce8cd97f2c239cbb97a5c45dcd18fb26653d856342ea5aa3aac8ab96106388d68c21ab09592c65b85dcacb4628e5656134cb50d2af6564b19570d2ab655ca90b758429cb08889666996d3b424639d6116151cc492f3ec306ad97b17752cab8d997b58448d6d4953d1af0da234382629af1cd284255314744c4bd0b70a12625e86281ccc52d4da89e8dd94b314c1b826151d1572c2b690d61c26cc388e85b9a30b727686886a46c39a6538b687497a2ae31c66c66cbfa46246c7863ac61232a46298f16e9b99e86a9e08d27a8897f0bd21a5b4468c518f34d61067a1aba92f3ec1ad2f49ea4660c16a8e98a23a3bdc112308d2c648c52cb18baa465499e0a94f460d1d36c24c5a8db19b1b4c565c58c39cc55ec55cc3ada31e2dc23a5b9874ec73810acda7a5b45e8c536c3a41b50d48cd349565)
(k 9 17 0x2226742de21a50cb89776946dd2553c3b4374678d597a16ec78999cea18738a741d5f5b457ca7876b4a30e53c10ab68b69da53da55c55714317f2621431435dcfb6a419ea1b52869c153c2345e91d17f6a453cdd734434c39431f6b68c48a19f60c215450c8512a53b3ad285a8bb97f3ec5b5250bf14e24c7f86996e36c55ccf16d6254f6dc222d1829cff09123a4c4b550cc39251772760cf494ff05fda9494a196d48d4f1b6b783eda918953c434b923a23a7c8738d30c7a3a5dccf14336d2552d651711872daaf9574f457c336a7aca29eab8b69ce0fe9d8ce88f0dd4347d9260b724669965276374374bd29c61c312d48a7aca5c5a5069a1a21a18778565342d29715b45c5c9214246538b29b62e223457cdb3b49293b12533cbb0c797a59473a96352352c794f2da12563ca78c7ada5786d87fb52376b6aca4ed6f5840bd55d7b2c25fcb78b0aca614444918888c70a15dc9f27666c50c5dcbd2c22debfaca222739f634a16e34ca19ce66cbb9da2be2e25b4bb976222b7a6619b58416e5e8e750c694bbaaea7ab233a74c3a699a3a2be6a4e99892f455d7b11d2d455c3b5a50c1b3a55d870ed57c312aba46b6816ad197a17a5c43cc69b0a17ad1873ada7688e8e718f66c2be5d93e2d53356444416aafb1263c2be63ccf5b44c55743455c3b4e733a15716a67a1a10d16a3ec9287d9764d8e91252cc50c1a4c729cbd5843ec262c3a3a0a70bba86584cf3ed0d0bd0d317ad483246da865ec63ccd9a68e82851d2a52559575))))
(br 174
(br 84
(k 9 16 0x17a5083e99224657cbb91e2eece8bb94762c5b4dd0c49ba8688697219d1f49d94714760cb88c1ada1de276cb86cdb11b3604ceaca18151d831471470e36cccf5dc33c5fcc599d36c36cff624bd1892fe52d7f312639b6cd86db060de9d8324a33fc5c547055d9b24cb9824d811a31235fcceaca4787f9232ca5c4a39466785fc63146bb98a302674332b299251cb88428c76240fa678a15dcb74946945c5af2e61322dd7f09938acb8685c55b45fc604bfb2ed88868c95d42ee302bf86c45fdbd594c19771cd3ca7157165cc52da928c08bb8488bb9836046856d4341f5653141f4c91bace85986d92309d95736c5dd232fc30e92926162578595250874ecff1771420d2868ab9162b66cc4dd812ee9299e1267398a16d27636cc53422dc314ff675893cc16e538e70d32fc5c857ce736c16eaf97733c6243e83e83e96eaf9830a31a6bb867977284bd0af85b873597605650a127c7d325110730ba3064c9890b69bd5b56918318366d7f0a124c9d8c48d2379466285b4ed2ec5b4b70931813b4b18a131cdb0e713e1b6c497231213b58c0a08def28b193631dbd09b14244b066d89f2f451c62c3122e9473159b2be2e4d30ce8dfae2276c4ada132116c498a28426428cbd1761b6638a38bb18e4f8b68b6b3a5b8fa6e869869b125a85c47d18103eb3ab693e15b60d1d0b693e4755f32507)
(br 72
(k 9 14 0x8885996e2d414e5b8f334c2e4cf11111136ca11571e651c235632e657c2cd772ca5c96e28e4f85b96a1622ee51cd309f57c264b509d07b2d427434caf2c42d4a12dcc709d0fa6d82e42c4b71f43125c91a284cf3a45d431c55ccf1f4598c48ef13b2ae698ce8d32dc6cc684a3b2e28eb685096e2ee66c7fb1267a4a19e312bf869aae14634cc497e13e33c5096e1f62fece8b731c55c166c496e6da2215f19b51cd30fa28466c2858916d14244860ca159428458c9b1f422463565136599b68397a2aeb69975a4afb165dc48d871775cc388e92dc51c918e91462857f1771d216ea393b0b728c29291b12b08684990b71fe15733d2316d29e6db120d2886b66739320a110e31c5b9b6c4afe3125945957f3a45fc55d892e64ec356366a39ce5cca493b5dcc0ac23661c42dcd99325b45bc6d8cf07d162b6a46ce9e604db4631d9d0730c71595959d2644ec5fd653a461cd096518533a7fb12276b087696a838918f328e3fc5fcb719d0bd2c6c48ceafe14f16acdb025cc1e648d7f59420c204f316e28d7733c53c7f8b48868869e6bb85bae616ec18c09895fc37ac09892d4674346c09893526757f595b31bd29e2ee5ba320d9aee60c5bad221a53d875b4e7494c5)
(k 9 19 0xb94cc4982e9e617f33a604435893cc991a13525c48c8ceb32302508498c71e61a12d22e96e5c8bb97f265251bd41cc50598aba3a1f4ac8b9302185331bc166589425b85ccb718920ca79fe31253cf30b9abe4f9d230226caf83d9de08939ca091d30216e20e2dc2fe58c9b495bd05ba4aa7b120832e6838c4a22142928c18c09062fe999733a4ef0cea0eaf97a14617a146508810a3174a785ba462485091d2b228d99147069132284a36040e60696f525604b905bb3a4945cad2629b61463022e4604b32dc166a395f41c2bc83879b121e6ab8132739729298a16e7682dc8d1b628e4ec5b932314e91111e61665b8605112e4b134c12351cc19de20e62851cef6048c95f0afaae28e57c57d81444b1063a0e3cc4652566c1813165c8b99d25b8d31812ae8c93e20e15f13e839751d2cdab218a2dc5a5570c1afe18ac098541c3a45b9575d460c9da4a8e99217155c19c79885624625071893a457c34acc84455f1d16959d1d1624b496e0c1971444c496e8c8838e9312264c51f432e362afa0e6242fed89e6d4827d991571116657719d332bf8799070b71ce88ad2ac9ba0e920eaf83e99e173079a6e302b98fa57cac9d20309813125e9426781f4e907d1425e9c65b9191850610b13a4551252b2cc9690e96042cd1d0992e4d31712b223c44483abe3625d4749570b2b2e34ac1871b0e2e2c58baabe5b8838c59972dd811f43628897213e30a18e2be83972b295934c2dcac827d11604b08cd89f4951912509b2dd1d3246a424abf98307d23a39d710e920ec2b622ee18747483932132bf82eecbaca9283e9d2cc8bb9710fa2e56109917213223a50892c483251d2b224a5c9615a46c48389910762465c5fcc4b667980990f637a2e972d99ce33c5b8711429282343e972b085b8773a581314b5)))
(br 180
(br 84
(k 9 16 0x17ed28bd2ca2ea868c4a7a634b98a31a6538e324614e868c961c1928e84c4b698d18f31a13ed2b3a8e9ba2d434c674dd435330bd1895b46258d53c474868c4a8255c2fc5dc8e98ace86e8d296d31434c63a1a998594c51ba21ac696d53c1ea5a9415d4f305e9fe2ae5dccf06e8bd29c6746e96d4cca796e29eb281a62f4a72665b8b539d430deb12374ba84ed5b0bfab65e85ea8ece83e9723141a63251d27a634b50d314715f3754129c1cecd8b52b64ec38a9e8a1b3a2d42156d2ea17ac6abe2be67457d6d5058714718f0df8b763cd9b3a51cc19895b45b5750dd6353341c11d325870b19baa0a5e09b2b61f653ccf14f36cbd03eb3a64a2209333c2dc9185b9b62ee58ccf2e45b44f4b53d448c246bb989123594c70d32fc5b4c785188335e3e8abb162caa19b625e36eb199b2ae16d32eba8cbb3ac788698133a50d6518f1465cc21d4314358d7733cbd18f0cd9832f5bd27a37ab2855d8f0c3aaeb2a3a31e31e55d2f19d4756d3243028e90d1815b455cb897b30263c6cd650cf43417f47565067a1ac79776f462455d8f5b59d31525)
(k 8 14 0x20c1c4276605570c0aeea5a4a1e641d85314588629722ea31a9289994f14349422492a825e88e8ad94b494c536c10ad2892b020e73cd4b0999432dc624c789dade52d250519f627692a2208550492a0e5e8928a31253ccc508517a444b134c61417adea4a24a674aba7a1315d5ad0c2a4a24abaa3a30aa79920c541c33a38811440a663ed116342223cc53ca096ec6a1a4f4dd05ba3a02447d38cb712526cbd232092873a5e5ea860a1a225eabe46427a4a89897e5f912d2981254254a721425453ade2ecbd2dc232c68b718b4743cc5ba1a51cf933c2ea8e87984758b2dca19f212a61c92a7a2ea24a8e8494916045ca1a15726c49451841d3116120e4296e246a192a24a16e8889eaae50c604b7a0ec38434b7166ad97a6985d4c29ad0d69362dd2f2f420ea19872ae37a615252c29e8714d8a0e2ca978c8aea1a62dd25474c90604624b76150d02fe92b62b2848b126b51d314b5))
(br 90
(k 9 15 0x10734c911f22e46288b33c648e31a618a5b857c911a65e834c9118a86b0a31e20e55cc7b12312c39b1076a0e2be978e92c2c289790710717a3a43a49793ac2b5aa48769a61a6d991963c33d890cf0953b55f0ed2e42dce30868d31c62dd5f17a63b1a0f32ae192839da6b430e9898d3628e9255c43a40cf5dc73b0a8888684f9d2ab85b8cdb1a1e64ec7186290d2dced5847151d5645c441c928fa2443a4c91424c4b711a24a5485b99e16e6997a31425e3cd5720e6443157f0e69c131455db10c930e9793218a65c3e42a4c50cf16e50b8292856ce725e18a7989b96e1a33158f0a13fd89475650639611f64949b0c70d7ab6564325574443a5250c3992435612dc32416664b7e2dc929521612b67f9236242a45cc4446255768cb096e16e9299e21a2ca2ae23d7706d5851108f3cc51d0716528e928799470f356cb89d21d22e58934d3d028692a5ecc9ad0b71a92c25644907d2bec08a92f425e41cf53b42f468c5085eb165b85e83251d4944756f50c8c89791d11d494a909797ac68ab95b2c25650d0b714215f444fb15950c50c5ba1a292549da67820e3e8912f4c492f0c947413e74a1a0c09da889070e94355f07191d11d4c47d21a0732464d9d21ea3a48691e2de474c088e88e9ea274bb0c0ab286885284b71af0e309319259a5e2dc508fb4640e34c43e8b2a4a3ecbd0a49663eced31a16e869526381ccf5055d87444a18a1a4a41cad97a0b74442dca30b71115dc8f1e61ea39d433b450ca58cf08f28633cf51e634661ca314719e92a3a11157ccd8c7ac21875bd770b705baee7695b5650d34d75)
(k 7 12 0x5b8cf13a869724952f59497aae444838504e32dc2dc9294228641c2645c96e2bea08fb147494d31111430c7a86b18cd98155cb695b494cf04cada31292860525594998b2a826d97a2c63161ceb18718c70e333d770cf24638d815243724f9990cf39cbb8bbb420e736d832be5056d3b41f6979330b695f4bced07d2c43d498b3630216e99a3a31e9284951d594c9))))))))
(br 153
(br 131
(br 102
(k 9 13 0x50c17eb9a8abb85f89f56417ebb858afe30e4f8a2858aeac7a922b631eb69692ba0bd5dc4f8c50bb93ea1ab21525642dabb98f215450d59875142eead8ac93eba8baac633ab68599770cbaeeceabaa49fe28627c2fd570bf1775656f04fa925156d0c5aae514a1ad2142196187524b708d16269b3a2e26296d56c60c65d7718a2ee698a4adaae9e62ae52465d5d1572deb88ad85f59d2eaa49fe18b2e67fab228a292ae84faae1395bcabab2cd8b68a4ab250d8302ba4f90623d971495b423c61c9f2e6a184798a0b72a4d35dcc309f2b233aa497105fb3616d66c5c460aae4f8ce9712c42fc62c2fdb3565775d4a28b98d6afe32e162b98ce99b5fcbbaea061362ceb2217750c2a45eafebe8698428ce9a65e97509f0b113e5e98208b0cb5d47d6b56d5a42dc16e4e9753bc34c2fcb75dc62cce8609a95fc8d18b0cb16ecb8c59de4f8604305831755fd9d0cb3140d355d9b62d6d57547051c5d58f2de5e8b104391e648c334c5742d2c684faba12e61d452a4192b788f34d9706094e25c322ce83248f63cd315712e4f85bd9d51cbb98f1866982a4489160d321c4fb1eab96309f16955c659825f85eafe1bd5fcc59915d56d0870bf0b497525cbf8a38baab2b790e5e85f89730e51c9f04797517e438ba93e64832c8713e528648a51754dcc33bd53)
(br 162
(k 8 15 0x1deb4859ada1debe96217d2a49d16a13e5b4b79da658274b73a432cbf02a6bf96f1355dc1deb491ace8c797d2f22cd6d32cc1054d7f16f65ccb30e1da2e46085fccb5b57707d3a4c30b5152302574e909cb1e5bcc134c31eb78c5aee15d62ca98c79d2d88d296f31e509a565cac96f31a2dec58b7b1e61c4d4cd86996f5642dc69b1eb986987f8d299963d5b0d35bd7d0c70f31862bcd317704eae6a386946b0fac796eb4854c5db1e2a6c58c7ae628e54d970c784cb4a5b854afabb8cd98f61c6ec579915bc2bcc15b59d1630e72b2c796950c2a65086959d2d234aae9632dc0a9574b4b3a3056d5fcdd)
(br 156
(k 8 11 0x1351352f4574b70bd54c5657715e5eaf20b955d7d17d5a463cb98beb0ab1817e2b257b3ebbaba7398a1772b22ea5dd530a916eb197a1575f4c10b33b463cc185f4aeae62bd772b22d2a998a65854d8518d5a41e6b78b7aeeae8be855c3158f2bce71432ba56c5dd592dc5d4b197933ac78950bcb1e77b161793bd970ce8b3604acade5dd532f4d30c78c28774d5a50b763450aee3226356f5641eac2860ab2b48bb82f452a86b18abade5a431ea184ab4a28636ab2be865dbd352132285590bf8fa565a5574dd)
(br 174
(k 9 14 0x30218132c604c95d460563064b0226a6e8c52bc33e58ccb0bf996ba8af2e40c52e4cb112698658658459bace8b91da2ea2bcc90af11662854ca397732cd35b44d45485d5492a6cbb5224a9a8a9874b4a628aa1a624a62b020c52e5890ff16e2b665851cb71754d4c90e924a15eab9893147d2d426a13e648fa1921921a5674dd0b332d6d172548649a64284942359d6f42dce90c72e4314d30c53125a854d8b0d3112ce8b3142314bd0993b4910c32a6192a38674092cea8ed295b314172d295216f2fe5f4525832b22ee62d47694b71770cdb4a2eec5a8e6985fc5dcff17739c1a6bbb36a4855d9b2eeac8eb83bd591924389f54cc18674c51772a6658c919d3742dced51d9715b2f21472f45ccc51593759d1811795dd534d42f22ae62ab617a1a6bb85eb02ce86399d18a74b124e862c33ecd9ce18b66cbb96d3cd570c91894dc4d4bf97e0cea6abb97f0a1352c4b5e19b55cef0d7aee5646756d336b7aa605798a27c2eed79962b26eb2e32e698c08cd966314bc8d59bb336ceada13e674bc84489f5b53551cc1)
(k 8 13 0x322699532f42ae51cbd2b617aa99960f555cadafa0bc97a494d30bd2a656ccb5b449454ccb2fa64827c50d6d324ed02dd492a6ba95728e54d4729258db316f61d75179302ad97a286604605353b43125dc9a80fae08d35258155cadafa2ea504abb1a5a82deab9472c62eea9aea31ab88bc85d5535bc634bb56436eab97515719b5d56f5b44d439c618b7aa61cc30ccb19b26a4f8e08c55f5590e704db365f5570c927c659630bd56d6d604c1039d576cc152be8d35dcb798318d2daa08ceab62eeac8c685fada25c0d3312c6877b3a5e85eadac087791119d2da33a5b4cb63c63cdd04956d63cc92a42c4608c3054ada648b69ba2220b512a6990e5eadea984e8a90b51965e865b3a1a6608d69924e86f4bd3143626285498246b0a0bd6f4ac8c12ee262549815f433ac29ba05491a60834ca18c12a4dd0234c12a4b91a5182628549753245bc6cc2bd9d19d34c609520cb695752f56d51d69)))))
(br 119
(k 9 15 0xad851cc0afe5cd5d0548bcb06b48c7aa65746749899a2a6b785b85e8cd31c17a334c751c2b2639472624eabe0a567427465aba74863982ba868cc685b952afa8619a2a62a66698f27c159574564cd54cc10cb066982196b6aa6618af96e37a2dc57ca399618f1dc32d7f2a6196314a3aba548b998733a1b32ea5f4b984eafe16e16e54b1ea3996b48af85a58751c5d4a395332c2ba5b8ba969674853351d55c9c818772d8153cae8c38a78be97115c3249f09f3041823349f5b55716f2fe5ccff66c1815b54f0cd5a4a181824f96d09f47557066ada4e4b4a9e6db1e0b6a9e608c3943334b495d0db52d8316d18e18e1a625c63996b79870c7ab25c5372fe33637a635792de31636c648c5b1eb49711792fe62c32d8f322ba8cd8db16963d6d1696f49cb162d2c88548c59824e5792de272bf8c8ae21a666d6d30c574b68ae89d30e5c4cd1751875a4bd064ad2334bf9791691b966d6d3049f55d5303156d16d19b335570c15c427c66ab2c082742a6a597aac98116f5b40a98f65e8b709f305592e2668645532a5750b798316e5e8cb0cb60411d6c4bd060b36c0afe04fb16cd9811975e4be8be8c099966d7f55d5d51d25)
(br 127
(k 9 15 0x644b9b2e57c51d3515d15b2ba524a796e30253c53cc116aafafe0af17a5255d62416d304b18bb8cd5658d0b716a2de52cc10bd0bd304cd5d4564b7a8a18214e3345b97ab4a8616d2b2c68acaea28e52c182a38c55a4c78ceab2578a594728a2ba4dd5d2d261d4f624624a3ada14556caeb3a5d4acb02524f31750afa8652cb495d2bc5dc5a4b185b99aa7866ab6c08bf8be97557c5d4a796e2be5d45d56319d5a5432f5391750c56045dd5d066aee16eb78c79770c762473ab69c8c695d5644e8bfaba4d4574b8b12336304c7ada16eb19876046045b43055d314e70cd17f1892dcbd1ce15d2dac08bd3156953c5fc669751770bd1bd36665d815fc73abaa38579730af5a458c5d56f1634e4bd13939d434945dc5fca930e05493a6085b8c1574604bd2da63857c1422fd4f15f52cc70afa867389a96d61cc117f2865e9b6286574574b70acafa15952d8d0a19475bd6d159574c114f2d256c5dc634b730aac858d972feae8ac95d1595f55f4e4dd15f1755b41875f5972be50ca382a5475b569065d4f2dcb68a7abe2bea3aba6485dd4917756434abe95d53c61c1dcb728eb68a78b72ba46857427d491a52faa7b2e28e1bf51cc7ad229ebb860aba56ca4ada548bf81eca72c429c8f0912dd5f0b19771715658d0970bbafe2eeaf96651c2d4a75a54333511)
(br 115
(br 167
(k 8 16 0x1812745a4b19772f29c8b198d28a32e625691392fac096d0628f36255d3041452a5391772d44e8c48c5262609962b216e6c49d1228c9973123056918f4e435e62d7717d316cdaba2ba5f5350d8aee37436ab48b4b82284c59311c132e625793058d0c118d2ba5a462952b6aae04eafab48c150c1ba2c69c89a8a93047044e860ab2c0afa0b96056d0e69851425e4b69822c45a82847d846af25b4c12e41972747d16d284dd0c162d5d44409aae23825c57d6043156d3041813045ab1a16a1822865c8bd2742d44e98abe96d5a409d1428c9353042e58b16d2e21bd2e57d0b917d2458909d2ee62d693155d0b498a18e315774e525)
(br 155
(k 6 11 0x2be2beae8c0b1665caf99d5742b2aeaf2197575713042babb8bcaae58d3915d15d15d55cbf2727987993915257d7515d15d4642d45dd391972f215ec59730bf33ebbaba19f5757131525)
(k 9 22 0x1770bc91d3058d16a0b50b550c2f45aad254c54cc114317952cb932d750b5181181286b685dd435643b465aea6086e86749d159374c10c12d43056d5a413e34d530c296d304cb575110c097d3045f4549753b42b2be9ba575390b514b0bc9a6c095d2da2a4c117d054c8b6f55d314315391712ee342c497d2da54ccb024a8e96a6985a9820b4afa5a8bea7262812c8e84e91d24ca912554c2d48132d8f08f0c117a2e59b16d09294e69aa61a654ccb029cb52722a4d3054942142cb89518d2344e9352fa474cb23c11e50c9d14b474a72da60854ccb2f42a42722148f304db0cb96d6349c9bac789c8b8b02262b48c0ada575bf0ae8a99432ec32cbd274374478b49532ba6595208f2a46996a18b574be969302172bc8b48bb50cc16bc9f0c115d2d2628609ba1422da5742a5693745c93e14b302254d317a57424abe892aba628ae9825a86eb222d232ebe97318d0bd5f5792ba9c95e16e1752a4ae93e2225a85d46056d2f25749f05caf25a98222216eb49756443045f4dd15d5e5390c10c10bb5b45cb1a1353045eb0213a3b4508b917aba84eaba4e467c2e48123a548ae8c12d4cb57c26a5a85e89296aba8a483149167467462ab65cc2a662af22222dd8b5745e418ac595b5745a43b4c69692a421462b022ec67d5d5b4c10af1ba3b4ce8c515f304b1a725faae14217a65cc18b9356af83fb3e2e626252d8f0a960ccf8549ab57ca993e16d4c454ca12fc7146746597d0dd196b6ad20bd5a45c85485f96a65aea2d21526056d1792daba9820ceb2eb68bb860b2ebc860b16aeaae18230616ebb8abada18ac5aba0bc996ae96d0a11352d4468c509f2e4314bf55d8149417eae9e61525746585d4ed185574b50a90bcabaaf9350cb30e11ab4ada6082622cc9f304d30b69826ea221a55d45a4a950d47)))
(br 155
(k 9 15 0x15327218154c464f3175186bb851ca9a4a5dc2ae629e64e8285810c4aae79b7adeb02624ceaa618aa39773055d0c1272b186d8bb98a62457447557119564bbb3630ca3ade0ae982274db054cc51822a4f31bc30461aee0a94954753c604564605391392f4c115d1bb2fe315810b118aab8bd3a55f02850d36c0618db4355d2ea2d55f3a45dc6da4a1b62fa6055f0afafe565774e4af0244c51526d85d4c905095b17d2baabb122aeac95310d1814e55f36ca39820868b55749cabe748ac82757d2e2564c5179157465530ae98a618bfa8e1862b6574db625250baab2232232ac8beb124e45657560427460ae21b35fd8933a62d5d11d5e419a50afa0c1465592eaab9493ccbf1812ea2be3025d45a82f5753351d17524a3357756432e181292d99a55dd7f3120c0afe302a7b2e2fe30257b66625252ae0c4982a79490608c4b7a312c08c4b16bf94f55c55d6f3cc6045e42d559302ab8ce9575fc2ae86aeaafaba2be2eeae8c09b32be63d5b18931eab85e8c336657d594e4b7)
(br 163
(k 9 15 0xb4ada575973360f665ca5aee24ab9865834d773cd352925f4bc847597575571775cc31559058996445690c0aba1962a669aea18234d570d3494302aba6a4fb5e065a222e666d571e6b686581c4cb14e4f8f334c2eabb860ada574a2a6a2e62da674bab065bade169182b68bc8bcb3a16965c65ada8e823a5b99b4345cc23acbad207b65dab32d7506590d5d4e90b68bab0add9ab1755cc29d8719d2da302668b6ad23026155d2c51157c5bc60c5755f15d5dc376d2ade61c65cbb9875a51153c55cae8335692bad685cdab366bb9411574742ea52c5d57332c5d46755d444928659e63560dee182cdab38660c9715d0b35a4fb1695ccb765c0ceb7a6acc0b2eae8c0b320cb575a51253341bc6cccb1e6b498a1523665a5870695b335670d7509f366c392e1bd21abab361871bcc102a55d2d288826d11304fb1831692ea6655718332d735b43023051d2ea574694b695d0304d997a2a5752ba6651d3026586055d3a4614e88e8aba30a5746a4ccada58a22afafe0b721ad28ae8d295217f695695b49a8608c7972172b985b50d6acb4abe21aa98bb89a8f62ea2bcb89522e24f8b6aa616a30e5ccc58be8954748b0b918b334d3086aea5a45f51d17f316ae93a5b8be8c08b499a6f42a4c0b32b68cc96f19a0de548b6a1aba9350b4adaae982ab8609450bf99d57c9aaba748ba8428a919ab68ab99d574f30c126a3342f432c62c7b16e1e655cd3334214528cd06490a335813056d15935a2d2bb82a466aee2c4a9b6608a181114cd0bd19a6485dca9952768c15b4434b6a6a0bd2c466abeba8798cc97f177675691af2f2674b781e669aeec58b689119abf8668274b75dd836949a867d852f233abf85fcb16ccc1abeaea220deaaeb68d9ab21774d432c549815b57502ccd311630455d875b4cd1772fe2ae0c760462afe2ae9ab365f55d494bf)
(k 8 15 0x1625b84d465cb75745756d30e61a222da38eae98d62418258cacb2e9c85fc30426c9f55c5fcab84f9a69c8ab85704e8d355c7a85b4c12849f494db66c13a52d1124a2ae74987179304698928af18230e60c9d0ae9d27d8619a65baee13a19730c574b6b123789f15715715734c9f66c65cb715d5f4b482fd575c49d0aeb2e5785b4be874b1aabb362de6346055d60c314508b69692ba8884e9962fa5fcc68c4b4666d5730455c3d5891695bccd9a6df8c48604b493e13e92b36c3828432cbf2743048315e61c2ae6257d34d773cc5742f4ae98731a928a295d31abf8b496d17f09d6255d13561d111694e5530d318258c5f5bb04e9bb624e90e95fc65821ab4b0a060b2eb49775f430260ada18258d391b1177694c29a11ab6242c42f58958d5d1691695b5874455f)))))))
(br 156
(br 96
(br 167
(k 9 17 0xbf0cb1a64f85f85faf634c4455f11117aa599e14b3fc52c52cff32c3cc8983f861ade3154b106678748ae8cd28433d0d0a1196bc8c52fc698ee1e6162a18cb1ba578574cd9612b21b75a45896163c66d6f16954c2a6db91157c66c44ca9b02352334c0a2232d7733c66c2fa5f94b13b50c2c58f17966db70a10d2a96888cb5dc68cbb8e7b0630d5f3fca70c799e31e15963c33d79444b197e145374fb1a634a2f658d7d16357433d8d57cb7069a7636c2f666cf318f2f2a184f989162c799b1e6bea963022d2c49792ee10d66c5e8952eebe9a618923d6333c5dcb70cd82eec5b4a66cf333c694beaf2312b197e19e634a299b4bd570e92c63b4494494e92f42d25bd7d17d386af96330616ebb8dd942868be8ae98d012a678bd34dbb5f59b17d31a68c33da52f2bb92f55c658624bcaba5a4574b1b0a1e62f4af886b4660cb18bbab2bea226389a8ab9632b228a6e8da6342c25a58d0b75e48d06d26a768be985342694614fb14508d2e462af2ae8bc9432f4e70bbaf2584928af8c09422bc44d5718158c2ded197b2c657cbd0bd39d7d1892f21422b2749792f468c79aaeae8c097d21a3745f4ac9632ee578e08c0af23028697a2b25858f61537)
(br 174
(k 9 14 0x5c959089afe1725157919f67418aac99d0d2ab6675770cdb126ccbe8bbb4a1534355f62c54c5f4c4aee18aafaf267aae2be2c67396515f4ec56cb795f60c5ec6957f169163695771a338623cb313635af3ac62c6c1abe32e5f4bb95f5bc630468bf97abc8c50509e630d6f1790a93155f063ac618ebb8afade59996185564614b098a2be376abb1618ae89791452ae13eac8284c35dc33aacabe638b295327618aab8bf8b2b165e55f2e457cbb861ade2aecf91ecda0e15933c2b22ae418d319a618b75dc5bc65cd34ec2f2b48bf96917eabaa617731669862cceba2a997918aaf857db70cf5eccf97f0be99f5dc5b8c75bd233bc2fc39d5b1ab66c918b18a2b4abf86857b1975f45ed9b0c33bc62cbca6a2fa66d891892f691ade31617f74459b3a196bcabe7f84695915957c57cbb95316f564162678519fe2bc5b8b36acbd15b2a65fc65c7fac61e6b78ad96f6247945c86d82453d2f5a91ba31466abe2465dd7b5942dc67cbfaa656caf8598fb18ab18bf8ff2bebd9ce2b2316cd8d1959246af98918b6f419d5657f6cc316cd98967c54cbe98944c334b155d37)
(br 146
(k 8 14 0xac99a5389d8c0887334284bd5652316ecb89195931c565530851420c6b02469962960871a4cb2f41b45e98e3321425e81ec4506d1524384397a918b7335770be8bd19ab78bb85b96f33c29ccd65c33577595432c22ee31d630cdb2ead9fe16950ce705fccfb3618a33469b1ead85b81a6acb3661ade17956cbf96f5845fcba8dbad25dc5656f54c65c6995358d0713b19b36c36d7d1a62f2a98b295918b5a463cacafa2ca32e918c5afac089a8332bc99d52d435dc54c302b297d65c31ec596f18b5f4ac9a6cd99e19e4ec336bfaa615966d770acb3a634634d1b02c7866ad20bd60579033d431b57d3bc1975f46d1da2ca5a48d0cb1425e85eaf273aae1535dc33cceaca2962c6abafa1650c35dd5b17758c1ce19a91acaab8768cd0652f55918519b5e55365c19e62cc78618cf5dd590cf55c31ab29750bd5dd533bc63c1fead9632c2bb8e75ed37)
(k 9 19 0xbb8b717716e29cff25e55c638e71de5e8ef21ccd1ba2b655c7105e8cd3bd3716e2ca468352b28b2b3a9b89bafa5d55f0acabe172514a916e4bd3d15b26e26eb289baa652d8528430a46857c451f266834c4692a2be36a7a4784a89a821ca113e31cef2f457c978ff15f16e6393737455c9b8b2a0e2dc8d3a417a52ca70a73bc06590e919de29c5bade55c5dcb7a0e0c4aae1ba508bd41c658b71feaf8bf9cea185b8c713757d0d10719661436831c950a11d2c297a16e39c4a85e98e1b53d0af8a718e7fa1a314b50a9b021350c0a6aceabe55d8d09b841ccb55c67b1a54855c5099e4a8d4aca2ee296c68b537ac288398d51414e18a1a5a95f4c08ab8af9575f4a528a368b79772be2ee3992f0b719e9b86504d8e22cc7443519d28432c4c89b0cb22c650ba8aba0e658ce99e538d48c49536f5851a40610d4cb136286538a9853b3a388389852840c21c58d25410732c3fca763465294bd0ce8a76dccb857d4b5dc2fa5dd570c357ca999e2c617aad95f15f2faaba6e86af214368cc597f11117a1661fea192f137434d6b52352738ceb32af85dd8b33a66557083ab65bc2ee86aae57d8115f2de2beda8af94b2a68686750d56d7517d2ae27ac0a8a2ae5dcaf97f18170431a7349e9752f4445991cd4d58b0838ff2f42f49a8d623d9d0cc8bd41c9b9352cc674c55646042ae5ed9d039da541d431665e855da519d34aaf96f1a55dc2dd754d432cbb8c704685f94aab99e86ac2078d810a955cb0b1ada8de82faa197a52ca9852abec686d1942aeea98a1571c4228a96742faab8aba6e868838838e72e53506d1523021d56055f6743fd0d5d4a2af276831ccf27a23429615f30d6f022253abe5bcb4b2ea196517d2cab199e28657c57c5bcb7564a29ba7f8bf8469431b457ca939c9784f55f2962eaa982b29195e39d634dcfb))))
(br 105
(br 131
(k 8 17 0x66c2fa5ecbca8a1532f466b02df8c58bc8574935cd533bc19a5f4f31861532fa4397a2c65b86183745e94530dbf05eaaebc95d2bc17d2f44449a91a334c33bd77079aae0c317924d533bd970abb3a56c58d5328a1bf55d2510e6cc5dd9d12a65d530928d6738bc95356c56cb715324cbd0b55f42a4dd03165cc8754d2508f36c5b892ab62ae5399ac782d2ae846af21baa085e4bf12a5647a8e908d3145f4dd30c23c30cb73357719b0955943746697d5145158f0c799ac0862ab218a1526682e98e2fa4aaee798428bd061b36504a90dd17a6286199a0bd5058f36c3142c4574a937424463cc090e3029a830d8136c2cd592f42b65e93d2d411e6195d16a66aa6b78c68c506358b5042a5792f41ea254bd2d42a57d07a96a3a53d1ba18636c5b8a73340d490226d8b061564bd1721865a836c618b762ccd5755f)
(k 9 16 0x2f4ce94519a17743436686b16172748bb98aae8634b191a0c55745dcdeafa869455e4434408acabe62c2fa3c98a18a488348912f46685f50d31658c302beaee33aae857cc7b025f57928a549da1732deac9792fa322054ad2ce96162cbc8deafac78c7ac604897a2e59b18a2d45f43145ab36d98be96563c316b299ac0a4a15e3d41eacd95f0a916221466b1e23c3d4434af29d9718f2f231e34a63d9b5f41723145a8bd66d590b96255709f0ab91e6783d5bf2f6336ab9e611eaf95331c30aa08bd98f3cc5887a98e15e31e5eabe4ecb70b719b34a5f55704b96e5e82dcbd2aec08f506199b55c5e8cb1ea54cc75dd4f08f0912ba32cc515d2c4102539412ba214b908b2f42b2444530910bea865e5111cd1ea564cb3027684357527aad96a1591ea5a8bd1725b82f65dcbe9812445491e34aad98a8682bdab5745e4659432f42f4629da2a6b1a9e2f229c4342445dd593025e4ed1ea5a82652509f2be6597a0cb2f4b10ae98d2fabc88f21a5c8a797d0cb29eae92508d26419b0b563d7d43432e488a95748f3155739c2ba628cd1622f4a78b495d0bd1963a46686598a19a47adecb8638658cd65d5f0b918b2865e4bd05eaf26293d17918a11e5c8e957466aee0de8de965214bd0c7952122b28bd335250bd5e42f466d9d091152629a50bd5e55d55cef))
(br 87
(br 110
(k 8 16 0x1a5594c298d2549a8b787fab20e75655f1594dc979f6186a2858c589a95f4b28ff26e57ce910d2c46a47d5742c42ba3e8be95d1a4c32b26289b90715931ca104d9355747a93215f30c4c8af9ce4dc979f62ba3ec26c995146d03e959574a28a50e92f428a4d85655d28a5b943264851650ce9972fe4dc246bf98b55dbd5742c683a8a548bb9832be30a09b5ec5b9432642fcb10852f4629ce0e72be2dcc72a463caf9774dc18abe8a94bca2a9e33a33ac48c4afe57c294a58a1a9e14aaf82aabac6857452952c287aaca51541)
(br 94
(k 8 20 0x4f83e9263683892a3061369790a28612350c29d7f3fc5dd4f08355c6385b8e957c30c91a6e29e57d2f38c4bcc51133062fc1ac419723062c62baa085fd5d5650716e628538a7a4aa1822c912cc03886b124911692a4c5132619ce2b22eea18bba962c6286a58a58a597f33aa599150d2517924a61aee0e7b3a92ae631e59523173574cdaae14e50c2ee67543246ab852d432e65749198ab78a197f31e5cce706281b4c552cc4a4a12331e92aae1d217f1b4c52aeae8b1a829b829d111572dc62c748c51632dd5d282af838d770e36ac5dd4314357c5f45f55f16e39d63062946cda9e0b1b0a5f54f18a1f453c8b0b72d4a0a5e678a18b19432de7f8cd8c753c3a55f14f2dc494af8a19ab2f258d4f39c574a596f29e57d370c78359324d84c972316ae89d94e30c2a4738c7aca9285485390ace8c48619225949555cdb)
(k 9 14 0x1960b71f4508c0a1a6784bc3f87d99e24a4891a15f24c5dca08af8d267867865aba468af9254f4851350cf18e86842aba3e833d354941e47d122be94f5cd4333c55cb717929eaf857ca099e9ba1a1574953d12f0aba4a67865a9e2fc6191a52853ccf18e26a4f471b1e57cbb8afa6e55ccf0678faae8da0da2a80e2af93531c234a18afa6a6790a5885b8af8b115f24c1f4b70aeaae9a98e2fc1f4638a796e6588d08d4bcb53a41b44a8b93d46cc59426a244c31f6494a087a1ce2ae24abace8ab96a1f22e6549ed054b7a2547c8aa2ca0abb66de9a12a55d1bd0afaba5a42fe4dd5d26ade9222d254b3a2d47d023c92afe3ece70e915729e51852869494cf0285c933c5fcc19731835e4e49ce15733c55ce76cd5d1b42ee53c5644955729e11a20450aba5b8b497b0bea9e5e5571595dcf3069177574b08aeabe2fa574bcaae3eab18bf86757f5745c824469102a7ab2479ce1775e4b9851ac650c336b79692c6a7855c6d5845dc5cd575741e44dc5f4c79ce66c6d56450c6596357ccf434c5)))
(br 69
(br 155
(k 8 13 0x19e336b7ab23025645cd8f56c19e548335652f2574c554c5f42dc83ae6594c08e757c2beae866d595bcbd9652fa33a5f5811815e557011e7398a5987f94f15929e574c52dc5645f4ac98a5f8e32be5ed5d31a2a6ac9810b71b35ecc095b594be99a15955c518e30d0ae655cf31592f2594c0aa61c63cca9b0a18a18ab28afaa62beaba4667b561522dc37ebe862ab2625230c539c2aebe8be8cd5952f0c50dc98ac2891b12a985cd5d0d597abe8be97955c5f4e70c599748d6517d6055f58c61460455cb719e4bd9762c604abb1eb2817a67952bc863c9794f65cb1afa16e2fa6e8374bd19e54855cbd2e58909196e19e2dd8f0dd6256f0b2891ade668b93bc2de312b1b0a17962439d8557462c336abab22aeb18c792f53d7d16325e336ad8c0b1e1de63c97aae19d5656f594c56f419eac877ade58c21a668c719eaf8c495f15f59497ab61231da63d5f54d75)
(br 131
(k 8 13 0xb99611355e42b263cbd59454c2f58f614356abafa33e33a5e55f5741f49e8af9575742c6af9532f4c70ef2ba0f22de528f51724693d0ad8fa2c44bcb314256ca116f54c284b7aae2ea58d5f5cc9f55ca98baabe136b18fa1414bcaf97d15f574c52a42942a427d791f43fcb3214bd0bd93517a295791662fa6289a87aaf22fa6296a7699617e0ff66c315532c6b781f4b119f28452abe2f62c6af86297d5cc57ca9ade2c6b09da2de30ac48c6abea085bca92f62de748a9b16284142ccabe0a95bcaf98a1525bd63574dd088aae54c2dd5f0979535bcaf8b48c099959457d7531a5a8ac9432bebeb4619d564b08a995f15f50d751592de58cafafa768564b2b1e31eab9534945ec54d970ccb1658d5f574cd)
(k 9 21 0x2b258c1de16e3bc3bc62b36b798eeb80bcb3256cb19962c6479ceafb3e2b6c78ad8b18c72a65bcafbae9782be68d6330637ac7862af61961962dcdd1cd0f630aae98ad59cea783356f0c519a3d46055f2765b8678b763c57c48d6f2ea564bcabe2de5659f68c5647795f16f5959b15f4ec2ca57da315f67d431431652dd8b0639912c25e55f0af94ea1b0617e5d57b05b97e2f2afac60ed564a195f63cff15f0a9ad218ecd97d1535e4ad85bb1ede86386398157d6353c16a32ced0bf0f629cbd1592c66e8b188f314e70c196f2b619eaf8cd2dc5f4c51530ed56ce74bdb705eab22d2c08b4862b4223d630cb0c32dc17adeaca614b49451792ea564c08ba9811cecf96f04b8b748c2dd691ce1ce65b56af85d55f574624d092308f08732d5f16e39d6315f06ada357c9299635647ab67f8087314c30cea4a574cd5bcef16f2fa31e2f47aad22d2694aeab62ba56c5bac619e2dc2dd6318e4a873a8aa78bc94f16e97b2e18a1cf66cb182d45ea6a624604c50c55e456cbf67c4ec5f59b53c37423c5f98ac7865d6357ce715d33e5645e45f491a4ac094519b56c2be2be5fb1616f19d5cc63d7d494684ed564a2b563023365a591312302c78c8afa28a63ccfaf233654c4958f62dbd0bf2a6316af85952324acb892b1eb182fab1b1e34a6acbdb36a799e0ed33c33caf97a30c33cb70ed15f2f4c715f3342f42fd7d3152f0b299a6cc6197305499e3143d4c366c9795f3bd57)))
(br 177
(br 115
(k 8 13 0x10d10d33cf92d430665a1a102224b307116e4d4c72d410d36c599721362dcc72442d42d54326436aba95d0435e419e44afa549da13b2fa548af8971328687a9da264a7a1a2f257cdb065a1a3e9361fe4d49795f2cc5b86787f0cf2fa7694f50cbd065a1a01a50d2a4cb1794d4a18b32f4434c72c44342dc990a290a598790bd1112ec3c9621890faae8f528a5f4a9374141594bc97a1a15e4c4a1a2e668c978bf8bfae6768fb05f8cf5cc9796a05c9525eaf2152a7afa10710d5fc979862faa78fb0a7a1a5ab0a34a2fe5f5370d4afe2fe5e55f41c2d4a795f32c20ecf95f29e5fc8f05e92253cb7574c5)
(br 131
(k 8 15 0x57ca996f15f4bcbe82a55b3fc4bcb795f2dcbd0af96a10a5e9da2fa574c505b97a11a5a8c515d2a4b30768bd0ed5f55f0ed2fa978749fe1da5b98e16a31ca18a90b51526282a42a49732c2a55f2f4c30624ae8da628b90b94f463c1222a4c32baaf8af96e0c530c92b660c50c52a4c30af98aae854a4a1225983fcaf952bcb1218f5bd432f45e44f58b2fa31460c628c58c557da515f50c5058f3b4db0c50c31d21862c45ea861620b7254791da628a18c5265a30a1afa514c2b620892f421499574574b2943504282c58a0a86549ba0a1aca514be96e3140fa5e8bb96eae859847a863143141a55f574c3026d4318a2ee54afa286b09811b55d43155d3b462c2fcc5494cd)
(k 9 14 0x17e0a521417a4296e17e549ba17e6282dd770c316eaf99a2a60c52fda53660c32dd5f36c2cc658598bd1861d20972f57932cb717d31417e57d8b3352f0bf65cd98c31ea32e62989595531b6bf85b82f58954d4f19715353d6f15d1115f42feb98b717d604b2a6eaf85e55324621aafaae0c57d45e8e917d222bca5e638668469412f45755f12528a54c5755f65c17d2f55f16e6389ab025e4ed28a5940c55fced5f43b49e8bf84a97ebe986063d435dcd9afa65c63c6cd7d595251891452c54f55c18a749890595895fc5955754c2ca548b297d3148f157066aca6047a91eaf86242aebe98a919460bd0ae23458a465b8748bc90a19717a62aca3d5774dc0bd5f54f1655047682d5852ea1572f57d1dabca5e678b797f2be2feb287489315f32c4d453d5f4445fd6513b2223745e55f0552f4444fb17e0955fd232ddb70cf18e2ba889864bc1dd4312550c975fc598a30cf1ba5b97a11e0bd1dca309aa9648c2dd5f18e52852c918ee31ca932c2be868b28346be98688a8666826a5e95f3a40ce65a1a17a594afaf25faee2be2f657cc08b72f42f466aca9b81262224b9722c4cf15d2cc6e8668374974442a56530c19a48c7732c334ae8cb1da1526e96e24a16eac98e19621c4b8c716626a2a4a30970cb31d5f09710e595431232dcbd65cff)))
(br 186
(k 9 16 0x978f50a10af86f565574c70ae972678cb1f41265a8ae962159494a10cf16e9ba1a748a98ad96f3fc54cbdab6bf98f286838ada6e1ce41c604c70aa1966b4a1b3eaf8638a98aa5bcaf94b4bc29c196b79fe28656cff32c0fea58ff33d7718e1b6838a19ce928a196f0ad996bb8b78db41c5bcc714339c2fc618cea0e31c38c7aaf2af85485e55b32c63a5e13720e5f43bce330c7392f17912f1fe5a8b795f434cb155a30a9a6e5bc5bd9f18f5dc63d2f17757d4115b0a9afe838ff02aab6cf84d52530a18ece866cff65d6f1790cf1c6c28bdb3a9b85dcacb3aafaba1075fc1f47a88557c54d370838fa302ad8f52d433e5fd3707d57d5d0a150431d2f14317d15341d771532ee9b86248519633d8f494672f42be868868f221a19e9a8868f23e8bc86d9222a83fc3fd435dcaf824c85122838ad95f4bc20e9a8112d490a2455f15f20ea18ce10d0fa4888690a2a8ac8af9225b97a16f2f42dd3725e4c816e4284292f10c2a97a2443c94a0f51964d873a862dc9a8a585cab6196b78bb9a91d91bb6a5590b96055f0cf4dd0d2d460ca98a98c8a1a13738ca9b3abb8a9ade2ee2f27a8b99796055f17933aae95276841d43083a86ce826eccab250d970f557c1fe33a9bb2e17d5dcef02a5d1342ceabeae8bd830d5f41c57d3710d65c152284c33bc2ca53a862862860b71f59d2a457ced1e42eea185e8bd95f2a42f4ed15f5742f4ae9dece85b8a1861b3a838c5a5e7a84398f0b74dd0d155a3032ebbab65484dccbaee2e648d6f2dc5dcb2a863160ac9125e8791422045dca91375759d0c8aeea19de928c58ef2861652a6778bda6ece95f504cd)
(br 60
(k 9 15 0xcb1773146d8b7177177494a099a19a2b20dd19aacaca56cb74dccd1422a43386696e16a504cd2dc6da6e25c30c9f57c314588cd0c79594dcb713eab8594b0861aae57cb708996e658a098a9783b456d770ed57c5b9960599865b9ba4dc6d8584adaf63bca18618ed57c62caf92326e5b99a7f8204c52fa4f418a409da13e28a0dab2986152be8ad9612ca54d2517d1527699a2f231457d7d16117d3b4b28549652c29299a6d82dc7f86f2545853516109557cb496527c57ced15b15b27d851572a4dd41c374374c31721ea2e4af857c9f0812d4ed1ba6581da5f58f18f1dabb91e2b256c434beaaebf8bc8b50ed0b55657d2caaf87697d4bcc539c314564fb19a2ae618bb95b18d54ca2821abbaae5157d05ca1a2fa62ab276857d3710d5dcb2a82678f29811232eed493d28214560553011a52abe7481f55f31463431aafaa631a54d6f3b5790ed24a1774f4ceb0219d494495730b9aee604ed0a55e57d19b2e663d4555c16a33a768c56041252a4ed0ed3157919aad82a45b89b8ff49424a7fa8626e41c67abe286a099a3a41f4c682b69299a468618c719e9e96a1075f4b78b783fa0e66883abe33cc5033497af657c2546696e314c30fb514dd59431441c9b8ef16e2d4cd1f615f5fc31d6f19f26e20ebf84dcc357c33abf95f39c30cff68cdd0e719d062b3a9b8ff1de6693d4945f412a5b839cc55dd9717d5ec2fac7b4a18a6355f0c54d4ed56599)
(k 8 15 0x9ba4a14a2ae5095f1da142ae98a15d39c979762ba638c50c530c1b4afa82508ac8a12245142fe7dab2282ad861aae0ab96e42aba4c9ba15f3741b55d1412ba6296209294a748bf84946d2bebe88d314564be9da48829457cf91f457d5d03a49b31c3d4cf1b455caf8afaba2fa3e8952b6628314cf2340f55e48116e4d44c8c51127696a2a617d2c557091162af9450cba6e2e65f4ef0ceafe11ab998b18aafaba1221776755d15d224ed28213719d55c3fcc7ab6b28ce8ce91233a4885dcceaca40ab217f65d5d494cd))))))))
(br 162
(br 131
(br 102
(k 8 16 0x699c50b7102d882dcf55d43bd6f2ae1deb2850c9f63cdb2ee0a19524fa7623458850d532945949d96e17b594ff1c536213e3fc594b75d4b561c27411ec39de2925b85dd99234698a90448a1152ce8bb96f25e7a8548bba921525259d0db16e7ab622ca1de50d491492dc3d5710771423d4a961c5dd6d5d42a42ee54ca12765958707734c2da368a920cc130c157715711436c432e30e63c54a86152c89eaba850d755b45c45c455ca95b4c13b45245ec304b35fc6942cd976c4302bf8d2aaec5855d8b5b430e2b2d28b78b2b0e458c12dc694b9860aee61cef0c334c342448a9182b68d08ff27651d7b6755d)
(k 9 16 0xb690a264b904587d32c0816f42a5696748d172bc8b6a820659352a47d0a9274468b930c27a6989e996099179204b718e07d32ca91a6be96a0f35bc6583389b14210a2686746988a2da56d350284cb674142ceb725491a2da2da698dabc85fdc31976bc32cd7ade15b2ae54b362fe11abc9ce0bbaae779a66185945956d0b292a619b60a196d2cac7b4a16a2dab2b0231eb79a6c3865c5fc54c6188d5e4c59de19b6a57b1341a6d785bcd362d3d06058b1771a555d792156d09b2da2e8b70d2428b686993a4c84e912136214a10990cd95921434d776944ecbb9535b44d16d13a1162644d1d42ee09b66cd0af2284cb2359d574c102649a89896e5d4b50b527452821455d715b42ccb6aba1669a9820cd9472ee60aba2dcba9426585b5570705972f25484d8b95b426c2156d3057f0b705fce758c4f862cc8adaab9532a42a54363c54c618c10a95b4284b7286b79b676833a5893a2d45b9410b55742d4c30c115325e458588fa15d2749908e982619411632e626c186aba6a17d30c5b89334cb531c5e44282dc9927427455cbf9866084289d504db3a42faab9632a65bc6c48b1651763e8b68adb1e2b6bb82a55b099182b6afa54c5f56f2d218218f21434c3c96e304995959d17b15b2dca10c116f29c5da861422de5fc9784cb0ee284685b8d32659d04f932294e91352de2c45c48d16f255b117730e4bcbf8ce957165286578cb1712856f0b1b0e5d9822b214356434c28d435f4990368955f47107309f2ecc10715a49d30c2642ae54ca91592dca10548be982ab9532c65bd8b18b6c42ec5486093e182538b196e1765bcc350ced09d19d5b467422c699875b4b1952a0874865ce96c460822cbeaaec585ec57952508bb8d315e1526942a56d1a15ec850c396e1162bca928461c2a469aee16f62c665734d4744d0af64e8c599715b5dcbd846ada60b3a199352ce856da517758ca396e37e51d7b0e965d7f574dd))
(br 151
(k 9 14 0x23455c9918d53c32ce715333cb783754f6ad8f30e30ec1861d7d2e2bc8a7ad22e21dabc8991573a5630991d21326e8cd5946ac61d651790dd19ab28c38cd5f453d7155c61ca7ad2cb96e3466355733abc9411b7076b1eabaea282b885d5572825e5651830578b7324264dd55c316ab99ac38bcad20a11d2305711ab604b4876af2a78c68d196a3b56f5ec191325871c13745e4302549da1da2e2c3aae0c732c2a4e7179604694d0aaea79821ba15729e429923345e47698207d116a79411822ae182de9873b4a97140e599231d87264a0b3a0a93b45a4cd8a4b0e648ab99abaada1572f62dcc917b31c0a51522c64a936648bf1c60c89c12dc6757b594dd61c32c5b8bf0d28a910a2559d5a4cd8e6b0ebc992304669160c8ac665c594b78c8ac6d196e12a1669eaf610e2dcc3a8614316e12a549925d5792d42a6678c38a1ade64810a5b84296f50cbd82cca916f2865bb2e648648324952dcc10bd95e1822a4b70b78af2dcc39926eaca7d86083fc54b5e58c2a5570c15a57b0e706e8a939c39cff0af3256550c5d45d4cd1d27781ceb8ac61635f5570648990dd3a47905530412a1f4c92a4304cd594b730d1d)
(br 171
(k 9 18 0x1794742f261ca9b5e5cc9f1a52e630eb697b09f23a2bca95fc5e56f0669862f65dcf333636d4f04299211e548a7060a7a0853e47d0a12864a96a12a54c6986091a14232ca930c284e687d57431a5a97516216a0af3ccba8b51f4369922ea1a65d4b7334234b68a70cc95919a5088d11e5b4ceaba2fa4a8be95d19a5b54f0b295316e63c8d04d2d42eebe92abc9828c99e0ba96a2e46485b99a678e902ba8c9792daa98a32fa34cb199e608c885096d3167686e8c399a30e6094e0a99da2356d0c598269854a3abc8d985bb4a1a68e96a2fa1876cdaf19d2f262da5336aea8e5f84785e57f13e2faa799633c0852dc65aba2fe32c9904c9e609962d5d2fc13a578bf30c2a41656959117768499171214d8a9e6e82e87910a29e214ba8992ba4e97218e2f617cc3199255652da5c4dd0992e42a6c794e2ca12a4c8a723c54cb197e1ba16517e6eb0e13a374a76c433a0cb14e4f8bf74c9d0d313a4a83e44a8cf6748d0bf0cb19e46adabc88c88996e1babe9bf1536bc09d735af474234cf57463cbe87994318f634951795745dc2a442b1e66d6d1baa798209d2dc5c8dc8d32a4302b88b69795746e4a9304ed0b71a62fa6083b4990995f4ba996095304304b70bfaf2a1a3a5a9ce173334648ae99633c2ee6686696e6185bb1e06199a186574cf1a6bb861a766085d4c301b56d305790b69826755d54c4eca38a99860a530ce9051ca32a64e8c957454cae99a1772dd87474ef)
(k 8 15 0x548cd2da2da19d6dcb68bfa96bca8e1915043e96d5dc51cb6ade2ee51c5042827794a27451c7d2eece8b284e8c158cae9470a09622942ba6493a778604ae8c12de5b93b1792baa3af6bf85ba9e74811952ca71c736e5b8ce85759d196638ce94eb785bb1e2962ba3a466b3abb816e4edaf2626e8ae861aba5b4c1374638ae9653243257b67466b0e33a5b4c781f5192dab79775d4ff1411ce5a4ae856cb4b0e1534d5790b7a6aaeb3a5d433c5f861d9d63c15e5fade2ba18ec3afeb6a8e3023d47383a4c716e51c5ece72bc2dae08b2af262d8705dd792623a58117959473982a79e617d5a4375650cd5bc2dcbb9de2c656425d650970af2a4b18cd0bc8429f6b2b6e5b833460b6e538768539ba738264609633742ca5496333c3b4bc9961da66aee32e5dc0a93ecb716a29c30d775956f0b796a16368d7714e2cabcb1e2fa1ceb48608dd5954f3fd43))))
(br 174
(br 119
(k 9 13 0x4e80fabbaea51ccd09d19aab85481a4a936c6784e93219e488bb94619c9130e10a36caf1572f2698ab8628a136c284cb274bd1750cb15355c9d32465cd32a62a6baaae5fc62c6758151c51d830cbafe13e30c5d523275771a13326a4c0b0e66a4a2f22ae12330257a8e2f2152ceb0e3e833c65aee605751f418b38d7507f2846992212234aac93a0db28436cbc8c91f4c0b0e5e8488851425e4648c58752fa3ec50979274b944409f32c14732d7554c5dd7306d97a314a32742c46282c49f274d33a42b2376c58c1a9e61d253120ff2a69b862caf196a386a5750cf1a932c66a4abb82f52517532d596742f4669591472b265afe17a3343357705ddbb495652c21773a462996e3830abb9960dfa8eb0afe3a42f2bb85e57748c48d470baaeec1a4ac086c4ce9bd33c6d97d0a11b30cf66ca38bcaee92bba14233429ca38c58deb36a9977495752b6ab8bf85dd7f30256c8f177284147775253865d4e6b163020db7dcba9222859d01049d0cb2344948508f14e3ab0209a5c8234b9285791dd2ea0bd1d765d7567559444c1)
(br 127
(k 8 15 0xdbafe51c4dcc39471ce674c103e98521a19d4657f18518543431d7957ca3996ba8638b917f3144dcce8c4aca608c096a2f657c2eec0b124e9d21ce19e19e30ce35dc2ea19a62c6259f7dd77066aeec38c5a8e51838c46b123064d8182739d1312c18469c6306bb87398758d5f062ccd73411e66b3a3166ea32bf84e8cca6a464c497d274baaee3124657f0c71752f55f063af2434c10b90fa548bb95f18e66839d5f2f619ad9a8e65a221ba2ee2ee6749d17f0775dc539522fe29d4730ebd86084799619d304a730e11e1f4b94642e69b94730e9a8c48c08bbaca608ce93a31257824ca33122bd870bd98960414e6098132c61d491875cd7f314f3)
(br 115
(k 8 14 0x28ebf89909223c3fafe4e8cf09d53c17f624492bcc508f34c2b2bf8a7ac21e6ce8ceaea17929c508638378a71b68e85f4c7564c555cc119d0bfb3aba9611891a666423cc108f0c5664ba854cc53057f19eab8ce8c51a63048685490d0ed2b22f5795d55f1572c2a7996065abe2be6996a27a674a905494214217247af22b2ce8698a929c142bc9962be5998219d14f26c9a95f27428559375110d31895fc33a9a84d9a6ab8cb0b90f305c8812d48f67c678c099915b2d4c3861cb52bcc48acaf6bf89b81a59b2ee60c60d872d24ea9e09b91ecf8de8868fe5ec4dc8f15e6257f16533c60c4e8d318361d4f244c50cf98a2b633c57aae0abb4653ca98ab9a6628a79962359718b08f67ca7a6a33e53d7b30525)
(br 99
(k 9 15 0x3342845398a366588314509e64944d4e92bc3cc2f45aa4a314694e934c23234ccba4aba8be84d4851529285f46917f2445898a0ba10a548798833144d94260813eabb0e1a6c393aaba4a0919724f98232cbfb361961894457f60c5fc2fa9292355cb199e31261c33d571961a6274e909f1c630d250c35fd770c910d3042b2488ab98130455c9d3141852749295213a9a88698215e31214260b4a18228579157274c56f45eccd9971575dcd312318372c27d9b0d35dd873cd4f0618ce8bf91ea982a59b33d250cf302232bf833d5716619e55cceafe19e55cc3024c6791eabaa6cd9820c36ec314e91255fd770cf1814d4c487f0a1464126de84787f61c6798a152232674a111959455c33a67942594c5304f34dc17d304baaae08f58c58d7f18261c664699632ea67a22179444cb57c27c799611972beba82ea65b2e5ec9a89a9970f361cbd95e17b3cccf2bece83cc3a47998a33a65b2e57cbdafe18715e2fe4e98a15e5e46788997b5fca926a182af829d5f0cf65c5842c5792bc4947493e69aae0bd93e674cbb025fca989a8a92c4ac84d59d0d35e57744547)
(k 9 18 0xe951c55cc12ee17f494ab986054aea2bd2507497a24a509820a93cc748d9a4ac08d6857851a6a5ec69aee2ee14e669628881f4a90c52bc352ce981172609961964945a8bd1d219d1d248892952628c588cb3a0fa2329289296a152ce8ce99713666b5e57d750b505dc67464cd07d1da334a909116a2a4c566414e2e47985390a23c92b161622a59d0929522e5790928a928c2448f19a628589d2698438bc95333446a3257c17c17c3b1811dca908c98932ea993650827c8d152658508668a1194a7053b162322a4469425c827c9aa4a748b285088518629c9f05090e29ca91232345a91e13628c2a63b88f021ca13cca72a4c5305570c10bd98248c23257862caf6959b55c55ccd8304539e657b2e1822ae798538c9494d30d498218a30414e60952798ab9a6bb96353c3143365dcbe9812a49a98917717728caf18930211ed9ac692848850952334f309295214f2a4bdaae2bc2a42b6ab9190c097966cbb98a929892ea15279aca15e594ab8652f423c6041fcab99a548bd674c14dccf)))))
(br 102
(br 99
(k 7 13 0x1863d577525192621863b59d2f6ba85aafa59458442b1a2ea0f29782ee51d9d5d4b0a8231a5d4ed0b0ac6a799621a2eac389797f2ae28ecb8f22ea4e83b575674594ce961314f30c387f8a4a5e61cb29521264d96a16151c5852f3b42842c28ca5e2eaab98630e58d4f4445dcb085dd992c6b48665970a7b2e58d8d0cca5ebdaca332332b28ac9651e44bd630665596749d6044bc6b4bba3233a142bb9813bc3bca085bd9d594a95d525)
(k 9 16 0x31a3cd5750c4bd6305a8c328e698ab8a729eb2a222ee054b02b296965c55cc68c6ade054b16b299d29ec094734d2515726e2c26344dd713b44dd651611115dc63557143143634b094e186286538c55954f0b7855cd318ac0aca58408755ca92eeb4a4a608889430abafa564ed0ceb1e2aebb8c5942608d315750c5bcc559431559494142bb87195208f15288854a4a3055726e618b2a8224a0aca22494b8b1a5f463cc12ca12563ca955ca7664262604136978a31821f55726ed18888d1a865383045dd2f6741f5610a4aee4dc97b1650ced1650c5acacb84659908534c304698699365e850cc5aca2cabb952ab8594c7b2e9b947494684a395f5057533c09f584c117730e4bc5655705648765cab99605e9825395726eb098631a143304c3acaa794118b0c112f0a930599027d8b6658712331e65c0c34bccbb32c5aea14f30e6d8e795718748d8b605650c098218b32e5e8cb982665750bd17514a63cbb8816659d5641810a7304bd62c62ac22ae31660455d8d59419b5bd8b0cd9651b316554d8f1864bd8b55cc0b3a18d3364bcc7aaeba87a8548c597a63d7518d12312330d9d274294674bd305775a5253bc67416ab29694bc3cd610ed2823cc2ca97b0eba8186478a710abb85bcbb8d1b1eba82f569274b1946a185e8a918d0b2a82cc9631692fe3b4a0aeabb94732c2c2595871871752c6594c3aee618c3a9e8885e851aca18d161594a70a194ebb853a6ea7860421ad8ad2bb8b79775d4b098726e0b09435bcbb8435a553ca70a111ec38bda6eb298618129ced304ff))
(br 96
(br 180
(k 9 17 0x63826cc71ce36e4bcbb863898b2e17abb9de34657ce7054a3aab9861435dc5fc7f98e4bc2a44bcc5286739473ed7d07f93a14a2e44445e8e74c455c594af9fe86afabc831e67857d1125e6385e90d55c2746e869a1abb8549cebea9e1bd5f45f49d0ff4341fec687385297abe8aba3a4f431d0d2d42226386ea5e0a94bd970cf23aab8be93d1babb829c59a3a23a6e9ce658ef0ff29c6392f1ce55c8e95b14a5e829d43434c317d13a3fc5dd4315f31e7394708e97ab08314e72ca979f61ba31ec681974c4c72ee5e850cbd55c738989babe817abe91118d594c74354f6fc15768cbc8fb39ca7832d772ae778628c31f653ccf3e431c33d770528d31520b531a4791a11aa18a197a678c555c33cab8ab99718a8e89d15718e50cbd4bc222674ac9812746046049d07c996bbb1a2ee9e84bcc7aae10a274baaee10a538ac89131cbd3bc23c234c52862f609d31597286978c1afe18a34d8f1435dc2f54f39d25)
(br 192
(k 9 17 0x39cc316a29d1d33a1754d4d6af230e9e851cc71572ea7392f3b430ab29a3165165614ceb0e33ab88baaf21ce2ae5d4bd0fb47476ab228e55c54a7a5085658d30a31ab2a9e1f60c497a61dad30a30a8e8afa1aba860dc76345dccb863865c7da5e73977474584c4a6e26e53d0d5946142ee8eaca23a434c3aea6757107d9de39ca3a7ad484bd973624dc68d61097b463149a9612d43fc584e726e18e3827395f55c56cb29572c2778b0a5ec3867957065d5f32cab96139c7f92f3b457cbb98915f674ba8b2a5e584fb0d290d584d6855d0d123705651592ca88888aee135444e716162497a9ebe8ab81b57d0b534a5e8bea1ab0818e5eac265cbb8af9ce18f2fa4356155d8d06d062ac23fcb5474950e69c147446952316b8862b5a2e22a43128e92ac68599370ff4bc4dce90e955cc497a2c22c218aaba9e4dd0d5944344459d3121a353d574d45fcb787684789f15e73aae0ed55ccf0a926a9b8444b09863ecef4f5bf018aab99e3bc73aca21ab8873aea13716a53c3155733c5f4a39de0fb474e7584f907394734c6b4be98d3bc39c4690d0da628c7a322462ae33a2f5473bc53c6745e9debb8a38c34dc18ae098512a3b42ee7797a678368d323a2745e9ceac827459a8e4dc738bb9613bd3d091846a322b614ec597934c7386798a1a62a4868c531d5719711a31c5e8e753c11d46435e4997731ed999e18a73a6e18a7041423697510a0cf63c6d9525e8428a94f4c68c786357748c8d3bc70426c5498f18a8e82ae678e724c12673b1e468638bd9265ea5eb285f5570cb18eb797919d26e51c738cf5d44dd634d525)
(k 9 18 0xef5dc9795f16f65c9b84457f0bb8e733d4325e7d8b29c71ce4dd611591fe4bc9b8e75e458473b0e2623bc5393763c5ece721ab095f17923a4c55727a16163c6589891d55c474e715731688ae214347461d6116162ca7aca0b098e1f657ce732eb28584fb4dca793d13729eac85e9615e4342b0b0ed48be26e55c2f29a85e55725eb88c3957584690bbab24bc25e33d5730e4dd612f4254374368d22a45e93539c58c17abcaaedc8af9572f21de5dcbc99914339cb8ab28882ee7d897b2ea18a1b4662c316af9875845dcde886b52a7acabe86a4ce86751d29ec4853857d1d39c19e7daeea1aca33a34662d651cd2caa7aae2e2c284bc39abb8e750d652aebe836d575e40a1b52af9ce55d3d0ab91157c2f21da5e4cf55c17117ae69795dc5dce73fd4309b8cb99631cab97a0cb30ca793a7784aa32ac9420cb3bc58429eabaca678b08afaca739f219e21ac78ab99618b25e31ebb99e17733d4f0931b618f33d194dc1a631e6791a7785f4951b62ee868b519b1b4c759417750d6539c9a8685572c239d3d1615e5250a507d8509526b46c5711794d59d0cb1cec293a2865e4ac93130a0ef6a59d1420779431426781fca132d7929c21c9b8ab9963a4362c5931286538658f95e4598ce9872f2614a130c50c699851425a8ac9f65e85a9651a30893ecbd0fb6146d5870549f62946e41a67db525e9b16751d0ceafa614509da2ee61c5fcc70c71da61c3fd7957c26d5726e8683166791d55c17a474cf18ea38c78cb4bc274584bd3bc19e2e53539c2ae4dc33c912f4738678ab97a2329b85ea5e25e31c9b9528e8d49de4356517b1571432f4cf0bd4dc50c9a9ce1961121b4674912f42f57d3bd5949575)))
(br 180
(k 9 15 0xc53cc18a92a9e15f53d1114f24aab8c48afaea14f32d5728631a0bd34d570ad90d12a4794f31525222738b98f30bd18ace85eb1217aba8be85397a325113fc2ea6583625e4ceafa5e8be992888a98db0c930c63855cc0b3a62840aee929de0619961ce9297a0e7494c50c329e18e55d253243ec4c58d30a6ea5e2463142f4cb22218d21aa79e60af5f59923a4a88eab66985eaeaab83e88d46455c24aabafa62868cbc97555d5f06997aa799e2fe2beba8af86588f34c32cc555c29e32cd358433663cd305e8a708f25463d5b34d574946cca78665255dcafa862fa889ce0cb1924d8f323250c584c53fc4944954305799231c15ecb8e70e72f5431633157d0bd6b432c5e8c76344946489298a2ea58d614752f2d40b539c6cca717931d5f2ee17aa3941032cbd29c5dcef19e2ee73a86063a9e39c15b39cd32d4618619795d4cb55c3fcbb8a798e19eab8a0a8e2f213a374bea9e739e608533a0c93ed750fb2d51d0bd6352f0739861575f4c90cb14725e38cfb0d32d41fca72f45f45ea9e888628146c78c555c2bc1924daae314870c52ea5399e17515e32cbd05799eab8c55dc2bcc6a9e15355c4bc36c9d07b2bc31eab9a65e8c53bc31aa78bb8c53bc192ce98d4bcc7494a9)
(br 90
(k 9 15 0x9a8628cf595251254f4264ed0f325e37e3b4bea223a40e723cc525e928f2067a5ebb833d2f24a9b86585495f444e71fe53db12fe2ca6352f312312465611d225e9298eb1823263a5e08f3142c263a5e44458412f5f4c55949aa4a7387992f3258703a4773fcab94702e9962b292862932166889ce27a64862474925125264978ff314af8c4847a220c523d251d23fc9793609932c97911464c72741e63a44dd6122211a97af61ce33c46a4a0be98a53d650e95243156127ac483152f22211a74abe19211d3252f11109792625e4f9d228e48d2511d264c714718e659362ae2b2929114d44bc929ad31a8c95e0f32c263867a4a0438933cc518c7a4a6784948e93d33c8f0cf27c31e1da8899e18e7994e246222678679e657aae1963cc4f5110799222e463a4aa383e5a32be53c14eab94f3cc58466d4f14f63cc38658b091e5e42e55b0b2ab64caae9282a4f5172889ce698bb892aa62bc55c55c55c54a4a8e8ad97a071b16ab94314232ced33c24a1dacb869af657c4953533c57cbf8a90afa1a495351571d232cd331d470bb99603da4a5e9361928c86598617a7181428c9890a957c4db5e0e357cc0af213657d3131c65c5851911d2a432d8d0c298b464549da07d0aa548e30c29526597a67a5e098a5e4d88892f2a41da88abe0b9222af88e9814bc50d7f0bcaa62e447a6a17a2be86952658af92f0cb2be5498609f157495431352f4614a91da6782e463c8f55caf9a67380fa32d1d32439c659da07d1924d84bc7d2a436abba865e85e8719da3a58507498e0ed1e426db113560456ca932d0d3fd75)
(k 7 15 0x5f48e9ea0da1536749d07d9654bc65a3a23a929922622c6be91d4c4c30afa627d8bea926143ed9d054c73b3a6592f5e428e65a823161372f256ccf28e18b594c09de2ca97b7a19e8e99d494bd0ab99d2620bcb1eab9416d426451b0a5e9256341960993fc638a75e45187fa2228e9297a8680a36755718f0d7aaebb941494cf0ceaae50488a8e222738ff05dccf524524c74bced))))))))))
(br 153
(br 102
(br 119
(br 186
(br 152
(k 7 11 0x15f2dc6c55750cad94916e55d3f31e51cf31872ae3d4b48a11225e8f91695c59d2926a86755f3026086386387f51cb78c797f55ccb0c30c375c66c32c6b4cdb3ab48b151c19b197694af0ceb4a50ae213e30d490d51865eab213e1475c432c58b1e3364f9e60d53cd6b19b0cb5acc355d07)
(k 9 19 0x173322145644abab619f56ca2a921ead486095b5b427eaf8afaa62d657cbe8ad9fe60ca9b0e1575a58f57ca09452ba524ab95b2964e59718315b61cb798f2ae30ea9a0e0c12d23c8c38b657ca58d305e9a683a8e17a1861865195341c3fd3f4dc514a38ff1715642da928579e65a42f4d54fc2de2dec789fb0617ab9ab233660c7faba10b75cb4ad60b128c5cccb51c10661aa6838564b89e654c30c65ad6ad8fa1ad5b4ab8a49913ccbf8bf8c38a9aae51d6d5a418f55cc39475b4c11473e455d5b07f8c1ab29f82f559305370e78ff1c72dec0b362d655db330628ebd8a98a49fec3827d572a6c78ae9455fc5acbd8605572f65fc28d4766c5ad8717b63c2a468b22b6a0e35851d6d021d9b28ca38494931b6af8ff1593cd3f051c9f16f1375acc32e63555909b98f56553197306aea0e18e36c336ac89ba3a799b303cd974dcc397f3fc61d532bead942ce8ab9251592ba8385798228a564d515d0ce97341d59107514ad8565075a47d0a9a0e31eac879b020c32d63fca283cc9f1aa0ee61ab218f5155341cad8faa481765eab2574564aea7e5fc18157559304564d495756c32c3360c33cc775645655341d4932250854d871873cca38ada6e2d267cc095955c5a52505eab26085ad5711d63caf860a8e658618d596b524515531456450723daf0c126e51c3e5570ff28e1465acb71470c8ad65baae5fd3f06f43986093ea999155c216ab8ff4fc1eaa9b0eb4825d8f16b16f74cb984497a27c6bd530bd4e4bdab219154cb6a8a2a6a3828e5e8d1564c88605bd322b6aae10b564b898328e5aca9aba83b160aca7e18d684c79915b55707aabe524abb0e3e418d316acaae5fc5653f0abadaafad251c28e2aeb4ada292b58a48b5b3a55c35485b1e5cd5941d43))
(br 156
(k 7 12 0x316ae8aeab22ba31acdade17ac0885b1e336bd885ae6ac86456f54d0718128a7c8aeab631a5f4ae8f50b7981674a19fe0afb1aa18abafa63d4f083b1e61cc8a8a085885adeceab215965cc3aa62bab58564ab9536758f0cea1663d7d62d69)
(br 146
(k 7 11 0x5e98209155ca38c895341c60c5cc382c8b02af8c0aae9fada33a296c58c685ad8b60410eb6b3a33abf83fd9d316b9a7e18156437ac0a7e685af0abada35ec58c0a6e3065657341d5d17318f10754d8b1433fc27eaba3a29656581062d534758d14353c62cce89fae653d5d0d09571576458d32e5fcc3b3a382c0abe2aeac86ccc5b1a60cc8aa62a66758f5b569)
(k 9 17 0xd29ad1475b433ab495331e5c5450a993f5b58d1af5742dc6395f16933aa382b2cea7e23ab48448f916d524b8a8a2d2ae9aa27e56cad0bdb022ba136ac8b6a8e578ac9812f451ccb3056b18b3225b4ad94905bad6604cb8c8adeac95b4fc605371452925b58728ece82a68eb022d2be8b4b1a16953d6d5fc27ece8b589fb3ac0949574f30dd8f993f1475fcb998731e62d691815659d062c09b42d8b31e60a9eb48305695657d0b490b674314ad0bd35431eb48c30d16f41a2ce8a12e2314dea1660ada15362c31ece9714c4be8b88ce98b5a442cad18b30498ab206ad5f42c5ba7e21654d69262b6b1a0c516b28ec5a7e302d782dd8b18b5b569062d6d2fe8598104fd8b42cc0ad213e2d6c5828462a16b6982ce95b575571ed17f33a6054719d56cab860ab233a2d663c27d47182ab95b0c1322a98ab863d5367418a608a9840b5a0af2fcd10c115e5e857ae6ce854c8734c304d551d695b417a63d531575c430456875cc88c0b365a4d2b3a63d711370d32dea997aac88582fcc118f34c304cb54d6d63451c5e85dae62d667d4918d0e795e1692bda505eb3a27d5762cb994956442c5fc54cb5a6e608ce90ac08c0851d9b55c55d6b2e62e230666c2a4cda8e4d8a3ad215e2a45fd9b5acb9b3a16b674c55b55d1af1461aa798ff2fa2b6c78ad2a6112292284d50d5142bd8988a132c6946055d1875b4c68cb2156b1810af0c326265afe6085256b18b5744c4a4aa6d8861cff2d263cae85cd0b564112df85b8c33e485ad60d5906b48bf1a65ccb58bd96b5754717f0d36442958718763d536754541c29eb4863d570ab982af8c3860aae0af57ca3b3a28eb9ad2b6841d9d0c7ae2ab8ab8cd85e9825cd6d5a5590abae28e8ac86099d0ac96d30431685b3aabad2be84c58f2b2182b696b17b079b0e63cc6ad68396951543))))
(br 127
(k 9 16 0x5b4479111462d25b45a5252a433abaa722d25b4c517550c574b485d4579524fc60ada27e1eab4a86061a86235691692a42dc2b25bad20c153d6d060ad21773055950d1113f19d3165496d17550d493445a43045a5815f4604beab20f527e688ad93f6056d09fb0230457aba629e61421775b467559159322a296950c2b2574a395e798c695d0c71ea2a4564ae8a92bc564b59772dd5d15d14654854adaa4b3a2843045098a16318261861ad26354341c5b4af8bbae2034458b22a1b1a3165659d051a1a1a26b54708150d6d5a417b30c5f8bd9664686954f1a52e6ce97f2dcafaba88817758d435f45a4a92b22f64455d17d33a5755f4e4dd03155b0ba9ea56cb6a8a0bb96e5e96d18aac85e85eadaae850d592846c4574574a967413e548598a15ed751815b4186baa86a4a0e2b627217abaab25c42a4a198d15b2be1423154f6056d494ed0af08e96d15f5753f0bd53d25053c8f57d1115b2d614a3da720c097a6b42ee6055f2b6ce98d1ab13f6755d49428e5dcbdad252433aa396b5742d2bbabe8891a2da17a65c578ad95d0bd53c5dd474948f1971472ba928ae9395aca30ad84fb029c9492b456c5d4a11472ba579493cc29ecb93716961c2daad94a2cc2cd470970c3a8e33aa58b6a92ba81ec9f14e2cc47879b0e3c8568a591e579635dd112a42b25c45c55f27e2b25257565c2c64e4771490a928d7505b15652c67488abe57857caf2c62b27a8c6963444a492ebb821dab15f44457d9d05789744428c2bd7527e5ad9d5dc444a75a42b2bb8645115a54750ce3)
(br 131
(br 118
(k 8 12 0x4f8688c393ebb85753f2da2da2da9faae5245b42a557181524bd8a15d42a49d2fc66c5bc1e44e96e1565faee1522dc26d6d18a4f86284dada2da4faa66387983f85f9365584d94727c1824681fd4727c304ab0b1a623049b5b40f2ba8b79162b251ca28ceaba5249d08d2d6b196e0c127c57539314302b6aa66585494316e10e50856cab9e62aeb895915717f28d9b17f0cb1e456d8713a30e60aee2da3155327c5244e4ba8a35dd9f18755d4316e272628c38bb91a2ba6288896eb791e04489b5ed7508d16e2a49d0891422a48b2fcc3)
(k 9 16 0x1775a45cc33a33ab3ad2634cb02bdab30eceafa525450c333a6449c84456d057b3a5b4cb18eb48b385150b31c514c35f428ece9ad0618c75a56d2922daac8bd8bba8615e31d0b10b32d753543e45d4a29aa2da5d4a296f54c1fcce8d516f54d770ce97abe811ebb9532f56b0a395915939eb497530ea986a95359d8f0cfa8a5b467d755dc8f15914910e2eea391e1315dc5f0bb90ea9ade06aad6a286742a46aaea2157711aa3840ab2579561592ac9c93f16d55c1fd5342c26c578ac8a28688a95f4af06891ebaaee0988af224a315a1925ac3e468aee47ade619a67a833a62c444a48cb10ca904faa6858ac96e08f30d435d42223d465986196cf8ac9672a64f98f22c2dc55c42ada3d45245ba8a9f84f8bf18d2d25751128a2222225fada16e4288599660825cc711e28e524ae9592bc564658564872bc32e5b4af1a562d471692b211ab8949156c79160ba2bc4682ea864f9aa0cb82bd5762cbdaba17b2e24f8d116e2bd8d56428eb49592920af3042049d1a50af5ec9f57454c5795716950d8d5dc184ae850d8d3045484099d10ad28ab89f11661c55d3f0a92ba57ad2b68b38f50579eaa183e4af07d5759d0b8ace65861cbd9a567427c57a86a4a8a6e859c565431672eea38325532921692924e4ab102bb8b49493542dab493928a5248d63c8f06bc6b2862588f0ac9ea1a28898618a2245b42b2558a99527a8518a95248f1964387a8ad88f2b2ce95706197723d4915750cb3856b162fade08d18f2c4558be23c0ea6a8ab9112c4514b695d0ee469362dc3d4c89810c69811522e99116aab85158f2da6054921d3f04694616d2ee32ca491a2ee30c692a42a4bb9492dc09caee88952438858a291a21c812fc1813e42057d2e215a36a8a33a33a644b6a8e1675153f5a4514ba8cead25b454a862e218a7c8659522fa9caae30e152bb9451575f45ad81044952b6a92216ac8548c5574af34cf3))
(k 9 18 0x1c65dc30e71871aea3554715716e16b2fe152baa8e30c34d7714755caf9c65f8ae8aea7215f38d754dc2625b4bbb0e1772a4af08b3143149d0a52dc4c4a78b71b329e548c50b70b72da2747f18a30eb794f5dc3144195e063c875dca917b0d518f1532ee439a2b69822823545b8bd9523149d07b2821524948d18a354af1a50af2a4494870ae91a409a65fa8e142142548b4a8e59c5746756931455ca388726c315a50c8aee2eec7859c8128e2a44395e18d15b695691675d4475712baab94934c694439810d555ca48d68d528e1aaab8495692922d2abaeec7ada1620ab53caf14f18d2ea57a3a2de525771a514f2b21a6ce8549561a6c095e34c6e8c55a4ba8ceb4a2fc5d59155c5a426d750815645dd5d4449d0428bf0f92ee3baae106578548b12ba8894921c5c4c92dc2e2c396b13123a5b434aae96d5dc574b6888aeea79521422a57b141157222688419725b8ab95d19d2da69581314c74fc2dc31d5d13f16ec08ad94f18a0c55753f16f31a2b255d75171574c09492dd9718129e0dd55c5dc6ea225b8c569433a9f8dd0a4aba604c52fd373cc5743755917e2ae6d84e4f92bc5dcc70ac95d16e6d86a82f4d55d4c70a78ce98d18f5b4bfad22feae8c78ceab2ba8d294f0ee5fd770bf15ac096e30255c9f0ad1aa5785645f9aa2d23555731cf34fd0b))))
(br 131
(br 122
(k 9 16 0x99624152be8988e25e8be95a14319235a30c524ab0bb5f4408a92d42d4912b45bc408448bea62112b695216a6742fa54a6230838b020892a454ca39f2494b39225e82ec4c5811536b4b50b50618a216a5ea92be93aba851c5dd752f44fc3bcb7aa633aa3ada08751d7d02ed852fa176ba97a6b4b518b16d50cdd056d851842de2f5850592a42a4c56742ecce8a95d418617a3e5472bc778a3adebe8ce9ba34a31e302a3b0a2d451d7d6b49d5a456463c73ac656cb38c79592cea38910ad1ba548b50688a9172b6828e2e4c7ad2565a527456859caf3748510a24cb3b1e564be9350b3b1e5650b0e75dc2ee478870d52bd6b0ac8c7ace4781b58f2ce5795608f59c11a57aee3bcc32ec35a2d2be96a0692742bca911a1964c8ce8b493a619ba1ba112ce9590ad5e4ba83cada2a6489aab78be8b905aafa56856ada675815145dc0bd6155333630abb8a9a6a177375595bc2ea5e9792de18aad9591532b2ab9de2ce2d258c275532b628a46b5a0c3acec2b3a30a1164d4ceaa62ae58d250c5a4aba8ceab21b323c5797726ab397a0f32bcdd63d39)
(br 119
(k 7 12 0x6284e9aa169274e716916b574336aba72618ae96f54c1825bcae986b682745ecab8cb30466c3525f4e763ca9a72ac9721622ba498c78af62d470ceb1ead9872de798234f916d2ba10eb79aab5826ccb0c097249aa62ba2e22a6c68adafa574b697209754c8739c56cb78b7aa661a8a1572f455c5d54730455c738bda8e11a6345ead628ebead21692745496f54c54c10e2e45790a2a54751531)
(k 9 14 0x2de61815a98aea122a496a2a65ccac9490b55d5811532b22ee0b55256f28e898734bf27e5caba18f5cc565574e4acade1aab58c32a610e30d7731e2dc1475bd1317230d73030c5cace5f8634b91bac7926a28a484eaea2d6186b3861aee13a204b7574564b79810204b75bcc082256f1766195a5742b24e8b88f2574dd51458cac8568dd0b758cab95d0ab1ba2b461ab2bba7257824cab85aa924e8514c30c344cdd0b38dd5142faa2a92169375472ae579f20d2854972ba8ab8b528a565810b528a618628bd0612e4ac945186ae82d5811812a4315690a9514152608c50c52f42c6489572b5390bead2564b685aa8a31a39a58cb397a17abea725cb1e478a094928e17aab8688891525ed5d574b385cab22f6bb9631592c6b48c897b6049d0d10d52345649d0bb2b42b4bdb0217254868abaa28a48bd10a2aeae9452d463c6d450d7d30ab195d28a0ad3142e4bd565392bc31466d5d18104895aba851cac97ab4860ada9881a2575692bc6c4ce91a2b256a8a2ea1574c58d0ad5145d4609455b46345e96d564ae9729f9ce13f2ee67d5d1852ba4e8ad062840a723a45c93a2b46e8d52bc13956454c5ad591595dd115bc18a5484aab25f8549392bcc318727e30eb79ba5a49c95d15212e11ab795d152a48ae86ea72b395e1674fc59cae8a92bce709b2ce2bccb0ae9d215a12a574b52bc6085acad2fa574b6972c0859c9d1673746a8a918d16b734be96d15e5c8738b484aace57b1607493a5797d0b95b4871491592bc2b5811524db1ea282b58103a545604ab93a1692ea6749d15a5b4850b395725cc08368952fcc109fb1a5b457855d6d0af5f54729254ca94c4f3)))
(br 119
(k 8 14 0x60823c739821ce31c9d56431d6f02f49f09f5b49c982ab8ac83549d13913a738c35a4af047aae5c87cae2564b69851f256c56cc2aba6186085eab224ac085498a50d252bc30457ada1e65e47d9367397d31e31eab8fb18a50c915a42ba7d972a789f8614974e42a650c494f33123688d5b4a92fa0a78c5b3a564bd494ba9ad15928e24aa7afa4ead27a86a8ad18b33a5bcf316f5d460a8a4c43e4196a3a6254cad8695570c4a7e55c55d4f3ccba8635570c553d2514f12e51ccb18f32cc58c7a9e1e6beaae0c53cd890cb5ac2daabaea2a631663d4f494a95a453c54d570cb30aaf8b59570ba18b39d4f2e69f8bc8c09d2302c28c5152adaba1f25ec79856cad5d4659435151d)
(br 115
(br 159
(k 8 12 0x53c314539aa4456918d6344f8b4a9e6051d1695b42dac694f2e4c10ac91d0ad4c4564355692e58d05c8ad2ecc0aea5a8b698b2ce3165dd4f18131218a4958b14f3a51d57427412ac095d2d45485994507493aae86057b11213aa795d304444a92e414eab96724a172888b31590b9574a494529e749225b853c9885cab211d3056d6342d4304b92d223a23a5c952ba872c5c59b17b1a558cb896d63c970ac9725a4bb152a2a861822f65dc304b3b02ac96d1810c0ab25aaea2623d43151d0b518a578c0a9eb48674950ceb02568d11752e5450a2b3a2d22d262a3a2b653d6d2a418acd862aee17753c5dcc52e42e567574f3)
(br 167
(k 9 14 0x2e2c6852cc10a913a2fa0c15f4a934a63d1d5a4f30c50c316e474c12b6182448c297211d304f35744c452d592da1520bd182e49a56340c54747a95208f2a42748e89152cc15f4b6ad218a749791d2c5b5e6acd1aee66c5dc172be85caeee696d19731667cbbaf2608bb96d2f25f55b5741b44e8b50bbab26086d5692eec68bba6a2d2b682e4c15758155c56c2fa5c461b025b463d4b304634316c683cd973361723146593a2ae60afaa582d42d46d182be85c8c1634b6b02b482749704e981274bd98b2e5a10b95f43144748b5a432c5cb0a608be8c30c13145f4304c51d25cab6aea4a12e52c5496d0568bba962a58d3042e2bb8c79775f4b684ead2a2a860b931ebc8c6a6a18a6a55d28a19618a5cafa17a315691672ee63cf18d98f517217254996c28ab85e972336aeab617d2b42a4ae97218a66c6144d48f15d3149d15d26a468bd17d2b5133046345dcc2afa17a5f4c6ad230a15e5dce95748903157d2745f4bd3e539)
(k 9 16 0x3164f94308886aad28991e13e0ba94327d775a4564b685489118f44d6923cf5047aa608f304cfab211eb49721772da2dc79aea08f5d479ad21775a5432bc62c444928f32bc23c5c8af67d5d0cb0f3604ae85f54b04956931aa596a4e4a28d7977574af0f51131ea658ae95e29619154c4c54b6044c46095b5d452c44daf282ae879a8a47b3e2865645f45ea725b45642faac8bd4e4af05d8c28b552d6917526a615393d42b22cc5f4c14e4305472b636630230aba8baad247833ae591e9ca9689825cb485c982ba860a7250d4563d670f90b54c415e26a7c96ac088998209d302ce857b1a0f527c60afa2fa8ead22262bd5d11d0c6a625785aae25b43055d6fc32c32d4b3025b4604ad8c0a625a8888b69726957506196a474304b957456c7c85aa62226608245135749f0f91814c4af67c5a48e83d48f1594e433a5f4f50bd15eac96d5a4152b4a3a4b8438a193e0875f4b89752da47833ab4a962fa9ca2614b0b523cd106348f2d4950d15b49c85f5392a4b93058f55c226474b693132c6a94301b56d2fa634a9444474a59814942e48e859cd53d42dca188984c51d2da5c9961ea3b5112a57505c9962bc10e24a2a4b90a9474cb16e4b832c5b8d52ae898af27c5648888999635474912ae81ea1f2478b308717a989963a5751692ba56498a222225b85a5594945d4605312baab8989692eea196a11227c5a8b697d2ea55ca190e04f91e32d4b09f04f91e32d4b5d452d5744c44cb39852c616323cab94321c5b93ac68ae969234234ad0c6a225744c57518d55ca18b75f432c98ada5c8bd817c9328e50ccb15b2d452ca193e8e852d252f655ca19866082e57d1690b32ee578ceab63422f4b495b2e5591811592c6599772d23e4f54e55f)))
(k 9 16 0x614f51ba55c186ab9d2bb8fb05dcb697d56d572722ae18d55d311313d5691810beb2e5dc5dc5a42a57d17d575976ccd08c497768c0c55a51d05f2e59b55c9c982798438c08a2ade574354559ea89825d1327c2ae899b615e2ae4f85adaf21ce304e95e7994f11d02ba88aee7997226216e48a2616e22219671876aae182b5a2615d2fa609e65143a51d0e31d21c6888549e61e6aba6243865828c798a94c4aea221e692898ad655c3ccdb16b19608d21c4f982899362d21e66e8db1c65797ea3851cfb11136cb595704b813e8898243860b0206095a428b392e488a94c415d2d2ad96d55d1d05a50d10d574b3aae2ba8897210e2d453caeaee51c1d55715959ca28a92bcf31c6085060a1a438a90a78cd96d21c5b57755d1d0bab4a574b59592da4394f60488888aee5c8ac88e96d19b53d5d0b918ab48588b5192315811670ce8be59c8551418a36952579e62da55cc082ccb39aaba8ba86056751416a2e49d5a4f303a9e6494a93d426c7486da22494564574af29e524f33ec7198e0b5177086aea574b52bce90574af3a5570e92e44741529890e29255c8eaee2922b2624c7922a788694f0c498f4345a4b695d53c53d7755c8897228a2a4ae84e8c09592d4a29d228a5680eeb4952574dd2bcf32dd3f)))))
(br 131
(br 122
(k 9 14 0x17b32e55cb3aca2d2af85b98117759545062abe2aea183355723c2543348f1653145d5435bc62ca18a189e86b5655156f13d55c8f18b4fc2eea18b2b16af96ad186682e5814f43356918b61454d750ad17a132628dd0f9335651535a4ab9de5bc2a6b4a8a0bd19aa9aea2ce5bd6504d93a334c0866aeaaf98616555cb78d69232c6a9835a88adebb8b48b3969514366b3aca5d42c6b3b0ac78c7a7e27aaf96ac386e8568b996f31661cbd1bab299131218b2f459c5e95a2eeceaea2eec2a8227a27a2c654dbd244bd0625814f4b51812b466ace0a957d9d0c7aa6302af96619a19a674bd5641692d48d0b92742ca5d5ad2b416ab49651892bea08ba8c3ad2a995904d93a2ca5aaae5e8af86daae564cd62d2513513a2ae408a917718f2ee235bd1531855bcb19577342b6c296a5e8132204b50811322ea2c8652f49d05a9772f48d6b40b5594812ee1676f5451814d45e85bd5b1a158cab95f177674a92b579)
(k 9 16 0xe71115dc574913a4348bd0b5122738738e96055f17e5bc2dc59c5dce933c2d57d302254ae9d216e5eabe16a6cc7490b4fc1863a55f36c2d47494163cb916f0c76a4dd0254c33a45e8f916f374af0f90f315e17aab82f5233bcc30c52d416a548619deae8d198758ccd1630af916ab86e81a4ad3a44eade2be55cb797a0675571115bcc31773a49d1671662ca748ab89faca2bcc52e433c2de55c9d17d2e4ef15e5e8619baae8629670f30ab8bd3bd9d1bac58778274ef30c53b466682556f009557cc316921cbd18f2bd6f0cd04e97a0e2274c119a61aae7782b44e862abe2be5c8b995eab8b38af63ce7495591870af14163ce9074986ab82042f440afaab861d5b2b21bd5e42d4bc97d23d5763c31e575632ce679ce2ae2f215a619d2574ac8ab95d2b26eade8984e85e58f056afaab855cc35bc1de1debeaae63c3bc7caca17211a2b48f39d870b39e61dece8779ceae9822de2ae4e9790b501c92a4d4bc9865685696f5042745aaba74829c2b2778779b661b3a1865699a15955c55d7d2f62a6cb82fc67aae504aeaee1e63365dca997ec385dcaf2823225f413a4a8c72bc254748ee61ade09b61d8f37545))
(br 119
(k 9 18 0x23c1465794e32c29d6b1612ea17aae9da0ad3546284fc3555f574ab8951110aea22bb821c63ade5e85eaae2ae31d5f30cc102e9aa314264b59255bc5ad5f12555cc32f412533cbd3b42be2de389572ee6198f2b491018e5e9735bc2d292aae18239d5f30c9d09192518b574d509d12e62844862aba2d255d252f4af16b14e048aae5e85eade92817ab793f2aec5aba66ab215a18b4d42e4953046284e9da0b79575f4c30639862d2af9574945c97a33a11ebb99ac081d2ae876a865ad7731e65c091b2e2bc7f29c1f20f3314cb94348ca718b2ba50ccb985304910c7879b2e4892e2822bc2869196b2fa2fa7689d2d2618b5985575770b482c54348ca717725c31aac9532ba56d973356f0ad8b9abacb8246c2aba2ba79aee1b129c3166155d19ab497b0bbb163ed8d5ad3f06a85499a2f5252f2181674be84945e95d62d691a158412a2f5695e45e5973042ba60aee05899b4958b4fcad84e9f2aba761a931667466ade2d20bd19ab4b16187594c097530a2cabcaeea583e4bb98b28c63830d812eeb4aa618a33a5d46397b5dd5b0ed17b2d231d6f5645d41972f4548cd6749ead2302c386749ead2bb8739872ee32c62af617733cad98eaf8bb8615772be47876a8662c3b466ab230a62a7e2d65943e58b1655dcc4959063d252f46693d5a44957955cf509f9225a42fa5a49155c604ab89d89329c3e4c530c63c5f4c52bc2f4f50abb161a13155d334122af96b2de182254bead2a181f24eafa2faae9d2a7945)
(br 115
(br 159
(k 7 13 0x30a59c2f58f2d2c6886ab217a15a74b0a2d261ccdabaa7853d5d31463cacb022aeb18c29a315d58c31e9286058d30a0b76155943421ac498530eaea9e5c874871ace2e4af8bd84357b634c4aae1222e453ae616ebb88695718ac38578ad9723144d9e69d85e8549663cc5955705b97ace8c515950cf5)
(k 9 17 0x2f23b4928bc9632e4ac82bd795145f45c959113514c163c5cc2f47a9792f65cd810f511ebb85e48f5143b461ac62ba3027a94514558c58cc365ccf03158724a579f213d5a4ac97728a14132c2dd872b68985d5411dab18564b1ad244cadaae1725142bc63d77224ad8a59631812c63d55728a7cb7e2f25746198f05a9da2f4569ea2ba4955928a31e8999eb38c39a311165cc89692821a13025d4bea4a2d433c53865d2518a2d5692bcad8408b996757457aeeac8604ed2ba2dc2ba5cafa0ed6345757768457461c604acb3a5e8be98ab4854817d4d5a1494ae922608489f256d3b0ac98a2e4274bd16919eb185a9d22ee33cad13b2f66082d460ab25b9862f61da342bd89116a5982b2d0966448ab96333c16a5e89d1634f5691f22ca30e9eaee7aabe2f60992d459ca18c295d1875f50d5ec30eafb1a05b8ab4357b30e574af5dc12261d0d30a3d44947a8578b7434ad9872f5690a5afac7972be99118d704d1aae31c31a868ac8b934abe8beb5abd86386290d55d5d28a08f2742dc5e85baba48b0a177312172bcaae604c286585caae54cc715d5155b06a8ae90a5c8b113a06aa1a488be93a62865841857b0a15b20d252e47a8be883314bd5a49706282b4e918a20d7b11edd82e44da1a21a6294b3cc5f4bd8a950c2b4a188f6ac23ca1ac631a18e5c8b116a15e2d4811352ba18a59cbd2ee48811e5c98a15a57952ab99e30216a169434911692757d08d0c511e2c45b93a09d2dcbd17d1223d4b5614a284e86055f2d42dcb397ac69f215729c628468c52fa19630a748ae98a4e8bd44ca28539860bd30a488614c68d230a48a26152a295a1b615b31d3518518eae8c297d2a4b93054f))
(k 9 18 0x24cb93cc2aebb8dd1575ad1302745bb0a4b9ea1a15ec2bc66b0202458138d0b2f45e4c59ea07c89510d63caf17b3d5b729c1e6514af0bd95e58d8f0e318142c7697a17961423d453d5970c52f20e31e6bd8898f365d8131c0869e657af61c6d588985ec953cd8102f4b5614a29eabb85e4f50c31da186102668c59732fa694cbabaac8314cd2f2c08cd9812b233631ab4972172be8c799aa79450ed19a7a9e60d517a2b2869c608553ce90ad29c2b27998a0beac6c68e92faa7a1a1456348d17d2b453cdb02054f2b4e31792f4b908d04f91a254e90772b4c30c68d51467182a54f2b46285dcc50be98aa79e66682f42e4928b496a9eb163165699d165314675793d50b55c302b286cc30d6b3ccc7ab2514b18b58bd09555c6685f4bb96b31e366ab9e6374334db1c657857a2616b44c3cd853d54f59ccf05b97a1655acc595e17a16e5c85988f2bd3b0bbad22eeba9590b72d661d653d416b62ccf3342ba2bcb52ae3b45dc2ceab96518519b59caf5ac768b796719b65d5d56443416a31577335810c516b434b38c6831d8d66cc78aeb1216ed2aae18f19718f55d692b21d2c0b1a0b53028689d614ae95ea78bb96713d2e459c4795929e0d650c564a78ed23d772dc4f44e98e18e629ea2c255cb38abb0e30aad84a8b0a1a159435850b923c584ac9d25b8254b71bab282e50d11e2ee7485bd872fd5d4ecf306aa1a2ca59c3759b2bc2d663ccf58c6054f05bcf359c4385ad8729d3b3ec2b4254d518a16e18d5645eaca2b25ad8115955cb908685bb02c68bd18f0bd2d43e45842755930274855d8b2f58d2bcaea9e0a333a71871aae5740b72e55715e79965334684bb8315872f663cf305e9c61c6478b30b2a82574e92dd3b0c50adb0a598d6b1616eb285bb3a11e2cc16eb4b16152c0a7a2ee13a598ad33a314314bd31cf542d3f)))))))))))))))))
(vacT 274)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c e0 e1 e2 e3 e4 e5 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2, e3, e4, e5]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

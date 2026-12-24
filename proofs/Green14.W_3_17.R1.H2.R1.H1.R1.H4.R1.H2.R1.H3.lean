import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3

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
theorem closed0 : ClosedP 2 [(3, true), (0, false), (1, false), (2, false), (135, false)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 3
(brp 0
(vacF 0)
(brp 1
(vacF 1)
(brp 2
(vacF 2)
(brp 135
(vacF 135)
(up (br 141
(br 123
(br 161
(br 127
(k 8 16 0x4985a4972cc32cac96329633abb8b6a923665bc344931362d228d775cc31a5b4cb53ccf0c110e0b6916514ca92e4ccb3133196578659461462725b4caad25142cccd33c30459865a7219666845a8a538b48548c112e6888b17729c9994f2dcdd0cd2e60d125c5ccb72cc166b985aaca608bd1490ad0bca964d8b5594518bf89b2eeb982157319b5045a966679ca2825b46556706e99a28a56828ccf2f45c867952336598cd94b14f594c16f4504b313e33ccd09999a4b82cd39274548c49e22fe5cc6794b0f525d7509f19b2cd4506893e60b420d1182c693364c274274c90449ba608ad0f11ca3044e97a29e28e2daa7b3612ea086f0dd5cca95a4db0594c10cf2f46d8c916f0ba9522f57732c6f0bf8b32de29ccd0af324204588b719e3254906d8b299a928a72665e92e0cd17730464b6613e324b7b060cd192428c136d7309718d2da5946d97a09b6bccb53ceb)
(br 163
(k 8 13 0x584674ba94909f0b720d5730eb682bc9f1692bdaf2dc2e4db068afe598579820bb96a578e51e26785a4d509733c9b1330b713eab97b17b33ccd5642dc16d374bd2bc2ee5b9920d7b2a37818daf2bccb07b5fc6d85b9870ac9422e42d4b3324334ab9c612e61cdb27c5a416abfb861525bc282b492ed78b48c13ec6699e758b68bf9952de5ecbe996a78bb8b79662ee9086e5af33635e5883559b35ebb9875d46745685a9d615e53cdd1a214f2b44e9b635427c6bcaf0c39c63546d8d15fd755a4f5)
(k 9 15 0x6595ec9866af628a29e668598b956424c598fb14f1f66e95ebf8494cd05fccd24c45a9eab8a28789920fb17a649d629e1a2a288104b91e26c7d9d617264b660a5976d989b34209b6cc64ae62cccd0cb0dd2bc3040f6609f6142478579730bd25ccb3ac2d4cd5f416a78a723042f4b50bd324eb1ca04292126caf3442d4b31a90d5634ba97224a31aa799aacaee29e1af3d51f058c836bcc995e3ec2de316a788fb5e4b86689f29e1aa5c9060254d520c5144b95918daf2bc36e57831b5e0c66789f5cc594b99f6f183d4494a79d6d78d795e16525ccd02bcd11692ea9294f6bc8fab20b292ea78cf0518963264da3e09b55c5d4cb23ed7bae075ade2bd653edcb058daf12a6a8e30689361a2495af0319d67d8b333c25c1bc2a4f515e7189b30e3ed4f072aae0cb0e526cd5166a28a08d15d51f6ccb70d7aee18b2da2e6b29d62ca7aade1453351f0bdb5e12e8fab2c18c58c594533420e5a58b3d42b27ab3e0bd282b79d62e6296bf8b9ade59c4b95e146304654af26611f13967ca751421c5a44e84398210e549722ca2e4cf53c5fc1f241c9f55c33e5388747c374af14133c59429d5753ccd1330bd0af3745a4594a925d4f13327cf566c5b43d4758de19a1721667a8ab9d62a8b71524f84f8ac883a8a53a3e29655c6899ed39b614f1ea658659770cd374870cd27c27cb31452da2a4668a298d32661cb4a9e16953cf536c2eeb985fcacaea36cb933c16623cc90b79924f82d5590973245dd7305e9927d99e173282b784bafe19f29d8709753cdb3ad53)))
(br 91
(br 163
(k 9 18 0x1335dcbb96ac9983133142c795e0b564d2f19333cab10770c5858b0dd1365dc438a517219e5bceb3ec3945bc971f64785bc8f0e34bd871610dd16938d1d17755c5bcba88e860d771e657a422eeb484f8af31cabab21a20e34856b19a2d2638b505a9c6ac9573d45dc6a98f2ba07195e32d775a4c38c0ad662c13e719a355d450c5aba316458c596f25eb0897b0e30ec18d98aeb063cc6f03196613e719f675b5e0e626c3548e899b165c8ac9333341961666e936157354735141495743cd6162cb495715d1c629279b062ae62cc1b1e30662d6f3acbf02f56118f355691694ccc387a98f514254d584aade326bb8a4b0eae828cbd30458438d2f30e514928c16054f0cf07d99e2ee9788e386838798759592941f6759721d6668728599d6166668508cb5149b2fc28c1ba55b8e5784982baa2af2f58a28a2af2e18e195d62c334aeb0e0974cc31e4b9c63acfb53d7b057aee2ee668668db1caa781baa795e2e56906dad27a8604ab8cd5e433c5dd8b1792bd5d0bc95e60cc3ad217e19abcad63025acaea9ea2a320f95d45a4af14f57432ceb1ea14f70c998ae9d62baab89988f0d55e45e4d11f62cd6930437425e6e8cf1c632c599d61cc474870eb2e412e7595e2d27a86e8730eb2945c97e16b60430438c871c56956953ca907a96a18f3545ecc790a1a2c3a9e15e608b4b020bf61d570bf29eaea8a31e5bc6798b30e06aa66c597e23c2e48385ca9e2fc3cccf5e44bc5f8e191a33cb33356d)
(br 167
(k 9 17 0x7d8a302589358cd999326c0eb3ed6312623c630cd0398de25ccb1811f65c91d0d12bd692da08f61d630fb25c930b4b26326499a320c1cae5872cdd097345630972da6a8cf1633aca31af1a51572a4c0b1e65c394688d562c5a417ab49812ca7db261462d4548f90bd294324eb61ce34bc0d125cc98cf1ba499330dd03d9ba5f8cf28c25c1bac39260a12fca30bf18961d333acff0f19f60bd9ab3ede319699868de328c3562bdaf0af25c20d8b0bd1422bcfb0fb5ec35ed19e305eb42d597b1ec31e7d87d8f6c99c628a4e4c38718514d5b5e418c3b16d187d8ca8fb20d930a117a3567d87d8a130ec795719699b962d261c6586a9f63160f54e4398a92bad782f22d9965947a92e14a2bcb29f671b66bb80dd6043047326c34ad78d7b023029c9c637823e6e91d28c394474a50dd1ca398cd11d17b31a66926b18529c65f88e8a50af24c3742959728c21c28c578a9374529c67dad60e30345450b6484e325c1ac5b43e4a161c635794cc58c64c9720c20c8f98728d8f36c33ca28ae875b0e668a90931ba12666b021263356504997e0c12fdaf55c62c474588f92eea28bc8c4abaa485f8e312a3258117917961d651810f959416ccf23c8508f2bc1ba9c8474c1574a10ae9a25146486e99a1a2608db47cf3)
(br 162
(k 8 16 0x4bc3946e826d3313324c59859b5e838d78ff65c292728538c59f60c39af215493165ccb33743eccb9af30e71a5eb589c86eb4a1e613632e1cdaf1acaf20e146538578cf3ec25e474dd2cd730af38c0af3547c8c11920c626ccf5cc598579c6508318a31c67aad6068b3a63caf065cd52bc1a2ce9791667fae632d335dc62cb58558b98ff5e45e4cf31ebb8478bf61c5ac50460cd10ff5ad8719117932c508d39b1057b2ea08579a2b98689793d5776bc17b645413162e6688d28d15e438eb5ada9782cccf3ec2e69797705dcc592e2ecd10d1304e50d117309b1a2bcaee6a8bb8dd06457726cd53ed1f58c23c1c63adb30d158ce18b190634a6cd734bc2143344dad663cbf0bf33c3cc5cc374f35dc60a3e1731cc5dc830732c64983acb538c26c23c5f92614a71ad623e09b214399a223e458344bf24cf36bd57)
(k 9 14 0x1ca678d516b24a608638e52ad7702ccff1653ccb9836cc10a33943ccb5060b4a5cc7d9d62ee3cd7b5656f05dd8f0e55ec2bd6f56457428c599ba7fad62721b6608e5030257aeed78d29735bc316b29feae8ae8a93456306ea3a35e17a4945aa3a08f345633042a4b48e52c65285a8a90dd6bcf504faee33c182ae8b53cc979d6aba7a31e0cd37467a5e1af47c24caf08f95ecb86e86eb5e7f8474bf1cb1661ba689fec38c086e9ea19a374ff4bd6b08f93363c374ff1af0d79ba1af374b307d3acff61d630e528c678d13fc1a27fa422c63ecdd1aa33d214745a83445acdd4845a9ea3062cc799633343ccbc8e58b68d7b16c18b30c93cd5d015e6e946c19f60c628cb53ad6f0dd2c61362c66ea3a302474f91ea04499a7992f3ad575245942d67f9ca5d4272b58bd96b334374374ff075b2a6686693d5dc8e866adab7ac21fe08faee292c39fe4756b057aee35e674c39fe47d730cd0cd5dc594a48655195cceb0599ba33c3ccd10b332cff5bd5d024ceb1af3740cd2cd49344ff17919e5946bc67ae62f22e6d79febb85e86a8579522f5690635af3fce505e9729c83adaf1af5dccd63c0c660c6d9d60a941c4745c97e1cad296d0ff65ca30eb3356f05c8bdae6d789c9425b46bccd0cd5e4394394eb23d2f58d41))))
(br 140
(br 114
(k 8 12 0x2ad470b59775cc5999e2b25d4b48c133654cbba962a65db3a23e2ed7d47c568711762fc678c1604a5025e56ad23046956128a2c6515812954f0978aea8e5e8c6856a9e574598bd36c514a516528a5dcb19565c85e8a50a55dc32c53c6047c97e498658b317e5ea8e2825f4baa5e1360c1564bf15358c32d770c6ac29795618e29c4b85f23e14f31a7c96323cdb0a4aa655c51ca994f24cb999e6684bccd0ce8cd54ca509319d54ccf08f1495bc63d4f36ceb)
(k 9 14 0xf908f9fe5a833c5996a5c821456a8a5282baa494f2d27f8599725484f8b315d2da5642354524c8f982163504a494729e1722a65ead229ec695e2e56512529eb4827cb95754b14f54c2f4ae8ff0beb022f47cb0261d6d2baa7a8e608a08344c10cf2cc166d0963504112a09f2c68c714728253c7ca666681a256b4233c5044f91e27d75172429f21f24b8688612946799a06d6842f266866ada7c82bcf90f627cd12ba60815a5c85695e294c15a54536c3d451c4f8f52d41252cc55d99157575470bbac258d2f3343d42d4d11922ba5c83459d29413e4b84f94a1ec5dcb33354538c0ad2a54f0bb96b0d13fca902f4a959d4f51ca58798db19e10a32cb48c91410da5a4a90b30b32a4c70504a91f4a33fd5d14714757459c47cb695e26d4f3042b4b5a9255ca99330b8acea7ada63463541181166b08a999d0ff584214ab055a82bb854d3328e608a999eae99a16214b31c5d8cf2b429e56856ad657433a5a4bf30231c7127423429c5d06d1625dcad3342ba2ce4a8de2ce9984a94e14e5acb3093344c11530295993457732a6441992b4ff16b2bd650cd0b29fe5dcc90bf1564d86d96b1925dcaf574396cd8a7aa6594d09770cd1767cb022ba254234af14e14e59846977344c1215453743025946056d30425e658dd5a43055d0a136c4bccd16d1872fe15d6054f0ae99a3249f17f31e5fa66a985a8b18a99960ff58d7316353c14f24ccb584cd1770cd5bc3757f575410f516a16516f1bac19522d55d0c90b33fc4985649f192a9858c599fe126a996216f2cc2cc9f14e6d84d8bf33ccd5240b132c9d17210a29e10abf9773626755d32454c3cd4f0f315ebb8a79fe27c53cc797f36cc10598cb54c7f96a2ba036aae5dd5d05fabaa9826d5d5cc54cfb304cf14f15d29e7f84faa60a12eea997333ccd514eb))
(br 84
(br 182
(k 9 16 0x17960431c659c6344604cf0cf302d28cd0dd0cb38c2b4c48c12bc3ecbd5a412e6d8b11871e6c48638cd1ba1b660b3605097a6d8c11ba302668cd98e2fcff0f35dd931825a4598b91ba2fc6386d99634441cbb99aa9a6612530e24a6dad254c18233d573c454c3acdb1632e67faba9e836c64c475a50bf61c474c4afa6e87a98738c374be99e1622f4c39d69083fd875743127a8679fe54cf10dd1873ac374ad19d41cd099a1ea36c758759533343accf5d54904bccd1c633d6316336c3ac3accf17f2de47cdb54c374a7863cff29e688b18a79b6674bd08faea6cc3ad9d54d691530cf58c33d4f1b638cf11491755cc36c7f9d61fe1febbb3a30e1febb99a19a8fabaa0855d071f23cc2ee6698538c3cccf18b141674599791792fc7d9873ac2ae25e2acbcaea6683355749410719eab8c71d6668b59bace855cd1305990518609854cc639b62ea49433a3059b4cc5e54f05999ac38fb3ac2ce2a666a66142a78fb375810cf17a2f66582153319e608e30f53443d5573c43428e819e57b3a33a65aee5242fd5705ed9d684305570cf5e436c678eb16633a6eb02cd8ba87fb3a1d65d4cd504292758c1b0255d875746044cc15a6d8dd604c10c12f22cc5e4ad32c3ecb386d8e32b4bd2ae16a714f506896661c55d791f6ba832cbd1821ea6d8d18d2a6617a7d95d1ea6e86e87d97a7186e8ff3459d5a547)
(br 203
(k 8 13 0x6748ea820b35dcb596628d3d13d5ccb39333fc3fd390cb1561ba1a2156638284dd32cff504175284bca826dac633e5049e9b6b1836cf521c3447a94a2ba66858d6f33e63c97a3a1e61ea55aee2fe1b6b7865a5e63ceb54c5d45ac594db18754cf50b58a08f3574dd0c29b6189574dd2ccff0c72ba16f484dd4742c67f8c7ade30ea98a9a5e75a9223a10e474db2c615323c2d52f1e675aae16950436ccb1d62826db0a59433475abaa9823c4b8b49066db1e5ac2e4474dd0af3246881824195e6683798e7982bc418719467987998e32d770cd04cc8f25c4987994129cdb0f30de28cc709332cff1690bead2594e30b4afa594eb0e318154ccb4bd4f)
(k 9 14 0x19620c2b4930b928d2f1813ccae8c29252c62d2615951735d4b2847cff2c630ab9aba2eecea8216b25eb1a7a1774f4798498bf17d5cccf55c2fab38bc8ca8c91a2ce86399d3ac374af32424c7d99ec086e8fb0933acb387d94f38cbd2f27599d2ee53c7f88e956658374cb09f38c2d46e8e331c5dcd13d5692ae33a0eb19b2bd9d6543358b0bb9ba2ee6598b17a7f875a3a30aa789293d169342bc866ceb674674dd0cd9fe33675b0a5f581575470dd0cf53c4d86e8cf334334b5ac624233c3ed814743445acd186894f58c7997333c2ca728b28b2b3aae985374ff1410932c47f87fb6663c51d8314727c6cc63d632e6678ab9654bc3242fc22d9d334f33ad490ba97a5743751d1672d65dd3d0718dd0b30cf344574dd0db61cff0c09873751d5ac6f42f51d0cf60433c799d62d67aade16f0ab5fcdb11d33c34233d5d30a2f4282ae9ba17a509feb1a922ba17a30a6e93d3d42e59513d2956f0cab8a9797f09ea5ed98c28bfb66cf865aee19e3ecce8dd63ceb54c11d3acca875b022943acb94f41b69e9ea0f34744bc6d9d62ba474cf52557052ad23045a49c8bd9416f5692725289c9ea5e84bca50a54e42549c8609bac0867a9216936c5a4cb3d57d0c09395f5250fb6543c41ea6d8cb5a459c909ba8e8604cf0bd3945a4dd5941b632c6386e97e7f9770db54c374689e617e6bc524c09e654ccd8fb33d5d53d89)))
(br 77
(k 9 16 0x18e99ad61f225d630bf3942fcdd2ac28a0b3504504a10971ca3c4d11f6c785058f1f6d3ac62922fe17758d413343555d19ab18a3042afe59977514334c08f1146a7ad62e628d5733c52414a63863966728eb1490b35142c45eaba142a79ba32c1412cd6b33cff0a48b33442eeb59aa1d6ab85f850aae678688669aa2bc1af11d7933c1f25f8cd47c33c334bf2854f3cc5247a9930cd1cac08cf090a9e6057105f9e6335570cb18e3ec7287d99e34419ed29aaac81f66e8d11842bc678559963ec5992eb48bf8ce95653c2acff13e156678de8dd33a684c297e29e3aec5afa29e33cfb075a9267464d7f19d1fec2a8219d374688cb1aa5e5690dd1661e675b0eaea8e0cf524524a396655c16333d4129255c17a304cf53cf10b4aae15763ccf2ee17e3e45041e5451452ee55c850cd574334f133c2ca5dd452ba55c99982b585f8c99792d61827d99e5dd4f07912e12eb48b49823566cc799831825a4c3aba0cf574c38ae982664cd51cd50a79fe17f60c598ab8b33cca7977334334428a51622f43eca3982679d616b524a39570ff5744854f0b11aa1f6608678c194131ca10ab14a345770305655aca39772cc354f95145245accf16b5042fc2cd5d51cab94f0af15633d77334dd5b417e11d2bab59aa394ab0b9ac612658c58d3927a5258f2ae0908e558c788b198204b2fca363d4f163146b599e1aa0a133d571ba18223e3e4bf1baa78609a27982baa086385e9a22e667a92b58688b999e31d4b0a30f334433ce50bf296638509ba32d4f3fd89)
(k 9 14 0x4587f8a12f45a87f8524ff3c45c8599ea6882e5571762cc3c4cf30429e0c65799e19ea38ab32c2cca08266599e22fc3cd250a39662fcc1344cd0f919e0cb2d4bd0bd065a9e7c87d93e1965f8b330429c13e5eb3a1426786859d2c65f82baa3a4a5989989996653cc1334eb0af1662f4334bf0cd17a2d52f12f0aba5e529a215d1a21663459d51c9f0ce99a799c61d629e7f8ce8c107922c688f95140ff51cc15743d4c494f0bf3ac2d6a295e15e568ab857a9e6086054531252a4237a0f2282248eb16b4ccb31f233268855982669ba0f217e6083c8c10852ba50a8a0fb1f2344c115d1e451416569085574b52e42b4538a13c43c4514bb3d40ab2845f99e28a4b85f8cf41c14ecc8793e417e99982669aa28a53c5e8a28eb394bc92e3663792f15e1ca5fa8e28e7f8ab0249252cc514f90b31c628e4f8ab5dc50427cacaee2c4799875754725e0f32fd4f3accd02ac4cc970ab29c852cc2ccaf07f9ca0af184a510a14a3fc28caf0ff2149d07990a24ccd2fc3342aca5126266574a7a8e10a29e66866aba7f99628e394ae87f90a5e9ba06f12f24c7f9960cd3cc574a3825d9d15aa29493fc28ab18cd4bcb30931e63347193e28a25c7f87f9ca1e62cc3749333424cb92fcd107910a29e51d2114f07d15d2b250a8e58c574499590bcb1e2d2cea8e2bab5a8a5784949d0ab58ccd0979962acf53542d46894f1fe3ac2d4af19a0b52e42d4729d61ca5285f99a2c8a09211e21e228ca2a9e06a9e2578eb5742e6458d5334a108b0cb0e52ac4bac60a13c44b82c4f15745ccb51ca5183c5cf1ba334931f42d4759f60aea8a3448516a15e58c22d490ab51cac9e20b7a9251ca29fe728564a28b519d50485334b333d7b))))))
(br 131
(br 120
(br 117
(k 7 13 0xbd2ccb3564ae91a7f8bf0b31535b49f08d57c2b2478a191a0ff50d6d143292af98615f30c7f98a2be4d83782a65e8b11fc4babe1335b4ab8c196d51cbb8a389c9da18228e50aba2daa0abe4f8a38a391a1629e9490b150429d5f15f24c4f9fe2f606f5dca916d14927a5b45257d2a56f18a17a5044594957cc332c2bca38b114307f51d771261525dcc316f0931fc5faa617e30d5f0658c32be23ca91364f99227e152618618bd57cd3)
(k 9 17 0x15d17613e3125ecb68ae9412922eea195e1431bc57ade0971164d97e17a2da26caea92af9aa6185485e94114124c5b5492ec504a495603ead25d95e17e2d2a09492cc1bc7f87a8c897a478af0b697e3d450cbd4cc2f5410a9054b463e8bd1a32b43fcb691a57d4930cd116d29257462855c55d590bd2b2af8af50c50c57c9b5249c9862fccd0bf03e8a95b46295607d1fd5f0bb868a8e5585aabe7a851d770768768e233e3447f1472a47d44c9f0cfa8e31418aa384faee5595f33413eaf83f8bf1262be4faa64d827cb6a8e5782a63781bd4931a5055f25c54c5dd5b2ae1da5055f27c5785655f2fcc316d0ab234226558a327c1fd9b17e57c2a45b49f17b2354909f2b29c93d030d6f5742d2b6ab658c15a458d157d413fccb06355f17a2bcf515f26c34454ca397715e66817d6f17723c29d1f18f26c579ea0fe59c162a383354727abbade28e50457b1e899562a652454d570bb95208f1bc5f97a11eb5ade2ae5241bcbe9591dc2fc4797aaf8b79672bcc334c142a18c50c51f434c659492be13eab91a2825dcaf94314324aab8afa92b685ec34cbda7a4e434c68a8e2f2a1ab2578a18162a4abe14957c5faae61ac62d62862b2af85055f292cf8be95955cc30a4abe55c578ab97eb19362ae186186a4ab2186186a4ac65286185ecb696634651a8e5eda366d472ee1a35256f2e6ae854ac61735255b1491495b55906195d15d58d4957c624c68688c516aae862ac6186126b9abe1692c6588b18de8cb5a4a90892942a4d398a3465ccc996ab6a82136186afa721632c45aa7a2f2057956bb979186ac84985dd7328d630a90bd22c618b557d433fc2ea2eabda8617950c61afa2b20b350c69a8e18aad96309b55d6d0b31a6ae809b55d6d50d530bd8afac6468ce8b59532be4dada17b5b45e57550c69a922ea2bea195b2ba31eb187695d56539334cf))
(br 117
(br 109
(k 9 15 0xe6c1a7e19aa48619824fc2f541694cbade51c51cb98126599822fc6e85997ab68fe17213a2c6274a11722ba6096ec483065b93e2a625c292b296e2924e8748509722dc9f57451d7908316e54ca71861722f41425b93aa0abe14209729c29c50a422de57d392f41849093910a5c84e99213e2be6185b98710657c4b94e6682149f30543062d472ae5f823c59a4a17aa0a7e2a60bd275415bc25c4eabe09357c2f423ccd182b798613f3342be6689d2e4a734c2824e89092e13f2e655ca99412755d05183695f1fca11722541b4ae8ed2053909d14216e408a392e668768508769263f89f94323cc13142ba508b79ea1eaaf9492ae31e55cc113f2a6524a18b195d50457cb19814e4bd15d049abac18de27c1bd1329224c24d735fcb18bf99709f6fd5704faba4e4a09791393155f31c282b786285189f3d4478cb989285530bd09f3d54304f99a28450c112ba9425ea920a71892fdbf31eabb46050973504a2ac6186a48b1981169474ca94508ead25159d27a31eb685399aa98a986f15327c4954712563d576e428a54c5d27214e2922fd895740a35745bb3a6247d0c715d314608b73b42ba5e9450ae97a5b93919324c624a1504dd02e45faa655d9516d33630229d535741bd790a717a2dc7d0c7aae51d2515f0c711e2cd533b42f42f4b70a72fc1bca19723b5410831923049f214a9)
(br 97
(k 8 13 0x126b69592c64cc30e5ba92152a0ade28252432cdfadead8d7a8619a2b60d7af64aade5b832549050a92b79522922c2c3a86c186482863792e34c5f9595bc4faa61a62fc4faae09f50c5489995e11e2a428699aae0ee23d6f1432bdaf0b695e18a478628a94ccabb3609d192b78a29fe27c54850c9f3358713307a92a2f4579595bcd35dc32c5e8508b11921425e8e916aa4834d6f1160bd484970bd2d5430bd304304e084fb5623450d5333431418ec499d5242ea65a825486e84f8d2b3a604bd18128411a7f97d16eb285083347d5e4629962f6314f54e55f)
(br 91
(k 9 16 0xcd25d3358c26631ab6c7825c63396b78c7ae616f18d871632862cad398b0a1adebd9970cd27eb98f60334ff18e3dae62bc50d6f30e15e16a4cca0ade69aee13361cd7819aa1ae65dcb195b17e0b0a9266b0e7fb661791da1392d25e9ba2d4334c118a16a64a860a1ade5046358c2ba605c11725a5130b50bd172a082594e69abe09714161d6318f5cc30e898c5a8227250429d3f5cc5056357c9314317b70c11d3256f25c324bf11318b2fc518b4a86316499ba2ba2d2a18cb57c2fc2fc9727e17eb795f3342bcae8ae961494bb8c5a663164984983789d2f45aa8216a589a6a38b795f04a89eaee0fab2aba1262544d84a91e5a83e83e95d2d49faba50c768aeabe4286593a4f8a48bbaba2ba9e89e962549920de09f525871654fca18cb0a19923fcb792e2ba32c5aabe5e80732755d324bf0604aca7e50c9f1626084cd3f2be63850d412422da0cb1212f464b3a27e4e8fa1812e62bca962c57c9f89fb0250aba10a2be574a916250c50a7211a594c137409f16aae85894ea48aca662be17957d5b4e45cc99a7e17d564a48a4ac25954333583)
(k 9 16 0xcb16a2ba64860cbf936668768aeae62ba1cc3199a9f8639792ba2ba33465ae69c8538bc9521a65a8aca7230629c69a7e49824c5956331c2ba4e8b50932a4274c532c2f4d35042ea25a862822826e8ae9921365e4a184998e149574c927c7b0c727225c18e6e8c757cab99732c57cc91bc0cb5049cabe14157c51b4e61c7f11e352698378ae88e98eaf88f1a6d7869b1e1362be2144e8b695f14260855ca52a4cb18f13618f5255f0a750ccd169302574999924f84f8af9ba2fc57ccd09f3247b54c25c25c25c6f32c6982d4c51a657844c4b98332d5f054c9b316b684cd6d2cc66cc90b519a2d260a860bfb36bc86fd935ec5b4b332c2ba60ccb57c9f05aa86133089574bd3746285285a8b695f27ccd0374a96949097a2f66486698a5f8f6a385055f0bd0bd5b42ccb509326c1265eabe2be51cc105b5475e4ae9390a12f4a932c16628ca0996126574b53141526284e8a932c5f84985396260831d3929450c15299ad2152c08608b292658d5d0932c650c574a72669c97a6e8ce8ac95b5ec0ee59a7e166a38a3828c4fabaa4865ab654854abe08d25caf8c628e6281664fae60b12cc9750ccd17b0b30af16654a8e2ba274146a39522d4c52be09995eba8b2ad2a18aea7a1522be0f627ca957549324ff))))
(br 118
(br 99
(k 8 13 0x4f430c9f6042a5750c30b53fc9faba1525b53317f15d4f5530ae95f0548b9575733fc2a56350416e54d333342b21863355f0a91961967f84d986bbb3a2ee186af85e986af8c50bd5ed590c1abeb3866aa635e2faafac6c085dccd049abeb1ae615f16718aadaea2fe56c2e45d4c6aa6afaf217226d593d539059a7e16623c67aee0ab5dc8f95726c0c35ac59d775ec2aebdb0247c5ed731730ab66c28cb9aee54c498db186cb95213e30ca085d51f175645531415acbb8bb9572cecd88f99b2a65dd735b545)
(k 9 16 0x1410b6986ae9470b316f50411aaea8e7f83fd41186af86295f4e43fc1532ce558931fd6d136a28284bd2be5b8ae8574ada8257ca38b0a864e4ff1732ea898af8b715251c9c94a16e2a430d7b17b55c172aba86a299e18627aae9920c795f0b915f32cb55041ea30ca950d750c4b0232cb995f13d2d49995727eae833cb59775b4a186898619e6e8a08c316d27c30d4336c65a8a17228a548dd16e1522e46eabe3140eeaf9631ba618b18bd0b95cccf09f09f1e4409969c97631a5149c826c8fada156a1858ca1a8a51c2a428cbd4e4ff0b98fe17731ea1a8a14524cb1aae5c8624a109b51c5b54544ccf1531472262ba7f854c8d2ee27d4511f26d6d059a8e4e44e49f3142c69cabe6589e8ab93e0d244c5cc5293ea2831457d132865b49f05b94327d4531228a2beb1aa65c9b60a35745dc47d632d659d451455642a45acbbadaab95f13d1455b55316d4cc176ab88fa8a19e54822cbd5bd4315930233c2f55f1969c9866085748d28a2da0bb9527a95717b27c5b51f514af88f84d99d0c15b4af88f8bd5858d27cab8ff2de09f55d5f0afae25084f88f2f423c448a916a16a4fa3ebaa8611213602346d23c9f1e4f50a707aabe4f9529c9861391872eea295f30c5e96e09997b27c13ebd956a3813eaea8e30c51cff23451cb705ec8d16ea384f96d16ebba8a11f5b426c9f54c2dc4fabe658a396127208f5149fb2e157060a3ea29524fd6d0a957c2ae2be538479461864faea15227d4504f90a13e448a1635430a195f27c6196e6d850d610bba860bd50d7b564b1866ca3574136a1abe17717930cb1abeab85b58d5cc5b5530da9522ee2e22e2b9ab258c28d5750c2341828f952b684296e26d45057c5b2f53933ccd))
(br 122
(k 9 17 0x2be6192e29c3fc6195e0c3514b689caca29cb596e1262dc47d6b09c9862dd5f2ec146292559521332ac9b0a924c4fcbb96e30c32e5589b2daa984994927230d5f31c14726c9f0b596d2864688f93657c50cc930c30ca296e15f03cabe908b493a6185acc3514bb16b27a524a989093f57c54c508b7514c73540c35149f9524e45b85493f292af8c515f04eabe9f9490b4abe15f23c4fa72345430b596e5b54516309f55c9f84f8bab12a4943169272af9525d8b1863abe4e41cd3f28e1672c6a295727e51c515532be11f09f2a663aea11f20cc31474956d2725483454715f4e4c506192e061b1ad8861b4612e2ad950af9862ad790c361c8f0af9865b85d428d1f30c9f50ccd36c26c2da548b696a6049cabe16723c27eb4981272afb161aa2cec595e26657c57d2113a2d257cb528ab589c8af8b4a7e514d109cabe5389f8afa865bcad8ad85a58b4fdb32d40d61cdb31211775d42354534492a8e18b18b50d5f24c1815a55f16916aa38c5ab20d1484638bc96aa48538b54f416a62d3f0b52bd455acb707f026d3d63c8f54c266a194509cab20cd1a2bb8468d16fc6fcb551567159133524a1ade1595dc5aaa61523345a4b50cd16a474475691aa234af51c51c2a65a826cb551c53aee8f85a82d4999430a49452d499ad64d85aa2615a9c88519aac8d1aa62862ec73d971534cc50d6f2d45bc5aa8e16a334d15dc8f0bbaca51c5dd4547c51ca4965068a8a4cca3ace50c51cac8549a22cea18a396abb95ec795622609711e668a991d2a4d10d118f55c2a5470b49a2afb162723442144799a2b44e49d5e429c29c4798b0e69f96f5ac57c31cb498b18b55d3f494db050da75bca982cea295e15917657a86bb85dd6b09d051aa62eeab99a2d65aade4785b95911e2da5a46344ea722ae6685b5692a40eec38952d45a56f50ca98478cd302a4abe04bb0e5bccda86286bb85148f54c5f45b9452d51f30cd3)
(br 116
(k 8 13 0x30c44cbb98e34c2d409357c5593627c24c4f49f9fe2e4af96a14127c27cb5314c71770af474898b518669aba1b633c3023fc3fd7713e1fe6198e2ec6793612a2c424c2b4af4cc4e8d282acad60451caf09d0db2e4274ab0cf28e57aba3783749515a6181cc5c8ae95e558ae9865a9a6a2858ca199e17a50cc30c3314156bb85e95d1fd630b19267f84d986af81e55d09344cc531c18a638cf2bc31e898af16531e165504db2e454cb105ca826785798f2be498a2986698574a98c7186a284d9fe5aa7218d50c56c9e9532ae2c62ca9c84faae1632f2c6ab2a19860d330d6b0ff2d415631cb51672ae58cad869aa65dcb5986a281a6c6ab21baa2a6609f18a2acc70c757c6d84e55f312678af9862ee1564d84698618651d1d0c344cd3574c1)
(k 9 15 0xafa924fc57d4113f266146a4832d5d2bea095227e26630d770b723e2b658c2a56b2859715d2d62bacd977186bd8d291f5b42b45aca959d4515b2be282b289f86255b2a42a5772bece8aeace9c82cea296d08d5a4d114e2da61832d772ca2345b4c357428459d454e4514b6a6618e18e558b74fc28a4cc970972bc2acd114e2be5ba86608998b386dac6a293917b574518594998cf2e6558b9996aeaf628a6191a1460d167461a8a58458c3055d1464cca9030da5152cea924fd6d0a498631d5f0cb60cb18e622658d4514530c518a4a6662c9c93f2dc4ccc50284c325c2acaf0db29c2accf50ccd04b91f30c32cb7133186578618b72ac1965b97e16e5ac4d8bb95f2d66199e14a186186af96e24c55868941186679760a94743165b97709996e578cf16b16e6199a26650456d3944c2bc2ee578c78d159cab0668af5aca196e0932fcc319ea29a60a950458c2e51d50c9c86196d152a2851c68a3a44c5949c9861a2a29820b2839aae8e9722ca524aba2613a619a616f594515490c555ca9844d8757c55ca913f14e52414e5b8a95156b05492e0d35bcaf91e27c50d1f30c2da51d5728613ea28b185e48551549344cd36cf9))))))
(br 127
(br 114
(br 161
(k 9 16 0x1692144989734419f2c45b85392e2ca5c85391e12e5199a758b196f02e4775bc12eb794e17aaf9d60a49655bcaf92e29cdd1450af8fe6eace23e12e5bcafb2e2be538b7aceb48be9690c1564ba826d4b2bec19971dc1dc970971fc12a2be448ee13d1c4975bd6516915f16e29d6f28a5d45d4518be96a2cac68ba84eb2ab494525d1f026d7d15c2243347346d25c4eb5288aee618bb8b38b39ba2ceb48369750671a92ea3f85392e5eaee619560b725cb980772ad6522247d771650bd29c5940da5157758d1f14905baeeb2ade4b83f8b4a225956730cb31411862b45984e8a90cd2b45985cc7f0ad594559721865e94e17aa386683f9865e4a7ace6d857d4f0a75bc1fcb30baaca26c334114bd2fa2b46d11f5149b16a4b84b87711e7581eceb29c1fc5f4a28a919a8f847c9734a52db337668cb78cd1dd6517d03692ed4a226182f2be8b726c25ca73362ac66d7328c2ac30c5b8fe28cb35dc30c27eaf8b2a96296b78c996f5cc5e4d4ab22be4594e14e24c4d8b31163b85255f1950a293624c518e21b326d8f59457ca4af22f2ac856ac64b824d5f2dda70bead21932b4668b116a2f57551ccf)
(br 175
(k 8 17 0x17e5e4eb28e25c51d8716e4e4bf0bf5942fca70a719a759260b713f59c932ec2fc5b8a7136638539b61a1574b28638ae975685410bb0a5172a08c7614ad9770bb16e0a724ccf0a736c29c4d98e9fae62b228e29c5d8c71b688823d112f25b86d8c49412dd8f0b70c6b52615412ee565734cc2a4336a399e07b33ca7069c9733e51ccf0cf5249b0a736c52cbb44c4442fa574bd189444b29774e45dc1265b8bf0a512663ae6a08638bb52c1d61852dd89574b2a92b18e594b2d25742b55913956c5e426d4b0cd5042e5850b38a752c2f23042d5a952c668b95dc296bcab62ee58d411dd6503b8ce9a708f61c1f4c726c5384591a59d4b04bb161d2c0852d7d67415aadaea2eab39654e4bd0dd1d61dc3a4b299d1211d6be92e0a50e24b89d15a2a5850bc95a3a4574c297d17a3898e1d66146e96ea4830aa497514b595210a7ac25958d16516552c604b1a9e638d496a306b48ae9852ea5a54147cc3)
(br 189
(k 9 15 0x3445c9771492cc2cc770771665683b94559cc305198361c3346e86e962a38a397a12e2f4c314f28e515672fc2aca38a39662261865f92e6785f8930c32f429e618933ac146a488fa8a2ccb999e538524a30e64cc498374b10b125431cb915a2f4b307712661847cbf1d630e4590a16cc38bf11f0c64b9660fa05b2a45c9665585987d14e2fc9305298e2e4688933ec2cc3ec770ad24cc30e42cc2f55b07d1612ca59a7e2b299856d1f5043743745f4a53441e4cd0c31ba4e8bd0cd1631f4214dd17a54a921f647c1ba3458925e0973ecc35254f6942bab98b2a9209361d6316f56458c61c9336612625cc353c2cd3f62cb70d10d12cc2cc16e5999a29ceb19d1d62cc0935a459aba68828c49a9212628d410a3126a7858d411a259859a8e14a3353306d514dd2fc2d2889810bd4e42eea7aba2222f5591595941b4c5a820da1bab2a8a0ee30a30aae8cd163374970dd0dd61c4b9852dc2dc61c5b97e1dd5b524c305194e1861ec4597e186558930a764c69cbbac616e2b6504a2aee4fc335472cc29d7333c8d02f55b0ad97a444a2aee1f625c5258753cc31471d22cc5383a55b29e6197e06730c2f461b0e4fcb703996e16ec386ea8e5dc374a71561472fcb314930cd10a7b121a22945ea921892cc624934fca38575730ad525410a4afe4fd650fb30c5942665e9f62b65959d30235e88aee638558514a0aee4b93f17d326a397333c9b)
(k 9 15 0x59aeeb9853aca2d5611655a460c6a56518b2e6bbaba187075b0eb18d9ad297a9e17757533093266ac85dc7b0c297a4686ea5e22261cc316b17556cc3979316b2a7215b4bc2f5770b91522d56512f2ee2f4b2b1612661a7a13d2a45c83e99a038986b796915d5d51f5045bcb186198330e186b78aeae658da70a90a5152618a088d3442a52f1cc30cae9871116154f0a919a375655242ac21d650870de5985992e0bd594a70b916625c53a821f6166278558fe0e25a4a28b51464b89e85e8eeb38a094f29251453c9729cc30db18214e28ccd0ae965334b30fb0771bc58c444710f64b98675853cae9a23044cc18cb30fb0fa2e656c594a7ac666926758608cd28c28c598971772d653cfb0b32ac53c9331c29e58c931161492cc8f92e1dc15cba8575411635151f18b24cfb30cb70bd03b9875ac25cb48b2b0ea784bab66187d8d10a314f4cc53c9331c29e4b98730cb726d9713f0c756c30d5d0c353c31d650951492346e862d4f27e19e375496044f45f54f17d27aa494a27a5c96211a0a3186a7b164ccc10c6a820faae8be84cc7d5754905289730c5249353c9e8b93446045e8222c996660d3f26633e1a230d690c33ac186c0a7a4cd5b05ca664e4ca9810dea7239a57581266be86e8b3b0a654aead21b6b2a9e2e6172aea8204594e27ec38b19953025bb622b659468d4f15d1bab19d630e27e53b3e2ba186caa66a49521832f42c4b70b7292688b5852499b0e5b94f17369cbf15d2b65cc5b852cad8b4a9e899735dccf047d5b04bab6a493361c29cad91f52c2962724f55b2f48faee2ba2ba8896930e47c57549187242c08a5acaa798603e94f2ee309812f4254348853444e8ba8a4a4227a53d6929412ac08ae8d22665298229e27eba9332e4c726d89))))
(br 117
(br 99
(k 9 15 0xada3265c19aa098a57db33961420c529d9b06bd7f58c58d5b119035b5eb1a9e4b8d99630c5366336575970cd2baeba7eb98bc941065a82b985754126c32d4f14129253abe13f4647697916e0fa3a47681c547272bcabe0e25389b60c930b516e66c7b13ea78b997f3064d8bf94f2a40ee2e653c6b2dd7717f28e136bbb66306888af2923d8931422ee5ccb715d2b62baa78b9a9262b2e17f2f25dcb4a9e58ca495b6241c766cc1afe4fc16abf89b29ea39730cd0f626d775b41c42fa3d83596e54851d5d050926a79822ba51ca094f2da182ce90a0935cc5f5112d42dc6299a0e960421d9d1811c411cb718326d3957d330a90cd03596e5caf22f24a84cc604b6a9e4e4c106b334a11d20b65cc5cc2a4a11ac51ca797e628a794e79812a7d89758c564a125e0a91dc3e8bd94e3a44445e9771420fe65d633ed4f0508eead89c89c94e50448466a92af98612e2c64cc9316316556c9e83888516332d4117b2c6a49522b64d830d5b15b2e6a28b1a7a2b69c9335dc50427ad3ab618a58d7f2ee9783781bdb3126bd8ac9492c2cd8c08b295257462421454acacb8798b7335730f31652bab9aee9f860832c5aad2126bd86589356ca913612632cc551cb3)
(br 163
(k 8 14 0x15257408d11cb33045745497a17b08d574f3306152152afa662662f48b2fc16aaf8c51e62be1362a4f325caf8af95223a4da665f8b4a8627c1365f9461e22d4214444b51824d8508af03ea22ae8aea925484456950cb33242d46087997e17e5195f17b2da2da508bd05b5812142da42a220bd5b4c12cc61c5f946468a498a2c2a199a051ade62cbb9992f617ab4a8611a2da548908c11524d8a498a7989314364ccf06e9522f45c8bf1872cc1dc598bf3142a42a4b315d3159713315e24d5f0afa92a19b617517d5a543049b2660d9b0d990e60c50c8b126af84d8548a318326c732fccb)
(br 187
(k 9 17 0xb183ec314971dc18ab191e318a7028477145254af16d2824e4a294f25c1dc8f14f2be539861a325cb19460973cc9b0770f10f131431e4d97a31e58ca325c2a42a575169214a28548b714e609f618a15235260aca44429c3b49b2f55f50c1e64d8a194e28d730c1a8658c53cc1861ac62cc33ad2861ac62cd430a2982b98a71bc6cc65d4314360c5b0c1ade5cd9b0a90b515217a7685e986a194f1b32e658d4157ccb05a84e88896ab48f150cad859aba4cc2ca5989995ea28b18b99f66743057917d3ec618ed5147d90a2743eca95d543175584af85aab60af142a2a6615eae8d28659525a43ec2a42155d67545047aba5aa7a2e62ba57d9715f15f60c8f4fcb705ea860aea229999315d3cca196e12e618cb53cc915d15d3141664f4a7aba658aeb1a27ac08578770bd5742ba50cbd2dc538af95d29e65829d3f604a915d29e27e5b89994e0a95b453a86608578b303b453ae60e27d859aba6096e14215e0a92ba7d90a5b8cb32414e60986a286585189992e3524ccaf19b29cbd0b1abe5b84b95f30d3937450c2341ac504732a4b994e28c598538b30a7286b98b99964f8518c313f09f5ccb30a198316ca71736bc77053d1161c61cbd053a222f55f0a70b665850d1110a32d732dc2b2ba8598a9494c0854a720c55659d05c8c51dc518b70a130c1526194e2b66cc3156328629cb35942f6598998c350ca78a108d29cbd0a114e2b65984cd8f14e35e57d8d50d1125ccd)
(br 195
(k 9 14 0xf32742ba57c9f94f29c3cc8f2a4c514f19d29c628519525e84e85490a5c8b193f30428a142a483b48521cb30c32ca5089b65ca915d14525c5d42a55d13aa4a320a32f4524a13142fc61abe0731653cc59a7e29e99830cb2aba9e8b999d19d595450850bd1a55852109d5d433a655831835855d524b73245cc8885e88514e07d2144cc9f97a5b95213a2f66484bc3ccbf214b70bf0bf14e4295233a61a8a27a1833a4444b752430c930932a428cbd0f317a1525b8c92143245b8214bf2a54557458cad87695d11616d60ca7166166b2a7e13631453853942a78a28ed14e439826e86d8bc94e1265249f0c315f29ca10a2ac6598358b30b114e24c8f1453045241ad4f14929ca32a42825f8b328a0b34fca294f29c8d09708f24c28c174b094ea498a2de0bf52462ac6152a282cab99612cc53a7e0b33cd5b13357c8707991e2cc5383e82ca35a825c8c50a929c5145055b27e599260a716633ab2a7e8885997a1621626e84e8308c32a427428c8122c2044590a5f8538fa314324324750c91f4444a90a31b322c812cc10a5f8a70852cc2cd61225492dccd)
(br 203
(k 9 14 0x3064d9920ee6696f196b98428c90931391929993611d50c4999614332ca4986af8595430ae9650fe6489318628630d6f53c2eaa18dd57cfb0af92630c4e4618c514f0c350cc169460cb98ae94f304a18b6272304b30c1274594186cdade286af8afa9e6585ccc52be2e424a4297a6d8c189f95d5cc5956f1330bd2caa194957c1522d95f53ccd29c594b788916a9f8c51964f45bc2d450ccd4fc654a94fc6294557565033565196aea92b9850d7358c05a99a5985999216a524c5196b9ab61962bab18bca860cd2dc50ca74cc29cdb57c0b3325732c6286af9f64380b2214524a1946538a491223c594b18a4ab6514a19660c3266a494529e186a1942668598599b61b658caf96950c3a4c32f414ea49430a4aea5889b31450ca48146548c517f3354927aae85754927ac0816e5e952b48518cd15e2dc334c34e453c668b316ea29ba1862e258cae8a7aca0c530d5b2be478478b4abea18a7899abe4d82deaea9258c5954315b514b332497)
(k 9 16 0x14314360c152a49861869c89ca661ba2a466a82af8668908a099a30da32e660d5d15d3ed490a4986ad8c1abe312505331892be9c8274c31e664c5757315d60d3d0cf27233457d752fa15f3356d2ca0b55b5690cd525435bc3267d9af1a568c1f6a4af663c3465f849b1e5ecc992e1694cd5f53c3ec30649aba0fb60d4318614360c498cf4e49985cc9326633d41035b5e292292618aca664f4a097e0bf72cd796610e6584f450b066bc5f9cb1863bade3061492fd6f4bc60cb98afb5e9f863cb79cb18b2de3d84583358c5bcc32fc4cca18a307730c499f60bf4cc2fd6f0c91ac4992e266634bd899b56afa9e37e594b985954360c0a916e9eaba50412a5b919524564c18a4a82bd87d97350d6f05b060b361e630d7b3165f8cd92e336c994353c66c5cc6f17360c7da7e0b0a921f6c194f282618292bc8fb60c931831831cd730db07b5bc5bcc3073186c1a86049952668334932f4618549b61ba62a66af94edb80d62387d8c31dc2b6a095917b4e4bf5bc4cc1ed6f1862de5f85fb16a78398b98f658c4984994f4cc28465986af87d87da7e2b24fca09435bc17eb786f53c504b29595cc2f46d85e986099b3a5bcbd50c4cc6da2228265861926266b9abe53868cac99b5bc3cd5b28658c0b75bd41266514a1ae614129c1b653a6658c49abe438a795f06dadaa18a7ab22b619e36d4f51424c1664299aa0857c3355915f574b6a9e4f45b54560450c50d590a1ac65c4b695d53c53c5ed3956c1b6998c357cbd0baab65644e46255d53c2c6a7abe1ba2b2668cc8c35b5434444e4a08618bf58c24cad89b049ac6bd8c55fc5055f0cf28a17b29ccd50c56458d41286b7821474a8a574c092153d6525da7))))))
(br 120
(br 109
(k 8 13 0x4b861abe13f57c5b54905e92e3054f65c142a78c1133226afb0e2da0855b48f982a382ccbd14f304af8a5986b3861d4905e88f982c3a9e27e5396913f61d4f28230ea4b120c128492a8e0fab49412daa38a4ac61562cc658524d125d5d09711e30c65a9e29e29e9f85eaba53b2e13f5743454759c25c14229d894fc6154928e5055f2a4182c68a906d29c51c53a661492da999590f553c9705ea7e12e51cac98228e678fe0c11fc58ca928c3246089d16717d25cbd0972b42f4a714f16d505475a543)
(br 104
(k 8 14 0x224528bd0a933c14a6195e31e5cc52c9e9ea47cbb0a911257ca7844a961522244d8ab50ccb0a595f5a4b69590b317e2ba54a7a17324c578b34fc2cc2ccc350d67066a9e4f46254b14b182a5a862965a56716657ccb0f515d2ccbd15f57d775a42358952c9981fcaf5049e83045999615e32d6919ea1b3a1692b2a18a1a968f8ba95f0c552c9e86085799e2cd430cf4fd730850c528610a59a7ea494e056cb32ec79a7e15d2d25d8b68bd0f56344d8bf53d3305a4af674c7a8217d0c35eccf1661892f6655a71330d4b12c397b15abe819e2fda75ed750ce986cbab6a482a56f2b658d3d0a908faee6784d8c329c2ee619562bc59a864b8498a911611a5246796611f2cc9713e11f314524a917a5f8bd8bf0c51668f85f459a3e679560bf2ccaf16d16a2dab48558af13e4482ad4315e678a18930732acb332d47)
(k 9 17 0x14b3142b6468b9a8251c6196629c234bb0b519a0bdadaa396315d28ea0943147286ac96615f59c5049e966166a3ab615f18aae9472e20c32eeaf8bba86ac8cf9435b4c132c2b250ccb27a648a4862ade18a9f8aea9618a17a61a9e292146a796b2b2bd82fabd8c4adea483cc6197e5cd6b2a424261abe08526c5e87989b2842923d8f32fc2845f92617e518ce82fca35ac5bd59242b684b98a26c51a9e14928d7327e12e5cd430a3286a582929098622cb9abe5385bca309b2864b84996357c8769c1960c6a18f323c284b184a840996a19560c52f42d43f99661831eb1a8619619662a965cca30af065a86a5852c3196ab98598b60c51736254b28ca70a11e614b6cca71962ac30c9b34627e26ca5ae627e5ccb315f2f62ba62ac614226c5e8a715e1426185e8af0b52a4cb166a18ee136564604c309f94279861ac611f17aa196328c975dc166d884743e8ed2cc509521e61465f8799262d216aba96634665ada57c64c298631561466582992614652cf33142fab48b4ada5d4196b4abe0ab32ca4adea1a8e67812ec399713d5dc9b2860850b12344e8ac96a5995f0b356c4e450c43ab251cc132c1662d4cb16712e5d89997e17a6198a0fe2ba0fecf8af94363430caeaf63b8a317b15950c61830d7b58c9707709b1861865e89325c25ca369c50c50ca317d051af6ae98a57d4733ce9)))
(br 118
(br 102
(k 9 15 0x2b2629432722861ec5748d51c5d54114707757c2cc5d92e186a18a296e14728a508b716612612e6298e67b5e2be28a548c516e2be9c846a960a730c5ba862dab1ace548baadaa296108d18a282b593957411a9cab22fe59cb7a8659825c8116d2a427254a8a6385b8b394f2beb69610b34e45d4b0a825283b88f849abe29e235812e6538a79412be5b8a094b0c553caf98e67b42282514678bb16d30c604ae9754642daa0847986af8608438c30c32824b9e612e679522be51cb39961a21661263d9520a91ecaf97232cc70c38b351461d4f2be166998b69712baa096e2c252cae8558c7196a38ce961504c556c23c34660d870d12dcb98a718359cbb0548ae961234f30c08a93cc972862dc29c798b75ccb30f32865cccf0a916e12e5985b90a2f41955ccc098a29c604cd85aae6598b9ace14eaf853b064998e9f85b8b09410b75148c96650c30c464b31462a4a197a14f2dc2dca30a70baa964e49730c2b6548ac98a2dcab1752b217b4e4baa8a366a39432cc2dc629767a83b8b692e16a53ca294330c25c25cc328c5045049728a5b8518c30a32cccf47c51c11eba8ba946302928c130c29c2a4971e61ec204549560851dcb333c514a595f2eca108d08f29427c790b3284234518b320450c4f84fae6286a58ae8a757c518b7224314c132d77)
(k 9 18 0x13f2ba28267867857c2155909f584d14fd211960bb96333d5f4e43440f6b98cf2dc59ccb5145cc5e89c85714f29664c5d4afaee5285b4a1aea1775d49cab22e651d5d039a8e504c52cc24c2beb38b730cb98b318aad9960c551caf8b70b3079aba64d470afaeaa194b15b25c51ca596b28c61a3e2f45058f0af96f14653ae61431661026295f32c14259b1e12e30c51851a868f8428a1a8ab9aee6796a0c095215225e3ba8a2f45b4a385ba8a4e4b3139286286574b697a2da47d4530cdd0b30b72ba16e50d4547c514930a592e10a5b97a6885145e9a25d85b845b4e05757726d4b1892be9c94718d146a197a0bd242b6851d6d60450cb6a8a508a394f18658c5194b0a350d1f0b6a8ab999e2ee0872cc52ca393e628c09475b457539052d672ee34eb89b7635430c310e29c0fe1dcbd5dc5754757c1b959c558b897750da1514cb3042cc2a4af8b18d6152599ba2e429e5498a09b57ce9079b025b4b32a428abd8688f65286794e087192598a52ec5ec2cca92ac294b50d7a8a099b22bb8b52ccaf93628c2ba2d54116717b56c97a8a3124bc6256752c2d4b3a7e498798358a724c9f5cc0c124c565332149089d1392da54852cc19460935753303ba9661b5618208b304fb0af90a7489d035893374a918a1bab3b025e84fd6d2ea0970855d4a95142a459c8515b2ce569ba15259cafa727a8504ac85aaba5994f2960b6b26156ad966a29830ada8ab98a782dd2f515630a92da504ad88ca9616aaf8b18972962baafa9e61a3e15609b0e259ca518a4984998210a484a29390c53042e49d2cc314a332cc7))
(br 116
(k 9 15 0x17a24c5ccab12628cdd0931ec24c5e92e2cc9f98a05cb0a49abe6385982bc9730c52c4fd5f2ec5dc56d5f09b4fc52cc514715957c26c324bd5dc628498bd56c57c2e5734fc314b3574c71770bd0a098aae966294cb2d42cc0ab35ebb93f17753cc726c2c6bb8cb15b2d41774cc49b0230c2c45e8c0986388998c326c16a61aca63abe1592cd434e42cc12e32c2ba5a85a81c90a10a5995a15a3681b44294208556cad37429255893274c75ec9b514614ac8518a798e0c7564b5266ae82ba63a9618e9f8b55942ba0feb28b509b31d3f26634e314b08628ce9815dc172d296369cc39675754b62457415e14665a8e0c75953f315970c307f5dc19e30d8d1164b8c18b2ac66386196a51c674c6a6605ea8e9980bd6054f4cc6198e05c85c8bd25cc31fc32cb50930b90770e24a98626cc198ea5aba18d2ba99a7e18d16a6186047113663863ac618d2ba63a669cabe2722e2a28b28bb83f99ec6833c61aeea28ee2fa1961965bc8763436d4514530d6728e28a14247c618af25424a63d7136c2eec68db059563634c32f49750cc1)
(br 110
(br 102
(k 9 18 0x65830cc115629c678cb17e458609a20a7282304a318705390ab58b5977342ae8c15149996631ab082acc307d0a391630cb325c1865995e0ee51ccb0d11392cca70519660a72cd770c31464b859a8e678574999022cc514598a7344bf5ec11661abe282524525810c718128c99ada196196d18438cb284438a768c10e24cad2ee3589985fa9e34453982b6a8a2da5943441dd4f14e60b4a2da28c2d6a29333055d0c74e40a3524adb3a12e24c458cf2b433aa2a8228a9c8459491b119d4e5415942b49c94e0f64e44e4a35757b0db0a09b69983592632d5f2a456c30d811815bcb085385f8cf186bd8cc9463024fcc75b4304428cb9162825997715211228e8896110a15251af609d1ec3248519663aba0a729eb084e89f91223458aba0aea3e44a82c68bb96718614e59c5d0cb2965245ad731495b42fc6d8c359d9d0518cf124659661522da36822c6d59c2c461a920e61ecd12b459cbb8649775744694121545464186a494129e126639391462ba998b28d78ee2ee65a8a045a925fb1613362ca706955b2de5049f834545282bb849abe29d9d0a362c6b0b18c095d28c618c752456c58d5d0f353c61a8a16b28c5ecf3186a0a3e18e16d58c594aeae62ba3446191d56d450bba8a998b98618922d65ccb198e0b6c38c79632e65acc3a8a07d5ac539462de2d6c3a66a485955b4e41164084904911a689390b2a7254a825996e27e0c3146b58a752433a54a820a30c35ed9d5742e6bdac22ca16630d492bac08518c10a48a95b44695d60533314146a781a24cc6b25c25c8715e28e519b61462661422758d28a6d86d95622ca70d128233c2c26794e598a08c690e1562c45194e16529cbb853a9ea29962f66346894511653c9982d94e5b84b88b2ce1665b8a730d43)
(br 96
(k 9 14 0x51c53c2bd3965c53c31d4b62459429d6950c0a12f53915f2c215f6356526c13a6187d8b326d5d05393a4ccc56a46906598e11253d3306397a5cd3f0fb14353c53d330b09562dc638b29669f85cd3f5758d07d8ae9a2a3987044a8e99844a7e32615f32d430b73ec59d8f18a31e6151f53d695b44fc18e30d5f52c2842dcfb0b3a9e2cd3f5b429c584971612de5ba862662f4b994b14b594658619672ca32c62a9eb4a3a05f5d553d890c2a9ecb8b1abe18714e2b6bb81dd5f59cc308b32c186b39b616546459c59cc4abe618618fb5dc284af8619f64d8c531d4b0af8b69420a15b4c553caea661262ac18eae95e09353c57d3336c24ca708b1673ec538b298e4ccb30c72665ba7e062ad2a785a463a9eb685b4c73ec5a4afa6613336c57cbf1462ee638628b332d5d51d8115d053ae6b28b9a3e342ad9565596628c498c79b607b15e7d9652dc162ae8a729e6585796523e1dcc30b7234284594fb26d971a5326604266e08b299b60429c1f65588ad095214f63cb998109b5957164d656756b64d677a4e68ceb4614ec38c9a66cc8c0859d811b45dcb3ae211a4b98631e5ccd10b9b3660c618b9ad62e632d775756d19b0af2c42bd7705f8c715eb3aca19330653cc3aca66c29ca79625dd1f11f1672bcc30be9772caae8ae8aeaca458469a20e62ceb2ad62ce619668c847cc32ca2ca5b9670db21c32ca750d45)
(k 9 15 0xa393d28252c30cc898553c57cc9062a26282b195f0b9965196a08a0926ad8a7a6626624d3f0b19772ccb3a7a13d2da428344b323e3ecad0bd8bd90a998b6a823ec68b3aa395228e5243245490a2925b88889f96e22624c850b71c4604a49330934fc5248fa825488e0899365485494618a4984991f30d4f16304296624d9519727ec089f8c98b75047d5940558e2a09020452ac5b8bd12654996ae826c3894a0e2294b719d0812dc9d0464465731c468d9707132eb3b623062cc2d6504b28e2898284714cc1f4a30a30a11c499b46ce95211f53c52cc30fb17b1ac9b0fb13630d6d0c31414643893a12e26630c612dc32c3ec379662666d8358fb28ca92b4674ad91d25e33ab294f0549812e28e9410531912c65cc6596628d770fb1522b460d9d595973247d8ab2822b6bb95d0c95945ac998ab0ab28c5dcfb2dc294598598f60f6678379461f65b8508a306f2ccab2a42a453cb72ce49af625e2e6152cd94a29e508599735045042dcb39522a5736656b0a950499942306a495d1773459d14f3d25ac998b99a2166a095ab68bb8599a23363255d064aba59c59d4f59427456cb32ca58d414648551456c3ec4cd5b2c65b82757d57c2dcafaca09d126388284c326c33a4e8a29425b8c697d294791651455ac5ad670cea8a33ab3aba0b59663e859a8230299ab60a16bcb38fb53c5955f2a539)))
(k 9 15 0x52ca74849c94503d8a52e42b45c85692e2045089d3148c98e14f64c24c4f863a3a18ab2a7e28e272a78baa92c2847cad14729e29e568d612e3e8cb17529c0faa398a2ed692a450c50cb596351461d4914551c59c59ca796b46459d7305493e5cd6d07b57c3026398a242315651450974cd434fccd053ca932450854ace2322a44a8548c393e06f2a4bf09c94b31ca118d1fd4f14f06b14254a66608302c3a9e51c15d296b493a17e504b996729251c9f9526398a0a399e304c516b18723c31c9998a53cb3823ca965d3f334214214b72ce0b9574575590b950410a56842abaa2a3e17227eac9692960b74fd8d06d5d49ea2229e51c2dd452967a85b85f89f96e2cd5d07f15b2dd1f11f29c27e5bae66085b5472962b6a285fab65fa8e8f88f96e222234b313d24c52d8f14516e5a4f52d42cc5eca3a3e5252113f28a23ea39492a4970b698212a1725aaba28a2d2484a2ada7a8a598a29e3d45b55d2a41fc538b707f10a4f86292a10a514a95cc2cc2d51914f2dc6285b46d2ba5cca924c52c5d4a905690a5b545095152aea926384b8b68bd92e304bf09729251c25c25cae90a27d7b2cc2b62244796627c224b69492fc56c4998e548bb85987ab0e53c47ab615b2cd4116f0b3046b3a358cb91eada920b31ea24c8f07a890a9223da52e653c6b4fcb70b30670c12dc1acc724c4cc5a91e1825748d314cd344f3)))))))
(br 143
(br 125
(k 9 17 0x31c1e62ba5a54715e28ea59820ed0f328eae8a9a965c8bb8c13a4b556418e6094905b9ba4e8a908c94960cb595f16e728b394914931d531891a635454ada1a757c2d549564a098618d344678e50dd02599e3ccd32bc146528cf31c20c518f31a61463e96e16316954cc70a998e7290e0c133c33ce91632a67282dcc115e798d326c3a43b4418a331c19e5a8b715e7982dccf34c21c574b296e72972031d61634b296d30416d524dd48413a6e8d35a431cc289797725c604b796e12e6cd651692966057d3940c165cc38b757c305b32a65dd5d30d4f07297e2ec2d22cce5163294b715e052b2e2dda12ea2c6be8a9b3a2b577394c31471832dcc70970a539453c26c6188d394b689d2dcc119204694a5a99e2ee33c468b3986186648538cf14f2dcb90beaee1472e4b7394579a60a998e0d125cc32a45dc5dcb8a9e2eeb196e2f62d46099e0a99712e64d98227430cb50352a4182b395a69822cc12ea1472a64d9a62a634cc75b4ed0ad13a5ec51ce5079879a8e54c9b09730cd31475b429e4b859ac61366096e6a82b49f15e15e3043b49730c15a4f85692a67809533cd318e4daf67485f42b4c35b416729cf30af33ca39a625e2ee7998318616d60d630c31f430c872dc30c5dca99762a619e548b731ca537545)
(br 109
(br 122
(k 8 12 0x2b4538ab9760e62ecb7374598a793e4f93eb69654fc55ca594f29ccd13f0b7484a395e0ed29e29d3f13f3345298e0b71a69f93a066acaa783356d16d5d5430c2aeaa395229e27c4fca73c452c31d6b09f1526884e8d3286618a98c79a6a782bd4f1a229cf15a451c51d930a98ed31c1a6b396d30c18653d1904e986152cd95334ca716529e5b9ba19a53c53c5c9a613e34d871731a668a7e18f18ea7860cad16e5d4c30698b753c54cc32a42a4d15a545)
(k 9 15 0x1e2538d12ba5785753f0cd95eb493a2d23c4a513f1a228618aae9da6084fca713f0699434fc9f2a67682dd8d1a2608538a18a1b16768d5684cd0af2ba5a45284fd5d3042ae7c87ca7e0cf9f21f2c3a860f95accaa7e5395d1472ae68455d3f3b458419e3e57530e5187c89f19e2bc439970a30f25bb1a31d413356d0374cd182b687cb0e2daa4831ccd504574c2a962dab482ae5a54b5658130c5acc599b09d0b728eb48c7242698b494750c28e69946149274908f904eb52608a90e5182182af95357413a728c71523056930c30a0a598ec2b026083056d5a42f45497d2be78854861afa2be5b9ca2be2be5bb1a528ae8a90a90f316e3e58d1690d33a462aba2c218aae9813b43b43b55d1f2b69823025e429d691692dc5a49faba17a27e304ad0a72a451aca7297216e1825b4be98d68409f304be8abadad08b722452829cab9a62bc4f829cd32d655ca333c5b4b2869b1a31c79a7e2ca161182909575b4c69f266a9e076ada548728a7941374688c1464504b702b4a718e6e84e8895a455c639821a6b68ab9832dc304b4952618c730cc133c539a665cad0950a734c74829d193955d0c32741ca56a8618215a2d2ae9ca5b82829faea5c4b485a4609caae95209a2ae27e63b2e2962a5433b453c6a8ad0c108705b31ca93b56d2e427c5b830cb7304504b28ae8d52ca5b8c70a90b73cc6993e9f814eb995214e698b296e678ab8c708729c594b7374cd14f0d359c3cd472bd45))
(br 102
(k 9 14 0x5d451cbb8b72d42fd570c12c22ee1615dd3f292ba8ae9a25aabaa38689475645754f2ca345775e4852e6345792e627cc10c359545061ab260cc598128aa485dcb2a8aa096ed2827e5b85ba82bb8a095e1522dd4f65c11667853c8b04baee5991a145234234d12fc2342825848d5dc11a5f846906a795e05d4d129ea297e29e5795208d34451c518bf0ee598ab0bf27c51caf0ed12e5dccf26c3b41365d4ed5145dd410ad9062b65fa9e15b1ea4d94f2b262c25d77344b75ec2bc16e2fc4f91a26c33c5b95230851c694b716616e438a092e12e679ba4580972244696627cd51522dcb514916e3545ad4103b96e2a54530c2a4608c382b6d990e11a2eaa297b5dc618ad95326c972cc304a394f1455dc2e6bb8bb93e9f8aea825b8b98b996626c51c5dc449362e49733ced5b426c514184a4a9e4f8b284d84d889514ed0ed574a90b117d2ee61c890a49123049f15b2ee33ca930c2ba2b428ca2aea54a8215233cb5051aee12e2983755d31a5154f09b3b433c23c4fa7e11e2bc28ccf5dcb52041772244688f2dc30428a44aee4fc9f0a3aee2a627ebbab25045dcae8bb95b5e4be8c79775d46656751497344d3)
(k 9 15 0x28e314b95755916d0a5136c68c30d12dc345690c316eaea9e17226c6a87698612e6e860cdd15b3166896e2ba2941932b428e46aba689361aa61860cb73426ea32a2851d6d0b329427c5984597518a679723d427c6789730c2fce914f08d0850852545caba1772dc548b92b54517d2947a9a25a82da28e5accd8604b725428a5b5470de28a5b952a79ba33cc11591820b32d55d051cc15b48ca8a6a95e1aa564234cf0d105f88b31a26d4f33ca53c41e25b46e98d0f16042755d1812da54a9e282538ac8a7a7e5a897102568b11822d412e609a21933041dccf29c316ab9870c15dc9f0c59671bc324a7085326574b52bc0cf2b47688926c1bcdd0a7304a95143445a856a7e2740a73042d4cf57456a9e14f16e9fb1a0b72a56d06892e6042d45382dcad3458d0b71aa2143449515e12a5aaba16e234a90c1152b685493aa29722922d2524a90ed1ba16e468ad0ad1ba4a8b507712e3166885b98b254c10c112a2ee56cb389f25c9d0539822ee4b8bb96e182b3952a29860d128e908a39522ee11a27d3f2d4a980892a4ad13ab4a9e16e1522ea6945959310a5b9123264fcaf0569da11a6892e07694f2a4b712e29c274c3375453d4d3))))
(br 151
(br 125
(k 8 17 0x908a496a30433c9c815eb69a21c6678d55a43cc25cb915e17733cc317e15e30cb7304294b287197e2d22dc2dd65302619caa781932f4b685b95eb4a9e4f4a494b14f292af9c65a89d052c2bd4f28eb483154b29cdd30452429eb49ba54a3a024ce530ca7072aca0dd21c5283754930c374af5ac38c6e8b28b29862bd9753cb70b50a533c2ca7296e0bbb02729862bd7b0a49a23741da354c12e4354524dd2ec2ca6094930c2dc618b9173304678bb9a257adaa28484608c998a2ee619ba2de24c524a394f1d319365c548b4a8e498b32be6e82a5690a79522d4c338cb70728a795361cc32fc2a418161c24c62a9eb49650a7b02b08a4ade29eaf96e0b4a8e5b86295f54c8714928a2f6a79772bcc90a28b55dc2da2da62c549c6a797b03da9ebb96f2dc5dcaf9861692a462cb751c18a179604a951c6485b54724d5333ceb)
(br 121
(k 9 16 0x2cd452bcb51866a8a78c316a2bc584ad8ed28e5999a3442ae5a8ab99a1162fc970cd51ccf05a94f33c618af29c0bf2e6484d1162284c715e19b31c76852979344b50cf2f260810a2e47a9a21866a96a17e37455cd10769426798229e30c6649096134451caf0610c3664d50d115e608bc8cd9425cc478bb9666799a46ada0eb5f44e8a48d1474304a79ba17d4e4ed0bf0cf2d2639a23342b5570ee6697ebc830cc759c14f474cf17e2ca113316678bf5d4cd284344618594cd149344c719e59855ca49a2374a75ec2f65a54f0c72eeb28c4ace5782d2a795e15e648d10af30d9706095e2fc2fc618a099d31ceb0c73b45d45f8c31670b566c768bf31ce316706697e8985fa9e1ea61853d57292539a215b3b4578beaca12ea48bc83b8a78c32fca155c1796054f14f55d9b0b3142b999eb69520b28a5b1a5c8a51ea2ae5a56d2d42da6882daa49a2ba9812a4172c68a798d5b42ca50b0260a32049a82116a38c316a29caf14b1732962fab2aee51c1823baae67830c759e22bc4e8a91690c0aae54ca73045b4b517d0a92d45d4d1334bf14f0d10d15a4a90ed6041265e476941177345753342f6668ed14b5f53931cc5)
(br 117
(br 91
(k 9 18 0x18356cc782a4c365cb189c98b53c1455c54f2d2186bd98318b2d260d47061aea5a49c831db36041756dccb60d5b1a3366ab8a7863da5514a08adaaeb1b5e37822cb32de51c28d5715b30c0c35056316f36e63d5b0ad98658d5723c60c62cb30ba9da5e463d4158c05ca72ba9da22624cb5181175655491864f4a0ab617b44c3358b179186d99a314558d576bc18332c479a356ca2889a8e11e19689aae0a4ab6618ed2cd970a30c92c64984e5ab36e2aed18f78c6baebd8679473965dd9332e89818cadac64781bc3999661a9e4b85142a4bca8a5d4b538c5e4b90ed2843664996329e478b296160c2c676966648e51572c2504284c589353cdd0a792e1823958114f2a40472a4e355c5056f30c13ab49810b09652924ba42304c514f186182628bc87d2e458c16c93306478a396f2c65999ac383d855c25b46518731c615b44cb7862d47146ab8ad9664596316f28e28e18136ead9633357960c3342d5b30a4916c1b0e2ca27e5ecb4ab616d187695612d2a3837466b06b78428cb1423665e8314bd142c7ac6a08398898f618a62c259460dd2a4728c587b2145a9c6a783354918b53c16413a4595723ccb0b90b32a47708e952509865f8c18888b0986668e504457930ecc96a3069f85a96d3b41795dcb198b3b53902f2c69816ac27257b16718cb849af6898c3ac6a786585dccb1ca2da6680e65fb8ec5b060ba9526ad7730e62c6346956d2d4e316944c62d635055f)
(br 99
(k 8 15 0x374484b917a2c429e609212825085045f53958c214528e538c6049caa6179484604e50b6b026087a96a17f54c498c314960c970f53022c6be876b3a9c8e2af858d410b1afaa78505130c92825e48305aaf2498c2850afaa78b35ec24cb18ba8bab3a6155f0932cced07a97b20c106388fa2fa2f4609422ccc30b318217d4e4b496a27a769791630bd5d54105097a6146e8ed53d890cd18127c1c49353ca132a19b51d752d4c48c15e45e5411791812f2719da169374768a099ace81c4af9c6618a08a99da30cb35b4a90cd0b31527685a861854b2a66a921ca0ee524cd50419a2858d0b9394b4a9e2fa5b4bc9828c8528930a9272be84e8b094f33453cada724586796916919a49866a725a8b28b68659493342a4bd5d42a45e8b55a54115309357c2a4830cd2424e4c08c095255c973b4c5)
(k 9 15 0x658c922c5143355b2d4a78b783fabe192444b68dd56cc30dd1c61860c33345aa9253d190c915f30cb68fe087334a9888986468d18870cd222618e30b10c321cc906f374a961c5e453c6186748899a2b660ada468186a48cc8c32f2b699a22658c61a9e8c832cb50b68b6a7a7196f30c2f466866ada3754f2a5570b316960c0c266822ca799a548dd14f3041625496ab6a8e1920a12946498651ca08b531458cc18e315f65c226193324931c6cba9e0c50598c55e4c90a9375690b55854708709325cc32bc0a628c9c9692f6a78a796a4f43b54144c970bda9e222b6b360a944c604bda9e38d5f08705794a1da508be8a50e26591125cc302f29c8b2a82ad854a8a3666248caa60cb504504c357c514c68afac6222b6a9e4b816a314cb25c2f87717e43b4e0b4a262d2a992e2de518668a7b022a4674c0a8a18a5e5690b50a496a3b5535bc196548b90a90a9604c53164bada0a111662c628a496ab697e146bda8e28a2c2668509820c31dcd78b18c32fd7b0b512653c3b55318b16d5e45b5531462daa78509865f8658bc9a30c31dab694f1645892e54862c68d6d2d4bc8c305f8cd30d4f4645245f84bad20975f4f108b14929e4b99a3041865f84bad25a98a18654d5f55ccf)))
(br 113
(br 175
(k 8 11 0x2da27e2e56929e0b6a9e3b4c760430c56dcd5d456d793d4604336c08a56354f0c32ed390f505da3a5b5690639ad31ad5a9e1ea53d4b0ba9ea595392d4504186b297d0b963458c5cb0231a604302c6ad20d7ac678d815f4a553c19ec095744ce511d1772d257853d693242bccb0a08ee14f30a5297729c4f98615758c6354f23a5f8302a7aee15e8e95733cf10b52ea27ec68a48b6a825e4c70cf19f5dc34a5aa7e2c617556d392922da5f54f27e63952029d872d6b6a7e5845acd097d524bcaae02d6d2a7eb6aae2ae5dc29d3f282c682aebb94e2d8d296d13f594b5234cd)
(br 140
(k 6 12 0x2a49f8c58a9524a5aea0b1b1ab08ab8bba96ba856d755245f99f18e9f82fd3f61cb185397519e0dd66463d3f2fd571710b0a7e5eb1a2b633c9fb02b699a152b486394b1753342d2a395744ce5)
(k 9 15 0x20cc0975292638ad82d263ab69e94144c4f45f8dd1493d5571412aeb18c28c297e2bc33c294bf15ebe8ed1ba2726046bd691851ba5f98ea7824c438c320c5143355706e99a3d4898c361c55ca49061f21922f5691baa794ecb84744a99228a3e83e9866e9421111429c94a14f47453d392f41e4484a10a714544c85145294bb06ea9ead8dd3b4599ea6384687d30c529520c31a253c832bc524ab8abaee17a55d8b1063e8bc876aea584bd1c4a544c1da448a530c14a4195e27e4e4ab89cab6214525753d45c4b297514f3224f42f58b2f2b4a3a5a8ab8768bd19e2d26e8618faa79ca14a514604c305a4b290a8e8649ea085344a51865a80fe52a9e1967a9130b52ee13c3f9865482951329e518a494719353caf65c31c1422c4c748430e31d1307d3d4a79522722ea55c1f56944c53caf18615b4e4f514f14f5a51d2d42d22aec58528faa785296330ce5624b70dd27e33630d5713f2aea48b095728e2d6a49415d432a548cea820d297acda9eb48214dd0a50f52ae769522c45d4b905ba7e1426e9062fd450b71722fc619211410a55ac59cbb9863ae5acbb8de2d6504bf514077514b717ec397628a5a4598a78bf5e4c38bcaae336b38ab833d93514b4857861ac2d291a17e5d850857850977694c390a29e61d931760d15143d461aae5a58b0a530e64d792dc53c5147ab3628e56cab9452d2898ba8832e431cb49861492945dcc361c44c6197e5496a31a33e6359b02ccd55141e5576942fc5859b4840dd2fccdaae177355451774fd990b099e4fd8104459b664374598d0b3a33abba8a58c29ed08b30c756d810cf2ee18e418ad97eba8538bf4fca9025a7e08b1aa5853f2fc58452aee2ee5d45f8dd2a5873356d)))
(k 6 11 0x2823342f666851d6d0b74f5810b515b2a657ccd5d4302548b7514ed1aa2eec0a8eb09652a65a46bcb4a9e8c851d6b2b654cc496606195231c2a4a71f459af611e14ea4abe7287282acc7314e9)))))
(br 159
(br 103
(br 117
(k 9 15 0x16507755c18d142335b729d5f05a8a766cc70a72dcc792608529c2149b05b94e4985bd9b31e29e14e2d5a309b1722d58f55c6dc5bb1633a0b56cd570a7444c5aee47810a92aba608b111a4f89b15e748b984a877136bb85f8a492a16a4989b05e9f254a8e3365dca73ec1da4386088725446829c690a91dc4684996a478588fe16a3348105a91e2bc538639263898a6986999b18e0c79775cc5ed9b16e3b8a794126c53c505470b52dcbf28411aa094f2ba74834caf16e2e649828463b364785cd2526c53c479162ee5a85a97e629e616508516a0ee548428b5152539f61f657aee2ee62cb70d991618b3664789334d5708b0d35dda70af1692a45ec5497e07b2fcb70930bf62cd351c1f455c8f1422da2d49c9f623a19a31678ada5dd410a70ab9a7214588d3b1a5dd8b1572eed5abaaf9c62ae04f9a626d572e63ed8f0a707714e699571f618b29d5f69c1b11b129d731ec6cc2145d4a91ecfb0334870b50a93b42a4fb1dc2bc53b962588f1366981924284297a30421ca93ec928304fb1bc635dd43)
(k 9 16 0x638bbaae354b296a718e91b616a798314f33045d8ae8b51f66987987714e0d557431eca96a1a657d6b38c5dc2d4e33ecaf0af1a618215e799f63949b0d31661655ac25c21cd355c50cb68da31ca715f2da04b94b0dd4731e17eb58ae8ae842961694c098d5b55f62c16aa398f2f628eb58c72bc12550c9707706329c479a614318d4b5dce30b30ed0a950431d730b72cc6985997eb682d44595e18e2d48708b26c2d4bf31416abb89b18e479e66685a814c5c90e26c1522147495ebb9a60299a629ccd15e6d8334d30669a6628fb0ab9b6a192614b18c2f6634abaee2eeb694a14a34d6b0c69ca2ee578579e2c78578548f15b4b295d1f409734d770af2d45482bcb516ec797218b34c2b4699522eebd8b28b2aae0c652c3daeea199a718508594b90b90b969d810d32bc52ccd31c52c2bcfb0c78ee594d3136bb8748548b51e26286999aab9e6a781bc31ea78cd90e479a6336a18698f129c29d730b728e59852cb48baaca2caae8a517229650caf2d41432d4af34c51c5644baee17a6985a8295772bc53abe7884288d2f612e5dd43334e304386994b2bca798e10e53db709b09b2842fc26d7f21c2dd4f69c564a580a923d6553c5a9a65cd770574a12fc1165cca126c29e458b5315573cd1d119066ccd29d43053ccd55c0b52fd8b51c08d3345497eb584b95e0660b915e294b518c3daee718a1ae616e31ca39772cc31c8c818e4dad61c6579475b42ed433ec2a45dc5c8c15b42ee5999a1662da7d95e26c5dc5996e7985dcc0a9e5ccc5874aae0b2aee51cfb193574a08a726c56c5256b31663cb9874aae0853ed7721c21c06353c4daae10abb91e2cc2cc7733429e5ccc5a8212a2a425c3b8875dcfb16a29caf34d45))
(br 99
(br 121
(k 9 15 0x51ca11622b45a8ed052973514a791d344574574bb96553c29e6d8d11da7a86686691e19a2ee769667583347aaee19aa78af0cd0cd2cceb5ec2cc928b388f36c574d147415d3b452a9e1a28eb121ea2bc5dd7506d494b32ce17e25c8f04993e2aca115a6683ac7a9422e45f8a391e53c5a56736c2e6bb87aa9e68ada5485cc4b9ea2e6528af08f3344383b9af11e758d7a9e5b87d84a94513a7488f17716210655d4f15e29e4997218153c564594aba9e5cd5d27a5b453c4e96d2bc8717705c90e266bb8af59c5942a45baee27c8f3d411e4382c46090e74821ce95dc3a42895e8e83248f09d16a2c44f9d22ee1dace952759a61da47434a2ee2bd751775a56d14f2b40f52ae6dad28e9520f50f54756914f1525d4acb024e866d5716516abf9730a15dc2fe7589d2bc2fe758871812aebba9e2fe30230414ca916a438b2aee152304af47427c126a793a2d4b28b2866d4f36ca90b55ccb9574654a796b1955b4594524f517f5642fea0adaba82a4eb5ec59c20c50876b36ae83ca962ad770ca9592eeba8bbada1d6b2b320da0da998549da2ca53c7913a22d8133432ab982a4eb6742cabd875ae65dccd159302574ed4e4c5)
(k 9 17 0x35eb992623c2e6ae85388f3b4698b705393e2e6ae8284ce8c0b5eae8ae94ec18c1a824986456919d5b4644c199a32266d5919116e35e4fb0299abe11e08f0a727d5f4cc33a5b8e918a69aee09f26c26c931522dc2845b97f08317eb68c51750bf18165d852daafa6613e18155c3149313e5ed9b1975dcd351c59ca391d1ea18a152a296b16b3d418a7a862adaafae61da13e758574af9d665cb39522dd8309f0a918a438439ea2bc1f45096718ab982a4574a13ad8324c4743d48f15f3acb98758b93a41d2b595f28e65c5388f2bc15e7499753c3d42a4eb3141ea2a48714f2bd6734c52457cf5142e39732ae322cb85099118abf8a3ace2b25b55f19b2d655c645672bed387a93e4383a59113e57823227c62afe69ccbaba32e5fd5704faba55d731852da2b213eb6b3a31474abe758629970574c51195c59b5fc25d932cea7a666d8282bf8932f65dc5fcbdb36a396617b2322a54502da75a66af93e1ba2225c8548b689f57c5984f9a675a8e1562bd6b3ec0cf9926691d1cb3d4376bbb061ab72c3d8bbb06758b39832bc2da574575813ac2d51d1ea11e3d4374712bc9357c0cd141295190b6b3e548f62be28a8c89327c57424c4284f8f6306525412a4699d612e3ec604ab87b46469aee30609f1c4698419524995ea382ba565af60c25c1527688e96a7a8b90f529434caf1651ea59aee0b53d55f15d1390b565d5f0a12bed39570d7b06a38af83e88f152ce85a9422cd773ac2bcac8bba8a1af2bd1d1772956b1570d35dd4f2dc2e4af8a094f0b2adaaf9892a459c5089f15e8c8b736ce3))
(br 91
(br 121
(k 8 16 0xd10d1474c11ea28a1dc485b31210874cc4cd572fcbb99a0a497e668b109997e608408c114a2c42c49d1b111d24cb285fa92549ba324eb0c393a17227453c891f25a8a78b527411a5a9527a82a4b52b42a4569da698e30b10eb594c90bb90a1692b253cf52d4474474b69ea549a22b614531ab58b59612cac3b662b6758ae9650eb1eaa48acac2d28266d9b0e31ec096f2d6a7856ca7aca575970a2aca322ac95d1916757712515a5dc1da438eb1eaceada6691e0a795e474c10ae98265c3054f36c304c916a5084588e8db1a26084785a4f5344b50870933ac1e4438ed55c5a8af08116a234f513a6698a0874740670d668936668428c911d1da6087693a0ed5cc5f99a19a459d61da304cb8d15dcb3)
(br 117
(k 9 17 0x698c583596f50c1822d8d34cc8f2e6266266ab8a4ae65f85f96629ecb8c582864754329c47b465ec2d58b34db10a711ecb8cbae632e16638c1ac9985485a8c96c4e323c6a4a09b13165385cd5d65cd316161db30c91b30b532ea185d54329c23d8b34c18a3b88f14e99b96bb831669b620a734dcb32e28629c5999736c49b4e026daf1c623cc91af3046d8de12633ab68bab02524704ce86748f3356509318156c192ca9815241ba49ada19224d975758719d31615b6bc7328607d09f3249b0ee29c29ca09892ca6e926b986485258714923c2e628aa4b6ec586d89d284232ae9923981825098b574c3a665fb0632e16a7186cc770930eec182c4b365c324e361c1ac65cb309506f2cc7734c23a314668e36cc18b24c6b1661661612bac58d6d99a61c6374cbb06d781caae9412f60e6b6b06314374628a11a52bac586d84d9ba10e668c55b5331b30731b6c59a629219a459665fa8e1a631626d830699831ac9306bc93374b983258326c3b5430dd1421264da662383944716a7181f4e304daba33ab6a663b426cb565c2d4c38c90ae9923345a8e630616a76a8611d324608e50609426d8c54cc2d4e308e952274608cd1412e41ea62cd7b661ea4996a6991e28217a324728dd18a335331162d4b98429c62660b61ac6db16366479a65f8316669263c623c674930cb926c59a61da61d4307a8c59266982d952718c529d5f)
(k 8 12 0x1924783c8bba423981a2b5a4257caf0f514f0f55dc564a78d12bd2117702c485344af0c93d54514515d1a24e48503c9435dd212e4d302bca1aeea785dc7d0bb94f34ced0d329cf52a462cbb85e9652d6a78b295714aa29ca1490a12cab59471cc5942ca5a58f1f5770bd292c5853c851391c42844489c8a29086a8524d11c43552125caf16929e5d43e455d4f34c3e444b1619750c4e42245489669aee1022ca4495e7a8a78bd15e28aa494a5a8a751d932867a95f23ab98bf09996123caf1652ae1eaafb2e11e64c7376c142a28f50f516b17ea28e62ae8e8359331872ae398a73342e6a2871b2e578acac2d9855d591574743025accd1527a87a8aba3a65d690b9157334cb976344548e519aa48768d12d67a8a15142d24795ec5850c50ccd69c64c55d4316b2aec59a60bf4cc75cc38d618c2ae1fc2bd3332e479a630e5b5430a538d8f53cdb)))
(k 9 17 0x157334b98479a660c7d8354b90498d33c51d09f023c8d27da51872aec78a919211a2a47b3340f6ab9d671abe093394a288e85e96a2845982cd6d16157c9f3343344795e3948d050ada60424c728855145c8af15928a5aa3209f16a8e8b909f334d30b9066a8a3d9527186146e99d4cc3357b03d826c7b0851364fa6666ada2be0f6549c62da5982d4b331462c214f190e18b1336043056d6ccb116110a62c7d8564bd19a3049f07d88521cb166cd33ad471472ac394608514d30609675156d2bc464628a91c62ce69a9e1760a12f4f10b3ad215ec18ab8a114e59d731062cca90ad0c690e4e855ca38e6428438f92a4214af34c374c54740bd464e50e52a45b454919304274748c110a2a469caf94e51cd32e42de698afa662da2cc316429a624a54a8e04795210e50a665cd5705c9a60f6284a929c2846ea3214e24ab098a759b60d35943445aa3a19a5742855b5b426c3ecd35643043045a94a1821824d83ec8709726cd30d32a5450a1043942378d112e173152594a490e25cd315b29e788629492d51d0266ce91a2cc54ada11e6994f0b30499a6ce90e10e10e9998a66813e3baca2ba8885748728419a26c5485a98a5b487524eb61c3045145956d3342baa79450db15e5956d2a447453ccd15e6282666690e1264ccaf16b19b5954f34d670d30a0af618a15e6989b1529986296a604cd15d0c54cc335411a65ec334b53ac4ccb396b17f5745a82c5331f6c0a8aa38374a913634c19abd8b38cd5b456c3356734d4f0a9050ada608eb05093e668588e92ce69a6623a3345ac5b59f29eb39a20689828e827cd13347598a13e14ab38e30d3334152669421d62ba3351d314b555cf3))))
(br 163
(br 103
(br 117
(br 161
(k 7 11 0xa11412eeb497b08b55c2bd6f1572d24d8789755d4cd584bda8217ab497132cb083898f1dcb496a0cb5fcb785a8eebc8b697d53c9718b0b55dc6bd572f60a6b785ea9e698ba98f33a53c27ced19d5e4be876aae2dab7abe0b52842a4bd0a92de4456916f304fb)
(br 182
(k 8 16 0x9b1251da668a097e08b2fcb50b50d3152234cd0b508d2a4cb0cb2c42fce308d1da1822a4cd1624d866972bc812e4d8b73343367187198e54857ccd1e2588428bd2d4282574bd16a6585a8bb9525c8fa0575412f425ced2a46045494f04593624a4697e6682a5250bf18f18f70c5f952ba96a24a5d41e6549251624b8bf3c43cca98899531e65f9821531fcba9790e228ced1751fc372baa8a1795759d177214639521251815e463aa614f6e4bb8c744cc166c674305130c1604baabe5082856f0a1162ae8388698a62a63e83b9162ea604ed2a43cc608da0d31dc2e493181284284c133434c5dd530bf3cc588c13c41963e8789422d2388a91822fc18c54c931dcb53142d4a98a994916918e08763d532f4574b4a2254831ca130409b2a4bd18a1425a4c124c0931c44289b2a4588b916a126234c134cfb)
(k 9 15 0x6bd7962d5d05a8f162d71062b02bb857a8a31e5dccead209b53c5c8ae98ac98628fb0ee18b1a44397e2e56f0608a94945aaae0bcb029282a52562c5e4ed1792d45746058f15210ebb9f6125564196bf870d7f31633abbb5eae85dc70d7f5745255b1530b519a31d9b565750cd0cb574c0ac235e2fd5708b15d2d42d4fb5a4c56cc1692de23826c9353c2a45789f13631e498ee1365f9a60c72a5c3063126eb92e16233a6cc8d2fc18c499f614f1ec25c932dc2d47d86f1696cc1dca78c6699c60a797e3d8d328c3a4162ae9422d2bc8a49795042fcc53cc5fca787d97917933aae95917f55ce318a08e31e3b838842af23a54f17e698238bc95234c5f8a118a51b36bd825d930ceb360c72a42a5790a953c97179085234bf38c1f25f85c91a1422fc9b3cc27c458933ec1c60ee26dc314611a798de13612644ccb0c59776bc4714117d64c44d7753c970a302d87b62ce31e629e5058f2fc2a42a57b16a7d851ade5b8136584aeb264985a9750ceaee26d5d09b3342d4c144c5f85f9e63ecc508512a2d41524d84d92a17a5f8c596a16a5c8b229e29e3b49508d2d42d48131410a5a98f15d2a421c88aee5bc27c499827d9a6d2814a4b8b13945d4850b510aae8469e210a66816227d8131ca90b51363a457474a9e0872d421ca93ec6282d47d90e1fc4b89b2fcd31810c0843962cd8f28b562d5d15d5f447466d5d5a42d57544d5f)))
(br 137
(k 8 13 0x2ba5a42ba3443e96907d604e331c28434ca91961a61a6a796d1815acaf5143146155f18133e5bd6d0bcb1e76adac2876a8ac08c0b261a6b787cad2a7832caf8c5142302a29da3cd5d0c51793b4d130438c52c2a43e95f5d54116d0c0af21f54553c08928c1468c8fa71aba0bd14213628459ada314a328a7699a1752922325b58f175292548ae96957ce314934c31619a2e51118a32cafaba34a222628c58bd5b4afaea31ea29da2fa5b4ba82bd8f5145b5493e4b508912a30418f23c59afa568514692ee5285686589b1fcb48a5162af814ac295d464b515d2be2beb497528a548ae85ea9e2c4254b534ce5)
(br 162
(k 7 14 0xe30e35b4608b696a066842b3a2a47d0bdaba53ca138c74829623af2798a59660e36bc5e58f29e6995e0a51722bc5ec8c8ae9522daa799a718b582b59b142336b68b717ea79b63b4152718c116624cfb14f04daf662cfb15e3b4d36042da68ced25ccd16a5ec5f95206394a3e8b51422e5190bf2dce313604790e548b736c69aae2822ae5a8db1822bccb)
(k 9 15 0x2d4b90b538c304578d21720be5a8871f6468484b91823c49f05a8a59212bce313d0f15b42e55d3ccd506d982a983c47193e54ca50af1a60f12bc55cb538c2d4fb5dc304ae8fb26c15738c55c5d4b534cb7ac22f62d65bd990ed1b611e5dd9938c971991c6af8629dacc8b51366987197eab858952286bb8c597734cad9c63e42a43b49b17e12ee18d33cd755b4166bf97ebcb36232bb855d6d62c2bd9d18b55d7734c6855f38c2d455d6d3cc68462ccd8af38c38d775ec464ab97b06397b4445ed4919b55d6d6555d16b0ababa7185e45e59f38c8b0548b138c79a4a17f15257ce331c67c63866dbd136ab9da0cdaba4596b1da56d7b16118a13e5ec7d24abbb0211a36c32a5d4e32ba18a7896a2ae1a62f575057d5738d5d19b36c38d814941432f62ba8cb367195322c38c38ca18d366c38ca18d35dc2325096626c55c8d2a676ab26687196f17a16a3c56918234a5a4e52420cd89f2be6d9824841c6b68f33c45ec3b48d2fa54ce560450c2da788afaba18e5481f5692ba5a9c62d21aaae9e60ee18ac09a6578604c11ca2bc9b0c70db1da3cd5d15d0afaba5b476b02609211692d4b91b10ada922d457cc7222ae99f24215d1795b4e32a63cc28cd36043025f8ae8de8b6ab6bc9c6362beaf666a9e1e22de69878aea5a4ae8b495d29ed283045e9e25a56d0d30ad9593357b0d35d456c5d5591755b4f10cd16d4958102f55f3c4504d35a434c32428c438af2f58117b3355d08d14a04b1f4528ba942c7808ebc8b695f2c2a194b63c598c7942579492d4e31692ba2bec08a93ed1d))))
(br 95
(br 117
(br 182
(k 8 16 0xa095d504b74ccdd24a22c6b6745d4674dd28ac595217a78856c458bd2244682dc4293e11a2c24faba292a0b1608d2e45b84d911295790bc88737a56d9d09f1141646e9165499a13e2944686683788b24a31d5715e359821522c45e8234af304234cd2cc16e10e658c7304548ae97a13327c598dc90e0c11eca918e13e10e1ec6126c7999a0609b63f9e2508548a11e222c6698a092aae5d442af23726582dd755245e82145d4bd3358b063a4a51456d752842dcc51825a817a548c134cfb)
(k 9 16 0x29ef18db1e6b78a79cb1e6c38c28ae96961cc098f11d2babcaa630e3cd5b07313e1525f47c9e636d8b0ae97a274429571452d45a45bcacafa2deae858af2438be92536d9b0d31f25042d4b115d19a16162c2ae588b897a1252f45a8cd5d58f34c0bd33ac79a6b490e2fe3d84b8b095d61cad8bc98b55c61cc53065bb660a929e9986491611a798fb16a0aeaf25d58b1ab0e329ec5ac25a438cdf93355cad8ad8399e5574b48649e63758315b17155c234c389f16a55d611575a45a58308e91227c7d8b55d58f0a0b561b6c58ca899ab23ecb4b06b796e07d846b16e595b2dc5d4c38c396e2aec5b661815842d56f66c2d4258308b50428733ecbd66c2de889872ae6093e30e5bc525411813e4f30c119d18262c6136cd369412e3662c44b34c3987d86f2cc2f4e30ae8b49525645fd5738c2c45a82597a1115e4cd34c9f0c918e1366686691a0c9284bc8fb2dd83045b3628a5c54f11a33ed98aeb063d829e6e89299a468f92822c4f35ec5e432c609162d433619a4f96a3ec53c574b570c12cb706b1f630243b6636cd30c18a11bc458c196a3ec731410458a48b4b3ac293a5f43251d06096eae872962bc8ae84d99a2c4a105b99a5a85a98a898458668a91572d49f05490e7d84f8de1521527d8b50cd2347b0b50dd25c5496e718695692f2664bc8db3526045e49f66c6058315917f6059d57432c66865afeba82d28eaf2be8ce88eaea5f5910d4888af25fd9b53c17ace8a10e532c0f6cda2216e13e3759b605854cd5f))
(k 9 16 0x1845a90e30a09768c608b490a4f84f9aa2c4f10e51ba378b70d318a1a610a608e544c3147311d2a45c8af0a797215f395132d22d22dca5074a9e6e86983056944ca28c08a95b4f918408e9f2c09821a6788a50d32bd250b48a93c4579a26d827ca906115216e2a54f3947885e9452d43741ca36af2568c90f92f45891e1ca2a47894a06d5e42dc8f2d42d4a144c061514a5089a3214aaf9ca1527886e8bd11e6990e0a48e65a8c70d33c51d03d88518e27ca916a1964683796e097394548b534cb90b30b32245742cd6d28422c2f4498438bca9e4f8b356c5291a0872ccd30b694109f68c63ab6548a08439926e99a14a1a69086e99a1a6788b496a232126698de36c36ca92bce31130b4a9e348689750f153ca506898a366a78aeaf66685b94f2e41a53043055d0af34c78a9e2666692560418a579191a6232a98cd56435431619d235793042dcbd99a688bc98b1f25a8172698de4cd810b32f61ba1bcd31191f23086696a57a8a0af34c34ca90af14218e36c6aa661a63543e4af1bc2f2a28315575a4d130412e7c8a115e1422bcd52925a8a783f8c544c529e230255c688ab95b1526e86eb7a6842ae689820bcaae689f21a259855ca49f25a99ab69e618217a72824c529ca5742dac095d3041cac08548e52f56953c34c604c147434c748e5514fb))
(br 167
(k 9 16 0x5b92ec2838ca90728315853adab2f423ac98758f31ecad1ba34c59c8e995214a90ad0ad2d46d92e1d612e6993a7a82a5a50e3152c2993193655115a4668ac8c282b5853d5694842f45fc1422e454b0acd95f2d26d85c9f61532f46d8c297f2be5ec930af996614bd93e75820c699d65783d86d8cd25c65c2c57b0b164c5ec24c4fafecd9d618a3ec749baa482be2a59b0b75dcbd84d8a964ca99d61d62e4578cd38c304f34455d16d1d62a45b4d58d59932fe6d92e1522ddaf0af1823acd30a9054ad20ad2a5790509d6b6b362f25b8b488c8b75f42dd716bc3b44e8ad1ba699eaa28304e91ca5ac6e8608d58c896954c34d9325c3a464cc2af2584b58bc8c55a45a460adacd8528b4b5634d5f36c35e2dc5757965c2f2bf84d8a154d6d0935ec6bcbcabe10a304d30711623343d8c11b61625b98a0973145755f09d34ce93ac5ac5a4cd97765c13ee18bc95d66d7b0b38cdaf254854962b68668e557c2a41672a47b25c152cbb5e1caaf8b495f2dacd8e216227cd338c18a75841b5e162699e619b57c7495307b2a66e8e519b28c698b5827c5e95215243b36718f33ed81)
(k 9 15 0x5dc58438c75ad2464274549a6d787184e8a919a8c86e9a65b5670529c63ac3acd32d43ac6d9961970b3574f32cebd809360ceb0eb5dc2eec19c618338c578cd38c7a9a30f560ca98574cb29655d135dd190691820e964ceb08f5dcd36bc9f0a10335af38c38d6727c2e4fb0718fa27cd78fb0fb59ca917b1d627c7d98a11327c9b0cb9d63f838c52b5e1415a416a528a938d9b0504db2954b0e50bd5a4fb1af1e61c6a5ab60ed36cc123d9f0fb07599b1363ec850db1d63ecc109b2d466ada08f36c7695d2d2e18cb1bce1b3a386bc8658af66ceb0379533aca29f619b23c7d9c60af3cc27ce35ec1c63ac5b0eb1ea3b43b4dd0eb2ee718304a111e6d92e1a2374ab0719d67dada5487a8b90cf91e11e898479961ea4f9b626c374af09714a2d425c7b035a265dc9f0e51815146f0dd2bce31f68c87d86d81ec971263eceb0db44c21c759e63f8898f323c2acaf3157f09306d98521c605b315e9987a9a60d613e6583888b15d1bc8316d504604cb9f62ea196b4824db35fc5a432d7932209f66c66d7f6158104fa3a09f6bd9b56427c3065499608e99654b2e13e608bf96ab6a660b10e92f23ed1d65cd33ac1525c86ccb53d42b6cf99a1ba57824c438b693e548504a91622da4f8b696a388cb8a92dceb38d5f))))
(br 167
(br 99
(br 121
(k 9 14 0x186474d33045a42bcc13154b15233466d4b167574d316d2a45b456b261aa1f659cc14643ecb75145ec3a57d2da16a1aa15e30cb5152678629d6ae8bc8c53354908c8cd06a96a1b4758cd5255d2725085e4eb0b3952152b68b71a652c2742b4a93156918d4e4314cd3d43045b4569522743b53905b9863ac1a4759520b7304255192e434466cc15b55d0548cf574cd4443b4b694b0d797751434c67a96c685f45f57917d1a262a96b486983acd32d4508e686991d1724a9821825b85c96717930450ada11330433cb90b53acc508c8b7087314c11d65dcad93aae86947aafa14a3ac678c15e421cbe8eb1975e55d15d59c33c60942548678b7161314cd55c36c2b4a919213a19234cad1720a92b4ed0ad3a5450c9152152768648e92741ec5498aae83a57d08513a2541b4c50a92e4ed4e43aa7041b454a32d199b0c35acadb4a1674e4b8b2ebe83146d5941b617230cd32545bb1a31a3b5850508cf66c2e4569a6b686d83ec9517e2686d9421426784a9d209f19e5c8eb1422bcc50d3296c2828467b36b6aba608d787698a17b314cb9d614b315771af18aad8b733581)
(br 109
(k 9 16 0xc10bf2a4514ae8bf0bf5a5190bf31429c21c539723d4304c9ace302644a096965cd301bab3b226985e4d36942fc6cd63326be8ae8b297964c5742fea2aca17f6957125c346bf87596d145595935f410e6e8c992e2956716714a3acbf7ac17d574b298a18a295890e90b959cd352da70bd0bd09d3745496918269860ada2dc6049c9693156b15727217eae8abad21825e4668eb182aba8a75aae304ae942142c983b460b26bc9692a41fd675b41850e35a5c1169182bc9672a5970d3af221c4f8bc99e1721825186795a17e4f8c995e748b48549ba3056734c5fc5e45e4a564c1526eace09f23c5298218250a320f22ba4e899875aba548ae8ed16d08713eaea6660823ceb15733ccd0a95a42d6be9852f21eab49672ba9c98acd89c866c765893ad5d0c4aba58cbf87aafa2bab6b420e94cc30c315cb13359cdd1a133c266e59d6c08d58508e91ab59cb18f56858d0e5061982c08c094b17958d211520a16042ca60972182578a99633ad5d6141a6302998e32a6b38b3b3e0c960459cbc94a505970bd32e3d4c55a55f)
(br 117
(k 9 15 0xa107697b574b89651452f6b695218644d1904791324cc505d1da2f4d30498c32a4628d355c08566c579a61a63151307d84f8fb34c4b2dc0fb11e17a999c65b8f608caf223d9b07d11e5ec564a1376d78479a63ec2bce930d771a91495ec574bd9816ac30c4e59f17918633d9b074986cbb861693945ec1dacdb025f5391dadb97735e69ccb9c3356ae8cd0d0aba4e4b495271871cc319e36e498be98531a30d9f0935fc186be96d2cad38619e365d6316315d2fa5889f2ee1ec1ad65d5d0c4aee4f8f1b1ad58575810d597f362aeaee5b40cd4455d1695b45b4ae8e9604931b134e19a49b1acd82c59703589b6ad7718a5b85089c9ea189284c2b023027498699abe0909a76049b1da324ac823dc51925645b51111915250986266196af86ad7710c142e39862be196bb9a64f82dacfabe1c757d9b1936bc312614b28d7b1aaf8ae98a2ba58cc08bca8a8c8afadad38d48d3b26698898575712f25a5af1a766c69cd30d5aba4e4445692ca2d2b698d57d9724d53)
(k 9 15 0x2f4e52d637415d55d773a4c316e35e146bc85dcbca325ecc314b2f6314e91191d2498bc8a48af3a46e9a6678909792ae10e2e43a4af2ae10e479a60f62ca5b45f4b8af628aab9420a555c8f0ed5e4a91450c30a50b695d5eccf13959d9b028425d671c4c30ae9863db5e54844c8f09ca267a8972f62946b055c6b23db30aca72574a16bc6bc2ae1ac971114e5b31af6acc9af25b8bc84284284a95e7488e91e6783a44b27cd35dc59c3785a4dd0a2952618cf6bc33c2f6668a515e30c418872a59b17e07495e679a6b585c8a52fa59432ca58714f504797a35e7ab4a595692d42c5810bd01c4cf30c30d692d4578b95742f2c6911067b36d78bcad25dd8d1635f4adb025753919a0e0ada59c1f4dd5a42bc66aba302302bea7254abe71815e1525ead2718d31a7099b9614a2c66e8f6cb812e23c438af14ad99c607294a5e91115e99aee0548a338cdd18214938ca55acb7052ad22ca6086082dc95136c094917a1825083f949274dd0718718578e34e4dd2d2c08c098216938ca95ac38ca59b35dcc31b304399f26d6b0685636043b59b139136bd8374508ed6056b152618769455dc615931932ee5ac5e82a4dd5240f210e1bca9374af34c1723d8af98609534cbd8b68f61523029cabee384e55f16ee584582cac997f21dc76cc2b290888a72d382a48705490e57ad617a10e215450c352d7738ccf0e90a51825a4bb9860889811fca509b14a1fcc33744f8604a10dd524cf54cfb))))
(br 171
(k 8 14 0x2daa284b94315261825d9b52c17d624a91772dc336a5a86728a19e234c0ad214b52ba28a484ae92e14334ca92e4284574a92da0c59af66c8f08f5dcd31650b08d321d9b0d35dc30c634bd8d9b1e186d08da336c58c78c7b66bb8b69e24ba866682f4608b950c23c18c97334334c48374cd50ca91430a318f50cc1314334b70bd15215a6683b8b72e466cc58b929c10a8e97e699b60a918f35e69c5158b2dce303147125c28a549c6cd8cd8cda9262c9318636c30d7723c574e918a6985f8c797728c619af051a320a9514285d318ab68628508c52fd7b66c524c798b0853a4629a6d1804b28cbf63d63034ab6b4628a34a6ed7d1bb635af0c311e2145f47734d7703186c54572c971b61b6698f163d433ac0b5152cd8c51362d854b5e16d3c430c2d4eb19aae9452fc3c46cc2559b5742fa66d5d314514e934c2e46081dcc3172698608a716a6281866288b1dccd52cf3)
(br 187
(k 9 15 0xc52d43358d3022be2a43f8a308f2f229454996334be8c4b265ec972be4d9ca196594f904b9ca6e8304a30af982c697b3a42f4749a605b8fe528444a525c1622a49730c66ca307f15e66ca18578a10c332c9715d12e5955f032cb950c2b2a195e0cb57cc3312a596a3125b41864b8a190e6586354b63c08d30c975ecc09e212e2964684446c56525c444af50c2d43257b57ccd019ccd23a478a2979286578478cd1d21d2578cd8af50cd9857ad6b283a4af604d338c60452c1828e8cd18a69834d452a5650c918152c63c628b29d219a31454945604d32bc15d52cb5444f30cb1da604c78af16d28a35e625ab15959464d8f1392322deb6b362caaf8d191918a624afb02e584d8619960bd34c38c5ed4325c57b1e19b12e14261996336c7889b022bda1145324450cd9960c52f4b7302286b285a4bd1435942f4b2b1ac78594bd325b104b8b7574bd85cabe50c6696d44425c9c89c95d1435ecc985e8e5182b4a220d34e4c996963c5a5651392ca2bc1f4cb5143a45ecc507d12ad28c96057d3ac594579810bd038a9657a4205795a3c8569522d66046490aa289095d28a7585b84b9c63ac5e83d8e31e65798f0c32868896a15e52c3b497304fb)
(k 9 16 0x1b30d364caf82847d94363c3ed633260a31ca0ee1a65f9d6c79b31e6bd8fe0bf1f63f8cd5ac1d6af85ace30a921c3b89b3ecaf071b66366498319431f634c4982d4fb14550c28a5a942718db63c970f31f6b78af8afb12346b58c0af664c52ca2ada2dab78b7a32cd85256f34c574c696557c334768f35749c9523045b54515d464a10d333657c336c9942615810c098925c524b2875af61d6c0b3652c6055f1f5c10699522ba16f5246158134d9b0c318134d6b1495ed8b01e6759521e65aaba3042debe9612be575390eb4843123cd493c4c50ae92128ab281ca3cd5d1e2485b30eb1ca3c49516d5154911915d57d1115f0ed66c2dac99a1515815e41933ec930fb58c898bd9812420935ec2a56d514e30498af38ca3069a262bc1c6579f6b5838c51b1e34cdb07195e0af1ca718fb13934d8f6cc574234589110b591a3e5814e423c304fb514f30eb1a52fabd8bea72312ae834d212f6c0824d8f36622624d7b6355f2ddb704995f3ac46452cc528c18528cb596d604a5866abe27275b3e1b32fc31a89abe50c670c5062c75926dbaca1b75946057921428c5a945326a49a634a28c3ac458548c52325197e1164654b0c9b36bc83b97934ca1ade05294624cbf1163ec1d6b1abe093604d30b907d1b62847d8c516357ceb14a3f8284f35bcb7057c9319c4596f0fe28c3ccaf8a1946051adea49a65390e1e2394294b50b50b5484b915f1e22be7298115258cc305aabe0a15b4a91a631aa199a30257434c325535bc2bebe96515d2fac4878adab1832d7916d28474a8a1650a363d632de2da594bea8aa19d60a62424985c8e32d42d4c305318624ceb1212725bcae94534cfb0a316a2ca6058d17d2c69c85e56d51513053a420f675829ccd28c3343aca1514514758fa15a4387894514630469a3a1d632658d4544c3ac3f8a3294db25da7))))
(br 117
(k 9 15 0x5aaee6cc75cbf83352532aeb9532d46d91ec785dc8f2fe32d6f0db2fe5382ea5a90a2a4284f11590baa4a584ca96a4b823ccb13615230c634b525ca9ad2d783d8db01dd2526c37ebb94e22db31990c91da2f9b154d730b517d0a733429c3b4538ee23c4dbc6bb825cb90712ea538468cd12a4789b72c1dac79b6322356b99af09b63d5334c474378be98d0618c693e668ce97f2fa78ab20f12e2c6ada7683cec599f1692ea5484598f2ea6696f0b53c48f16918216a32cf1069222214cd065b3eba94e1a519a7cafebcabe3160f163c63da51596656d31247450c17d314b52f6668c0a3a18f2d56d65454c2a466b3619aca8cdada1a6be95f30c332be85a8624b53c56d042b3a6c4888c7aea66af20acb5ed99a10630cd0cd315b306698abd96d1812a4564c59af34d9b1bf062b7ecdb2a1b32decd85fb7e16a66daf624336d98588c730c29c4d8935cc6cce357d5d5241da4799b0e32a65f8478d1b36152334d315b1422ea3056d2fc25d432d412ebc8bd8ba8c15b42a4a118f50cb51a51d11926959b0b6b66b997b5745cccd9dabf82faaeb36336bd8548cd0bdaf26448534c674464bd9422f6748ce98d50d736fc5eca9824cd30e3196a183194217e18250af2175334be8fa5a8be9791a62faa183e8e95ecc301532846d304cea322f6097284c934a548b70c591e69aba1525cc5b8bb99b5ec0fabd92e136152479a676b5ea28564f10d7aee2d2d1aba604cab360e36bd772e6d2b12548bb879b1254c9b0cd8ed28a1da5a8f162c66cbe9820c0a4a608b505aa4a788cdaba1525cced2856d07989329c478bf0f36bcb71af2ee0c630ca996f0b507130464892972cd91e125214e934c0a118c4591e26c1992a478aee1e2a9ae639630ca99a636669c494ca9536bc9750d3d)
(k 9 15 0xbba7a2ee62d4b0b548466c9e98e2a418b2e42e45f2d41ca14a5a86390e4b852a9634d7702e58b2d416a5c9da5759b2d6a285dc9728623228666c973940a54657731c25ca19e20b5514564bba86a585094928a50ca90b517952c2b2a19e21da5485aa92af986186186604a10c796a5ac618b5af2de8b68b5a3233618b6bd5f52c23cc59a6ac8afac63361a63182586357c61aee1525ac25c7d15d18f25c5fada14a2eeac97d08f63c2a56b4642ee5a9a6a298d2ea5ecb694566c6345d55949435ecdb2a58c16a0f69292e1da6983d946bb8de95f14b1a6bbaf208b35eaf9771592224b986a199a2da0f121c5495d1a21e2538a54743049e843a86286b18608b7514514a91432ec3e4539a65c85b95f027ca911e29d6d51423c5258b34c23d4b18a31615a1e867d5f5d408725ce349407b225592a627cb69da58d43334db13d16a1e22d47485498a0b52fc4b9426184754929418aae81dcd318a61a960d313d3c4c326c2843b429cd30b53154b1525c822cc307734c142314c30c35b43145096aa499a09b0c130cd3514f3))))))))))
(br 144
(br 106
(br 162
(br 119
(k 9 16 0x1570b59ca334a30a32fc1a642c7993b306bc89d98357461c2dd7953c5c8d16840cd55cb90d314342d4f1a2c786894f32433a648c996eae8ce8578559af3947b8d35e5595dc970a30ad394162284a3916668518459e630cc70a33dc5aca38335790955745dcc32d6ab8a185dd436454f34c5641a6334ceaaec78698234d31ca1a666af2bb8ab97f5741a6aea8ea599e322654bb8668d9b0eb28c5ab235e39aba8c5ae217f3356516563422c698c708b33431c7d0512bd9d0f72cab9ad60af4741c4ac8ceaca2bcad16f2d6c69a22ca3162aec8ae2a7a7e0798c33348b0cd2ba0b13356b173186b795e0f3334ae92e1162acbb85595e36ca19ee079ab2c997708335eb58931862b219a2bd6b0ab1f461ae663851c22d575e455d77049986c38a18468ad13a31e66aae19ab994e31a14e668cb0cd2c56b0a71562bc5caba69a0e11a27453c14e6981f5cd61c57af2244cd3e40d129e5ac286a598626b1a57463430635eac96b18b6855d02eabab8b9a13909b55c61879afeaeaf231a4e92a14718614230d6b29e2699a09526c16b2ba5791634416eb796b29655cc32341346184894e0cf22c53942668ae8a70a330c9d674c1)
(br 133
(k 8 15 0x284cd15e2dccf12f31c3347889b1652bd070af39c23a3e88e8638fa15a4d8af5e42ae458d315e4fccd09f8bf0d347c8395ac396a2f61712eac897355c675670b8b222eab3a7e3743345d8ab9ca304578c7067aae6984db26bc869864d654fca986e93f1b62ca73869a3eabb0e538334a1066aca17eb398b060cc711629d9d52433618ed7a9257a7e18e15e678b1866a7e718dd4bc34c2d43cc8d3c48b0fa5786589f9e64d82848b0b19e2594af3342bcf91b6375075ac2c6578cb1795245ac6daca11e08f5ac654bc98b5645aca133d5716f10758c58c971762c65ccc70c119eab8dd4bc11a2749719a1cab78bb1b61826ea3e61864cc3a3e1672f262ccf061b0e5cc6da3e11f30cdd55c15762dcd15e12ace84985bd9d0af5cd5919d0c71f42bc955acf11b612226ce709b3750757434c4fce315719a0c7aae3796b3c4cf1b62f215a6345bb5e61cc88c6aca728bc9f22ba50c9c9ce3754f)
(br 161
(k 8 15 0xcd053af22d4d355cb585ec9face9785986984e8f14fca70b753c136c689d39414e5e49729e14e6998217b3c4a58dd34469ace1bab1869a9e5784fd951725d82cc5d835474b539c16a9f85a8d339c2354f38c36c5b8cf14f39c58c798cb1864b85bcdb2bc2dc5e4e72ec54c36d5718661c63ca997753c5a9a68f8bb8ad1825d42d66847caeebc8ac8a78971775e49f95a2e27a8bc8ba9792b47d6f416b4fd9d1f23049d14f6b42dcac85b8b94fc29e4b95a08d3442dc5c8ad53ccf0d13058d02bc4da9e5ad710458cf5ac192428469822b4d1564dd3dc12634c5b8db0bb19a2d59509316e36cc318f5ad710bb15332a4e87d0712b57507baf61ba335950d30af58c9f8468b399e5d8578bb19e7bad6ac87b87a97631e698c78f52bc30e569570ad3d5bd0bb4742ec4e8589a60bb2342ecad15e788618af3059d0579635ac63cd30f11e6ac8699b62dccd5e507)
(k 9 17 0x459061bcaf0bb58c394674ae8e52cc0f2bc857aba2e4bb39c2d651caf1761ea739960ce8f55acaf1772ec6e9860b555ce305c9ea18632c08b254af1865986195a29cf13cc6746744a8838cf2845dc8395a33a3e83c8a1374af0b5976344679ea2f220e29c5fcd129ec69722d61426e8b9574f70caafe9f9072ae33a5e4bb29e5742aeae9ba7387399608b41c3c4a133c31a674ae9ce33d1f1790cd4fc16a5995e16a2bd1f3cc5fc798972ba1573ccb594741c1623e8a137453cf90a133cf726c58c578db1ce15739c6d98e2e62c673857a0e8f83e43e4db58c14c2bccb1161823747c90626d7317324c5cc4d9a11f21395cd7728cf704b8f91ba574f738c24427e638b5182186578bb41c3744fcbb1652ba326a78a789b2eeab98e738e305ac7c97729e4695d14f07d26cdd0c12eebcb0617725cb58f907d14f2ba509ba5e4e311d16b2bc32a5ad592ba6e8839af30455d3f1f20dd1f4aeaeeb99eed286e826c5a8b11225e4bb1667385d99e38c38cb986855d2ea2fe71826d5d674c88fa15e1f2b58c39915dc4d94f284654ae94f15d20eb98a347c3e5793dd7b2dc29c2fc5e4cf30e5dc15a6346e85699a3165e4b2aba2bccf59c28eae86e8b50c5b3aae8ac8cd19261aae2ee14e254c10c33758715d12ec9a3e23e5acb3a7e7994f1c62ee4fc5ccc5aae30eb394f0c1056a9e678f95e424462c6748d13a9f8539822ce568b39ba11667ad633a0b930459ccf2546eaba1765a9ee12a2ae5742444aa3a274a708d05c91aae89d182bc82545dd5d55d4f16a738ca85a84591a27422cad5e43341cc16e9f8cf3d433cc599a32eb189b22c57ad62a661c09547cf331e39c334db19eab8679531575e5770b311e33c57ad65382bd870f155c58cb3aee0f159c23d5733c1ba3355730e8f9860b90c365c5785987995e2fc8faf64a8618af3755d41cd3))))
(br 122
(br 178
(k 8 13 0x55ca984597652c518af1573ddbd05da7e2ae3dd3b17752cacb4a0c32ec1a6a994b61c5656b0f734434d4f6348d05e46d2ec5d93955c1de63a7e18ea594f15ede8b594f6345d42ee9c93b14f4fdbd31a7b8c68838deaf23c8c69222924fc37a9f98d1e56b0970db52cc6a9e6995a0c7048976a493f15e838e314f39c39c8388f98609539d4f34c524176ab9495ec4ec9f848a925b83d89753c292b594f34cf72f414e468a788394e5c8458b90b947c7993613f2928396e0f326cb10619e657c8394227656416e4585794213f55cb15ac61c6553f2b2524246c5867aeea594e272564a58a5a46618e08ab8aca96bc8b595762d4f3bccd)
(br 180
(k 9 15 0x998ad0bb98915a9983e8ad1a2c8b7a1622b44e85e89d6b57905daae5dc54d8716b51cbc82b4d2aee15aaca66ce84e57914f0479676f4611b935abc95a147147234a58c227428e9d94b5e59d0af8d31e4589bac28ba8c485889f8c996f51d6b18627e53b3a14f615ad27466b2a1795acc49571910b915b55d7917a0fa62c916942d69f8ca9bd34a64499a8eba84cc612d62de4ed79063ad6a78a7b2ac28b58998bb56c34d8732a1a62dc738ab9de9d86996b18aac85882dc9118eb587ba6612269a8e20ea9839caf52d9d47434c3dd3b0c59de3dd39069a666553f13f20e26673abe0f709d91639c3dcd9b1e61d3934c64cbc96e2fe0cf4e5790af2f2b59de2cec4a9e1de1ce99857cbb9debc87797f53d4b17a738ef1773dc6686996e1b657caca66266ca854c919ee2dc8b0b912a61859d5931266c4cc344f76fc4fd6b16f61d9d0d10aca7e57c565774cc58d8705897a24466a9eec8b59331a216f1dd4f025c45b66a78d113a7bb821a625c678afa0e39c53cf708d6557950d8d)
(k 9 15 0x29e18f59cb599e2eeaf8b315f48c34ca196b0d30f750d670ef57c15a77ab6ba84ccad12f0b796b6344ea9e0d313a77ab6bcb0a0638f70e21b57514f2745ac9c850aead28cd73450cd9aea5e8cd6953f0baa7ec99572de1ee13f614d318a30a77a665e468b3a1424cc28642975674674d11932d627e4eb0a53c1c551ca1aeabc82bc30a7798e28c2dcf728439cd118a07534c428bb2e5a5474048ca74fcab96f6749d1baca841c2ee699ba4a85c8a199a42831c950dd2f24294215a0ef20e569e20ad3dc970cb1864e88f9971ba2f453c9d2be6386e8b71072d6568ca93a13a5ad4f1072f4d31c419e0c33bcc707bbb237431c9d2bc764cd2846885e9722a82ec2ed431432bc266a19a6176bf9ce0a319d2bd230cf16b29ebb9a62662666992e1723353f3bc13f2f533272286a7822c790af16e50ad617253825c51a866886897b5fcf70bd9864fc688738bc96b2eea1a6654c58c7ba6e8391ac6ab21635d4bc85d4a717514b3bcc329e4e83689d033cb1a86e69222c4bd0b33741a6186b194f18b3749d654122c483149d09d1ee58891614244bc9852ec0d353c41d6b32a4897910ad2a3a33549)))
(br 142
(br 164
(k 8 14 0x4fc5ece30a11c645822ca127e2bcf30ab96f6645dc7996b4fcc298322c57853d6f1855ad3f16f19e619de32a19eaeac6638bb8ef34261425c30cef65430ccd2740f225cef077ab6669461ce57421663b2a38cb50f318627e5394f0f32d43cc83aba091334ae83349133c0cd33cafaf65dc973bc65433d5d17a0915749513a2d4e734c16a16a5749139cbb1852de6940d35659d32a1ba13f245a533ac4845b0ab58ca845b0a32ac485ad8569587027eb592255c614a16942d6d289761c3bd6f29c674c28838850f2d2af22f23125ed951a65a8b097f0b707d2846989b08b09b275850d32550704a936694cf574f7)
(br 172
(k 8 13 0x25c998b7866aae5190750ccf55c659a61a65bc9995e14f34c5acaf4fc41c326678c355c6598e778a7858c77a86788668638a1063ad6579e29fa161de29e3bc5d95e29e699c62ae5ec9994b0c74dc63c30a59caf4cc0a13bc5fa66ab8d14fcf30a39736942aed2a9e2ba2e6bc8c2a7e28e33d4f5ec63ca78a795d55c4cca3b3a5cc33d7934c08b51d0727e1223265099e779ee16a58c55c33c5aaeaa38aba86077b2634d4717955cbf8af9971572dc77a6eae8ab8d326e574a594e18d060b1a69a9616e18e12a69b1ac98315935746cca1850ae21a660b4aa784886289530453c9715e1cd33a48825d8d2ba4a8b33c4694ba96a68859d3f13f33a12e698af13f2ecc68d598d305430c9ae6063b3ae0aee5e55713f1663046ad855d42e634ac5aae5d5694cce7)
(k 9 16 0x9d85b8c69de3343bd6f0c69eec98e753c366ca833d952f27789bb1233ada877aeaab853cd30d30e761c65557069a9ec98ca95e2d4970c395eb783bd071825dccd05a9ce5da8607794f64cd31952f219aceaae5bd4701a6c6b260b934c608a7614e714331271a9605ac778c367439c674ef37abc8738539de1ba7bb2a9daae0b78974cc7d2f4cab4a17abc96e19e23cd33dc266bc9ce06691634d07066b66679de16e34c26ce70d338cb551c0f75fc5ccef1ce3ccce9ce36c674f71e633a62c5b9de0bf6957555d331330789a61de39cd28674e762d3355ca70b98698f11763345ba66ab8b56542ae7b85dae62e634c2dcbb0d33bcadb3a38261455d9d15742c599e23cc2bc5d9c6b5a7e1a63cd4b0cf0c29e264c36cc10c2a9634aab9a67386199315727612e6299334c3e84ec9719555d793bc64c7387799a2d45b9c62d669436c65b261ba1b62f47393b1964b8d28971823996f2dc33c32c973bc09d25d6134a55cd33dd4f5a41ee32d7f10754c5fce70679961a68385d4bf96e31441cd30c59a6b09ce1ce77a8e0b498a18abf95f1a673828e6983c98a7399e31671a9617f52d73061da11f45a50d07ba1a1ee6087d6242e4698638ef1ee3e8638d31ee86af219e714715a12541ce3bd470c16256109d195584bc98a1de34a684c58bcae2624cf0d093651c6858b41c5c4798b597f6247b982e6aae05b9a6738b09b61a671834cc492e0972f2b496e16e21a699827b85acf73cc1833dcc98c99a61a65dd5725cef4ed5d)))
(br 157
(br 174
(k 8 11 0x2ec5f90b0d326e7982f6578c39a6798699ba36d1f036cc155c5ecaf0c5ab223e57cacaf6116b18db2ec3142b25398211e47c6097214e5784593623e599a6738bb86699d48c53c53cbda4656cbb9a61721a6ad8ad99aab830cc191e47c798c50f3186ab823ca718a69982778c296b16b61cdd1611832c63e92e35e918c12dc48cb5855982778bb8ef187185584b71cd0fa11ac2a4630a08d614971de2556905a9a63bcc12e45dc1a43e9595a451c1762dc7d1e455cb5989344dd15e5d8fad78d791e05d8fa47b3e1472c4bf1773bd2317708b30a918c2ad25c8688c48bb94e11f29d6b6a45c9591592d4c126cf7)
(br 178
(k 9 16 0x12e6196e5ac91868ab2728ac9ee2bc3dc6184595e60829cb718612e30cd31872de5783bce55ac2dcf70d130414e7b8d11ce5d922077ab253c8b0d315e1ca2464b8979764894e1de2ec728ac9ee6885656b24661b1a46869831ab5922778b50de8d208b34c47cb71a2488614ce8b4b1ab594f1935e5590911a61225b89b2d431aa79727b8ac816e3cab24d8b78b5b1223ec992217715e1ee4d91f0973bdbd1f431a1f5c12e4e52b42b27387396b4fc29c25c64d5915e2ece71b60a70a72bd3f38ce50688c89852e65b94f06dc912dd6b4fcf70a7ab213f654c387bad6488b91866983ccb90d13dcc14341a6738c109311f1822e4b72d6564e515902fd6b29e48857a46304b70b72e42e4d305daae2b26f46f5a55ac62d3926cf708f8e72441a24d9ee1ca5c85c9a6122609b65e82fc5788b0c930cf302fd3f42ce32be2dc3cc719a62be6d87c97b18218611660aae15b55c6097734c5ac5ac458fa53d3f3bccd)
(k 9 16 0x31e2cc39c1cebb9ca34c312695773267b8694e70a73127b8539a63121365b96a16a394af4fc1e65a8b13356100bb5fce742c798c51a61e6bda7e1e6918dd5643dc1a55b1470af14e30c738d2b48ce8ad24469429c24472a1a374674348a727229e578458a72449d16aca8ca986b086e84bb2a09d654bb16a1ee16b274b7b3a16a56922a487287395b434b905ac30b7a5e4ad06ea7e58dcd05ad3f0db53d93034ce753c53cf74e45ac3dc739225da1a0ef4fc5ac5ad6929cbc8c36755961454c3bd4f16f2d654cf7061cf754c50d792d62723c4668568cd6f58731264c3356b34c30a3ddbd36a4885b98f1b65ca9e13f3bc698699b639d5f14f36acaad21de13f5ac5c9ee1ca2bc654919693dc58c2e56f304176654911952e53f3441deb797b0b49222e4f7048ad61736cc4345cb4a12291b2a9f94e1b31726996f0e5069b66ca8d99729f8699230a716e9f99a0ef34cc10304b70b494e6992226c3742549d65425c7c8c12e4f753c1b63bd6f2c634cc35844dc0f74fc4fcef26eb59160b39ee3cc77a462d21deb78cb9a54fd950d31e66094e18648c304f70afb4ac285bca764d7910b05ba7e7186e8d31934fce70db30434c9f9de27e182182c994e7ba9e24625c46854cb497a2d2568b911a7b8a30e727e38c778469ee7287b9762163cc7b8ef304d15658d)))
(br 167
(br 102
(k 7 11 0x634698a189f96e34cdb0911c625e2dc9fb1e34c5dc5b95e67833c6dac28f8cb63433c6d92f09f94e2bc1165099e71aca5750b063c6095e2b54318f5e42eeab87d5741f463d8d28455c2c2a58d299155c69b1612361cb792f0c6a7eb5850aaee085854b0679723e4608a155d79594ef)
(k 9 20 0x15d1ce36c17e718cf143067abaab9de47c21a538314bd04cd436345855d2542545e91a02dd854e46312a8692e18d10d1e421a3caba4b857495244cf01bc8d254c139cd3055c4b923574569de518574d32d41b609739cac98534d0d17a1b638c858b09a63bd650bd12e2fe5a4ad634e50931b611f5dcb285b8cb0bd19312a8695d34ce70c6a86a99470cb16e9792e31a5943bc584d3574c105bb1a15ab29f215743434d8d0d35942ca2eeab9a6ae99e7b86f4e314634c4fc4fc7197ad287790b246b7838d0d5a42163dd7f2d65bd630db1ce3bcc4a961610d2ac2594971611a517b50cc492f25d690b08488b95a45a55939d390db1433dd6f4344eb2a0f15c4c392f23e5942de52cd2ac209d63d3909d1c697b5a0aa16eac8509b648c564e31ce34cdd0cf1b60a32dcf714b2ca7186d85b9c634ce7435851ab18263c10b435652bebf8bba862162dd2f048aca2cacaad613a16e63c1c686afe216978254e750c9131e42cd99954e44e54b13962439d4314b4bc2b4f16f450c36c34ce74344697232ab5ad21432e5710c10b76bc3bd230db93a3741e48d0c79bad296f6542dc2d6698e34fc42cc10e70caa1ac7ad215a6d8778db1c6c29232442f48f8ad2e5611612462965fce313f2deb58b094b34c3dc738e31a69c87b8778729ce348d30b59a64a8375a55c42462548d0db2f448cad3c42347b8dd305435658d0d31c616e7b90b1233bc3dc67812e4d9ee6d8ef0db39c23425cb738c0fa778e348d7f0db0690d992e698bb9633066098739c65a72ae95e05199e2ae4b84b867b1a788b516530455cd30cf2bd0b034d57095304a4aba5942cade95a14b5958d3bc1ca4b8af0c136c638d347cc3))
(br 172
(br 97
(k 7 11 0x3cc6755d33c728dd1b605099a679c6ab85bca5ade34ca5aee1395bcc71732ca9ba462ae469462ae2b4e50aeaae2b4d315731c24431ca1334cf08d0b994b574a10cd16f574bbaca19d19d5e55d55cc13bc3142aece86999d1775d4b1abaa483048b16f31c116d3a662665796315f2ed37099b1a31a788bb50d0714b14b50d1f)
(br 87
(k 9 15 0x2fe0f70b7246bd878acea194b6340c1a7e5eccd19d2e62de91937274a704fc8d26e50c4e94ec68688e713f0a739c7ba8612ea3873a6e26e9ca1a1420aa689baca816e1ce3dd4326e1ce9f96f272caa1a5a85fcbaa6e33aa3867c48d7f3dcb1a8618f246c69bd17537aa3af626e51c8698d5bc2c2c28718919de1cea18f36354b5e40cf23eba9ee31a1076358f5ec59466848cf733ece8dd524284a18c118d3bcaf9674e4246778f74dc614635a518563c27472879872a163bc69b1ace9950778d31e63945b8e3674c6aea19a69431a3350b394798bd8d33bd654fd6b03dd6b374394a5b3a15f26e9c8f70c127e77859d393cc42c9b89f9e6ce859ce726e8389f85ec3048d0da4a8305693566e86089a738839de272694f750d8d0a19ba31e6699d6542725685e85ea0ee682f4bb2dece98d5d53305edab1eebf8998ef0ef3dc47d7b1a6ba83ccef32e34cbda0e30648cf723e5bc674caa0e18a67aea57c798cf8d090719eb78725855dcafad632a3746bd851236757f5244cc838b5973266778e31473dd370b997f3dc2de91891afe5dcc28c13bc61458d7f0dd0b198a60ae630a3423157b1a6b39ce9c8778af97b053982778f30ef38d7f52d5d)
(k 8 13 0xe69790d1594254728429ee0b34cc778778739074ccd31c61c65d8bc8a19331372febcbca2de4e5cd133614f72358d185179122c695a31a0bb12e1765a9ce27e27e33d4316e7b89c8488b54fcd36542ec34d4b5e50d0a59ce1e62ac459de4cc57c52d8b2f2ab8aba8e77aee57c64d4b0e759c39d4733c52d1f34c34c23e314c10d325c3e9de518698cf0d36147196a2f62ae6995f1c647c838db2ec16734c156b39776145dcab9de695391734dc316aba8e7baba0a33bc33c8589f9e619e3c50716f04daca9f9573bc8b0f10cf0cf654e311f1a532a30452d9d594ef29c2c210d284f31e2ca96a045942c69a514b674608ab8cea96b2af220e196798234cb3bd330859e638c14e1463e93a778718ef08b675ab0b91071de1de5c91a274674838ef23e4349134c41d630d3045aae52c55d333bcc1574cd)))
(k 8 13 0xa70b5a7e71a16b28a9a0e0b521616a69aca798ab96115738cbc97109faaeb294965431e52c0fa518d35ac55ca596b5e4524a5986b29de149216ce89b9c629251c5b8c726c15eb594638c7d057a9252cc3149186699de43418e868d31491924cd9d3cd5d0cd08b0e35956b0a99ee2d2738cd4cc21ad89690a5acabc9610f76544fca58b08f750d8d34441c7b8678db29673aba11f50ca4867aae143056aeaa481f4c2a925cd5d3c50713736c55ce330d63)))))))
(br 96
(br 162
(br 182
(k 9 17 0x13b2e21791076855d5dc3b58f07ba7663d6b039c97a3ec19770a19d634d8f2d6a7853cbf87bad6335790c7ad631e9f8c797756d995945ac1a6595e30ee19a7c87396b10ad0af21da2f2798e75dc3b453c76a86c785dd7f0b91362858f046972295935c4334688419861a2186669e61a230c1d47799a698669b62f2738dd09f18676b32ab8b599310756c1e6adade1d618683ac61f66e8798f759c5ac34d790cd0588f33342c4569a6bc9de37e30cdb1baab8368d32d45bcbb9671634bcab9da2ae59cb18a19573b4e75f447c738dd10729e758758838dd5bcab8498dd39cc30575a12ee7b8dd0db5bc47cd31d67d80da4995d0d49722e8ff39cb516f27625e8f88f9a639c4bceb17517136c73aae76b3617f5741d6a9a0e4fcc996b2c6326674ba96b56c1a2ce81a27b99327e55cf31b60cd284ef5ac7048f9573b46dc2eeb592f594b19f6cc823eababa3b4a18c9b162aeb58c99632ba7dae2b9831e6da165dc6daae778f71e60ef36cab9773b467441c6daca758429ce10715ebb8b2b3a2acd10c78e711f12e13666aca838668ad36cd30b296b62c34c6e91f1ce838af17f2d6326ab9b62ca64db70bf8fb3442bcdd06e8db4fd9315b3ac8508d1b63bc47cd30d1142738ed0c315e6e92e1573bc7f80eeab986798db19d25e758799a214ebf86d9da66b325d4326b28bf9570db64c9719d2ee594cd7443446e8cd2d60cd50c4fd6b36c4bc50d8f1b6674be86ead6db825caeb7a3ac53d3f2bc5cc58d8f34e66cbea0e5d5a9055da515e3ac3ad93374738ab82d50764cb59a62d634a47d573266d8799072d6ae83fd6307989f41d570ff2843bcaf0db594cd5c587)
(br 161
(k 9 16 0x61c7b8bbac659cab8738ed2d4328618eb2c65acabb9a31e39aab9672b430e345570c327430d672d6ce88386790758c59c4bcbb9a27b87d85dcfb1a235276ac62cec399339c35233a30ec7ace7396f025c254af59ce72de678ef52c0af59cf75ac26c618798689ee3bc3cd0704a9a230ce70f320e669862eca586799a64c64d6f31ee6b621936c4c386fcd17359906196f6c45fd8716f73476b420ef16735e689772ded8861877aeec3b82abafa35a0cabe8329da2540ef2b4c30eb1866681c4c331e22cdd05b91d6943754b14b2b432cab99aa78474e73ec03cb4a498b712a7396a0cf1deab8a5a3e0a93ace73b5b50ed37a0bb296214dd16a10a768cd6d5d916312f23e23eb79862d447d4b11f3b4b586acc38b19ab2a4a59ce47c3bc2bceb0d31d673b1e23eb78758ef3354f09b0539cea785399a1e61e64d9da1e63b4b51970f36946bda118766433d9b2fa61aaee6ae217755c3ad071a3039dbf7057d0798ef68c3744285991a73834a4db7e7bb3a68841cb1975345cd0d122c52c5dc7287795a3747b8f31ce6894e2fa5a82bcbb9ee1ee679072c60e61e6c7a7eb585fc374af3dc5dcb199332e7385785d9eeb3839da54fcfb0b39ce17752cef06db6a37abe97555c1af39ceb4fced56432c7984a9ce1ce2acd10af0ac9865acef1cece8778cf1ce15e30d9d39467432cceab275830cef0c339c758618fb36c9d0f30f334c2ac678c396f2ae6196b0c336c579de19e7295a10736c778eb1960d33cc18636d573bc3452f15716f3cd071ee56833cef0cf394738db17415e738eb1b61ce3dc55cef3946d5f42ae8f8d10c30a72b20975dc22cb15f5571872dc55d4f2d67781dc7c9866d8bb9ca17341c9794f3accd07794f07755c29c36c7747cc316e2ae6782ad4b0433ace70eb23e30e5dcef1ce4388f84f88d3bc67879aee668a783cd1f55c9b3b579)
(br 133
(k 7 14 0x5953f0b727eb29672bac3a3e33c57861ade31c5acae85caf20aca3e6e98623e33ca755cf316f1f62aea79b60af33c5d51f27e0cb0a792e4d8a733c5baae1674bcab98e728b985f4c306757930c4e4fb56432d6b5bc30d5b1072ee56cb597330eae8b7a9e146316798244cd032d7d30e50b8604599abc98b6bcc3047cbb1426195d11f14245ae6ab9de04e9a61222e55729c5dc9f9393ec342488af574bc8ab96353ce7)
(br 119
(br 188
(k 9 15 0x6d8d22145886a285772ae186838419a208b1868394226c5dc34d071eeb58af234106468ba14e30c7d87dad626c9d6742b2668618852ee26c30c1cca50ea0ed3cc8533430d9d55c2ee668abab25946d6d433c738b10cf1ceae98d0ae88333c27cd317447c7382bd9d3942aeae99d1ce678ab96b061892419a646830c739a64e92a29e0cf1b57d0cf2725fc15930da509b68557574296348ab83fce70ab9a61fe79aee2ee61b4aae855dc107399e30c5892a14266afa09b234508c33b453cb79592d6c6bca17153c1ce55c32cc32744aafa14214a618528419863683493a2c4cd0f32fe64c3fc3ccc316239c274db69c1ceabb660c993e2c5574ecc1aba1571425ac639860f318e52ca54bc739dae68ab96b20e13641c1364fb4236c7faba1a2578ae88396b5bc2355706daaea59861b65fc518ae9f64e8458509862c4cd6744d18718730c4bc32c579e6a583cd4b1eec19930af1862344b99319a2a4a30abaea31c26c57b3a36c36c6199a6357304d8c32a430d3909b186a583499a69855d2f15761c61d770d30379861a667aae5489c86daae27261a962962bc6587d98616b30ce51a6193296418c309b34ccf1c432c30c559a21e62ae6199e1f66991ad98638fb1572de4e420ccd30c4bc588c332c1869d9a61866db2e13b734de851cc79a16f5570a58c355d590ed37ab584e5bd1bd52d650af20e2feb28c9ad64bc62c978f30cb27c64c8f0cf2846daaebe98d704ad)
(k 8 13 0x2ca2eeab9a22ae768fb3065aca30738af3ec5bd5d0cd55c55c55d6516561caea3e0af3ed4b3cc4fcbb85697d4bcb78634c9aca2eecead62fe5bcbb86db3aae8baade55cc308b186b58b59f62ae768b59072eeae94216f33225e66aca5c42eeabab22aeaea3eb981f2bead616b0a155d7d30c30c61cc191f2eed0aba34a704345995941da274186508c1a3e594ad735750b584fb422ca6daba34e19a838b28ad36cd10bb97341c5dcbe87f96b5958730c15a33c72986345756755b1652e2a782e6be81dad8afabbaae5c468426c61b825d42eebeb3a634b8ad615730ccc84b9991866d8cc8569a630c664cd5acb8aca13b067acaab868aeed18bb9af2e6b585bd772d67d869d5737e39cbb9daac8bb97f0619775f5570971a12faab8a38bba3e2faab9a62bcf30b7a7630c685571595956b1072d613ade8d696564c1f6799b15dc2eec396b6859d5758b))
(k 9 15 0x15733a0f73448d19d33455c11d1e63dcd1234574eb1b6ce86a0b79573ccd12543cc20ead93f5645656f0f75ac2848faae2aeb8847d7316b5fc3dc9b57447d4f3741ee4e91f1f6157674668db394284ab91f3b458c30d5739c41c668bc8ed4e4a7883aba758a792f0fb2bae087db5e2ba5ac7db3a25e59866a3e6e87d8ff20e18e36c839ba0b955c254c306d8cb1ba4b8d798eb18af39c05399a7fa7228e53ce70b98a99ceae8a70ff35e61a0e2f22f2a7a5e75952cb830c5c9ce3e4a595d3266793f3cc2b4f70838cf0cf3dd791d62f27388e2ce272a789c9ee41c51c172798db55cbf0b5b3a9f8d620e39cb313f3ec13a739570c599d57434453b267984d86daae5d4ed062d5d55c5e5071b666a3e0db1868f853d4b1725d4e705c9ce31e5dd4f4e463c11a2751f39c9fa0e5ad9705d9ee17951c5cd3f0b2b0e19b56cb9b268f84fc6799ab39e605cace738c685dd5d39d4f4e44fc1ce9cb0e11f5e5931731ce30e8faba838ce852c9d5f433ab291a14b09b186bc9e65684d8c33742ca5e433cc33ccbe99a17d33a47c6bc674d0a3ec59e619e73abaabb8228e0f327c39ccf2546d96b0ac86a8e81ac4884d13f17e2e4751127999a2725ac2d426aae7683165e48f39c2e69f85cd5d2b6316cea3e2f247d573cc55ca7a721475e411f3cd7911f5dd5b0b309533a8fae68382fc7d9e6b591a27e316ab94f1733ec2b26197147cdd694d3)))))
(br 182
(br 157
(k 9 18 0x11f5dc47d930ff61cbf8ac85b9b61a253aba2b24b8ac96e594ff15916a5e4574d13dc77ade3265fd3f066d5d30e7b93f59c5bcc99870bf16a12e61c5b9a29f8ef56c23e7b87b8a75bc3dcbf1cea988f83b4ff1deb78a79ce1a50b75bd4f3ac3445bc392b4b266954f3dc33ab48b98bbade14e39d931a72d25dc973ec39c68868b261ce3ed8d68c246c699353c1d6868c509f14e1ba4b8b995f2fe739773eda50e70ff694b504baee1bf694d59ce1ce6158d3b53f0f716e27e73ac631260c69d1f0eb5dcb18bb8b70af3bd6f077aee34aa7877ade7babab08b785b875ade0cd5bc5d8eb5dcef0bf9d673857c548d339d87054abe2bc5fcbb23eb185e5770a99b629c584d15bc31a17ad099b0db6256953c3ed6309b61c5bcb53dd43060d4f2be29e61d6918764ceb075a9e0fb3266e8cc9a25e4c3ad27b8758578eb3ec3ccd10eb1fe768a99eeb78d28d2973346b08b530e2c26895f4fc1a22cc5d9ce3ac3745b9861ce30a5b8ff3b5634bc58c3b415e5b8d33743445d9fe30e6da7e1a236cb19870db57458cd295d30e6e9ee1a70cd1a6538699ee5dd3f3bd6b06883758734a868d32ce0ed1a25fa5e798db0668c520c1b64b8b950c618688ed0b130c50ccb57c25c6697e19a2c43343349f1522c5ab0c319ab48d59361865c9a61da34d9b3bc09b53cdd061d1d374a709b36c1692ec54b7a172428e6969574d10d12d4f70b709f5746188e8c52a450c698c329c5f4618c52d41a21a6ae93e2c45fca70479a62fc6196a2ba5d9222ba0de30da516a5f4b939d57)
(br 159
(k 9 14 0x8f98f2ae18d5dd435dc7f873ac61ce5dd4f073a86ac9f628653c53cd314329e55da33065395e39cc49773561d63cd8f18b0d3624c797718f335574cc53c55cb91fe086b1eab99a1b65e8548ff08d2e4e73442b23fce71a65a85b9e67f90763c8f836d991d6b2ab61b6538d11da6686d8cd594738b78a719a75ac21fe36c1b6c98a186d90ae49cea7810a8eb921b63cd9317234c2d2ce8458b59a6cc99aabb0e1f650cbb86dab22d63fc2eeb09d62d22eec399ace8b085d9fe19e34c6da9e2bd8f06b56f30e31ac9ac21876756b332b28344f31da36c5d4b955d230c394305b8bb50c5a9ce41dab0d31fe3ec29c5ba8616e0bb3ac5ca867385bad61ce83b1e16a3442deb099931258cfb5941a6668dd1773b434c5d9ce18739cb955d5f07f8db4cc3fca71613ec24c738838429e63bc584e73fc3bcaf34411a29ce72662b655c6d5612ca68850d8d2ea69972063d4339cfb036c2a4e757d434cceb19f31a5ac50ceb0ff5d4529da0918ff584eb08b1a614e2ecef5ac3cc3cdb51fe68850ceb16b3fd3319f2d6664ed3343fc10a7f9e63b46996ab986d8dd0bb9f6049b56a1a9e7380cf64cfb53c3ecdb29429ea19572c273853ce733c79853ce72ae3ccd3234b90499a22d4344cf050d873441cc18a3994e1591ccd168c55c50cd353ce70b594e2ae156739a21cea79ba2d61cea79b68e8b28bb96e09714a4285b95e7782dc919de5386e8ef5ac55d4f0ad8ac96120cf311f36ced334584a18ac8d58bd2feb08b0ae62b650caf942768539590bb90ab08ac82149f584499ce4bcb29f62ee63c63c63ce750d4f3ac56c2e6769871f6798779591b6b58e70ac9a261c7d83bd595ad6516b57ca78918f318d2d65dc3ad8f5cc2463eced1b62ccbd0c39d619a6d8c7846ba23358d59457c59846ae673875b1605d91a7382cce73b4678db64d613fda5)
(k 9 16 0x64ce730e30e39cb28b2b2675861cc79d60c347cc39ce1d639d6958c20e63c5bcf303ad0763d9b2bea996b4cc3bc658c39861de858619ce05494f36cf719b3cc30caf8bb8b90a166c36d9315d30d4f39c1867399b3bc2f2778cd9e666a66ab8bb9a510a2ed593dc2a45d8a79672ee7b9ce1cec386dade1ceb18ab8b9879aae688b194f1de6289f4cc266539a264d3364cb19a22ec55da5234e70e734c26653c5790a2663ec55d4f2b4db0b30ab1e61ce658af34469825c79aae6796a5c86e8db0ad10a3ccb926c3ec6782bcf316a838a7857ca91ab53d3316325cc986db0e30e29c214baa660cf3cc6596aab8a78bba6629c5a9a61f65d9ce8e8344999e636c2ae8f9da1da53caf883a6629e4cd690b095ec38bb1a631e3364f85d8db57c27c5d8a742c22c7699e0ed33d770bbafa5baae7799a0bd23e53c77b0e14f39c39d1f19e1ce47d0758c57c5a4ef29e1de83a660af9772bcef19633c6e8999da16e146839b6b78324d316e3b4838839b61a63b4cf15f0deafa5682dda52345e4564beb162be69d870bb19ebb867942669de12e14f25da515f19e5d8b539d5730c3dc2a62bcfb5fcc38a9ade3bc20e5e95f0f753dab0c3a9e3bc5e499a0e0db2ee2dcef19e50b1e10a0853ec999ee1774cd075cc53ccb1070ba8a94cd5f0af2beb492f0b49f629d7f04291e1dabfac634aa78d294f3262be53ca961ce73ad43)))
(br 172
(br 161
(br 142
(k 7 14 0x1a22bd3f19e798705932c604b9a24a84697f7958d09f98f58c9f97652d8d7345fc2557d66431ae6b7a1572d429c6e8a59932558d6d431e634ab8c7b269985dd334fc4fd4b186ce863d712be14f5dc538b54fc36a6757155c55d7d1575cda50ceb46ba9ce02f4fb0a715e9989993e7387d9332dd5f19e51c2eec699d4fceb)
(k 9 16 0x689790e707397a5789c8bb3adcd1570db17939c3dcad1394ccaf0a9af227e7d9d6ce83ad9d27413f3ada53260e74fc77a721d65d9da0d32967990b1d628e2962f2344af5dc99833e9999a35e4ccc30c35dc172bb8c35e5573bc15e999790af3ec2eabf8d116a5e455d3327c5e45a8579a2bb9ee3462c6694c9af20af19a6e8bb8c33ac5cc30d573bd3341c3ac4a97af69bd18f394dd4cc2bcb384aaee7d8449a22ea224ed0cb2744cca596a2c664d3b07d8579a25e89d0eb3b49117219e6ac998abac626658d6717733234a6eabe2ae5dd4b30ce75f452cbd674674ed1772b433ca10a58321864492a2a64e822445214296bc85dd4b0e49a2b4b3a19e54dcd1a42f25697219d5dc2e85099a1126e86d0dd2a63b4850ef2a64a8758af98612a134af0da3b415ebb9ba2e4e70e458c16e29e738739f66e8ef09f32c39ccf2bc34c57cbb91f52c2749730c27e19633ce73b439c950f707334c67839ccf52cbd13a16e0ed27ce720e6e9d63882fe73b52272274284cd13919a1864e89a0d34e4950ef04e98673a96e6826c6889a1ce4a88514f2f24e827c738ca76bca15e3947d8839d62743aca59862ee2d69f8779a63ac285333342968f8bb9de1d6739dace839cfb09719abf95311f0eb0fb2665acaf3dc1f65784cd773ad3f0bbad283b3a1ee2c662ce7584dd1542f28382f42bc9993e6e8cb1a233cf70cf1ee728759da176334a5857b3a63c33ca10f74ec659de0ab52c9985089992a0c632c9f3ac57d3b0d114b30c9118b1a94cc7d84a9862663cac994b344b917727253c30d4b0a5b3a999792bce723441cb589f88398614b39c9f9f61f6bb88a1716d44683dc73b6a3344a8739613744553c52caf86ead660dcd053d3f5dc5dd6915f2eebe89fad63dcd10cf1de2ee3753f06e9d6739da29e57d796958d))
(br 119
(k 9 15 0x2342d64cc8d296e686193a5e59d19313325c5d8508c9ac2a59da0ad1a228ebcb3a1392b5cd0c30a155c6586189d39c4f9daba8cd0b58b5922e69990a12d611268b3a0c555d7903ac628af3ec15e9c95720e2deb59862ae52cd167464d7923439a3443ece567415752dbd5e43ecb5979186ba813e688ab986ce979334ad5945e45386d8d3196a78a594f2762969c96f30c115652ee27cd129e0d234c674a130c2853305294b1a44eaf26688f93b2ca39c33ca11b43ec52d1f1421860d26886199e3895a23e2964f8659862de9d88faee1fe30ce73b41a35bcc187da9eb094b0bb94262c7da722965dc58457ade2f28389ca66ce85093b196c98345231f627251afe19a1162bc518c35bc32d3307d99e34d395ac8d6341ceb084ec2ecc30c33355715751c22c51c39d5f584ce86199d37a64d5718d1ce6f57f52d7909b96f30ca3850a722766887386753930d4b68c15a3349f186142b98668c332c27c65ccd98b30d5717342c29c4a8a139d3313913b2ae61851ccb0c355d9b061aaebb84ec9114213a619ce768b08585651cea593b03895a39c39ced4e4fb5f419359473850b2e2ca5cd371655bc9993b28e79823469c2859d30d731735dc3dc7056f5947385dc50b3a1ce65a8e83815eb7b3a53cc28a796f2ee1e657b1632619691afe34a316d08508c50fb5fcbbb5226e5dd851a31e631cbf977675734e46749c862d6f4ec26cf713b64c5cd335ac26c32c274db19e2ca5b86991a5c8b49a105098b7357d2f25dccd09b0c591614265cf33359d0e6b2e25411ae68508e7254735c162c5ac5a59b2e6316bb975674c355d5d)
(br 133
(k 6 11 0x8394f0e504695f4cc5754f172738739e69c87295715734c6e83456f2ae79a7662cd18b52fe34aa7a3a1a60b091a739a236d8d19a15e11ac69f605b99a5acd11854cc7d9e60a13341ce6897f29e5ad1d3753f)
(br 175
(k 8 14 0x2de4e4b597316130cb195e29c698b74ec2dc2dc9cb1e4ec4e5730c732ceb0c79d62f2658bc8c33946984dcfb36d752ae18e1ba7d855cdb34d1f1616ec5b9a72fe5d4eb2d632c3949c98633630cb58619967685d4b5a6612e619b67f8272126458a71392ea61ae675a0e26e2faa5869a7e17526652d8513b5fccb0ed0d12ea30d1d1611ba316a59775f4382d29a11a11865dd795755705dac62ba30d5727e8385e8be9773b435ed48a12ce5fdab1a35858d3743ecc6b9a2fa1865f4ed6d428460cfb6944cc768769f6ba8d48284cb0d49426e8d36bc34d671a17055d065d5d5d4c54e4e7)
(k 9 15 0x13763439d9316b1ceae85bd6b29e4fd650ff23e2d6578f31d6b7a6e51c9fb3a16f1d658d3728e4fd7f0db0db5bc7593f23e39ca3aea1630e764c3acbf8b195eae8b2ade9b8574eb51d0708f9b630c2e4e70a123e79aae1662847d8599da186284e70af13718653c53ce73ec31cb3375390c78aeaee758f70f30a32bc75847cc31653cd3b0c31d68389d8cd1da2766eac2b78b0a9e0a12ca9b8e71ee53d570768b7aba53ceb179185574a79ee1e639c6daaea38186bb8c74dc7b8b59830dd5dd4f17d55d390e516a2ee27c73873aea768ad97516f2ee5d56134436c36ca123ea7a7ed2815d4e4575654dca39753ac8388e86daba15d4e4eb3ec5dcb39731631d6bf94f4e4684ceaaeae82455d2745d4ae9da15d55d1d39c5946e8cb20e1d66d82dcdd1b67d83fc75aba5d4ed06f5650379d65d59d5742ea11ab195e13e2ccb908d29e284eb4e4474574b955c10e6593952ce765c57419647c67b363367d87f93e5dced0579f6474839ba2ae272b98b314b157474ae94f27609a474b964ce715d0b9aba9c883aee474574bcaca2ca3b5610284e73b5753ada53144fc4fceb23e1d647ced11d11d1d65e88d3dc2fc2ad1f17713a334b28d227e8e8679867985c8615390bcabaaba9e2cc2aeaeace2ca166c697519d5a53f0b514e6789d84695d2e51f39c1774e44ecb2ad6a7839d3b55c2ba8396111d18b575570ed5d54714718b39cbb85cce70cf62cbcaae1b68fa96177474ba8b496b62c276b585b96b53c23ab5b165dd8d0e716ac2a7ed28474f713f0cd59c8f9e62ba4cc9fa0e29e30abb96b0e733ab38b3ae62ce4fd654e4314674b49650ce88f9e6b4abac596b15d59c6748fae60c5575791af073af2c7afaabb8229e05cb1eab8b29391772aeae99353ce70b71e655d3f09708f13e9c853d394fcf70478cd63d07066aae5d51f65cd3)))))
(br 174
(br 142
(k 7 12 0xa784ed0d0624854349b1a67b89db0a3140bbb0a6289d94734d610bb8a7ac6b094b62451ca5afe5d421611e6989a23569312a7ae25fc5c5731a15dcc517d2e25ccbf92a1a63156155ce7021aba996585471614dca58c496f4eceb1570b716f62432e08d435893446daae9b8ab9a61ce36d332a652cf3)
(br 102
(k 7 12 0x1972be2ae34d1f0469fe34c679773153720e5fcb593906189c916116b5ade9d84f8b11793165a4c355c30c5d861d5b34c6854b5dc5845945e5712eeaba9e778ab869428d975bc62cef4ec57830ca152c99814755c9daee778cf13b47cd33cc55c9d85bd3b47cdd0b72e611e34c538b718a9d8b294f197197594ff5dcbc98b2fa284b99de9c8539652e6bf8cb8a3ac26587f8b70b316e33d373cc5dca989caca33a32d4741ceb)
(br 92
(k 8 12 0x26e29e7b9631fe1b652c5849c9fe55c1b6698d298aaf8d318a18a134c715f36d390db34217e5baaea787b86295f58c53c6cd6112a69836cbeb6212ad29a118aaba7673834455ca39a62ae34cb715e36d3b3cc3264cce70af58439ccd8c355c36d650f70c9a8e5dc799a631612a478c555d3b0f332656cb794f28e4ec999fe778a987f953594a594f0b3142a386d8b098b1613154713957c5854b1852c218e584c553ce716116118a6d8af8618b75dcd30c332c65cf34eceb)
(k 9 14 0x2ee9c94b28e0e751cff1472bc41c7f9860698e75e53958c5e43dc758b39ee5791f37473b1242c778a39672721deb59a61361a636cbf0c33bd574ec39ce6834d3b5e41ee3bc9b55c312738ff1b6c2a9e10b39c4dc1de9ca9e2c23bd4b30c3ec2d67b93642c798e70f73bc47c47ca393669a7617a29e698ef1ce5cc9d84e4e708f4ecbaabe7580bd624db26c26cd11ce1a257c8d0e71775cc52d1f276779fe2c65840ef4e54f0ef52cc30af0f711f5ac4d9ee579ba3b42bcf305f49c95eb19ce1b611a579de1ce29e51c2e65dcf347c9b34d3b0ef29606f51caf0b728e20e2dd3914220e2dd9d2f451c5dca397f2dc18a9cabe738a795f32c3dc3156116f16f5846254f2be5b8588beac2778779963cd3b3ac556a462cbe98313b29e30a75ad22961a60ef685574ec28eb49d6ce8628ff062b2e2aec5a7653c3fce71e636d3b1da18a75b3a1fe53c5ac79a76ec89d8eb26e52c3aa6ace753d8562439c2963bc624e70ef51d613fc1ce5dd610bd4e4eb073b4a1b6735890738ed6258518955d4f0a5862a8e7f851ceb5dc1a664c9c9ce55d4f5a5e516539d6323e55c7fb122e66253b073aaea7b9a3424e45bc3ccd30e755d3b0a994b276c49d6ce8c4875a0ec284ec77b1a42c628ab869a7669c53c738eb27612a69aeed28bb9cd0ca27662b5a34a3fc18b3bcff51c5dc64cab9a63446da76ce83154f0ef1d6a58a59fe0db48d3b625617442c67386d94f1de29e739861074e4312a9a6e52c2fe73a9e17f2c22eece9ce2f5473ac47c5e9731ce1ce47d4f0ef11f6254b3fc2bc7682ce9cac6738f31de0b318a6d9d60e758479879a3e1f67796b34d3b6a491))))
(br 176
(br 142
(k 7 13 0xa39a61a618aa79b60b530ea5947029d853154f39c4dca39572dc30e1ce4dcd155c64c326c69ba36e5bcc99b6a78274e719e18726cdb1e614e75861ceb1e639cff0614e753cd352d8914b3ecdd0e72ec3ecc71962ae6790714b3fc39c23c62a963ecd30c394e0c752cb793b3eceb57c85875816e75a5e7d85785d5572ee679e60d33cc578619d6838c3827c53aaece8344a78b563c6da9612e61c5d8c698716a64d4b5f464d7539d43)
(br 102
(k 8 12 0x3953f3443bc350d16743fc1a98610730cdd19d3b457c27eaf9fe16b1da9fa7658ddd0c32be14329ceb09f9de1e65788f9a69d876ac62a84d829ceb1fe3bd8f1962de2be758d311a9d846a3ea785acb72be1fe5ad8b0ef27e9d85bdad2e2a7b4a1861863624ecd355cc6875b3e1d6c38778eb52c0ef3fd4b14361c50d57076aae9db4a1a642d635f431418b5e55731a16b6353f4ec3cc6985393f3bc61aee2de316c39d621636c61c2dda518a7586b4c5316634ef53d65)
(k 9 17 0x1dea593b29e58c2d439ced72461dd5039d3f2965bced069d3b3b59d69431614f735a52f434c6d8a59873ad0d0a59fe4ed9d5941433b4629d613f3b41dac3a8e7faea1f63b458ca59861d616e5787d8f71d65e876a3e27e34ac299339d4f02cac5a967787d8ef53c5b89c8b3a964fd5f3fc13f5ccc29a61f653cd28ed36c2fe5cd3f2de68a76c68728ed17d39cc287383126da3e14b57ce704b9b6c7b1a1b6b2a9e1ce316c68739da1ce2f54f1895942f47dafa758bb826d3f296c48a788f95a11ace97d18b3b4ef0b3a9653cb792357c1b639d85314ff7940c562c3ad772c676875818676a960c336c7b8d29caa7a3e1633b53b0ed2c61da9d94f32d850659de3129f8b3abe23e3ec6da96af8f70bd2dc858ef53c47c3bcff62c26c6598f2e662ceb0db13f42c7689f96eb185b8ef1da3ac2343c9ca3126da76c683ad4715f1dea596313b1a23b5575f4a505e9d634a9c89cac62be18729cc58c33ac39c69ac6a58cfa760d352c9f90b0be98f3ad4303b5432fa366a99d6c58868af8b73746cc6cd8919360c33c694a19d634c42cdb63cbd0bd1ba30c6d8af9a5286759ce35615ea18a532c42c768f727e39c6d99347d4f0b5a7e0a7a6e10d5cd3f6249b14f18731e53c8d27e77860cb9b121ca5886593f23423ea598612a234e757cff0c185b9375bceb1371d62de6e95e1ced5836d6f64c5d8d30c99af53c36c6e9f61de689ee1ee2dc738d31af2bc6dac606da9e68c1ee688dd3ed8905bae6af8778b71b6b583ed6b2ce69a7e9db1a27e27eaf8674ef51c51cc50bba866185e8244ed13a628d309d3bc4e43b54757c1f629cbd0c539c2f4739da32d433ad756a41a4c6877852ca18d33bc3fc659d61862dc7f8c79f6738b18f31fe3bc2dd4f3458d234be8468c318a11f30c498b734c1a6be86518d25430d750af9a62dc3ecef216c28ba98a7386353b29e314db274b9)))
(br 156
(k 9 17 0xbd6f4bb8375bd4ec2ee7795f3fc6d4f2839dc108a34a9e15e29e658758db4ec739721b652853ceb1de2340e44eceab826743fca7b6a2299ac68a796a2ce1964ec2e4ef0e55dd5b0e7276b18c78d314b2766d8cb1cea789d8eb0eb39c3b46d8e731615f6a4de8bb99a2bec59d6a987f8d598b57c3fc778768ff39d7752c19ec78c79da1a619a09b2f55f6ac659d62d216963cbd19664cdb0759de1d67b86d87b9de69a7617e1b65086148d2e4e753d8d5e441c3acb79874eda912e2bec397f10763c3ad6f05cabe5bcb70e72bc6787d9eeb182e677abe17273aee0b939d670bc9ce17919d3bc5e4ed5dccd0728e758cb90e72f21727b830d790b11866696b3bd3b55c33c30cef16f3ac17257ce758c6ac36d8f17726c2bc738cb3bcff52d7d0bd1a650c06daa6998fb1867585e8c339c2f46582cceb39ced073a8657818a759da528b997d31e18673972b18c78a9b3a2a658ce75dc1793525e99d56cff5d42ae2fa5c9de3dc2b4db1ce1790c336c3bce552c57cb92b67f83fcad16a0cf2b41727f9ca39cc35dc1f65e4488e0972469d60fb1ca2e4ad58c2167289117914e7597a1de1861de3fd3b2ee0af9973ac8b58d79031ebbaae2eea59de2f27594e17731ae08c50ef5e56b33565)
(br 178
(k 8 15 0xc355ce710b58c7b8ab9de0b928d930ef3340b92a58d32616e669d60cd0b71dea7b0e1722d6a78bb1071fe36ccd58c3356f0c30b38e73cc6da3a1de668334c31cea7aae9b80c529e498694e098b53cd3474799ce1372ee61cff027d4f064aee6199aab9de15e628bb1862cc5586292218a63cb939c798314fb186758568eb03fcc7af2bb8bb94e6685687f8c333464a9e77a5ea587596b16b58c5ac5dcd13341b6b5a9e0c48669a5296499a21a25a9e63dc5fcb38b997f2ce688ab94b29c34d4f39c75a3a9f8738d114f1ce7b85b9ca2fa7782ec9123ab585b8ff2165ac4fcef3343ac7d89f9ce1feb585b9b62de77afe2a619d31268a7e7980d12e4b716f2fc34ccb0d1334f314f1e61ee5b9b615a39a488b90db1e611e5e4c3334ef05b99d0955f51d11d2e4e755d3b)
(k 9 14 0x9796b05a8e724451c25e5e8ff52cab851cab8d14ec3fd4b294295635f450c61a5e39c39cd5a86a78a78618db50d630ef394778be9ce36d431333cd4b16316b53c469a20db1dea783ad2f5e49f86da76344a5635e51750b19476149d94f2744bc4fd5f0659d6a1815aafa869d8a183267b8e75e53b54c2b439c75a5ea7b1a19639c1a679a760ad09d5e53b50c0db15abca76abafa1e63acb1872a5e1d6a195729e869722ee51c51c14ae0aae1bac699d1792d6c2a762667f8bb8674186738cb5f4ef18a7fa9617d50c2faa1af24ec5f54b30ab18bc96b0d9a962a4bc8919b334236d430db1bab5b1a6954f6f42d61d63bd4f13b50dc123ea194b2ee53cd28568a7933795c107fa5e50db51144cca9b3a2761de2be5b8db50c3fc2ee77a5ea5af21fe27653cef1773ccd114b19667450c3bd2f4ec4ec5dc9d9a24cd4713b0c32860b15e4688c34ecef077a76c596355d7d3340f35aca707397652d330ab86ead65385488531a5f4216ceaea9988a15739c39cb5a766187b81ceafa5ea59f6382312c2873b4aa789796b0cd13a10754ca7b1a3ca634abb4231ade838852d7f29e428750fb64dad7041a63756b1f61cea7b4a276062d8f55cb5a661ce53a7e1b34cd47296cebd20752ae234e72d51d))))))))
(br 156
(br 102
(br 174
(k 8 12 0x15753c758518bd99e1975dcaf96e36d37034cbb834c8b142c599e31d5715e798758b28c3a76674a313b15e798cb0659da32e2f6b19d6468658659d65955f060d7958c768458a70eb32c58cb365cc38f333a5b9fe11619e698bb95e15e1a65eccf3cc2e6b19ab0ff08b18627dab5ecaf8d33ac2a45eca12be6e8db41c32e0cf2dc83ade2ca9bb5631656c8385099d18a67aae2e618641cbbaae2b641c55d772ec3cc9705dd57674c72745a45a4618f32ee66d9d2e65fc62d3b0c36ad235bc25c25cb717741c91af6578c5879aee41c4ed4f0f31b65dc2249f08930c5dcb118b33a3144799eab9a62e655ca797761cef)
(br 162
(k 8 13 0x2861724582d5430b95e4d333c63aae0458c30a129d5733d0b17b2c6758ab8d31772bc5bcb19d6a78728a916316e7585e4ce857952d084699e1ca5b86745492e2dceb1670af2cc2a4a10c39866559d5dd7b3fc0d363cf10d33cc5bcc79d62a62f2ab94e1b615e69b0e58d772f62c6b385f5632cab786e8db55c3749d0db61c698699591ba57986063cf52045b9a6152be96a83820e458c394b1771f21b683ae6538c38578d35dc62d6f30d651810a95f45f4c39656747745e57d0a71ca34d9d5dc1b6c797741c2f2698e514b30c35ebe96b18f2848b33d570cf2de3b45ccc30b9b3abb96b56435a30e5ac5ad7335ee6b02644186c3aca30e5659d0c390b63c61c6758f5945cd6b19d5dd7956cef)
(br 198
(k 9 14 0x3bc1d6a98bdab2cc8af871af61dea195e2f617b33d4f34c664664ef077a9e69a9605cd3b6556108d0ef42d5916116e11e1a65bad2a78585955953f10b14b0f553cef16541c3bc584a59c67fb0e1de73c52cb28afaa6a1b9ac596736a675596642b27586784e9dea5b562163bcb08778ff52c28d6514b25d8715f0ef0509de1de469fea585eca58aa1952248d5642d2778db1ba38d4f2bc2b2bb883814e7aa0ec388395a2dd5f18759c28c678eb53cd330c2dc7f9071691071693bd590f921638d4f2bc5dcb395f0cb53cd34cc41ca18bc98b57ca5875a7e1ea778978b5a7e9d852cef2be7f8698e3216b5a7e65c3fd5f15f4dc59c30c34d3315507083a86674c59de14632e5b8bd8cbade8391aac81de5199e3747193f1a62862f69b89babe4bc638bd96925ecb9d61a63bd0b0b49fe34c63cef61d4f22c17b1d6bc9431a63bc6756120433c584bf08d3fc28c5f9de2b250ca78a1abe5b97d22416e329220eb5e43ad532a4ed)
(k 9 16 0x5a4a338c276a78cf0b74dceb1b61c614f3acb096e7f855c9f93756455c4fcd30af61d613cc1d65e8ef0a198b30c2d2da8dd4cc6d59515f216e681ded5a6634d9d0ff1de76ab20a11967782855f3fc798d352c38c30c7c9773bc3bcb70ef0619122846730e7986e8ef41c1221da448b533c30c449de69aae2ee116759630ef0c7107056986779a6bb83bc71aeec3876ac6ab9522b220e674b721619e69830cff57c23c508cb03e9862dd593bc23c1a6c78cc9635cd071961d641cb7061aee1de5b95e16341ccf50c0bca8622cf30f334ccf0f32dc30cbc85baee3e430c5b99e778698bb9de186798cb08f116678db41d571557d02ee85a7e2bc33cd338c19e18b23c2048d0f316e4888941cd33d442c838ff05196e5e4ef1d63e842ce30c5a0e3fcf507999e1de7f84ecef56c34cab96341c20e4dd53067abe2dd633ad7910b13f3cc7f8ad8bc95b55cc596f30e77ad645822c26d8f3d47f86989fa167184fcb91127284fd592de57c70cb58838bb99ebc8bbb0eab8918cf078ccf63d7752cef0a58b0a7ed98ac94b27ece9d65384dc2dd2f12f2fcb79d633c85816ead9d62b6af9fe1fe5ec55d0b38c5647f9e60ff2be449ca0bf19e1eaaf89141cd30f9604bb89799d62c5e45e4d35a45dd7d55cb985f5575ec39a285592c2b78d9abe33a62c509770a15e54b1232ae41c52c5f4d35dd870284c3b46c081f4a1664284c3af22f661d9d56cef30d65))))
(br 105
(br 131
(k 8 12 0x1ce62972ac94505babe75819e4097a274569eabc815f54d792f4eb22c28a588469590e73ac3d4ad2ba6284e8c515a5c8a28eb374a70af17a58c39c2bcbd1772ac2f5533d417a15ec7aee54ceb4cc2bc574c51525791a1364e87a95a28a0c556d770acaee574beaae778ac8b197e5e8574c50a29626e8be9672b25e8ac81bcf55dcad33c39a1c44a88d3144e8ac9ba2b41795d4bd1ba1722f44e8ad2f6c69eaaf9862be594bc85e95f1535945dd5b6b4a295d1675f4b5)
(k 9 17 0x27d811967596b2ee1d6186bb96e0769e6618b91ea1ea2ba5e8af2aea787a95717a4785dc2bd0b53cb7085b023d442d572b43d42dc314a72ee42c1727a91e2b54f0af3ed8f18f0f5172abace1722f47a95d2ae1f656abe67853829cb910d2255f04b8d6172418a70bb9da44a9e2cc3b4185314575676cca28ed53c53d570bd136112ac8c69ea1125c85e8c51ea17a314549d64b8f91daaf9961672c45a9e62c656431ebb9591773b43b5633d450ca29632b25793b05a99e6186287698d16e18754d813d43b43b57d2ca5756318d2fa57476a760ed5d4c6876afaacabe09b16a9d8769ea31e4cc574cf1125c84e8be97a61aae0acb1abb86d8c69dac082a4ed0b96557917732a6343b5930b95e55d05caee2d54518d2ba5a5870b91225745a89d13b31ec3b0aa791e738ac85795a4ec0c397247b1a3b4f51591da6584e8f30ac96b23c3149d30c2e4564c528c0ee379232b228661d6b055af2a59ea2d6a28c31232bc25d3b29cad0675592b67a87a98a4eced09d98a28d5d5dc5ac12e1ea6795ac280f533cad3b42b4b9162c68a18c532c1ce62abaa782a49b18a276568768a93d45c87686798aae8ae856afa15a5f4ce8ed5dc674768ad0ad5f46299e3e4c355cef09d93615d2f4eb05649991eb38ac95a7a859cbd1450bd54d8f0ef17ec39720bd145374679362ba5c8678bd3d5570ae9621462b45b8c0a8a6e85b9ea2d22b45a4bc967634b91610f92a61ce9987a9e23666dad2366ac834959172ae97aa79ee0cf3bc33c4f9ee0913bc53c7d9ee9d87a9361da15b2cca19ea0a93b4eb0eb53cb714329e2d67d8b596a1c650cb18ad16a5acb72bc61c30a5b8678b496ec6a9e3ec5a9720b517aac8c298d53c6142f56531a3b53b0b915a2f417ac6a9e2ea768b53d42345c9d64782d4ed1ba276588b93cd3f))
(br 99
(k 9 17 0xab85eac61ce768b18e73741c6adaea1532f46e873a9e7b8af27e1ce2fe1babba0e3fc56d3f0f555c244ab86e942a787f8574ad97a758ae8ed53c4fc6154f374274179734bd0978e754ced5d42ea6355329e7b9ea1ea2ba6e95e54b120a79d65e83acbd0bd53c9f9c627e5dc738bb952768738ff07b1865687597a294a295b5949f94f14f2c673891aae5c8a29572c4e507b83da0e28453ce70e730d770c348c29ea28a7aba4fd830e31eeb59ba32a634ab8a7ac629eae8574eb15d3b46e8e556d890ab8ababa5ac3ac738508952ba7ba9e5e87a96a2b24341723ac7d2f42e54f394157294791752f4549da1ea13f285590ac9421f654a9e0ae8c27b8790f72ae528a9514dd694b70fb15d0cbafe2ce6585791eac9ce07391e22c2dcaf4dc9f829cdb41c1522f5754bceb05e9ce3b46d8769652a6759ea1b639c39c5dd853ac196738eb5754f3140dd18639476b02ac94f2ca0c32dc56431aa78c54ccb1ab25c826c8f30c634f55a417a6199e4fc3d4ae97d374e70619b62ba5e56341c0b195ab297d3942b4ed1ea0a126c2f4a936c6584b93f39cff13f07d0d48fa284bd15339a4ccc51f61331ce5b862ae632d0d5d45e4579730b9b525e57557439c6587d8ed6057d0c08c32f4aeaca75abe0bd39c16a73ab215f5642d53f3941f65ad3f2bc2b2729861ca2e6ab8bb9cea2a1615a12e19e1467f83b9862e45795a7283eaba19e3acc5053c932e628c618aca46728f52742ae679231521ea9f89512327433cc53b4ef)
(br 114
(k 9 17 0x1d60ee5945e9fe0892f4ab93629e2ea1d6be85eab23e55f39c2faaf94f50c8584e8b13bc1dc9327677852d5f59c564bb8a2ab6ab8c2a9e15f2f4aba6e049916778448ff2ed2f0bb29c4ccbf07794328a3884686748d3fc584bb9de50c892bcad1370c0af614e5785e89b594ff1d650c15a28a58aca1125f5570ad0fa274af3bc3bcaba165185682c4ff25e498718589de9d8234b113a738868e715a274b90ef1ceab85289d15a5796e1452ec5b8a29f63125f85149b95e6185b8979867186185b9452c45e9d617d0552c4ac84d8ab962a296e2f4e737415f286408850c3224bd07f1362f450c9d21628cb9044b122faaf94a10a27e4e8a508697253c618f21724085c97a5b81867f9362be5b989216569b61fe43428caf030d452340d257a1a588c08a2aae5287f8a53b45aca79ba2fa0a1b3aba8d2564186ceaca294bd1570bb10b28cc314a1ee57818152cc328ab28a295e7f8594c2ad6ac8bc8c0b0aa795a6782d45f55f15f1452b25a855cb19125e9861020fe619332e4e705c9ce1332e45285296e0ad30ccf55d0b026c53abe739d61d60b9614e753c53c2bca78a1a8a5687594f2f44bca794529453cb93dc5f4618ab94317d286ac867a8a53cad3bccb)
(br 123
(k 8 13 0x172a78ff2a4e71e2152574acad24cc5a54f1667387394f50cbd05b9722a45fcae94f25e5e9d615a2c4ef08d1721432e54f15a15353c5641464aa9ea197a0b72f477aba3eccf0cb04f9652b4b914a2a4102244550c22a65745754f6244ec999590e733661d4f50cbd36c5f4ae8ab89daba5642f54f17729e29eb482854555cb08a294f57453ca9694b70b5aae24615e26d3b5740b76a55d0cb6154f62430ebe8ce89d0690fb674a118d33a5eab22d62d66786796b5f54550cdd)
(br 120
(k 8 16 0x2d25d8a595e55c2b4ab9627782babb8aeac617f5745d59d5643acb4876ac62ba5fd5923c5fc478aeb3a16676b2a15d15d4cd592c6046b3aac91e2ba4eb0a629ce12f65c1667f8af1e6b395720e1da28425e29c7d0ff14e469072c43fc2baad9632b28397a7585a446aba29e3fc53ca295f2348b10a1664e85756915d6145996a2b22c65641f5bd5f41163e959574286759595d4bd10712e2cc4bcaf95d15f22ceb1592bac298a739960e718615e7582445798a55cb15741863fd7d27e2bcb519d16b2f2a298517932a574c514a3565a91a0759ce628a53b458c39ab583acc5575751d658c7f8f56a45747ab9ac48b5b225a409b3d5755e43ac575591fece8ac87a98b1fe2dea79161792ba509433ad8d0a19d63fd7d0a32863148395e5e99e1ce0a795d1227fb1211e739360e723c48abe42c0a1624ff0bb0c3ad22eaad95730cef2b21dea295a2161862b55f294db)
(br 93
(k 8 16 0x2b23c8c30578c31e4ac96521a2d48d0fa4896e16e4e8618b72f44fc3c9da12e3acb18578eb15f30cb1a0eae87f9431772ae7785a96e718778b3876abe7f856c7d41cab83ac7f85749b1feb197a2741125e9ea1ea3acc51630794344e87d2e4769ce6582b4f5075aba5e85686253f1ea17a4a9220b73fcb50e70ff0c33bcad1e415b3fd8128a3acab8e72a4ed33c27448839c9106d14275aba2160c341d4318a0de29cb72f4314a504fc6929c9985e98a0ca3155d2a43143fcc32b419e7784f9894fc152759ce768568619de0c32b54304ea0e629726d89b93b15f19e4bcc3057aba2c66182be4e96e15e50ab2738739ea0c317b575570b74bd450b70a94bc32c2845496eaf93f3ac31ea19852fa1d6ae8be850ab21a55f4c68f22ae4e8af8cf15eae9860b75754541cdd)
(k 9 16 0x3b46d8cf2a46582be7f8e715341c39c5088539d5f0853fc2dd2f033ebca0ead95d2a57529e28654af2af97f29e738ac97e1422cc57d7941c41c1f4ff25e53cb758ccb19d15d53c1755eca12be0a153cb75e463453cb70892f2baa1a1962dd4333c0bcaea538c341c26e57ca7ac62bc3b53f2dcdb2f41e623c29e5e95d2dccf07f8a995b41c2dc2155f2862a575073b2e1911525090d57ca1ac6286a797a20e2dcaf32c20e5e85e94f2dcae9b65c85d43b5632dc77857d750afac6aea0e1da9f828458cc34dc58c8b25e3b4614aea9e1f653c312afaba3b4b709109128ca71430a728c618ba9dabb8294388813b42850d15f5748f33c17a1d4b90da16611e2665b8598da4b8af94f27e08f1549729c1b46755d2bc8106d11e2dcb10f502bc8f16eae85b95d434458aa5085e857aba19d574c314e2ee65cc495f2fe2be2ee61857a9e868ed23c17557c9f8bba9e868234bbab25759d15d1f42feae8af859a7eba9da29e2be9997a5b9222be23c768b188b15eae9527382de4597a2662be8390d2de2be3e92f5d420e4bc816742de57c97aea1f4a91753b42dc2a4e70b19cea78af8acaa683aba6598a2b62beac8af873a9e31e356af85bade5750722c16e9b83565ba6ea78285590a15750714f2d257d2f2bc1a91cec4aba17a2a428d3715f13350d070a94bd7d107107624312ae96e25ebdb0ab18a78bf05b97aac9854fcdd))))))))
(br 101
(br 176
(br 161
(k 7 13 0x2ae778bb22c334a30669de4e88eaea23eb187795e11d5d4768f315e5a986624be96b11f16339caba7656452d4f19a2bc29eb49de72855cef0779935b4c6a9e296af8af09d94f64d1f34c2d28f85b5692bc2d257a9e0b6ad29786cc67b1aa79727b814b274e71de6194705b986b78a38af89d39ced14b2de5384bcd38a7634634b89ee34a64ce753ceb)
(k 9 15 0xcd2f60ff31c7389758c1ce4b8c72ae728af18116d58cbd84e9635e4eb077af22c660daf3dc326bf96317f5ec5b56f2ba408b50813344e8274eb3243c98a2f618541c62ade57cabba62ae2ae66866ade2de56cff06199b306b79d62ae186b798567d9d1a68e94f14f2bc7f87799a19a2c4599073ac53c7389795f0e753ceb0e741c39c769fe3e853ce71fe33439cae873a9e7598a0ab5ecab83e8eb2c6366a796e3bc698979667bb5e18e39455ccd0cd34c7b876ac664d1f5242ce1feaf95e3147783fcc50bb57c334ef05c9ce1ceaf83c9fe1ba4d8588a53bcc70e31de57b5615939c18a739670ef48d4f23e698ab8eb1791ce1b68f96753ce505c9ce1ce162c498ab1a961de0973bcb793a1debd87785990b2ae3bc9d2ec3b49791f0bb1ce7f87f95eb1897825d2f58c274e73ac5ec8f8769930ed47d4f11f59c5a5570e707698aab91f3bcd316714e23e53c7596e55c136b184daf61661024e9d655c2f44e9727387591f16f2ae47ca53bce51570cfa3e2987c8c9aaece8ab1af1de97864d791f211f5ed85193366b4825ce31a6d7a9e02f4eb2dd9d25e2ba55ade1f2b39ee9d83fd7513a0fa274459d6334116638cd3b447c8e8b4a9e3ac579a61691727383dd4f0e54ecb7071a9e578ab8c533464c5d4ed2ba052aea28ced08b5745798a0b764d4f3ac4ec578eb09f1cea78be99a69b4a0e71fea58769d634c52c75b0a1ca34c758759dabaabe2761574eccd23a3fc344af0d11852c4274428cd2e4568529cabc8528d31d6162204cd0b714a4e86695e628575831a664d1f3bd47))
(br 186
(br 162
(k 8 13 0x3249d09d29c618d105ac66dbd5b4528cd9f22e96a14e6d46886bda32f25a858b3a8e8f130c5a96b0c73443adb50d15e43949d0b59922a468844962ce836c7b8e72165982a4d116339d0710b16b16b344ef56c2de619d6be839cb51923443bd6b5b47d1a30a3af220e324d119e54855ca930c2a42cca319e3956b025ca5394294729ee38c7a83449f1867882bd4734c71055d9b342b59915b4ad0a10bb2b44e8c996f2d43bca30ef39447c5d94a1362da5b8ef31c6984bc8514a5bc4e8a13aced)
(k 9 17 0x2de2c6a9956b78e716b3bc6ccf717930a6bd2f18a7a83dd530c52de979d62de58c2c6c292331c5acb197619e7b8769d67fa921d6af82c65bceb0d7ac63a25b56f1652de5acc53fd495740ed4bc2f507083afe0bc9d6cfa5e7a841cf530cb1831ceb2fe19b2d66382f4c76956f1a316b31d9717f34e5d9fea4ab607aafe3ac3ac619de17a738559ee2de2deb697b16f1d6cb9fe0ad2bc58d8519e56c4d8a51868fa92ac86cc1ced997d24633c5e55b18aa485eb3a19e39ced15b4bcf523a1072c623e728f52daa4986ab85a8d49695f42d257cc72662bc5a4f767c698cf9da0a95e4434998292bf98a07d66d9d5747696f15d54d953ac3dc5f4434ce9671365acf75ec0bd5a5793acb7875826da55ec31cef0b31d628cc5574af9fe16655c998d79ee34c54ceb15318a3acb59361d6528af15b3fc3143bc314bcafe75866ceb0eb39d970bc9d661469abeaeb022f6152778372bc97a266574b13ac2667595d1a25785b96a0e71d6bd8ef18357cf117f0739522ba75b2e0589d699abe2d27798e2f2654998b5185574599a68e8698eb0eb3b467464d0d0c71a63ad5d0e32d418e758ff3b59b15d26634c574629330893b4eb0f71f42e4768d116a4d85e4bd13a1d6769ea18e3dcff39c34c314eb54c6146155d1a21e216e57c6997a085694b915b2d5794755951c5bc48d570c6af232a33ea3b3ab486bd3312f28ea996f2be75855cb39ce47c3d55f1794bcb5ac64742d2ab828d571762bccf0b947c1da5d8ab96a58c58cd315730ce70bf8a9b3a4bcf53dc5bc29ce71335fc30d2f0e73b4eb5b41767391d17219e618b70b48998c33ac68c75ae27386dceb3b55f1571a62ec759de1720cf32ab8afe7b8678ca96a2f26893319f266758759daa382bd6919e30d1f56543))
(br 86
(br 162
(k 8 13 0x28e3dc9787b96f28e1ca97ad60c72165294f0a51b68f8639fec985f4b38b529e7b8778f71e4b18af0599675ac5acaba162b230cb58af50ce533c1a62bcf312f284598b71a6b58a7a8629eb68a71a27b8ab869a9e859ba0c347c7f825c5f9af0bf30c5ad7355c6394b3bc31cf30594f355ca396b29e3bcd356c0b79e6668f116abc834c778db5943bd7d28e2fa5947b96315e34d7934455ca70f1146618778c7066b32ab8bb0731673cc599ee0c76659316d58c3bcd35ad07)
(k 9 15 0xa3857d6b10b5fca794b63419e11a7b8ef6354305d8f74eca394b17941d8514b18641cab87b8ef50c16aa39434741dea193342d7d1571a63dc5ac55ccd1a6a3877a6652c25e25e8fa9e2d6ac9331791bd4cc5ac9d1ca1721f26b4f52d45ad4f51c4bd4b61457c47d4f06da3e3bc234f71631ee564b90b88cf53c29e7b9de7aa86c68698689de1a3565432d64cc3e4b5869a3a23a998d151c614d1877a8655d3b0ab8f74ecde8a395f296cf8a1ac6bcafab48ab91f18e1eeb18b199a1ee578778a7ade2ec5e43c877916ab867ac61de698b485a9ea2e2a787c97229e979eea182be60c7bad2375434cc42c698b594f2bc29e57ade11a2d2a79ee1fe3dd6302c43bcf322cb199a17e4bcbb0ef29e2f2978853dc5a8314ef34d574ed6d0a587b94b38c52ce54bcac8778798ac94f3bd4b030cef52ce555c56c3fc2bcef29e34c5a4f72b6b592f01de7991658ccd0ef3946987c9eeaba76b287b8b594f0e32d4af1bd13a296ac9fe20e618de81448d2cc5acc53d42bc604979867286388f9ca2f21e847ce5184a50c094a16b67cbc8b33d42a4cd04bcbb1a63dd6b2be1eeb7a762ae1333343fc9d27c334ab8ab9ca61857a16acafa17d1e6ab96b1a27795f1c65d85f55731ca583bd5734cb185f56b16a7b8a789d6151d03bcbb5ec564e511f34c4ecf732652ca7872ac6b2834d7b29e4ccb18cd8f5186ab8718f320e20e6996a2462ae1daaf9762d42e68395e1023263c9231230ee5798e42847cdd16b0b5b36ce8b595f2c655d790bb2cd0716348ccd18105aa5ebd96f2ae12f2cc6e9435ccf75b549))
(br 196
(br 164
(k 9 16 0xfaae97d1a63c4308e52341367b8920f1234728e217a429a215d1f4c516d06a06a3e89d8738f71a63b4f51072bc8e8e21a24296a16a12420e3ac551c43c4574eb16a3e83ad6d0eb5748508d374b10dd07d30a3d4712741842a8711ca2c4a50853acbd15e2943acb113a2fa728b50f71ce2f63dd2f17b2ba58d070b70f75b56f2cc2945a8b21e212e2a8851da3942f43e8ed23a5a89d0f110a2d45e9622948f15f0678ef1eeab8af5b49d8eb0f75bcb185aa3aa182bc9d1622f42bc2f4ff1f41a65eada1ca52a3e448ae94f0b295d6f53b15d58c33aae8618ff1d65e8c514f1d66eb0219f1576f41eecf96a6046e86193abe8beaca7a853d5d1ba55d95057afa52862857ceb1ba458314eb2bc0978ab1f56b3741f4bd3dc1c4a79a60eb57cabac68e84ccab90a246b19931932d653c55d636f43acf6ade2461d65e8d119b374af8c557438c41cd31ee5aada5483755d0b515d3ac578f75b43145e87b9ba12f5b44bcc513a2f4eb15415d3ac350c30552ba7587b9b65e8b50979d66e84e9da3e85e85e98e3742f458d5f15f374eb1af14f0af29e4bd6b374f716a8e85789786ea0e758b5294a1)
(k 8 14 0x1ea5e8aba3a1ee58c3fcbea9629eab8759ca978a7aa62b653c34c36cf9246aba760d158c1ee978ca8f939c344629deab8ad9575bc3dc7590ab19ab11f19b55d9f097869aaecd95f60458d8d157336c996f53c41ca7a660d11161ea7b8d355c112112c89ee47c7395215e50b7a0ed3741565487597ad08c8b2642ac60eb57d8d0664cf55c7b96a067ac67599915e3427b87b96ab7a86b686896b3421ce7f96759ccd96b35e718b18eb30c59cb68c56cd2f53c1d62954f3465ad531572be10b5b54f4cc54ca78f70f736eb585acbd23a2cad19950ef5f42ec7b87b96ab6aae9d839c635b31562fada837ecf9eece9ea1ee0852c44bcbd16a1ee2d5b353c55c7598629e3bd331a329e30c16a2e9c91567a9a2b686183dcb513a7a8af1233ad9550d69062ad26bc59c7987989701f4ab2bcdd3dc59caf9a61ee7584e8739a619d5a4f755d3b1071d64eca7aa61fe0e74755752d5d))
(br 206
(br 66
(k 9 15 0x1da7f8575572966683bccd514514f50bd8b7af2a28b796750c3bd4b2661a24cd470ef05099a79aba2fe2ce276ae82dc67ad6a494315d0cd5a5475ec5e451d5d1832caa48515652ba51d6b16950d6f15d2d25954b784af0a39d60eb41cc90eb2f452c838bda9251ccd0cd55c15e162668a1a5e669d619a508a922c16e50c839d65eaf229611a375451490b7162a28a2aca668a29ea15e55ca1ada0e755d5934441c474ac8b49d6a3854ccd55d33066ada1d639d590a1ada7a89794b3fced6ac5147586388e9e24cc4cceb2c45ac9d08b32413b3256d3b41de26c5ecff2ec638b29452b2374af34416257851d0716e16eb58b583e56b55ca59473bc8b071aae5383bcbb14910755c8b05b91ab78468ef52c578798919de292515072c4d115b1d67699acc855d3b10b1de668eb39451c565452ca1ba3e55713b0e75155d1651452ba55cb711d16b2aed7a922ae4db2e2ca1fe5954909b0cf3fc514eb0af1d69daba2ce34aaea8e1365147aaaebd85bd3b2ae4cc1d6a494541c4ec5cd5d0dd19234545266e5866d5d29255c345456856d16511d55c3ad5d3bc3749d8a29713d451466caf564564eb50cf7)
(k 9 17 0x1a21ee1ee678af59c1f56f1de2b25a5470b49a22de61a3e0d1514a18ff03e9ee7783e98e4cc13a7b8a195e286728518af1ee778a498eb782a4a19ee34c9989997e33c63ace2922de638a49ee2de1f27ba768f83fcc717b2bc998cd94309d3bcf7145394514d351d6b0c9ad60cd5ad7b0c319a1e22bcff1d6b785bcc31ba2a42de668d35ac59cb10d30a91f4d151431c7b8d31d6a98668f51d6565330eb17b1d65782bceb4cc3ac778d13dc4cc579a6a3a0e2de0bd912579a2292344b289dad27b8eb07594512e4e8e5041d675147586e86eaf63ad492bcc30971ce39468a9617d56c5ed6b2da76a5e1de1eeae83bd6d0bf4ec1deac9ca1de5649d334374394668fa05b8b1224cd345450779a63dd1d05b91a1465e8999621ee4cca916b274f504e84e9de66828d45394c355c17f5acdd0ab97634c39d47068a3e7b8549de9d82a4c70811ba1e6448539f28f82249f14608d26c55c9992e5b89d04e92e3e45aca39a65489188b284ef03cc8b55c3bd3313a34d0733433412f2dc5099a28c41cbb1e21333bca922c09b55cef34c1425acdd3dd1d0d30f726c6997a15722c5e99a2ac5186294e5148106697634c7b9121070a7224cd0892f4d108b14e2f46293a7a87884ecbb5ec51ca498e18a2754b051c89344f73fc266a385745ba8e79851ced266bf85155d28e13e5fcb7a668392f3ac5d09998e25ea587aaae2a44cc3c49795722c31ca36ac55c514c70ed3fc9d0234c53c46e95e14351cd58af1472863bd6f1691696ac57a5e7584ed5709d2fc2c455cc53bc17a9d8af47c2bd6734c34ca593b13a3ac594bd394157474ac8ff0ff19e34d6b2662de7595d2f41d65e93a2767287593328a564ab9430a3a3a4ec475591592bc16257aba13a2c5455acdd067a8a0b7234f508d3fc5883e8b49ea5484bcdd2bcd13dc71))
(br 216
(k 9 18 0x3dcbd16aaba7654c4754b07f98151c51ceb07bad69d9570eb52ca7aba07b9ba31476aba2caa58aea9ec2855c3fd471d64755d15d52ca1afa0b553c51ca7abab881e24687d3447285e54332634c34c7aa0e5a81a6578a19d6589ba1433743aced0dd3945893a07d3744e81cea195d374eb16713a698b52a54507ab0a16a768bd02d67b97a1a662b4a654315854744756503ac4797a328ed16a6143ac7d0ed3155d52439ad0875abae08b9b9a6d459433d2f53d8117366455ca7b222ae054b6648d570c9b66a592f595790ae99e2ba758dd65425e52d656341d6ae858d7952ca1afa16a172aeb0a2f2654c086787799a3ad5d0b598a3745ab0aa48a594715f296634aea9e50d7103e88d3e42e47a8858cd23a7c867b265a87c8d32a4274548cd0fa448ae83354353ceb10b17d0f75c5432ce47cdd5145d0b78bc9d6a789daae29e19abca961d6868334758f2b02a383bd6b1ee9d89daae1de55d4b0dd53d5d14f0dd47434a8e8f55e46bcb28759655ccbdb2a19a47c6e88eaf227659841cef1f441c5985e8c91f4eb575490bca961fea385757953ca1ae21ce1ee7c854a0e28e54c5c52f3ac5c4b38b323e6e83ac2ba3e8dd3dcb769423c23d5d07c9936bd6b0459073347687c95d1f43dccf12f3ad7923e77841ccd1f219a6ea1611d5e43aced0f7374334d68dd6646a59532219e2f253ceb2d63b4688dd6354351485)
(br 226
(br 56
(k 8 13 0x2da5a8c51da2f443439c574a29da4e98e16a2746284eb0a5b45a4c516d59cf514a2da7f98e2bc2b25a4b6a8609d0c55754741c5ecb886188b5a42a56d4bc314a18629794bcaf3adbd0a914b2f441c9796a25e136839461ba55d4526c3d54f14a20e4bcff31c52c7687f8f50f53b4c72744bc6e9072865785156f2b6a395f41c4cd7f14f28ea183145e9161baa78ed4bc28661897a9e1baa283cd4728aae8a29da4e9d6d583cd1f15739c8383e43145b4bd5a4e720e7a8739070a913a77877a9e8e8c694729e2be839d616741caf34c5142faa297929414a9d8529d6b48528a289794a4e8bd604e51710bd5242e26e86eb026348e86eabaa28b59714bc12f55c23e6ea9eb682ad1d56414a6ea8a29e2da5e8ab9521ba528b55c423a5eabad2818153caba5eb695d0509161ba588b55159b0a531a2d43755d0e51ba4e8bf858aaeb688e8dd0a79bab6a5e34a29eb695d2f45b5435a4f7)
(k 9 14 0x28e51448d4f334cd1c61dea18719babd8b498d2da998a2a9643438c41cb59de13e6eaba1de1693bd6b0578c7634a2a9e0499de458459ceae8a28e7296538ae866a8a7693a32a53c6e8af94914f5b52f08b16a29c5b4d10cd5e54305b57b334524b69bab58a48a4ad6ae829d690bcad2ca8bca8a31a434ca8eb1baae93af082c59507aa86564a5b1a16aa4834559066aae2a676af22aeb896715717633663ad6a290d66428a638a295d2f6a38eb26652c1d6a98aea8e2ce54d4541c564ca9692e22fe5c56d1a532a57453d1d14f366a2af2ab8a48c691d1d6bc83ac8eaf2b4a5e0cf42c798458af19e75879a3e0f92d2668a39d63b4ef07913a73a86d58b888e86ea8a0e726ccdaba5257b14f2ae2ae7387393b0a494f6852f2e22a65595216acdada2b21ba1bab59570a727545075b5e3755d0ab1571a153d2f5b4b711d1575b42c55d3bc157694192bda5e66d6d0538c896d53c689baa2a867b829e6556913b5acc086542ad5950d79634e5))
(k 8 11 0x578ef1790f71ab5fd5d51c3dd1f10b14b2761eea2af6b38c68578f70a1524292759baae8bc8a395d5ec3346e95d59c344bc86eababfa8a2a651d3341c6943dcca8dd5148689d8bc9675158d0c713b292578a493b2e67b8a4ac6ae85257b18d515655ac2743e4cd2e2bd9a5332644dd2ca2ca1e23d43d5a519334ab2af28e90d1b31ee5fc5cc6bc6ea92ca86eb42aeaae1a547439475858c75abe2d2a79ce29e7785656347c7bb1a2c633c578ab94f3bc2d4e71713ac66c374e71f26b4f751543))))))))
(br 131
(br 162
(br 86
(k 8 13 0x42cab91613e4e98715ebc82dcf31732ed6b16b30e5f9733562cac38b2946b785ac8b55cc33bccd0c318b04b04b2245b98615e5a9e614e5ac5dc7988d2d42ec1125a99a678b188d16b5dcb707917616e6684995208b33454ad6619ea12629c3bc58cb595e618c58a7186559e2698334d30af2ec63834c2fcf75ac638af22c2e662ca1ad65386986994e08b0ee334d330c2fcf761cdd05ccc70d39de47cd317661819a69b0e2ca55cc30f71a6b594e6d86e8292b6a7e27e23ec59a6186ab85b8d32d42daab98e08d2e4f73cc2eeb689f186186548d311a7885256b0a5186ab8b58b5977186ab91e0bb1a64786988f3356507b9b616236cbb156126618fa2ee1a6b595e1b355c565772d62bd433bcd1)
(k 9 19 0x9d0b69ea1e25799e1a67396a15d2fa2d51d16d2fa369a21a6286181274d330c6382849b0a13ad5d0af15231cd13741a65745782bc9d23e618c58bea86758b398e6e82bccf1a65a8594c705aa3a234d31633fc58c698469e26185f47d0ef5746e95e68b623885385ec54ad65d83ac9f875912274b714230e2744595227e1734fca714322cbb0db11629cab0a71522acd33342fc2dc6d84e9d616b2ecdd1f42ae3ac5b9422c4698699e209d1a62bcef0bb95e17d34d873c41123b89f3745bc699b60675dc4bca997761cb79d6669860ab16e224cd073a3a1a66e92a069912668ea13f334788f70b71de578fa19a254b102bcc317636c7d0c31d4698698699b6668699ba549a224b3a0db058ad67799a0f72da5d8ce96d31c1e65785b8bf3ac2bcbb19aae9ba1e251ad67989f93658c5acaf12f2cc55826caf1de6799a39c16e758ab19e3c4bf0bf067ad6669ba0a196333cdd1721732ae7799a39cbb05bceb33455c3356b3bc6e98e4582bc2ecf715931e5dca99d61526385d9771365b9ba07d13a6d9721fe10b31e3fcb5ae67784e854ceb61c61d570b316b50d3f36ccd19933ca70af0af3347396a17e14611e1cc5196e6685885b4f32e45b4a53dc14a778a909f9e65b98e13e16d4fcf30b72865b4f71ce5982dc971522c6519b6146374af0cf0f719e3bd6b1fe09f9deb29b65d9a242816e2c49d34c5b417d3d5810b5b02b68b69760ba549a65a834cb531c2f27a83d49d30c3e96d36c39c5f439d430c71562fa518bb3bc61cb5ada3e8578bb0f52a46d34575))
(br 161
(br 182
(k 9 18 0xcf05799e6e814e488a92e4b189b36c30c23a538b19866d9832be398f52ee0ad22cc317721458cdb1772bc2d67a9ee6881e4c305484f90a6883c9864ccf53742bc3d53317209b3145d4b90db2f4c339cbb0b085c99e2ea619ce5a82bcb507a9ce1ea559a23242f42ae4785a8b15e42fac596315e5dcb39a22f658d6b3d4cf0bd0cf0d14cc4b8a30cf22c58caf62430e688b799ece8c395f2de22cb3aea0ce2bcad30cf105c8cd95a15e5eab20cf62c26cbd15a19eb185e8a995f5d457d891755dc24c5588d2b45796a0b939c5e8579569986e82bcb59225e85e96a16a469a27a83445e85e9bac68ce8bd6941a25eaea2be31e7393f0f533c7996a31e5dc5a95e8e8bb8585a516a17a2d5870e763461d7517515ab1abe17730edf95e2be5ec2f42f4f11762b45aaae67816adf97d55c2d58747cc334c4fc9989faae61c57830cd313f1a61625dcef2c6a48b18d31a427e798a49de428998998d35ac22c0d24487534cc30d32d4f50670f322c5dc3ccb134c34ccf55c27c22c2dd333cc30e7998633caf2b415ec78d2a7e27ecf83bd7b33e1873bd331874fcb7a9254c17d61c4598616230cd306994e0ce619b611632a5e4d333d5767458c29d3f1573442d4688799862bcd30bb0b710b1e6c38bdad65785f58730c2d6146c3af62f69f8c3adea48ca86db0e27d573bc2bc42957375613342de66839c5bd9d5e457c73866a92c394e2ea1ce2f414eafb7ec38ef2ee0a91ac5da5e2be5ccc38af2eab782a4f50db2f4578c967cc30bb97356439cba89f63c63d634cceb)
(k 9 14 0xcc96f1572b41b62d6bb97a2b4ba96f33e5dd7b2de67ad618636c2b4baaee6cd575f4f509d1ba55c66b2a1e62ae6d8b995f17b5acbb1792e657c6256b34c66916688b555c32aab9a62bec38568bb18734d6b0af15ab7afa8e8bc8c3afa654325753ac32a63d751756256303c4ad0d31793c57530c2ee5698d33462457d8b0cdaae1a636ac4aeebe8c6b3e0c319f344d998b5f59d1891795f4b5ac619d5f5950f10bb39c2ee568b51772f4186bbb3a6982be699866d85dcbd1775f4d15d4f50c5b8a1ea0c33d57d6246357933a6542f42f4c5192ba9d6b486d83cc34cef5dccd017761cd32aebe99a0e758cba97b2ae5d98618a1b65e8c90af18a32a6e8b797a6185e84f8b729c61cb9986669d61761492ec19a678d155cef0bb36c5d4b19ce02dd6f1867799a39caf16a2f6186655570af94ec38ce97d1955245e87995e6685dcef64c64c7996a6982f4a70bd30c14961ca717a6685798a324eb475610c59832ae64d9d1a55e41ba274d30eb19313a698bb0f7695611a53341ba1de66a6637abc8368f119a6895a1ee1ba335330c917a332618cd55c5dccd99964d9d5f47b99e39c698ad056a666e8568f130c214b905790a31e569a20c31a273858cd163c6eac20f56a458d7915a23eb099a0dd1a615e7bad619334c7b9a25e419a17a33569374186b597734c5a4bb9a299b3ac685c8d11a630c3dc5eb4a1a6324629d617934c3d4d11d6c987584cce72f4314d319e2b45c8314ef1d66487a8ad1ee689760ab15e2b4d119e1772be5e834da32b4c30c50c333c2b4d15e4f15d559))
(br 159
(k 9 15 0x9b8e719d5a418a73aca18b2cd61075ac2b9863d7334c1ce31e8e8cd34c3350b55c17a7a8539361ea29c7999a2bc2c42e64587996e1fe2e61f5832ec6999a1a6629de05f3343349b05b8e61ea334bb1522da7b83996331c7d0c517a32a2accd3fcdb07d14e16e0fa5d85b98e1366982ec699ee31ca70f314e66a3a18e34c19a4d8d32dcf50509e6579bab58c589b1ba36c11d6cc57d8b0f51ce4d8af11d15a5c9a63fc18a738af9ba1a66d9833aca70db1e615a6983fc8b5842be15aab96134c525831492cca7335871752da0f51d65e85e91a17a548b11592b40bd1757515a5c9a6042ada7599216d39c1ce5d9ea1e639c5a5473acdd05b91228442c85079aae1562f461d490b113eab86949f216acb3ab688589f2d233aa49592b4cd4cc4743141c58b0711e62f43162e9262dc2345b95a7a9a623a2beb69fe1ea6696a034da50dd2ed1d16b654b1b121a54745d442d7f67415ac59672fec686e8cd33acaab21ea18d39d5918d312b19955a40f33358d0cd3fd6118d04299d3fccd04a9e619d64c73166d99a61a639cb50d32bc36c2dc369de2bcbb0f33351d0af0c71a534c6945cb262162ac5b8af2edb31830ef3265d9fe07f96e2ac4f9e666ab21b632673ac6b28398f11692bc7a8c49752c2738ac873ac2598ab85990a2be55dc511d62457b821620ba39839d592d65787ab3e0bb1e62ac698be2163cc3cc6dad62e6c18e616e5799a0d28e6698af08d2ed1d04b8b3156668a49522bc234738f33c4654559732ecff67437eaf86999a312b18ce866ad257c73ab21fe3356162c6446e8b29693cc3347a96515e6983cd5761c1e2ac9ce57d675b4d1)
(br 155
(k 9 13 0x19a3ac3346742ddab3ac3acf70649d63c47795e2f664c3ad3339d5d0f7064d5d2666289999275aea32e0db192bf9d63120bd6245f9d64d8ae833a6257f574eb15d19a31d6515d5d4c5066ac65d416336ceb5755f54c28c5d8c098633a2b4cd0db0ccb3a66b16316284cf3cc5d8334cf0bb344c319d37431c29c549ee31e5d9b631e73a3a15f5942ece758d5705d4bd33c2ba789a236c6e84ccd11922c6192ae88f2f22cd5d344f11b67f84d87b9922ec678e70af0c32d65d85498e6e82f27797668a3a1b619e1ba2ca5d45b88f344bb6bc36c474d11ba639ea2de57cc385b8db18e2bc36d9d65cb1878af608f6c45bd650c3afa604ad0ad17721579604c395d061ababb85dc61af6b28bbade186abb3a11e0c367587584ef3342c62dcaf9b60448b2962d890a13616e59ac22a63cc6d8c315d08b594b7674cd0b29470ce96ebb85b9475ed5d1932667795f0a90b7584c33242dc57417b5dcc4aba5bb3a16f2ee5ed9d2c65482bd5d2de58ca10a157cdd3ad490999d631c5dc618ba9973ad6f069d753ad630508c9186758e72bc1767a8e71753c4050b7ace8ba2ba675753662ea575653ac6641d65dcb2aba1d62ece75d41ceba8e2585a53140f15d5571753ac37433cf10bb39c5d4eb58d5f0ba9d6382654c90999762bce70c333c2ea758c715e1927b97218e1562bd7509112a234579763dcd102dd9d22c5849d05bac25799a1a21a25c86399e334ad3bd59)
(br 164
(br 102
(k 8 13 0x539d62ac3acb70d114ecc87985bcb73bc6e829cbd3ac8b13a16e4cc2dcc31a21d6344d315d36cb595e2ee6186193a18648d870c32d66984f8c396e999de3064cc619ba24b3a30e1de3ad7b2c64741ba8eb4a0ff2dc57aee61cef1b60afac6d89d616e6eaba5b41a216f2dc4d916798449e20ce28e5b49b1a52dceb0a32ba15ec38458af3cc5ed230b696e27d333bd9d2140c35e4ef17961c6982bcbc9de61c33a57ade2b230ebb9a658d651792d62f61a5810ef4cc2d67795f61c224d32aebe8ab9872de1a65bc56c5dd6b61c5dd575f4b18beb025485acbb19d55c1de3cd6f2662f2604ce9335acaf05b83b8a32c4619de3748b0b5b0e2ee30c67aae57cd317958d6d2b434a69869ada1a6bd8b69ba36c694bd8c3054d9d61ca73ac6ac1864eb3a11e578ce97b34c1e660c91995675873bd61)
(k 9 16 0xef1e22c634c7397a2de58c998aeaf62deb68d33745ec7786795a1de7b8569a637458ce73443cc1f41f56d16d23456857aee1a6799a22ba688b10bd2a44a89d34c5a9ce17a2b4db0d796f2b2ba80faacaea246c4aba0bd5d57d0bd67433aac8ac95f34cad1ce3e99d0de9624699d61c368352f45e4624d11c45a86895a352baada788585592da6e98630e2d408f61c6489b3dc2f4d336c29c61857822c7d15e5d987344274234479a2699de0b71a6c38b196e2fc4d8bb3dc2ec5b8f32bc69ad6344619ba1862f455c2d5790d10bd58c8f0bd2ccd339d1d06193316f31cd10b788b344f31b639c045ac65d8b695d2bc2cd6f33c6386f457af626633ab7ada32ac38b78bd95e61d5d0a92dab182bd7b2da5bcb1aea689e27f834a6f57d16b2bd890bb16eba8518d11861862fa68976478b68549a21a27396617a2d45d48e9a22ccc70a91666d82eec794716d54cab95f2d4624ba9a22cc4cc5a8af18658c55cb69652eabb8b32be5e9a617a11a5a8788852c42a42342d48115b2a43495a6985d85a9a67384b8a936c0da34a468b106d06d5b4a90a92d58907d5d4429a2bc8c484eafa6e9ea0d30af9a61a65faf22cc508a996f1472de2fcafaba14e61caf9422be619b65e8478136c1b3a30d5d04a85b90aae96604a90a57c6182a8856755d2842a47f8b313e1875dc674adb065b85996151caf8b09863e8ae9b116d0b32f5754ccc916116e6243063063cd6f1a551d5d0b71a51531f4bd16299b3a0564b76753305d8bd1242dcaf90aae9420552c21622489d2dcc3374eb))
(k 8 15 0x6748586e8ce99a18f334d3312b4863cd35d45bc2e466afeae8335570b55bc3ad7f0f519a2fc27c5f9d6c78c78c79672fc1b32f59d6fd9105c9a63ac5f9ceb687b87b84d99e778e68e9a62bc7f8bc99a18a5d4eb22c33c2ea5dc5dcad0ad1cc579ea698cd2d42faca9751953d41a6578c51d6bb8ff19d335330334d35dc3d5750ff654d117d0d315ece8d31a28e97d0d12b42f4758569a61a63451d5d42f468b3a2fa66af2069afa6143359d22c34c6899d3dda30d119aca82342bcbd34c648ba8d33442bc674429d66e8cd4cd5903ac274b5a3a698dd0d33348b08eaea2de669a215f39cb55841cebd82745eaea674d307795e7b839c578b097a3dcd31b68e8d88af0d35842f6374af17b34d9d33433c798669de36c739fe07d32433e6ac4f8af65c3757b2be34c34d612f43bc3bcb71972ea628668c95ec60c6e864af6578779a62eaafb020bd16e6e8579611975d4c50c55ec2bcd339ceb57547))))))
(br 121
(br 117
(k 8 13 0xff26e6689d9720c0a8e5f8274bf4dcdd15328e1812a53707bade166a385ba6e459920f107f966284cd050d61334b91a645af20cea76524f72fc62454a6e6e8b793733c638a294b1a6584a1972538325492962762eaa494b286978648b694337452cff61c274588b939c1bac485baea9b98606756d2fc28e4fcb134cdd18e1a65c89f9430bf1492dd9d33434cb682da2dd75214a128664a660a133c26e51d7527e27e2f64e9ba1526997e13e2844fc5c49f3125dd5b34ca918611a6796e1360204ff5b4852cc5082345b90a27eb697e11a30c5b85b53f2fd6133428e2da9f89d2a45b8a99a6638978a11460a9966428b69422a65b5752a4698678bf26c524618a12dc2dd43324ed)
(br 123
(k 9 14 0x1b614e2b450d6d2e40852c4528a922ccf11d1721724e85c9522762e4a29626994aa49521267f8b68ad2bc5b8b92861892c29d94534c2a45b8ff09b34cbf0e731c7196a0b50b690a549c62ca6d8a188f8c096a4ccae9a65c8594db2bc52992099ada524a9099ab251caf13314e5749b0bf2c2564a502dc698ab9365f8af29c1525f8af5742d661c9795e574c94ec1925384daba34d4537410a1e233a4291a37416e468b50972155d26c568ae8b39572b4b90851125dc136428a61a42b46ea8a28a52ab20a7234234bf14a33a2b410a5f94a574a910d145162528ab891234b70a516e2b45890e1a6126294b109710a3c42343123696228e4baba14ab097e2b45dc47d5d0c391e47d932dc9b08d0c22d45bc5d0ad2a455cac9452ca42842aba0ba2da56ac25ca76059af6a2833a48acaa4833c5ecbf1472cc971892d55d159165514a385948d08d5b433cad5242e417e4b84b99e468955749b02b467acaa28498854fc2355d04292e2442448d524b718904fcbbb3ab297d0690b32156d05991a3422356d5754914951ca93fcd1)
(br 120
(k 9 15 0x6d84e97e3fcad15ebe89db1a27661855d3f2968e85ecc690a1a650cad33423a6889d10a34c1da4a8a190a2759d0d113f23e6985ad3f42c2bd432b559036cad19e18e5aa3a2ee33aac85795a668c30a93fd710b515b2ae54ca1a3a30c26cff5d434c1a6ac95e0ad564c3056c5eccf2a4ed0ba9a2568c491a7f8ce99aa484b87911609b33c668d14fc27e6895a19e0e355ced15aba8ce8ad0b35acaf11f15e18673852d672de55c2bd3f1165d4cf50c15e6786793f15e5a8bf0e731c13f214b53344bcc30bf18e56a1627e2545888d19a27e04daae59c9747c4495a15a30d5b34d450e719e33423e45a161fe548ce90b0d1625870738bf19eab93627408d33c712bc474578ff5d459c2bca28cd47ca39a6ae839c66867aea17533cc355c334569a61692b6ab97e1a6578ba8e731c2bc5bd492664ecff0a70ad19a4d82b4d319a57866ade1923341366999eaba3e2ce142438af5dcca96b5d45f98933c68cab856ad6668ca9ce5a85fb0e18e34c334ab97e39d330599fe046966ce99a2fced0a51492ac31cb50b3a76524b315733c474215892fc2b2b388d39c1667f9672b4d14fd6d)
(br 105
(br 143
(k 9 15 0x68ccaaae61c9d866a8e276c982dd3b0e61a23b4a902dcd11dab08619872b4cd5dc326136549da2ae6684ecb72d417d5149db0e61ab62eeb09895743b466a9256c3447695d51c59cbaa8a28e2c26557750c66c68c3b59b56cc5828a539721da7a816e3589b344cd08d0a93b466986bbaae0a48a4b16abaee15aad8574cd51c33a5d57719a0d156cad51459cb29692b6316569892869db0e04789b4ecd119213a234514ad2e45142dd473d59325c1922e54504b95a7a85b427cad3b45c87696a6184d82e57758430cbe9792b4cd1450ed1721da7aaae2ee2b4a299a15e2ba4d97751c5e476a86bd826c588b50ad2e54564ccf0f52b204baae61a8a1a214957416eab92e618a914518656aee04e8bb9872b4c351430c5ba863985744b9869d86885f4b708b344ad2ba6686255d2bcdd0a91620d12b4b90b92d405b8b925c8d13b2b4d12445d42d4b709f05b96ac98972b42dc469a22ca16e5a9522e4f5055ac217b564635691491b6b29a232a30e5696a668a384b9f630e335672bd3f)
(k 9 16 0x32611a3b46684795aa495903348919eb5a8a33a186a493b56c3344b83356161d430618af1ea334a195a1ea335b1312a583d45c95e26664c3d54b63c296c79a228a52cae99eb386898f0f90a727cb51720b129629ca2b162963357914519a172374568538ad3b4c359c52c5c85f54b1da618a28769360ee8e9521722b4cd50ccf054a8a334bf05699a1a22c464833d6133427662d612e45917717725c2e46197756c7c8ad9773345dc514f962c6b0c30971613e4b90c32ee4ed690a71da152334c333d433bd570588b51723342346e8f9514bf11e0f92fcaf0af09d0f92d48f39c16148c8d0bca4658856ab619a19a76aee1727c9de28a3166685a9ea1453b46695d5dc2865a95e67a8e0ef2c412a438a3a765b87a98e1752c25c85fa3a2b44d859593286286ba8a1ada15eb39ea0f52dc15a4997e15a5799a5a823543189189524ba959474738c716e2fd9d16ab68a195a2862fccd0b09652b25f8469ce868498f514726c11a5d4f55dc61c5dcad96e2b64ba764789d8639ea3345face6882ae68a3a0c9565810c095a7a825cad1815d4b90f51365dc579520b695e5dcad335330b7023d7733c2ce6393e13e548a188f2dcf50d111e16123cbf334ed0af1590ad594b3a8a17e25d3b3ed3f))
(br 102
(k 9 17 0xa322c22ca10234ff4fcab0d10ed2663fd8708311f09b3bd570974cc8b0224934cc23ced04587f2245248d3453f0ed274b705b9a212e5a88f8ef0b533c8b0689462743bc67916b785aa9611699b621522745b48b142638ba21cb39472bc5b49f8af33c3fcb3156165162a484daae5b8b78a496d4fc5b98e2ae2cc7c8b79370b955c5799ebc85dd3f1572da468b68b6a7e3f85f8af18e8596a1871165b84593e2fc51877a9621663834a869955945acb2b1a1662dc5f8b15b42c46b09726c4784b8289624196e1626385b89b2fc1fe468bf06daca564a496e31cb36753f3442ee778bf0ef28ca589b8678ef0dd2dc5faae116a58ab98ed587793a1de47cb394b17b1dea38b52bd5d0b70b522c5f8b882fc674b76940a1112a48db675875b45658d4fc274ab9462863bd4b02cd3f5b45b98e76863828e778bf5a4a4b0e28651caf0c0ab60bf674322b898f2eeb6aae21650c50cb75645dd494fd332144bc5bc5157b5ac3bd3b2862d4999470b48c33bd4b03f96e0a296eab96d15e8f8b79332967f88598e29629650ca3ad229650d233bc8b16b2162d6548564a29710f95b4c69690ef16eb2ad64585f8af2ca0779165b822d452ca57ad6c38c694515929216eab9675b411e7782145112e5b8b49912a430ecc8ceb22b6aca6882ee63d5715761d6d0ab98733ab6ae22eea4863cb7857b065b59d302ac8b6b1a99a7e0ef5640893bd6905b9baa29865e49d2b417b50ca498605b91f18e0ef474c599e2d2b6aae2bdab057b4a42ca196d5bc8b0ef0619de57a960579de52cc30653b49d0b68c591f55d4915751c51caf030cef2bc5dd1f50c15e77a96c38604cf02bc8b5ac3b5a330ec68b508fb1a2165ed3b2ee2b2356b2b3a6884784ba3e1ba435a50af50c5ad0b65424c578458c75ac2865ab0e2ee1652dc4b8c724c15ace8bf96eab85b8ca97f2cc112d2b3aa49a210224427c22c70c972cc5a9120bf47ca53b56d4fd61)
(k 8 14 0x26e51c7f833cad19215b2b2528c311ea495a2a4ed3bc5147f96e28a8585150b10b2de618b796e2dacf85b9fe1a223a588b924623a624b094a2b4ef22c2dc7f836d6d294618858869521fe428a29495b4474a515716d524ad3444bc778b78a928a51c525733fc1523498676810a294b38b32a4ed1473120a133cef2b45bcab864d79524515675b42b255d3728a51cb73d5750ad28a0853fc5285a9590b56345ab12b2852aea8e842885ab22928e95a15aa29a20fb51436cff0b994a14a10a569720ad5ccff3445148e8ff2d56d0b50284b72d458ada2a44ccad0b55ac0ba5b8479de2a4d13d41de2a4ff1670d13fd6d0a91735b45dcb73d4ed4fc2a47390b1de4e86d8b58c94fc1929fa6652caf))))))
(br 151
(br 86
(k 9 15 0xa78cd0a1a9e344f733c3dcb317e05b9a2286344dd3dc76976176618678b70f10d79a32e62d6619caa2a16638b08bb02dd4f2867bada047d6d59cbb5145842ce6196551430d4f394176619da7d82ecb6893166768c31ee0b728a52d7b0931862cc24cbb10a2ca469a2728524f131464862872872a92514a796e5b4c70bd9ca669fe18623a3fc122b292e2e46197623a25c529460932dcf70a794630cc707d9ee1ee3b4a79461da5d87683c98e6199e1460fa2ae618d12ec30c68a9618661ae6ab8bb146ad863ad215b30d4b22c5a42ec972742d261b0e0528b75cca197617649a7e6685285592e28c594ad8a791655cc30bda76025c69594ff344bb17e29e30cc70bb156157294c705d4a555cc35142aea28ab94b30ccf1492ae29e2d6bea8a584296b494f2c2c6825cb719e30d65334e53bc29e578b6976172604788b586484594e16742c9f156c399a2862a4779761762bcb74fc2e4618bb93f18742c3bc9f96922ccd06799a5a8519e21865daae18619e728b50b4845ab61629f8ad98633cef3345f472b120c33bcbb15ea58ab866a7e16208f14620d7710e53ccf14230cef13f2a42c69f93715e5b98e07b1666386494f2a414e31c2a4af53cdd058cb72bc2a45b9fe2e4d13dce3)
(br 66
(br 102
(k 8 13 0x31aaf85f916116a196d08f05917e23c2be45972bc85b54f1f4b70c099d5b450c598b7584a29da7581c64fd6d1d6b08538b09da1c668b3a1d616338c38cbb14f3ad6d1fc2da2daa49da29e15eb2949394b73fc2fc19e9f94e16922c29cc3a7e58858858aae4f8ce8bc84196e5382e6ab916b58b29a228a768648b7126276ad969675651f44fc5ed7313f55d6d2ec50c5082c4cf17e2f2639871432dc8b14f1f4eb0abb4256c729870ab916b4845aca5b44e9467782fc508b30f129ccf1ba1164fc30e39861d3f22c5194e31c156c394f2bc2bd6338c2e6594b6aae1c6a78b08d117b5acb2a7e2ca55d873bd0b)
(k 9 16 0xc685bada1525781f6c3adaa79d615218d2dd610af0c88e08a7b92c48fa54ada7b83b42956d16d2a4eb2fc32a152b696128a7b90b0b71ce16b3dcaf28a16e5294e3ac54cb4834a52d89524b09694745b5453ec2da16e509d6584a29da5d82bc5b9f62da7f84fc6e83e9ba5e88b5b45996e059ad653c71ada549ee3c411d1f4bb3bc11d5a42dc50d7534ab094511d1de0ef4759d05187b9668e96eb29f61ee286284af0bf0872bc16657aee0a32bc4596e1652a45b857a9e584f73ed6d3ac3021522fc4b8b75b4eb0eb0eb5d5453b4c91950579feba8f10579f60fb152718b717528a2e6b69da7f8768664b49574ed6d13f514ef2ec5840ab8d614f2bcfb15720cdd2dc2e450d4f2aec3857b4abb8c39ba7184fcef1ba5d850d632cd6d0bb19133abb9a111a15e294dd5140b95b53f0b928a59aca7b9a20b49ca3dd8d2ca5b42942da7d8b69ee6e87d9daa285ecdd16a1ba2dcf71c61ee778ca94f16a78a3a15724c1f65d96d39c719720689667b85b4d10f72c4a316a7a85e9452ca0bd3dd6d0f517a17a5caf204596e2bcc90c9126548a50a59530da648a52c41c65b857cb912a498a52f4fb1450c95b42242a4bf12a5e85f94a0671164fd6d0a9514a13b4eb33c28a2bce72c63fc58ca79d604754916d53cf73747f81a29f8b35b46e8b6a9e738c48b69633b4eb2a4374738768a29ce5988e94f15e7186e8b09da7587a8ff1d61ba3ad4f0e30a13fd3f624514ab8e70e753c3fc739451d615e39d4f694b484fce71eeb9ada5b860c3b5af0b95e453ca13ad5f16b11d29c6887196d53c2944b8fa27425c28c3994f294ed05b4b15e4eb3bc3744fcb942cc7))
(br 71
(br 176
(k 7 11 0x3fc30e28ccd176778f70a78b6ac6639ce16e739431ee42d4f0c317a5c8618ef3fc3fccd39415ec083bd1d15730cc707f15727e5b94313f2ae7797630e0ef156c3a7e66866a96718274af17e2dca51ca7d8c519a2da0af5b4c931a16e30eb699aa7824ccd0cd2dc1266693b294244c51721de3144a87d19a30a4e99261861c5b95f2866689d14a122628e73b4eb)
(k 9 20 0x7d19a778a316633c739690b33fc8587bada688548488950d2aca1522ed6d2d23e9a22da3bccd38c758728ff2161262ae2d2a59121caad9de08d2c41fe2dd873344e877943394649d66186882bcd13dc3dcc90ff3945b4eb3ec5249f8eb2b61deab9da07598658839cc72f413a4345e9867285e85e9da394cf01222c4eb30ce71da6283dcb48ff2c6be830c7f8b71f45eaca0c75951d0af17a1de1b47697631d6d3442cc628458b10c52a4eb0508ed31c3c4bd1527183fcbd0c3294e50b59ea0e524cc30e52dc24ceb0f50c53aced0f71ca2da7594a678b199513b5945945954b3fc7a863a3a0779eabe89f9fe18e8ea926886ac48474ef1f630c3fc55c294c73bc1ea778bd3dcd10fb1de7682cc58ca90a933cf70a4ada63863986738ad861b12728b687d0b532451ca197a1ee2925d9fe13f1f4638a39492c65e95e0b52cc679ea15e2ec31c5daae619c61620af9532a4c91ca7d83fc5b8b90af324528fa2924e98609d30cc5062a8658c0fa548c55b4152a48c556caf9da75aea0a91763e85d84e8e32dc509d61763acef0e514a42c738eb31c31cc507b9ea0e32d47a8a518a8e8b90a516d0c55d4285453b43b54f3accf13b1ea1768e8b5b2a32a675691691633fd7509f9de2c653ce50a91763bcf70e552c3d4c75945bc55c638b52ec38c7b8c72a56d3442da7f85d8638bb38cef0ed0a9594b69d6668ba1d658c3acaf16605a45a54b2da7598a2d4e71651fe1c642d6309d16a2ea52a8a17d2c4eb394c30599ce42c7785f47d13a2da152a49da758434b52da3b45e9c66387d8b78972960a558ca29e2618f705e9e28e838cc71461567b9ea18614a1a75d4c53b4589d66786387dade18ea5816e619ca3fc7792e2a40fa296869ca5787296a1de312514515a532a6754914514abc8a28ed1fe4743fcbd5d432abead27885a50d17a0a938d6d1452ccf734471))
(br 91
(br 176
(k 8 16 0x638294f71d66e85798a2d43fc154eb3242cc4fc7b8af0c72d4e30f733c32433c6497a314eb0af1d621a2d4c717b29e55c434c72c4274bf07d2e438cbd19e72b02499daba9630b6a9e5e8cf0c93dc30e7687b9f630cdd1a217229e758759ba30ce70c91ce30630cdd2bc5a8ab93f1d66383acbf0a53743747d0c32cc17b1f5491574ec5954f17d58cd10c32e4e525c1a229cf71f60d14ec7f8bb98642c4ecfb3947686e86196618662861ced50cbc8648b307730ca19f675ade2c60af38c7781229f98a5a4e70ab9866e8a54ec39cab9631f63dc688c69ba38d1d15b0ef4fcb19fe1ba1f63e84e98a5e4769d65d82445c8bf3ac538d10ed0112ca9d6a4b0e30e3fd3f2cc8f8a79f211f2fc53852475b4a599ca07730cdd19e19e8584583baf22f6a183bb0e4fc13a61c9f87cae66294324c28d1f3bccd)
(br 186
(k 7 12 0xb19c63fc7586185dada2da75a860ff5ac3fced56c9b8bd14a594302b5aee56c2f468ade5b4ff0638c33bc738e33d41427689d1812f4b796d3ad490c71d65dc39c75ad2a3839c31d1d3446785b4c70b52ece30b50bb55cb19da03eb9abe82ae8f8fb294ed33a7285e5630a1ac65b4c33ad45)
(k 9 15 0x13b0bd60430a6eb2a18a8e85a4d13dc1ba75b0e2d263a9e4fc3ad5f0e355d6d0b69d62da638152758b69eea79bab8863857cd298eb68314553ac5f4e50e5275490c717d2ae728769a20758c75c4b5a9e6ea8a0d119e7b867a8a2ee1ce3751d0ff514bb07a99e0b91c6c09852e29f84ba8a374c707c9de33c224ff33457cb28a4864aca7d8b298a7586386e8be9a22d5450868f7344718cf59425c2ccff0a292e374c32927281bab1a8a758e2d881de39d1d51c51ceb0cd50c9d87583bd6b1a53b53f5b4a284745d9ba14620c28c7327677866a162767382ed6d28a718b686ea8a61aae066afa768be9a20eb5ec3ad6f30c1de8e8c711d1ba7b8719fe17631cc307b89f9766e8cf0dd394af13f1ca27e778dd3356b0c306e986bb96d19aaba921a219aab82ece3157334728eb4ec0cf3bc2bce55ec33cf70ef1a539c344e30e561d3f073a3a38c72b260c55ecc38cd3acb7a920e517627e3dc8d344638cf1520fa5883e99227e394cd0c91522c4669d6a2acace89f863c61d3b6f4c693f58c63c37475b0ea78638c69d6af828cd10dd2ec61825d4f31d571571a233c56ce32d4072a76688af4fc344718e556c758ad8629d60eb58ccf53d650caa7e1fead85b56350c31c1125e8a918e30cdd0dd0fa50c274c53ac2f4589caa787f843457b2a5b54f19d2fa5b53b34569031c612f453cd11520f71952a47d374344344738ed2ec3bc4fce71ee6385d87a9ee6e85e8c71623142a4dd3ac3d0e705e9ee7185b4c51c6758638af0d2abe5b4eb374550f7057a7e7396a1762be5bceb18e4e8ca8bd30a2de0971765bcd14ec61c6a56f30c2c4eb5f4e552589)))
(k 9 16 0x3ac3ace55f4352be93a6543bd1d0c0afa6341bac2b2a18a3bd1d5a455c2fa67ad61d66184e98e375450c70dd3ad710c39d61a231c679eeb68395650cd0cf31cef0eb65c0ef3345f4c9172a2a8619a3e46e8cf42c614b298a16a2fa728dd0e5524344f718e5c42163bce559458cb89d638b621c619a1f4ef0bd0d117a3e9ee19a314ff1d6192394688dd19e19e858ab8c39d633c08d525772d22caa29ca779861ee394758bba861dea59f61de3fc1e56d3b418e6e84588595e3accf0b49e2514d113a1662f4344cf18e7b8594c306ea8a60430c9d2c45a4bd3947108e86ea8a5d8cf0c53d43d4c707c9de1de678729872967199a2ee5a4ff0c51da758bace8588d11c615e296be99e2ae54c6fc7fa9630c539ca19e5f8c518e19e718ca87b8c76148e9ba21a68a9eb486e85e8dd31c314eb1c52d63accf5c41ee9d85ad7d09d3bcf5017a549ee38cdd1de8e8b79fe2b6758ad8eb15b3443accf595491630cf3ac1b46780da1f4a9143634bd16b2ec3d4d1374f70a91de6387196ab6b121721873bcb194316f3ecc31fe0a294a4742aebb986778a49f642cd10ef07d98a2da50ced324eb0f70a93acb195717e166639c60f53dc1de7b94a2bc4dcc31c61862950b05e942314769d667aea0c29f63acc31ba3346787d8e314f3ad6d0274c93ac668c71da33c334b19fe62829cfb0cf3dc2da6e8cf0c9296579d6a186787299a157334e318e858344a50689da274c308e9a231cb116d2e43acc50cf2b63ac126759cb2ee2aeb4b0e286234e50c5274cd3bd61)))))
(br 161
(br 86
(k 9 18 0x578bb0ac9761a65c9c60394c32ec5a8538e516a66aae2ee57812e9faae39431aa78c599a698b393f28e579c66782ec63c53d771760d3375672bccf3ec3142ee2bc973443e4c310b10b4fc1769f9621a253c9f10b042ada6353f1625b89993e6d8a70db55ca38b75a41461165dada7c8718bb0bb2dd7709d1162da7c8c3a465dcc333430c0f26183caee4fcbb0cd28ccf01265d962668ab8b7a4615e3357730c276558af14b30cd105d8af4fcb48c395730cdb3c45acd395f13f15f29c24c334c32762666daae4489d93f0db53c9709714e0f561d4f48c5a5470cd15632625c55a760c92bc9d8f519a9185d84494e61aee14b5dc5dc2eced55c33428cf512e24d4f0a4a96176334a5aae6199e6985840af2e57d5a53b1771695f4cd17d19a17d5dcc3564ba8ac85f5571564ec5789716ebba8a0c333428a2debe8ac99a61aae679ca778728af19a15e2da7c8a5857946788a28a794528ce513b15726ca782a4ed27c688a70dd30cd30d10f929cbb36c2e4578bb0b90b72bcd10bb30c3d42ecc333c34c618cf39425c678f90b794e34461aee2de55c9f8679a61b627d870d330d6d09f19e2dc33cc36344fcbba8a669de8f89189f0689765b8db19233a678b585b9a234c648cd8ab936678cd9b6a285b4af53c1b6648e509734448c6d9a62ae6797212e1a46746d9225843ca1e2dead25857d2b209f34453cb714f1a25e83452313e3e4db1920af674c39bab681626884b96e375771b615e64a8a9d85d41525ea663365a54f36c53c3743795e2e4e30db2ec09353d3b24627e53cdb0b5a9e5b89f05c4a927cb534c2ec64d4f2de5accf3d4f7)
(br 91
(br 123
(k 9 16 0x33a5a44ed611d65c42de2de5ca763124e8d116232a57ac20952f4689223065ca9e2d67a8b096b58c3d5710579ca2fe4f8c1860d7153cbf9ce1ba33a68aeeacb1a0caad23ac55c4cd695645a4f56742de9d8ab9ea58d8905257b0e499d5ecaf326bb8c9a8e0db2e55730eb0afa161324584bd09d068ad25ad773d434c688f513f15e27e6d97139c1d62bcbd05e9ce688c96745c45c57727d590d105e9a2bb87aad6b1aea17734429e5ac25cbd344648b586957130ea79ba29e6795e07d2bc36cbd14f2766e93616329e5484ed4f0dd1365793f09f15e53d7f14f33cbd162266142b79871335dca7992758214d11520d125c8d0c4a9e112244d12f433a2a4dd2c4f513b0d33d46796a159306ba829e3e84b8af2f5b30855c436c5785e936c3ac25cada0a79d6648e507c9726d8b509727e12e1592c65b4972148d09b10a234b334434a5bc8d33c21429ceb2d60d14fc55c9f26c2142c4f533c1a27aade0d15641a25fc852de2c56b2bc5ad4f37545)
(k 9 17 0x55c33d0b04592e0c33e461d7719e48c4b94612e22d330aba9e5dd3f3bc33c3342d26191213abb89719e7783e4b498a1da29c8f88eabe274dd15f0ef55c8f986738718910e71cc1b67aac60733bc6d99a1b64389b4fcbb0fb04baee12e18f12eb781cd8712ebdaee10a2deb0a466682eeb59760cd1f4d14fcef0d138c47c5fce73746795e1691f2ab91f11d4fc668cf1c65a839c6798953c58559099ab22c25dd3f2de27eaf8738a799a29eca89f82bd3f67559276b488f8af1862e4668b0ab2b1b1a0afad255c55d614ec1ba2bce756462447d6158d7d0db03e9a22e467ab21de0fab1986ba858ca795725c7c846a7e1ce30c579ba1726d85799e0db47c7799aa29ca18613ec989f85c8af53ce303d4b514e172a78af9867c8a789f29e1ccbd1a21775b4275692a4f505e9a22d4af0275692a42d57730c2ea5497214e5d9122c628e398bba7e5985c87a85853b2e54f13b0a291a2bcb68cba3a0f5184578912f57711f58c5a44a96153cd10bb9a22e4c325ce70bd3ecd30ed17f2661592fab482bd69332b684b84bada23a548b690ac384789b176b18428971762a57557ce70b6ad258c5b5870e517a2b230cb69ba326136b19b6c682dac7af664c63d632de67857830e6d8dd5c4e75154f0b90429751f45851d3244742ea61c9115eb698a11d324628649864e8589ca29e3d4514c390a668bb8274c918a18666ac217761c3356d57d493bc39c5854905e9a66bc2ee4fabe372b98d28539762a4e73b42da538b69b15858715f18f33a39d5915f2c639d6d16d5253318d0f518d63d712d25b45b5891710cd63d611a539d4f4fceb))
(k 9 15 0x7687a94753cb78a7aee2ee618a73ac061ac65d4f11ba142718669453950b55c36c919770b7ac25643354f63c2ea0c53b4619a6bb8b69692d62966197761cf511d1d63354714716f3ac1da698699a228e48c6799a2f652c5b56f2ea61aeea487c8a79b651c66cd3986029cd31cabe986bb8628a788b2ee668629ea30ccf55cef05b5230ab16b2b261829ccd0a734d235dc30c6d9d6177334335231d6a39de2ee63c34463d6d48c3accf28ea795e24624659848cef27c09b5b47a8b795e5e84f9666e86889f2ec2bc53ceb3240c921c21cbd53c9185c92627cd30f51d65e8b31a21f25cade042afe5c8c90f51364ecbd23c2e49f05c9a2778cd98913e5785c87597a16d15ec4ad2a79b629e1622f411e5ea9e7a866d4f2bc1232341224d8952f4589ea246579a20ba9895b4be8d33d4b533cf709b1862eeb183355739451c54c3956f14f52ca70af2160be6189f1f2c383166699e14e4d94f1ba13e618619f2ab9b628e0e530c558619a61564baee19a7c842d572ee30ccf3bc2ee34d3b13b27c2cc54cb917a3e4db0bd15e17a698689766e8c93dd1f)))
(br 171
(br 91
(k 9 18 0x3d426d4514930ca78c99734fc2caa29ca29e7c86384fcbb0b08b1244d34ec29c33cb53d418ea79867187c98a2c66e97613f3146ea761c614e2c4bb3d45c84fc629764d831ce314f2c66d89b25c1cc2ed631264e814e3d4dd2ec1da7a8768b931ce32a44fc5dc1ccc52ec4d96a2ea2745a46e98e2d25a9861361ba25c5d986728224344972444ec9f84483592ebb9ea2ee618af94f0bb91e44853a7e5c87a8c31722f2a79f2699ce0cf33423cd30c338c0568a7594cd0bd19a1a6869729f8ce8cf0d32c65cca7a3ea282b6a28a2aee53d1f30c2ca699874ece513f0c54ec2c64b93618e474dd06392e5c9ce8583d436d730894ec36ca52ec2ed3313b24c3d42b47a98e7182757729e518688c70bb33c9b0bb0c92247c98611615b5cc9d9760e653ca31734fc29eb495b19d2b25c4b6a7e99818a518972757709d08f95a584c391217d4ed692ee08b2b4a530ccd09b17218e2fa5148f9865284b8be94a6682b54519a679ca77827ed99a219eae9330bbaea2eea48a49ba292678ca97706994e0d323cd10e32d56d4fcf50b59ba27e6d86d8dd51c13f2f4db4cc4fc5dcdd34d1d09f96d34499ac63664345acbb8e7644d7836c38d775b58716d69461c5e8c719233c142519ba1ba64cd34741ea718db594aea9e16b34a448b594f17326cdd0f61465286e8d33e429e508d333c3456306385acbb37468ae658c1a27a9a61ba71aeea28518bb13f112698699ce13f2466885e9127185c99216d0bf26c8eb3a1064750d0a31a6a79ba1ba1bac983459d4fc5bd2311d294db4ecf7)
(k 9 17 0x13f594c50519363345d8b9a7eb6851cb294f3d428d450a3334619520539eac58594a73343b49b1450cd5954f04f9125a4c334c34c34cc72ea13e2ee548c317227e334bf5b43342daa79a616d31cc333ce308b057c890933e40aeb5ab6458a330c1695acc30c336c678ce19e12e6da7e0528a13347698634426e57ccd16930c930793e48111233b322244bab62947caea1863e49d1334fcdb03786730c57cb58f214630ced27e679760bb3340ce6698613e2ee619c617609d5f4ce9755a44eca28c4ada27634652cc367430d7556c2d25b51d4fcdb3c422c53c1869b9455d49f99e51cc709314a1261775945dd752d20bb5dd7d2244eca28de97d11f5d577294c3061aca5f416b28d931c624c5dcc3514a799e7289d97713b08924c4f834664c4d9ea7699e28a28abb8af97752c9d9864789f89f14b28a619770c307aafa514515933b41226199a67a3e19a36c5dc334930bcad29d92e19a678c3314d33bc2da31ce31923444d816268a765d84fc919222140f25292331c48cb91893441eabe8625694744fd6513f13f47466d4f13f29e17a478c913e9d8f95b45d4be89dada5c9526d85b4e30dd0d148cbb23414e4cc5d9b6394294d1093324ef0779722a464c518bda8a1b6b6a9e2d4cf08e8bd0bb1e2588789129d899844ad22d2a799336c2669f93e27e0915b45fa7626c7a85a89d9364fa460db3d426d4523a6e84796528a11e5a99e699ee2c63449985b53336c6e8b98a298e8f8514c730c5d48f8639ca374d305f417d1e4bb514b798653c53ccd394cf03946999a678668970c0ad663a7e71853c688ad98638cf10a531c30ccf1870f912e4589d1874fc5b53333430c28c5d8be98e5282c461a8a594cd14533ce53bd0b))
(br 159
(k 9 14 0xdd1fe0eb6fd731feb98eb1a6c78c799a2eec986e8cd0bb31486afe1ca18a758cd5bc3fc434e307fa1a2ee718d3654314578f70e33fd6d19a5a8314eb1ce36c7185c9a62d43943ac93166374698db2163bccd61c2ec698ef0e50bb3bccd11f2766d85d87299a7f82ecff38c246778d31b638c5a95eb5847c9d11f2b4b68758d30699ce36d1f0db5b4bd1ba23e668334ef1ce30e34a335232c6758b53143947b8728718e72bcd319a24624666861cbd38c6986698a75a1aa7832a69861d4f0fa5dce32c65787b9c63bc36cf70f726c69b1a07d654bb19318d1de5d8ca9ee057a1aca8b9b3a72aca9d82e6498b31ce30e2bc5ecadaea71a1a11a39c39cf71872ea2bce308d3bd9d05d97a2be468a5634ff0bd2e424c2ecef0c515e858d31ba36ccd0b309167438cbb1de1c66385c89118e7387b96a34c34c738ef0ef2ecaf0595872ee314ef3356d3441772ec69a761de66833c698cd2246282f49d9225984f84faee649d605eb4a448910fa7185e83acc516a488d139c0892ac49ae614e24cbb0c558c344758970e731c634cd2cc1ca688b50bb324e33fced)
(br 157
(k 9 17 0x26e7d8ff0688e715f374719760d12ec6e9cabd85dcb785eca5394ef12336c18a619ce2461a2bb9c618653cc196f1c66e95e0e539c634344bb18a7f87f8e523e5783fced21666ac612e1da5ec3442ee53c9739439ced0b336d9347caf94734c2ee5ecc1aba2145ec2ba629fe5bd630af1633744dccd19c2deb18cd22c5bc5bd632be0a67793a1de1ded397f1a753c2bd770a31266696f16f315490cd234374524cd2c422c374fb4746d8674c90953746295e9b85e523186af8a78ed0af694afa8e16630cb19ced58c48bfb4a57cc68c48a394f694af98d6dcc99631852ca30c7795f5bc30ca7af6728af94734ceb0ce85b56f3eca79d60855dc5a58f2c629ebd9c61123ac3aca79a61727397a39426c528a714f2de448e513a2b448c759726d8ce95d17d17b6745756d5dc6341f45caba29eb6ad212a529a22d6312434d7aba51c6758f0af16d344538d58c4b2a156b7ababb86243e92aa787589f0d7ade578b7b1e53cfb374f7)
(k 9 16 0x186634778cd17a34a2f47796307d97ac998e30eb28c495f09363c0db33462b0eb28d28db2be314bd3ac2c6759ce1ce29e30c694af066aca77ade17a394578af8c6a9e34aba8ed2ded59d658d590718b78a53bcc70ef1c657808964d4f11d5dce734c1cea785cda5366578598ef474f70bd15e3bc39cca85e99d1f5a506795d1793bd931795bc6cc3bc9361c8b1a51ab1ceae95f53c39c694224e713e57cbd3b4eb51c33a2b62bd6f3bc3fc668614528cf5ec5ecdd2bce507d9ba1fe66ac62b66146d8619ba19e7786acfb1ca14a77aeed797730a5fc4dd8917726eca8d7a9e35ed386ea46b1877853cfb13a26eb1a3ac998e2ee4dc718394d10cf3ec344ed13738cff0dd39c31438c6e8cf1ce7dac647c3bd932ec51c1ba7da9e1868f8cd34c3246882bd7b2deac8ae96d58c35ebba9e0bb9c6648b34740b6b06a79f6674624c397b474dd3dc64cc487f94769414e7fb0e01f4852ccc91a5195624dd19534a6686e8c919a618c497b34aa786682cd7b324ed6bc6945bd370bbaba3b4b798331ebd8b797b306c38bb8c39fead8d2a8ece83b8448c390a189224d28c21123897a06956d15427cf711d2bc8511d2da224bd0af1ee1842bc26c851547d04d8aa4743e93a6484494a1ca1f42242747d374b13ec102ae8ae8ae9a51f44a9921955dc6194f0a257c32aae9024e84099a1870fb1161a97a274144ae8a396531eba8fa0ca1f4cd244c53ad49))))))))))))
(br 123
(br 156
(br 145
(br 125
(k 6 9 0x67cb396f2bc594d50e5172574ac95328667854ca919950c5b9ba609d6152189304eb15eb1813e13eae8b3aca609b615a122c684daba6a84f8af3753b)
(br 83
(k 8 13 0x2caa1a862bce31362dc63821ce30e352c639de34c50d570db17217a2bcab9aa37424c634aba862dc0892f5692d6779950ef574cd56435434c6a9460ef3343bcd56342a45c85c9aa32e5ead21ba354675690dd1a63358d56436c6a8334d3634bc87786697a34d6952c2e45e8dd19a2f22f2478d9ace69aae7a86686d0cd5a42ce5bd8d5843345e8c116c66ad21ba4d41f4669de36aba18214335466ac21b6b39221a616f574db28c5a4b38375355bd590cd0dd2fc4fcb79a61062fcd516f2ce61cbc9b608f2ce698dd1aac7aae9d83685b8a33045f85498e17a2dc468a9334ff0429352865e85e97617a5b823c574b73bc2dca909f11e2dc594bd50ccd0bd31c28616e4799a69834d5d2c4674dd0ef2ba2ba5b8ae952152284dd18e2ba69979304eb)
(br 69
(k 8 13 0xf534c668d50ab97a2dd8338d4318b34c7799a1573d4c59aab2834c77a76334334eb58459cc686a8bd5a4aba9619a3bc638ab9c62de6987195a13e142758e32f460cc597330a6aab2072a760b29a65e85e9aa7aaae157355610ff52c3d4c098b54d7913b28605baca2ca699560ab4ec2ac5b9ea26c579aaac8c599f54c54d8713b1eaabad626e4fcab826a5e95e0d53bcab85e9a65cab217634c374bf0b117e3bc5b9aa1a6394b94ec2f4374a91722ca639fe2ce11e9d8eb17318b4ecef3355d)
(k 9 15 0x26a59c28c5a5650ef5ccab9672e559036cbd1ca4d84d8d330428cdd069aae28cb94ec05c96e5e9ca18e34cb11ba1721a4a906b1832ae5dc8f0e511ec5834962608bb989284eb05f8bd4d43749b3fc2dc33c778e317619e5b9561461ea5d81de5e9ea558af3542bcc70abb0e3bccd0bd1d616e2cc2acc7172728e30ff0c4b3e578eb37466855c27d3b2dcd505b99a0b7335770c70bd16e668b4972ac855a7677aba3e826c2dc4f98b3bc9a943214eb2f42ba27d431524d48d14a1362865097a759823c4122608b918b2f4ac84fc9b051ade2ae4d98217a5f85e96f2ae234b93ac2b424427d592ca122ba8a92f4f534c0da7586997a6385c83e9591a655cbd38c0bf90a4d8a13ac9d89d0ac95e568f50b7026c509d61d6ac8d2cd8428ef1523d410abf98b50d6514a5e82f4d315215d2a42862aca92f56504e9524f9892e4db0bd07795e1725eab22ee50c698518b92dc34cab8ef2b22caa192217762cab877957172bc8aba864da7618531aa585eaae0b22f4ab86a4bd1b5652b27a9aa0479d6ac84d85909f57461cc882e5676045a58b1695d4bd163167564b334c0d318eacade09b565730b75dc34c5649b5ac2ba2a88f58416962c8f1595fd4b3bc66459ccbaae5482d2baaee13e5dd571832e617534d6f2ce31a704d89695fc2ea6357f2de758bfaae0ed93e7184d96e17626caf18d2cd7759409b0daabafe33ebb8b28cead25e85b8c115e2cd991691995fd755654333525))))
(br 146
(br 102
(k 9 14 0x2ee9d8eb0ff32c38c9f15d2ac53c759e612629c5cccb1062acb705cceb10661cb715d2ac7993615d5bcb396b0bc96536c63cb70c15ac62ccf55c0eb5bd8b0c155cb3ab22b25a4c79672d6a78b498d53cc11662c68382e55716e7586d8be2d22ceac84d8434ad23c588a955c63d4f33c2ea674bd2ba18d53cb19521262d2b58b71524885b98b2c6758c08b4b1e31a434aead6595574fdb30aca762764f8b78b1a7e276a796e2ae564a7b1e2d2b5b2e6985aca79592e631e418b594f24ccf05a58b55cb095d060aae5cd650cf5ac2feab850ae6ac862d6b2d2a79b62d62d62d655cd362c57573060aae574b9af21a63ad6f4ec0891823acb75cc20ccf5dcef03ad9558c1a958d775d45dd570b58a7b365dc5dcd0aae0a94ecb59773d58d1d521a5dc2a55730eca84357727633654b3a13b6741feceaee5ead21955a436c6bcb33fc3fc2447f87f952758759b61574ec62dc15a59d2d62fe2c69f85996e2d27f87faee2ee2eec68912ae67860d3f0b75dc7f97f3adb30c6ad624c3167596336c66cff30565055ccf6545cceb1955a4665751753042caccaee1573ac11a758f35dc5d4bb9822ee3ac4899e21a33616ebb98b177234bd5a59d56543)
(br 106
(k 8 14 0x17765436c79b1eb496718f5acb08625b3306ae8678469824dc3bd8f1692742babbb4aac82f46396e2eea1ac629e29e5b84b9a505e9ce36d4f5a416939c914fc2f44a99e10d63c4f5593041a55642f4a32dc694aca86bb85e8c499e21a2f426cab5dc286609b6b197229e5dc18231ab495e5654309727e304d309727e2742e4c12dc2ae698af38c538ab08f2ec578bf5ac55cb28b5ac27783bc2d669b4ab09890d35a58f0bd30a31a2d65dda55840b25e9855a4b70c156491077b1661cc78c69825e428631ac5ad21595a4c3aba0d3304c7ad6a7834ac598f5a45acc7ac22d6b29830d2a1a5757318916eb1a7e1875ac5b9435dc9b4ec1deb293d1796b40db2d663c9518f3065ad855a41b350c8d5958d0614d2ad2143625652445084e9120559de4885a49150c6d2f417a34a4f56908f614910972842748908d1692758d2dcf5)
(k 9 16 0xa91a633c55cb29691772a4ac9894f439c254db2741b66986d95213f36d4309133cad2e458cb58548b787794f2a45f85bca79525b9d616f1c6286ba90a2a4ff1566583fd7729e07b2dc4d98e738778738af0b597648a8612250ca30a926a16e12a9a8c62ee296c48b76cc13628426c97196bb8a784dafe73a8629e26aa596324c12ea78a118926ab195728629e50ccdaee519d66782cea7b1e33c2d24498f316a59672d62d2595570c597533c5bac653c911527a8c78a7862c9116f2242f2c79726790a15763ca93ac244244f91612ae62d3f18915231616b23cb0922d295d0ce9ea4ead217219d5bcc795715ceb4ecd30409661692ccb912e1ea3d8694f50d32e4ab9122941de15750c9b175224c08d216e17f0a766ceb224b2ab216711e2c6678aea9e6984fd652aea1858d4130e5b9723125290a0851a42b27a841c691ce448a54d428c2ec4b9650a12d6519ea112579de2ca4d452841ca11a462cb187a942c4839d7f27e55cc3a864d8da1a60de25c698d261cc084ecb4a7e7fac62e4509d63485746953c2cad999d6042e58717458cab1432ae7a84b8ab294a936cbd07798e15e678408a7962658c793b29e2d2589a604d95a658589a64e86794214f33c6d94a78826a638b904eab2598aca8673850ce732c7787f8478ff2944d4a19ce2ee3bc62ca594f18f14b5dd632b29a8498ef5cc17232c2f5595dc5dcff50ccf3ac1430bd55c9116b2ae4da7658c21c5ca9e16519b2ca5648d33c3366797a0ae9612b29dade31e4ed5727c2764696e166739d66987385687397a27d5914358c16c3bc50c9b1b427d571469d858d7f29e59c9a9810bd26a26d591432a4ff0a10a91123484785cd5d2c6604b29661de508c198f2ca27a3493627a2f5592145942d286b024a9d609d34c53ca914313a4f8ae84e9a67382a5432bab297229e17d53d9b15727ca536cc1)))
(br 131
(k 8 14 0x5e8bf54ceb18e1ea678b3879aae1e6a18a1a7636631665d8f54c13b595732de5b99a0b29b61b6ab9720db3e463c6d8b72a4cd07d32c17ab78db3ac6987799aa98b2a8606d97a758a199ab089d817ac4b1e6d8f30bf32c36cd355d7904d8cd05bacaa28bd0b917a9d9b62ca5a4a29612a66e8334b2a8a1b6ab85996f2ae7a9a6c394e0d30592dcb931a14333c33d631532ca2862dd6336c3d467859ccf17563d6334cbd069a8a30ac494337541066877aa62b25b9d60e69eaac855823cf52f466aa63cc5b9a61352fc26a564f32bc2ee9a94327c66427d7718f58cb7375330678db26c9d84fc5fa7628456427c60a762a42dcac942579ba1ba15e58c58cdb1969d97a2b234c31658cb39a628a4ecef3126d9721a62dc34c890fa136508508d296e6e82763497a548508d31332dc6584f9b66083ccd31b65c9d60b99d65b8798db19e6989d8b996e36cef3355d)
(br 154
(k 7 9 0x18236c2865e9fe1822a63056f0c155ceb0759a60e72a6489b60eb4ec5b9612f2c08bc96126cdb30412a758db3025e4be9d62ee63caf304cf53c15e4e8c10b11572758114f2ae528528a905496e28d4f09d946368c0982be9ba07d0d9a9e458a72f453c6e94a2b559)
(br 161
(k 8 13 0x16b0ab85c9cea786cd773ac5dca79fe1823ad3b2a61aac186d99a2dd4f1413fcb5ac2c682bcd50cf1d615753c1933aad99ceb19723fd691831575dc55d692d65cc4ecb9ac666b2a0b916953c34d776342d2c197f2e6ca96b5640e72b2ca99d29c58cfb0ceaee58d3330eba87c867aee2ee5e8e73122d229ebb9521fe1b617a60a9e0912f4a91ca3742f4b969438c374af17614e14e6698239c61cb78624a315ea79b62de2762c473a9e69815e73a9e67b762b25983fd4f0c14ec9996b58d7d)
(br 105
(k 8 14 0x31e1b619ec78679ceb18ac8e74fc58c9f8c155c574999595dc18233d892ee36cd9b125dcacb1a2f25dd952fa31a19e6d97a17d19e6d9532eec0830a4197d6cc6d844b0e73a9e2d65a4a78a7826cf32a6c5aae0cb634a7a822ae54c5b85baee09353cabb1e2fc4fa662de4fc5dd8f29e5399a19a37453c5c9535dc2f4574ac9672e53f15d19a2ee5c87dac211ea99820d29aa2d6c6ac21a5354b08bd6142c6c2ab25f434aa78fb2fa609221ba5bc5bca996114f574c128c2ceae96f2ee60432ad2ac22ee6bd790a798219a6eafaaba760b737458831e5c9e611623c53aae32c116ab86cd5729ca796e668c28a0af21b6a78a7a665e8ab85f8bc97763d331533ec316be93f0b709f5f57709dafa2dc6dadeae866d7d09331e79867aee17aa98498bd1892c53b0a336c6247c88d2dd4f304eb)
(k 9 13 0x1774fcb989d8738ff0eb4ed3f57457431aaea76b589d862d3b5f4c083ace51aaca81c63eaba29c99aeeab82f4be995302b58ab8bd157305791573025dc3cc614dd1b63558f0d9972172489ce0b9355955a433c18e3c9ba14a7289798230a2bc5dc57b2a6aac22761ba1726a9ceaea9e1631ce54cab99619655ca78538cb54ceb0f31ce638a797716632c13b2accd17ab18c738c29eb48a7afa07d5f4cd0458c13342c4cb57429ebeb026e8b79775cc6593b1592766e8c1051a766a89d9772f266aba2765656b0b498231c374e319a27663cd515d61c366639cea78719331d6565572dd970a31fe14aab8bc872aba7586e8529ca0c72ae728d519e5c86bd5d0eb19ebc90aa7829c5e53355cb596913b13b2e55d3041574eca515e03eaba6e9fe2ea282b18bc9415bcb48658b913b3055d0b19775e457467b1616e99872b2aab9d60eb0a99d64985f9e61425199e39477cc38c10758f35f5cd2ba614dd07398e0dd31cb717e71a9e548b48528ca9d6bc899aee58c55d6b1630d55dc6589f9632ee9d8be93b2eeababa0c7afa6d8d98c131ab59770db1aa17d1b6ab9822d6b1af2181694b19c10b1b6663d855a45f41b6d99722fa36d3b13b3666a8638b90b9354e75754f26d89)))))))
(br 153
(br 131
(k 9 19 0xac85f8c7196a28548c78bf27e23c9b33418e33431cd5514514668ac88d355495dc1ea2924fccd13f02a57723d4926d8f34cab08f03ad352cc9f052a6a5f83ad8f0eb2fca902ae398c794e669d61d6498cb3bc2da6695607585eb0e17ad39de59c9309318b1567a8cd1d6c79a6a98304eb0a193e66810a6697a214548c9182b69351ba19217a668f67597e04f9522fe27c609927595e0b9344579460cd15e1ba3549b2fccb1a606e94a1aa5c97e1363165c826cbd3d4d31661ba5785cccb0c797a62c589a6759260cd2ba4d83349b06099a549ba13611e0cd76d770bd2d24db1e69956a38ae84d8374bf5245fccb5143046384fcd32e432c2b4d326d310d129456411a50cd55141aaa2aba5785b4af09f1025f85596d11e27c524bd97e4d85f94919628e579521025244fa860bf26c479770bf09b23d8f34ccd0578dd1a632ca916a1ba54c2c56d2ba1a632c8d14327cc10bf09b27ca199a759e60cd5245fd770c7aee28a12632ceb2ee2da32cb99773341d6e186e95657a8eb486681aa5782d5a519a4da8a5dd4914558d6b0758648cd4fd830668579aaa2ad61833ac33ab69793342acaf1a562d470a097e4fd6317314509f5cd7f5dd5d0ef0a28cd7458f0cd1631366aa7e1361d69f98b17b63c354c787593eb98c78d55adbf0d30559aa5783ad7327d77564b7)
(br 146
(br 174
(k 8 13 0x4753f36c12e6d9d61473accb0eb34c68855ce30bba8e7589f8eb36cb908e94f13f29e4d9aa196354579ce14232ceb09b18b3acd308b13e5c86657716616e55c172b488739d4f0468b739cff344b50ff0d3196588344ff2d42e265a9e2e655c659367885983bcc5a8e1ceb3873aee5796306d95e17273a9e0b339c6584f8b328ec59ce5acd31732dc28ebf89f09b2e659c684a14fc52caf10d2ce284d4a9e6da3a053d191425b4c713f29e699ce1661192841bc9b474136508f61427385b5571815fcb993e6d85cca79ce5b9d611e2e63365eada34473866cdb4d4ff3043065ecbfa8e3fc60c9f9472dcbb85fceb2962da9f8d095e5a46943cc7195ebbb3a0bbb3aa38bba9e658778a58b6a8e75a8e5fc7983cd7f66c58d6b1972d63bd374fc29ecd8a7a96d0860dbb2d627e59ad20ab464bd8b75dd810b597f17f60cbba7eb98684bf9773022febca8e5ac19b23c5fc9f3acb48b599b4fcdb55ccd)
(k 9 17 0xa78f103fc434eb305712d658c3ad576044fc3ac738b930430418b3acb555d470e70eb32c69834ce70e736c36d0d30434c718db2a54f32653cb88a799b53cdb63cc196b1575dc53d6728615736c6aac660b1a0ff05eaae5c54760417155d470c108d6054f68453c51cc79632d6c0834d8131e36d574fc55d77334182334db0bbaae1994fcc29774747f8ab97733547066aaea18c08659ce3fc4fcf30c10872b421ca936c59ca553c29e6d8a19feb19e2b686686085acbb95227e36ccd0db30419a3054732a2fe1b6c7b3618ebb9d6b6aae17750d63296ba8598509d611926a7387391d1192b4db09f3bc27c8e9a6608609720d361434ceb0a38ef33e63cab9b632c2965ccc5a8e699820c10c12e4e73443447386897a30418257996bbaea1812e2a398f0bd122142b8850b0275811e6d8ff16e2ae4f8ef5d4344c0b7a5b4c10d397a67426c2e5435d45baee66ab20db66c34c5b4e716ec78ce8b75ac1ce718cd5dc0b75dcb5ac60a936cf516b1575dccd0ff079aee27ccd0ff3042bd67565430b3996043aae694c09b63d59b0c59a62bc19a698c3826d9b30461c970ad0f52a45e9a6478c989759cdb63c12e5e8cd14332c63cc09e6bb816e5e9d631c71812e5e8f52a4a19b67f83d5930b5162162699e217a3c5810ad0d33c42d4970af64d8f0970db3c42f5813041a65a8d508d2da6884b97ad29cea786a8cb08d0c104ba9ec7853cb96cc53ceb34c50caf39c0a79725a9ce34a658ac98f2bc6046599a7984644b8669a62bd8f08ca3a31a0ef63d7d53c63d59304db52d69))
(br 171
(br 142
(k 9 15 0x6959d3026682a419ad99a6c68b730436c19a2e460a7e2fcd30d31891a6609470d317e32ce72a4778ce97130e5ccb75d40d36cd7534a1a65a8f15e46042f4b71aa2322fa316c09a6608604569de2ea2f4d30b8aea5b86a8c12323bc2f4b7634cd0529de17a609e2ac852c604ad34c36cdd1b6739de5fce7312a79960eb2dc6e9a617a32ca30db0d334a6e9e618b5d45d4c90d32d4ad2a452cd50db07395265831cd53bc2c45e8ad34cf1077a8e36c5e451c658ba1de36d752dc62c34d8f34a5e4f30699e613e34cdb16e4647795a1b61961ecb71a66a99a17d65c4c5890d311e59cc098d46446439ca996b34c5b84d86dafa17f634eb08f3358f18d19a2b487192e084c4a921a26266aea13e0d36cc152669d65dc33434dc9296c5b1e0e716ec5b76ce982b486242f5a12a419254b320d31b639c2fea395332c2dd890db28c7986d864aea2d4ad2a5690e70d30b734a6e86e9962ea6d9522ea2d4c9604724b48b48e7332c9866d530cdb1ec68a98f32d4704e76041b6308a9b02ba9821ce1ce2f4cb0569522f46089b36c152988c6982699e2b686d8669a60bf0bf324eb17333439c892dc5184485b85f97a152649d66585b8698d221a5dce689fada5e571179254d50c4b9a1ce3546d92a31a624d0ada04392a2f4d317ec58268758e75b43ac950d32dc1362696d36c8f16d59c35454cb59a636c5f4699732dd0d3055d)
(k 9 16 0x17d5a4f302558d39c15ac69e617d305592ea0a11262344f8a796e60aba15214260879aceb6831a5496d39ca98be96d305632e41ce568739967a86985a9921ce394dd0728b1142739962ba37450823c604a108d564bcaba37411e548a113eb69ce608548192c0aba37415d23d9d2f22856d3055305a99214216a2a55d064b024a89f0da234c10c58c5ada294a9374f33ac32c29ebb8479622fa5d4f90d363c3d96e24c17f3ac71aee4f85f8cb5ac1a6ae8499960ae93e758bf88732d7554ccd0a906046a96a0a516d63c2957d5a4c10499822dd5d3cc5b414a60ad2574db53c38c32cdd052d75354b50d516e374c10b739450cb68b71a66da6205b9ba17e6585b97a548798bf9965a8658db39434c5b4bba9e538c717e32cf30c094b34c6395327c5b5470a112664cc08ba96d214b7069aa65f45b9475742da4f8a50852dc574a136cc13ac0bf5c4cd85baee16ec7aea1a52dcbbaba29e17753d5d0d78eb575792ea6986a85b96b31e26d970439aa27cbb85dd8f54c27cdb18f2dcd301f2a7afa7997728ea1ad209b36c5f827ca918e26cf30b10f327cb58c7aa66987989f5dc2fccb09f09f6fc214baaee5b851cbbad22d29883cd694fc2ee4d8b72d229cc13556d3350d))
(br 121
(k 9 19 0x50c4699a1421525684397f2ce5e4c136c574304b4860aba388cd0ac95d335a53742ba4d866a866a8a98a98f119a2bc9fada0f91aa668eb5a459d450608f15b40d5182b4b26578354f115ec4a9e08cace5788cad2a588e8d519a0db30466942acb1e14f2d45c8dd0dd28e52cac86ea9e21a34ceb0d327cc10574952d2a796b2b259cad171374136869722ce4f9826d86098e08c8a959c2fe6e94b434c105495a6395e1620a79ba8695e6485b8a79a60bf26d7b0a908f2dcaf14f5b4cd04d442aa6b693f28e52cac8bc8bc92a4dd5d14f2da26aac95a608f136c1d66099229e29eb695916e574dd0ae8c11535d4a914f26ccd28581050cc13ac18257a8a18e2bc50cdd53c214568564ad095574c111a5c8312548c996d1932a4c153c18b5dd590c159d450b911aa584dc255671a6608d55751d39c1a23e46ea8a1921526e9d6a48102bbab219ab39530a291a2a42927c8c715d2a5770a2abacf85599f2ce52c232bb9672d6d7a8e578a28cfaa63065ecba857ad62ea75a8e5f833455a8e12ea294917717750c294409352354b0a9085514324eb0a916e6691e2a647434aa38b751451d310b73acbf5fc4645a478b120c9aba609423269882b5815e46256708f08f52c60579262bf94353ccb)
(k 9 17 0x10d1691ca4d446472b3e479563ae10e2f277aa6077aa64b94b69c1524342bce52ad771632dd7f0a92da7389a8d31ceb382ac5f8478bf2ba5b857af64d57f0b69565c4d289b67c5fcbd8a92a6574429dea38c0850aba17a63c09b6045158f23c2fe2858131e9f837ae66d84d84d8bf2da34d813751d08c9662e65b8b682159d31e4da325b4db0bd2dc8f05387711e9f8bd34c2a6b68d32fc36cef33428eb69893fc4742ba6e8ef3022ce6da8a1692da8e88eaba2325a4ae8ef335472bc1560e56bd452bc57423a3e4395772ad455fc0f92ac50aee2cd4906e8598bf2ad7f1dea98a28cfaa6b38ae84294a15634c5b4bf1af1a6bb99a2ba3345995e0ab5fc36c6e95e3bc374bf16d1deb98b988f17e608d34740dd2bc2a48f2ac3bd731a67aa8e65ad62621224b8c11770c7b165cd3f2dc2ac36d3f0b1b1e5bb2e14726c2b29f9632dcaeaf61475a4ae9de1a551c5cd5d2a6b68674d30af5ccc789f89fb1e5b83353f2ba77ad629e356aeb1231228a5b86954f16eb6851cc713e296c48db0a3b2631e2f49719a32cb71471472d478adab486356d078a8e28e66ad254cef050ad660cbb85e8ef0ef51c5dca396ed584b86d8ef2f22f56932d5d5fc5b45a451d3f0d352c63d535d42eebf8c78ae8a399abf93f5a43340bd25d6963d4f2dc54c51d1d1730b74755d0cd58d6b434d515916915e514668baab2bb85658353c3d45fd632b215e3d5670ad196a79b629e3d4674728c15654702e4ac95a2dd3f056aee2b2609472bc0bb982c6ab2326b48be9695142fab4952a79ce19652c336bf8ff3165dc3542a43265798216e17a5999ace8bb8ca9fe5b45dccd5cc6bc2bd7f32d475a416ec6a9e2e636d634345dc15e58ccd2b26d8524b999a2bcb70cd1967a8ff5ad43)))))
(br 162
(br 140
(br 121
(k 9 14 0x1b46749d3ac3622d26049d1c42825988b0f2ae8e2ce8a50b70812cc578ae97e17e5290a0eb2142148b14a2ba22caf14e648698af06d29c26c47d4f27429e6584e9924595a6e83e49d15a1f24297215d18e7184743509a5b4cb0711726782ea8e8bc90a7c96d2ba698ad2d45a4b6826c649ba3e43fc3fcdd2cc5c8ce8cc9ba5290a1b12da388b296d214910a55d42cc519a11ba19e2cc244a55bc5a4b28bfa8e12223e3698b5bc2e56725c32c6e8b399e5e45996952cad3445745a5a509b594b68b3b021362b4638569b6bc8bc94631609b55d1f0a1afa60cc7a9e0b95756711f2ce18b55d4f61c234574bf15d26c56af21b65747cad6378498b68ad14b10a4a91f0b9574d315e1a631ccb2d415a2748e9a631c254bc9d62cc574a188e8af23e1d62bd43254214559666e94e2ca1ba2b49f0b313e2dc8d19618715a2356513e498428b395a1964697d19d47ca50b496516763c25d7d2b4b6826aba2ccb916d1ba16612a8f8855749b344c1)
(br 161
(k 8 14 0x1ca6785acbb374274d309f0dd3fc679921ca344344dd36c3243447289d1923e825c429a2468c184fab21493e56b0ba8853ac344d35dccd09d1770611926756521413e668a7174274214d11c4dd2dc5bc2244e8e51625383888553c68819abb96e3fc6796a33a1c6668e519d3448d0469a216e668b113a6e9962d616614eb58af2ca3fc8b2dc19a2bcb734410a6893e6e8cd8dd0b51bab58cd1a26782cd6519b33c2bc52ccf0cf3357716b24ce516907285b9a2b48539bab29a10d0b4e60c9f27e2965a44fca7872ad666b366d82bcd10cf1a60da62c439a24b8374a72ece72b43946d8e70d117933cce91a14b1c3594db1621a24f8bc8bcaea3242bc7133c2bc5c9ce568758739a64e83065b8ff29c6756b03a8f91592143d95336c469a26680e22159d0ce91ab48af16b136b2824c5792abe9a22fa5954f374c1)
(k 9 17 0x1463341fe598af3745945785399a7286e88515e6882551d2ca31ea78b28af34428ca98b4a3a346b29f66d89f88e9262deb29a62f217934433468aeeb187786887797f3359d1b737abcaa61b60d15dc66aa614a39d6347c504504cd0ff2a6bc82dceb1fe33c2b4e52d433c2b4a990e68ade1f217f0cd51d9d5a4608bf99ed18bf90abc850a9e14238c5e4a32f658d770f934c58c335530c128469ade07c90abf94f06890abb851ade1ca5a460ac61826991e0ab1af5e56f1735dc69966b599614f04eaa6bc9d629439c54d793e4b587c852af2a3851cce90e1722c4e716b5d5770a994a284cf066afa1721225a8dd192c085c8c9574bc84e8529ca2e614e6999a3459d1810e61ca3086e8b11e434c7196a33a488e22d638cc78eb0d108eb3a594c5ad66e8374ceb022d6bc8ceaca7c86884389b375470c39c620c3457315d173674a319d34c19a7c8d131e19abc8d79a53ba3755d6c5772141c6bb8a72f21f238c334e55ac334d15d4b706584f9a6bb89f8dd51c68c6985d8fa1a652c5d8cd2d428cd133c2ece72b40bb93eae834d5d2dc0952855d2ce6785cc69aba173575811767387385b8e7575871bc1ca2ee63c62d533ac528debc833d4f5ac28c2e4e70e763c604ba96d0cd5e5530e55aca70a516e33c374931ce6882f262d531421a6c785b42dd5d284cf3acb530557)))
(br 142
(br 119
(k 8 12 0x2e6214bb2a65d99e3ac4b89d4bc55cad0ab9732ee4295d2d665833d2f17712e162679967886786d97941c2dc5d8a31a6ab853c8532c55cad2e40a55dd73024d5722cb594f2ee65827c5b8e361c2dc458855e438c5cc8b5aca7a5e0a133a33a284b5916b98d341c12ebc85dd5720e53832ca153cad33428eb998f2a62ba56434d572ea19638c694a35ad770b9a5e29e4bccb19d5d44ed6b5a42d6b98b716b17f574ab0a716b2ac9313b38c2baab88f0b111eb59a69f85584f84894e2e40e62142755d1f450956b98bc8b994265815ed2ae65ac2f2a9aba498a084994e574d341cd5)
(k 9 15 0x1961967883cc5699e66833d732d260c19ebc9e61e6b58ab9072fe5ad6335419ab59571e61aab18b33741572ec659ba06596b2141e41e56b2ecdd09794e15e29d6b28266b3a4682ae6493d1572e48519a0b894a2d66486121466855cc96c4dd0a798e2ba6d8b31f26080a131c4d1911b618ea48fab18b48b493e7185748919e5a4e6ae62922e6b89ba6a81b6539410eb3243621843e47d5ac7d9ba428ac96935460b3a1572ea6486749b112116598a7334738e30c918e0fb13f5ad9d2ec674ab8508b31f66bd6b19214e3ecad21453ca08b3334dd05a4891ba2ba8393f5cc5745749531620ebc8679f6b18bf8af15d27ce33557b0eb06ea7e5bcb30b592a39c658b594137475825c66af26d8a096b2cc47c9d96b3ed6309f9b63246687d866ad66e8609573ac2bc488fb0b1a0e2ba9f9b61264f82bd0722cd55cc32c58d6b0b192e2ee5ad5d354e365cb71992e212a1f64aa7612a29247a7e6a85396e3e42543ecc1374594b303ecdb304214dd16656ad62ee5accb0f90b56bcba8182b5ade292a7b165e48f81828f860ade53866af25059d3cc18f2ba6085c44aa9e6a8ad23c3742dcd509f197254c115ac58a793f2ee8f87c8ad5e423e1aa47a7e2ba608c599e11f304950953e4b50b11921aa9f89f8b59aa2f85c9f231653c589ba172679161821d6374608479f2ce94f2de2dc588cd3e4524ae895354334dd0b519a75831e2dc9523cc162c68427d7727e8f82e4c09f2bc94eab85b8d50d52e4568316b7aca1265bd5328e16f19a79aae5a85a86bd492e6116c5a7e16e24cbf1495bd6b0c10c12e46a84592a2d55d05c8912f26a8b550437e61cc78c79262dcbf0694ae9793cd5731e8f82ac36d8b5ac5acb74fc47d7716b18b2f647cf32a636c1ccab5bca741cd3))
(br 131
(br 104
(k 8 16 0xb70a32940c23c45ed6d166428b49722fc5b9e617e2dc930f316e6984f97616d294cb1666091a18b2dc2dc63ada6e831eb29de2345b84696a13e1a62ec8d304b1828c9a8b71de428972947895a16d3bc5b8f11662d40c45a8428db184b91f4166788518b73742346d0d32d4f5077ae62861ba574b72c6518b18b58cf50cbb09f2ccaf02dcd51cd36a60863cbb14a3d59d0c12cc8d05991a0b658c3896e11a1c4ef1a62ea565352b42bc428c10d30c1214304bb05a8cf214b59663163891a0daba850cb58b72ec6d9aa16e744595911915cc2dd631871a6b389dad22ccad5b4910a504096b09758c58d432dcbb0a52cc23425cbf1772cc4f85ac7317b4ec1ac4ec8b0e6c596e79812229c4baca1434ec9f2dcdb08306308127c29cdb2ec5dc468b29b62c45dc6d93ea185c8a754c1162957332cef0598a715a3a8598ad2043e43ccd998f08f58d650a71222356b11f5dcb7062c8b3ccb134ccd)
(br 90
(k 8 18 0x5dc853d416b1c4af286599e23025688534c50c698ad23434d6d3d4cf09f9f24d85bcf52dc2ac4987990a0ba2b4cf2ba5c834c5b9ea5d86997e0214ae9264a9a660817c16b3d4d35dc5799e2dc4d98e0b32bc2e4d316e26ccb0408b70813cc5886784d91e559a66685b8204f313e1025b99a162698c704998e27c27d5d304eb15309f0af22cf30bb24c27c13ebcada22c9b13b0cb2bcb70bb1362bc5b826cbb5ad43024d8b22c4d85c8cd0ab28e4d89d3e43355d34cd5)
(br 160
(k 6 9 0x136679de5882844e9ba5b82744d9ba6984284e87d5d4b934c469222ed6d07d091234b90a39de5784b96526c2765dcb7aca0bb5cd6b2dc34c15e4897116226d6d58c5fcb996d574d5)
(br 83
(k 8 13 0x2e62e64f8334770cd5eceb18e1262ac5b855aee6984e82e485334508669532941a650ccd2b4db5dc9d8db1e62dc5dcd30d31e26dcb7aa62ee1e2ab93633213a7cad26a84284e9b650c9f13b3ac1365b9b61b66983acef1a6a999a162334f11591c30ab5ccef06d99a69879936176335431b92b23993b2b25dd731775a44d96e6a82dc2dca109b34ca190a07d2245099a6eb2a063cd33cc6a86a8bb36c34c9d99aab84284d9ba30416edc8f33540c65b8b31b66686d82e56f31e7997334d650559a63746a8699b619a126698669b67786ea6aa9b0e0b70c3a86286b99b62ac5999a1762b4a189d07996e50c85374374c10ad0b72ee2accd0b72c41b69f936136609a61ea0c65b8d305f9e64d82ec9150c26c5b86da861b62acd33343ccaf3556b05b84d9826e8af07b2a62a636c9f11a1a6558b996e66854c5b8ab3342fe429b65c8308509821de2dc36cd33345789b3555d)
(k 9 14 0x17e136508b195e6e858caf09513625c579721364e9aa0eb2d6136bbb461363164a9e613ea984dac62c65783acb71a616e77ae61de3544e8cb88fb4a4a96d2e4c105b90a1421424d9aa1363541b6b19732dc9d1632e42bcf10ab13e234b1827c55972a98429661aa4d99a0a9956678779960bb2dc294931360b7214234cd2ac2dc5d963286579ba1732dc5ccbb0af24c1764a8c70af3bca995626cd5058cd52e65b86a8cd2ac2846a976143334ad36c1567886d86d93666966b58fa13b3341a6a396e2e413a5b8b315e2e4f30dd173334cf0cd54c2dc66cd30d33cc4d95335433c2cc7789b16e0ad3cc678ab0b126cd3334558b71762bc62d6d5cca18f30b715a19e17e3d58b334d30f32864d9aa16e14a498669e62e6579530cf50c50c9b0679ea26cd33756b0cf1e216650c50ceb0f326c1024bc852dc13eb98b996b2dc679de6683cc678ab334d30c695d0b1046aba5b8cf1566690a5c80e65b8409a6668588ef3c4ad0790798d31e4ad0cd1360f2a486d2c42aca11711b115d5a4cd1b12142dc612e4d55e48b)))))
(br 161
(k 9 15 0x5b8cd5dcd30d30bea92668335772d2728658729493342b4af3741762ea669b65dc4b8bbb42374d50d527e136224d30c92cc325692d5950cd0cb0db92e6a8cd0c119a69aee05b99a728bb9a636d695e45dcb196961c039982578cd0af28c3343fc8b1ca2bccb37412a5b8f335409b394cb39c172538ad0a3304578b736c66c3345f49b0a75dcf32a615a6d8334f32dcd353c0913542dc6bd3b1cd2447f98207889a609660852cc519691962ec4fc599690b3214b70b709b244c16748d02cc684b71b6ba8baad23eafa2c63042cc5d8af0c125c3049b6bcba8f325c5d8e09e225ccb1a629e3c49b176d797309761c39c79982bb8be9bb1872fa598bd8dbb2abc87f8bb9593045dcb31592ee78846922cead20ea22c26cb74fcad09f8594f325c850b71652a636c852cc2a66d84293e1121635dcb492e1a65996eba869834c9f1624b80e4b72ccad08d0f305b2dc7f93e11e21c4889b36cc13340852cc971ea0ac90acf95e16e13e21c4088b2b4cd13b19a2dcc1374d1)
(k 9 18 0x5584d4bd96d2ccc196339c1ceb183356360cb716736c29434ccd54c1824fd832c654c0d158d970ef6cd771772c64d82dd632e628d7b04f8db3347a8a48488e2569a62926656d06dae63665b8778b75dc0ab3bc36c3446dade5b8e634a51b060c19a216d4c46e9f6199695772dc28d8f58c2ac6d96d54d7f3541a2354344c134cb985dc1a2305776ccd30731a6b182ec728d106334d7705a95d1a2bb8469a6d9ae65b82e4d329e26d9b0dd0bb1a66089a99636d5355c196bd93517b1bf2ca6e8b9aee304b709b14e2ca5b9b617213e9f8c58b9a7e27c9b0b6a7e448c696d18d2742dccd4c4274dd04f89b3445f44d94ebb9a60cd1ba16632cad5ec6a865867cc13445aa6a2ae1a255ccd26c37427e428b79825ccbd9a22e65389f96a55cb75fc0cd204dd0cd08d244609a21ce166488f1234244ad3446484d9aa09b344cd025cad19a6896e0c9684334334b7374685695757b0c10d51b65388b15d5056d08d08d2cc59ce715d36c6484e82bca7304689ba9a84b9411622ce6684e8c129c37426cad1924586092215a11a4884d9820ad0893049f162669a269b3a1a22ae5b96d05ddb36ec0d13358b0d126d8f042982bc89d34c30468a6aba9e610a1665686e9632ec1ba528688429ba7f99610a668334dd5b415e3796d3546085c4374fb146c186883556f04295e334399bac18689835dc344c10d29ba1ba989775cd651730af16f5ccdd5a40e52ec6eae6ab86086a9960973557b0578a634a518bd9966896d58c1ba3ed6f2c61f615ab18cd2e6689665b87d8730609765a57315728c0c95a4bb54c54cab3bd2f)))))
(br 159
(br 96
(br 104
(k 8 13 0xdb21ab496518d2d25953d1572cab6863aba2ba738ab90d18f5a463c574f30c1aba6d96163431e798b71b6b28c6886ac2528c78f31b62956d53c08d39c1e6ababa5d43526355d5949e8635572d25d4599655b4b95643cc634db17a2ca2cab69263cc5b8e613e6d82356d2ec5cd7718f29ec688d53db323d8f5b4c587998f11921d7734c2ec698db58d5708d13e0d29e6ab8ab9262f56d175584564468b195929ed296d049b56ccaca4885656516563c9782fcf30bb1266d84f9652ee69aae0f35dc594db0b32ca5b8bb8f321d1f0d31b62ccbd5a4cd1b13325642e62dc698b99dec6ac214f0ef366b095905bac2b1b1a2e6b2ad231a3ecb982359955cbbb3a2ec8f63cc1847b321bf584d1b161e6b39631f6b4ada1692e44385b5230b75ccb4936aea7608699e798c58ba86b3ccb71192da5d823c9f2ca6d8635591735b42f56909317aae850c9108d1b4ba96d1b6b28ae8c696d50ce72ccff)
(br 125
(k 7 12 0x5b45d4a19362942954f0ef2b236c2e65f85757336c3126dac64d813eb0848ad6c68b516b5a4d304f9b652a7619e152738e505cd8d5b4b48ac8b513b5a55d35424439c6356513e5684f93a2d2ae9b609f36c7398e5c8b087b13e24d9b2ee594c78aea8e5fc9b0f623c34c9f58416d2ca92afe5cc9333c59429cb29735dd4311939c4953b0b34bceb)
(br 167
(k 8 16 0x16b09b49408f63c9b1252a4abac63065b8584b295d66c4b8c6a96c98d48d492563543036d6506d93b60433c86aeeae8ae98f18f6056d55c66c6d8e716e5acc7039cb9574b596a17211e66cdb0d983796e5c85c94e66cc79ce3361572dd652b25b42e5614ec75c595c15ac39c36cacb3621ac796b33d8d0b58c296136c8f08ead6c484ed6b13b63c62cdb1ce928c78cd049a1ab589d873b169296e0a9316374b695211e5ea3ad290d18f5942fc868cd0e71b654b1a17e4355d55c5dc5dd652daa1ad2698b68b70c5aae276336ab91e6982da36d5763d6330616333c6d8e75fc2ae4ecd32ca5dc31619b33c6d91e698d1adac782dcff1b6b18ae8d2adac1a4a2ae0a73fc6daca39d433ac33c286284cf26c31eb697e08734cc70db04aad28e96d2dc24c1a6b585bcd3624bf09b36c63c70cb5936678b48c18a91cc5943ad815bcae96e0ad34c5b98e37831e5f89b34c638b72d4f3)
(br 146
(k 9 16 0x13ac69f218d50c508c691a31e8695d3542ca15d1b6b99655b4c086dac6c6824d5d15d58c3bd6167c48c34c2464d93e4bcbb976d285d90e1a6c7ada17634c5bac604d9aa584b2ada6daae152434b8863c935b4bb9650abb1e58c17677aee5ead26685d85b9ce09339ca38b721a2d651c8f34c16e6a8ab96b12651cd326c2ba5b9662c62ba5acbaa322d2136ab88c89b2e6b1ada2e609b5cd572dc136ab8ab96331e19b2d2abb16479a60e75741b4ab14b5a4b336d1d0bb8b72cc166ae8a918e2c24d8b0ad26d8b099a1e2679433fc59427c172ae9aa5b823c9b09b2fc5a4918b72ec246674c596716eab9b6b682eccd08f2d26d9de39c5acb18b5ae631e634635a516a13686ada5a45a486ac205c91e136b4aae0cdad21362d91e2e45aaba0bd12a2e48f5858b0605572e46856916b63448ace69a760a38b6a465f94327c48c27cff29c50c5089b2f451cb316d1664985397317326c5f89308d2ccb702c6b698b55c8f16320cb984785948f5b4930cc9475b45b5811635c45dca3aba594a10b1aca62c0de4d883296bba866782ee5991931c17f2e65098eb694339c5fc575732960a109f26d2355c2858318f18f285630b9aba58ca596650c2c6604a1166b288c82cd6d16e3bd8b584db16307caae0f9346abada5ccb1847a96c7863d5766c63ce718f0b191e2ccdb16e31e738a1a46b282c665c8f55c66d614ec63c73826d57047b1eb09b617a63d2362c316ab8b70b72cd4734ceb)
(k 9 14 0x5099e5856d16e2caa19d6286798e70eb39409329ceb0a70ba9f2759721d6c58918e7172439a611d34c29669869b027593616916666891aae0852768e862cb6aae669a609d8da669691ca2d2394ff13b34d611431de1366e8d30d32cc638e556416e1e68e9aa394166b69733164ecd31fe5aad62d639cb996b34cc19aa1ce1aa5c85c9a6ac88f91d26c10d3549b0919365d957157157474d30d32ae5ca761561de5d8b316e2d66999a13b2dc499830bd19d55c50a46166739d61ca39c1666ead67f82dd1d08e96e31c9b08317216628e5c8a39368e9a61ce7f833c4ecd34342dc4993b23c33ca11661a6839d65a86d8d316d5d436d690db41cb18b50d316336cc71571b65acd334cd348d8b12339448cdb30620eb1834d6b1e636d7326d3b1232e60a15dd570b713e55d8b091aae478d78bb983674394abb16ba8509e62de58c302d7b063064ed7341c33cbb8b9a7651c34c799832765ba1a758758c19b6306ba8839a61d63066ab1211f624b68c1b2e5ccb39e61b35dc5b886a76c59a332e698f31775cd570a70bd26c12a4d9b62ae136b99aab5a3a1672e45396b10d1e64d8b58db23cff1bd5d)))))
(br 114
(k 9 14 0x18e16b18948c9d936234779192ec3bce314f36c04b9a2598db3fc1367f99e0db29c4e9632e427433d6316666a860bd5642b26896b58c5ad4916316324c2d9fe688a729e1365a8eb12ab2b4a9eb121b6b28aead23124f5810d12d6575751731ce23e918a62462465747d14e0bb334d167453cb193b1d64a8718bb0c5aba624ba9d68caae33475926326244ab0930d14ece323e0cd2ec254ff0912ac3664d8bf3ad730cd58c1d6334530ff1723ac7d14e5985387f9a253cb5a861b60b35dccd2b22ee172738b53ac63c75a9e8cac25b823d632ae3bc69439d6350c48cb196e1de2f616b5758926c1e423eb58b2959434912dc2c24daae2c25ca761c61726da9e1696542dd850b4a86b28b4aae16326ca18ab8a18b743595282baa622c22c6b59751612ea09b59426d75156b58b4aba3e86da9e16e5399a6a83fd650599c6c79265ccff1731c69dac2126b4853aae5b99703449dac25bb120cf55ca905396639c5d8cf091172334b750c31c344b916b163504345690a7584cd4652f)
(br 120
(k 9 17 0x4db123bcdb1c61b648c48cd31ce538b496d53c5a8d10b18459415b429d6b2ec69c66b0624d7f2ae0c72ac6d8b6ae6b58b594b29e56416a8e85a956aeb2618e504a7855ad63456316b2b262419e31d6b5b45b49d9a219aaea464d829cc91832f44ecb995609b57433d6b14e2ad233bc5645b4b1a822d259c5389d8c719523ad891eb584ed6957419536cb592329c5b4ae8a753d5734cd502cd6d3446a82d56d33c1565eccd14f2fc334b50669666893623a2fc648ae94f33c5b4d12a42c414f26c8b2b414f3546f2fc334d134cf30ef152978b394f0d32f6b1818eab8b5604b1a7a19a1363cc6987a99aa780d539c9b47439c778db3d43bccd047b1e69a960db3bc62c7a8b5a7a474474ad0b11a2669a6abad21522ae6a8d30a93fc34c26cd104d9aa5f8b54ec18e77869aae66aba2e62d239c62d7318b3769daba0cd575670e18bd9a6b399f069ace63a8e18e1e65f8b598f34c31cdb53c2ec698568a914a2465a85297e0cd48cb10d562c8f0549b619e5dcb8976508d096b2e2b3aae13b2eeb4813e354bb17e6686894a2c55709daae54b3ab6a4a1ea055ada26cbb35409b163574d54ecbf166324638798f534c136b68ef0b134c564ae8b5ada5599a8381feb684699a5d4d10d52f65dc5d4f52c60699aab68b4b3a0f55a467aeaac8679feb594f00bb6f5773067a99d5a4c487aae21fe334b98bb8db55d6d49543)
(br 102
(br 186
(br 181
(k 8 13 0x2dc38cab0c716e4d84d8b72fc5dcc88cc991386488b50bf5ecd30719563cc1aa5056d2c62acd30929561a6798ef09b0b534cd57b47702445a91e698919730ad34c9b1432c634cdb04d9a65dcf30ab0bf1564d8d3354cf1650fa34438c6d86a8db26c36cb71de19b62c5b473d8b23c8696734d5716d594ac949322605b31495c45cd2f2325a823e674d5564b185cdc924656469aae1de386a18a934ab282fdc90b72ac2c4d3232605492446743326aada2a45cc2b44d9565b8499233bcc765469455cc591f64447c25eabb16da87a99146448c51c19eabb166988c95615762cbf67471c674f51fe62d7311f19b3d42eece9b5322b297350d69)
(k 9 15 0x7aaae2acb720e09b2dd430a10ab09b55d0d23e50cf305baae50d19075aae5852f17715915723ebb9e63fc38d2f34436c2dd6917734c5f836cb71713cc15a6989b152ab8921b62a59d2dc4f8f90d30d33cd772324885b8b49665cd2f0bf0833ccc7063aae2b25257b0aba5e2ad6d06a99e1feb892f50c08726cd51d62467a96e08f11d5c4930bbae27a8a38ee2da428b68910f3204ab34c50c52561464b50bb8ff20e2926a92f59460ccd8b2a860b6b322f6a492216e5a8c73555910d1a21c65a98d0ef31c1265b9d65a5610439a736c36d8f0bb9aa10ea187c96e2a52325eab94eca86d8c70db27c55829ceb2dc2fe919473365dd5704996e5a8698b50d316a60cb99632dc48d6d0ef67c26cc735467c4585dca95b45b82e4eb34c5b45b8d99a61a65596a79aba1730caa9247cb758417336c9b1c62e65b816e8faee69963354674548b7026d776749896734cb69e6a08594a909f1e665d65053a46a195d2a42825492f5b42ba5cc48d571610bf55d8f27c55c5094a8c9d628e574b187a8bb8b155d1914715746479af609f296bb848c9f5941fe5dd6525d43065d6531eb1956718204798a51260b891e4f8f30bbaae3d8a1aca918b6a8e7593602a4f523c2cacb89329c5c88e9412ca29d7317e7596e29631eb19612d20b8abacb9412ca548b496350c504d68a0ae6282c79575b42e6758c72dcdb1770cf14a97826cb10c75dd230bb12317e7596e2461d6b98e351c504ab96536cef08f10d09362d8f09d1a731e548890eb214db1650eb604f315730230258d6518f0eb55c2a56527c58a4615721c13eab9653ac55d8b0eb58cb716118b5b455d732ce5ed4734d25))
(br 180
(br 146
(k 9 14 0x27ce30b119e27cb58a52ec3bc4f96d2866d8918478a736c4f9a60d333cbf12f1c660c558718d363c798a514f0ab58d6b1fe3b84d85f8e31de3b84f87734c1a6ae9561a21d636ca90bb1b67786a96b31e172798ad34c690b758d3b19f23a34ab689796b62c6745858b316b58d7b06ae84eace9d85b58b14f23c52d0d33ac7850d731b6b1834d8f24631e11e69a761a61a66aad617358d2f06a9a666ca197336d5715715715763c8f2ce58c654c699d5c421c23c9d5742dc69a1ac0875866d5d6045ccdb2cc1a658c8f0d318f21cb1a1a67458d431432cd6524c6445dce49c530618f6fca0855aeed0897b02b68c8b6a38a2c2d08d0adaae8449a62ac5f86d98b48dbb1a131624c6d8d327436c34d4b63c62cc79c62da5dcb318b2962cc4b8d350d9d11a25c1acbf15658c598d30ab36cb70e31612ac2ad4b1a62c22acdb23c52c918919c62cc2ccbf1b63447b0559222744686d09b1a62c85c8c21a434c48c69b3a1a4979711b6449aad297a3322f4df8d991966c59d411955dc50c5c422d5766c53cb39432c652dbf18f5dd8d0598cc98d50c6f4a1b82d9971594354d09953062cea08abaeeb6823d8f045a86b289d9770679a6c78688bd1629185488936d57674f5)
(k 9 16 0x2dc2e662cb765557107192ae82dcbb9a2a18c58559732f6838b2a86b58b9a5e1ba5042fd5d07f96e689e60b341c16d2dc9d97755c2ca5ba861269785b90717eb59a2574a08920935b46d8d999d156698918db1a658cf916a654688b6a8e1f2b594124c6b4675774ec5b45dd3b15d62ca797f19258d1f2dc2dc2dd9550c344b5a5e16d2d458cd113b5746356b41d610e30b198f5b417747d8d12f33a9db7e2ee63cb1aca68863c9d88f90d2dc91aae2ca55d4325e1f2b08978bb96355c34cb6a762328f9a216550c38c69aae09f34d612d59517b1915947791928616550c549190c93bc6984588c8c59a6aba3ace86988691955c344459de232b0822cf523e5cd436356b0678e355ca18db1431b3634b89e62863cd6d0bb97f6ccb8acaa795a08a1227c90d0b70c5ada4585b57f173116ce8fa17286aba0b6ac21a6ab94324c34ca18ee2f4b505f85ea460bd48cf52c65b84d85a8ab95d62c8f08f29c2ad0d34c5957b19d08b3d4b9a86b58474b693b24c584bd2c63d5410e306934c7997153cd5))
(br 174
(k 8 15 0x634bf85482cc8b3ad9d1c12da1a52dc3cd737642dc5885b9736fcb299b0f35dd9d55c2c455cd301e57316aca8c58c5aee758b998b55c62cabafe13b5ccb797f2d658d8d2dc1722c4b70bb96e6eb02b086756d09b3bc698ce9e633a5b85b8f30b9ada14e75b3ab886395633627d6141c6045585943ad733cd710a92ae1d655ca10eb6b4dfae260cb5879aeeb985e846ae61b62355704f9775c4a96956d0850cf23cc085c981171147604a93ac5c45c58b05990a5596a6982f5812ae5dc24c5dcc193e758c09b65cd1905d8a933c3ac2fd5718e5e8479627784e8cc84689f2e42f5631732cc2fc81059926549d63165a83c8831566396e92848ccfb4a5ccc69630b116a34aab9363bc634559710a717767433cbbae22e2cc97355cd31711712d4b196e16e246508ef31cd5)
(br 198
(k 9 15 0x36650c10a1a656907316ab848d572ce6aada31659479a3a5941e4509aaf68c896d232eb850879122468428d518e67ab216e047ad65b8cf55c1aab697116e79a9e2761a6798cf0b71de0f23685e92218e244cf5ad6108c8b7584584b2a862ca56434d6108395a5857155cc796d27650d6108e9e6ac85b561595a3034db33cc5ba9e2b21a6569615ac1f2b283cac22ca584b8a9e25e594ac8b69592acb88a15acd52d44bc56836d912861b66992355c2e6cc9aab6891ae2156234bf8469aaac8c08978b71e448ac2b58584b717f3554f091aae2e66a841cabae22e26a86aa1aac8569d95943e4c08cda1ab0b2a5381f25697717f675570f30912b45fc55c8d675590bf8a912411ace95728638e6ccb1a0e428d999d2b4675715942da5ac5957f122d999d2e216b5fdc9584d117f0b59aa52cf30930910f2698598bfb92126489630f25b8ef05b85acb19363ca1a6a88fa32b084356d0c7ac22dd634bd411731571b352c6445ed570ecae2a79522e659ca785996736cd30c8aae53cb708f177674ef1b70f23f23685ddb31fe58d991a936c0dad9b2236648c654db0db2c636ae2a185b8142cb9672a5bd605651630b916b6cd3b3020f31a6868b3316bd8d283c9266044296e3164ecc09de2e28cac21aa41cc58a09b637a3325c4e08dab296717316536e6850d13b1a2c597158434c21c5b98f5044ecd51b32e2b284b9b65dd4f0bf09797720da50d2b1e31e5b96b34c34cdb050b9a684664548d36fc588db1aa34abba462d634abb92f5cd575b525)
(k 9 14 0x65450cd533a34a3bc699955ad5913b232322ab82cc798ef4bd7313b2921a610a46aae2ee1e6695591ead18978b998b55c62d770ab17ecf8bb98e1dd5257b5ad9d063ab22e65a9570bf0bdb226985881f549674524ab48c67d732c6b59aab685ad6316316d3d57108c8b9ae24f863844ae22e2509aa17620cb9aee2c65cd2f55d251570b697155cad1710b72b455a0e0b9b2a56a5e2822daab8979432d4d50ad0f35ec386b98d7af66a8b399155c41c34cad0c7ada2dab19aa558b9a5eb5897846af630631ee188397723abdad608eaf6b5aae5059d17b05bb2e5ed6317755cb68142bb96378cdb8db50d255942aeb28a49652dcb09070a49592445ecb68ef31c3748b3e497adace8e087cada568b999e33aca87c92f595570912f6b0ad60d1ada2d669ac21655acad14938a21ab0b2a5a82ca584d355c584f353c3ac53d7b2c62ce53d6504f9d614727cd317e21ab982f4678b721a59db325eb286cd6536d5709d8851072f5ad0b74342f4a558453c5b42857355d7149581)))))
(br 174
(k 9 12 0xbb99248cc59a65cc919ba7586756d3169d8b911d06d169374ff1572e4638c905b8b3374eb3cc31cab93b0b68da31cff0cd8c5a4675b4a60c9186389b58cb49b618e71855c9b23a136b48ab8429d65c85c91d31cd32f5250bf09b27634cbd0db32451cc18498428a136c1c4b737427ccd992758d10eb1a25ca0e16d3441a27f89b1d65482e4c934c19239c799fe192584eb0d126cb7073ada23a3acc70eb33c26c55ceb34c1fe498798e72149d9729283acd341c1563e8d988eb2a2ac624cb91d1f44ecb88474892ad6d0b753c27655ab24d8d98b890d09da1a559a60ab2ae3c9695b4b9354b514724a16279b3a5843bd071072a5772c260cb9a3218120e27628ec0a4a5e9a63cceb05c9a61a62cd2539c3122a4c08448b39522851d49458c598eb09b34d071071de648698a90b32dc5cc47cd341c2ce699232e6ab8f32e4db1890fa1e42eecead230a2d2ce8956546145a47d5645a45ccef09b0955ccb709511f6142d258b16698b48c71361265ccb71f51d3542dc36c48cb996115716148d8909f3128396e7585f8698698b72fceb3cc7f8d53749d)
(br 180
(br 78
(k 8 16 0xa9494a1877992152568b316e0a9494a09ea6d85b8548c93ac779762fc2dc2d65b8cea822963bc2ccb715250d2536cbd06d9251e6548b71de638638494a79b62cc538bf2dce70930bd36c2ad6b0db09f16715762cdb0f51854ec2245c9b65e91e928b590750c504276a788eaae9287aaea126b08b91ea47423d3b494a084a8c2a4aa797a2c412a7a96a324b70b90488b92dc549ea5688e8c694b0ba5d453d612e4474b1192799a617e0fa276b08439b65b8498d31e631c710f5163505070ff1433d4ad37463450cf514b2761eab5b1616b3d57716116126c614f50a1b4aabb2a0db18d4ec5b85ba86928fb58c29c2dc6153b5ad590f50699eadea9e2829881f5a50e70a5936b985bac6c482dcbb5ec798c285f8b22f42ae9892a13b17cab89723cd314f2ae5ccef474d5)
(k 9 15 0x21cf92dc63cf320e6985e85e9a667862d5720e7a8474e31572c2699920b350c584688e72dc678559aa464c092e1a617a1c634cc91c41233ac5c4d355d250bd1a641c64ac21e616e594584a1992718a785592f4ec8e9aa4bb4a1e650c83808f3d4b750cb092f1e6192839d623e24a2dcf534408f34d3b17a6aade27650c3557514315a2dc688d51a6b28698738e30d14ecb71231255dd430b74bc8387395a2864bc50d71355570e705bada324eb32a0c93ad810b72943fcb90d50ad34c64a76b09762861a63d4ad0d3119286678bd14f345250aca861d653c8e9a6798a78baa62474d552c276478b707a9a23fc2dce71b61ce7d88fad6a18a08dd1a283839c6887197a9787dafe5ac4bc5baea1ea0eb2f5410bd2d468a0ea38374738db1953ac1a6db856b2a7a86887a8bd495630fb4c543594254538bf2dc799d633c3cc4a9ce2ee4ec7998b12a7191905b4b936c63cb70ad2467a82b4f523a648498649ea39c7196aca834c6da3a6542e68e8db1c6c087182dca734d7706d8374b734d1d62cb1862cd34ed6b06d93b2e45285d4b71a67a9a211e4186f0db3ac718b717e5c88e8c70db2dcf50469ea19e36cb934c18b4ecd319e023d8b34d1d2ca6d97a1ea36cd1495570499ce0d9aee366c787aad64ecd30831ce4996e1ce718698e715a6d86484399b2d6698cf1b6a184d8cf17231c1c4bf069b761a6c795a1a65a81a50d08731e569a2324f305f9d616e7184782c53b2dc6789d8933ccd319b1a634450cbd36d2553ca9))
(k 9 16 0x2f47a8698f359c1d63446483fcc96543acb90d13d498a86b2816e738d319e24a6d869ad6a18929f616e25e0fa6bcb72f436d07073ada68a82b181f2569b61726982da6d972928302b29b617e6786056533663cd32f42dc6d99202dcbd34cf50c936c67ad61ce36c7a9a2ab86a835455a1a4882ae868acada6a855cd533c21cc915731e71a6205c9a69292f1e638c648b69951595acd547459415a649c62f43442e459a86739fe1661ce11e5e89f1b332a5b85b995091b2a39c654b72d6568204e72e57134c2dc59525177192a192f38c24a69827d432b45999e1a62f4d13d42dc6385b99e2b24747a85e9195b43cd0d34c25e678718cf2dc2dcc92ec4bc8cade069ac2928f352c17731c5b4cf14359431d2f1923168c97155ca385ea92549d60850a923c930a948c649071e62465b8a392f0ad3241ea325af2462fcb71571612da97925464e31752c233c31d5705999e978f339c1f23d49108692a27a4798b18b584655753ac2a45389521cb697108f51cb2867ad611e5b9ea4ec48ca385396e23ceb0679f21f2428ab2e525033c2a49f1922dd573d4ad07aa8e83829e4984a971324559720b96cd3b23a0931565c92221c4349b3ccd3604b5)))))))
(br 165
(br 161
(br 180
(k 9 14 0xbeafe2fe66a5e33c6d8d0833c6d89d0bd335250cf19a5a9d6c58344cb0c119a37e4bc7996f3458b0d159cff0cf1aa2e2bfa46246be873b062fe19a689b6c59b31fe7a8678c19f61aaa09794c43343fc33432c799fe3d4d16fc5047a96a1fe2bc324ceaea0f33345cafa3d4a0b620c13fc9897d1723d466af23ec17a6686682f4cd33c334af0e719a5cb660cf18275afa1573345c8718d51a257a4617a16a679ea92aee0934bcbb867b6608f4bc568c15f42fa659fe36639c39d7d3cc354be8345890e0b36be95a304db18d3661726345dccd6840b51f44e8bd32c15e5c9ce1a27aafa1722fa5e8af182334db49439c7f8cf12f07a996d98679fe324b50738cf5f424cf31921967f9821aa1e6609b619e3fc15acd8c136c3fd773356553c66ccb8cdafe196304304be83059d6347042bc7fb3a568ce9aa68b7e18d6d46a82758d304d08c6b4a15abea9e3ec19e36d8b17d3361ce66d9d5fc2fe4f8af65c366738f353c344694ce97a1aa3442f4e73043bc578ba99e27c2bcf33357749559)
(k 9 15 0xdb1ce19e24cb297d26a0b91ce33d610cd99eb29b6a78579770b953d59067afa2ee919350c1a9e6d87d8b5564eb02e4db19ea78b506797f1726d8f3196689fe29e29c5aa6212209d0bfab232cbd494539d60db2b25686da1a3acb91574c41226d8eb3fc5fc5fd771722ee48c979ea19e304bb9fe0e75fc3cc739231d6ab818267a4abbab21a63046aa625aaea03cd77495592e22462aeac96309296abb86e8e31b63acff1672ee67aca989591593cc5657b12548c7f87f8b90b90bd2fe48b62bb84899e12336c62ccf2ee3cd570b292f17f5dd250c5aca6785dca761c3fd413ac3cc4c4bba464bc2ca759fe19e665592d5750918db2f2538b50d08db58d410eb1b611a6e846a460f31fe5c892a46079a4a9191abb82dec5a4a504bb94f33d6516306eb567f87597233c91ac21b61725fc469a233c53d770d15e446433ca7ae25aab2c699a12f19e36c918ff123355650cb5f43fcbe9792c26083bd5729eac858d7d2f21823ac3accd5945dcabab2cc8bd8bfab22b24c5571fe19e32ceb5d429e978a79b633c7593114f5645649a97d15939d770bb9a356468a461821826d8cf3fd8d39459cbc9711315d45f56305dccf3d4a793155c1ce5dd7d0d9aae336d1aeaac82eebcab253c48ccd2622622b27a8cd33c26cff634f1))
(br 119
(k 8 13 0x15d17717f5a4f517f4c45e4bf8688fb6345a4bd863aeaaeab253c2eea98ab19e51c5dc5dd5d5fca7996048caf634c10c12f26682a6bf94e32ceb0c153d610b98d333cc78574cf14ea99470688a70a73acc12625dc9f55c3446a8cb0b497f0c75652319d16955cdb1731a66799a19a0cd55ccf0c799e0ab2f46882bd7f335231810cd62cdb5a4f50574c099a5e88f1930db19b33d5713e6d8cf0af2357f0bfa46ba88f5bcab9066785088f08f5fcdb60433c23c2bd7f48c31e47839afe6db1611e32667aee60867996758ae8abb161a667a9e928758c70eb32c0cd494eb0cd5dcbb0668bb5dd730fb54c0a53ac9899a14a19a7593129eb49c62ad2f)
(br 140
(k 9 16 0xbb12334c09f1ba539d60a13acc70eb19a474d329e60816a50aba3442d4ad02846992660a9e678e3059c30a0b3634bd2ba8e9f66d819363cdb1a6c695d53c3fca79ba29e2ba5a84f94e2cc7d9d660ac228228e5fd790d7afe47d5d0759851fe1826dade1a20ebaf275aa62a6558639b6bf87299e1563fc67aeeba8bc8bb91d1793ad7f17951c3043acbc96a67aae33617936cc18cf5854f32c6148e98d1653045e4a7ad20a76345d45dd8d1795a4e33342ca7d89d05851d32468ccf1960b132c67b1a5a862d752c2634bc96929e33a2f2baa82669d619e294bb87598d2d2b18758c6996a79ca9781225e89d1622b4574b934c2fe1611b459c57ad2c7a3a0b3b1ac7a9e29e58cc73045a4634ae811e5e89f63d6936ccd0cd2b26880d15644bccb5dc5fd1d3165a863d6917f564b1855d5916916217a558ae85ead24f91ebb8bc996669c605c85fc93474ae99e2944f96a13e16a284ae8c7aca499352b257423d23234cf11d294294234cf32c604b2847850afe8e9b660855c5a58f0ab9775755927c1b4a505cafe2e64f823d7f63c5fd4f36ccd3ad250648dd0b49726993a19629e688688eb0ff1d653cb915eae853c659a64e853cb90931967f95a19638c11e5c9a68e96a1d62d43ac53af223a06f0c599edf9422bc2857f3ac1acb39feae84d58106b0db284b38b38a129d8d0469722ce538638db2855d53c2ce4885a4aea9e5c84fab2294d1304f3)
(br 154
(k 6 10 0xb50ac96a344f30ab8ab9d65384c4acaae5a8d1034c6db022bcf353cc10d1060aea0c15d57f5e4cb0c129e1ce196304eb1790e25d4eb305815741d65dcc131eb18366738d11565a85782348f0cf32c599d660ab23d525)
(br 105
(k 9 14 0x2e4a989b47cbb94713118f4742b262d8f0c38fb63d7723c3eca08c716a48d6f13118226263848c9b2d4b1a3e15d16a478ad33cd507593a19653cb50cf08f5a4cd0b519a568c68b518e2de758b496f28e29c5a836d8d18d39d4f1475751d0eb334c158463c4c579066a466887396a32639d4f14f33c5e4ae8438e70a763cbb84799ea7848c7394e1ce33cb91365a836d4f0cd564d130426c2d57914e16ac5848ccd11d33d5d0a494e19eae9795dc19323cc599e2ca634ae9b6a79aa13139ccb55c05cad2b183049b06f4c6b02bc9d613ec5aaec78668b095908f2f2abb1e16a326599d6a3833abe8e7b165e48f0cd16ab38c4ac60b915a26c8f06249158d6763c58423cb518e11eab8ab9360bc98b214b93ad4733c62c19e7a95951c3d4c5a460cd48d6302d48f33ceb5bc64c23c1ea479265a8b10c791e4d84795a3c60b524c8f08f2ca2ba5a4694c11e2be83048f04a91e3056963c3055966c2d42d48f2ba3c459c23a4991e60b66738608668c10cf31c13a09d5a58f2e4eb23c21c4d8a70f91d61f23058f23c2b4cf55cdb53d2516704fab2d78679d61a229d770ad0b515a6791e2ee0c129ceb1591d65c91d63c116ab8608bb99a24a8e892ab2428ac996b784749d0a73045682d29894e19e5692210e5a8609d613a2b44948f33457433460aca17121a608638eb19eaeaae0e72d4594c113a3663058b29c4188b09d0cf10d21d9b24d570c132d6905a89d5a460b1e17d3e464cc119e326c7977604b953cf3)
(k 8 13 0x608ae85e4ad47d932e66d8a799e131305230b188f9fe0639f65a4db1ba8e96923e3acab9b631c67a9e60ac206d9691fec1a3e5dc47d7f0a78a79826daae6587a9310db2ba31e55d690bfaba67a3a0de48c63d575dc58c304b48b4b266d8cf53cd51772462d26d8eb0e71b648cc70789ea688758d118ea78a79962c663c3457729e574cf49415e15e7a97729e6a8ab8cf1fe2accb02d4f133c6e8bc96529e574cd14f35416a7f8cd122689e62e21ba33c688d55a41fe72aca31a6746a99a9784bc5a9d63c425e6595939c32ce30af16953c5c9593544bc1d697ad225ebb8c098b2b23cc59c79aee4f94f07d1421e65995e66a4a17633c7387f851cbf9fe4988f9772ac6799623e27c47c4c5572fe918658aeaae678ab8cf5dc60d4f35424c6881ecaf2fe6a85599615e1d6bf99a53d2526d7b))))))
(br 174
(br 102
(br 160
(k 7 12 0x16b5b47f8b4a762f634cb9aee2e660c9d9d60b33ad630bd9662326e96911f2c65b8d36947796d0b323e8cac206ad7b5dcb49a1584bfb3a16a16e51c7faf62de3fceb5d4cb03bc699475dc34cb496e448a397f2d24b8b196b33cd50b32d25dc7585b85b96633ab48dd65c47cf284da1a37423e4db3a33a468584dd0d125c6785f9d65baf60b316e588309423ac468a92d2b68b48eb047adebb91f34cf3)
(br 157
(k 9 16 0x5ed2316932c3443accb6742bcb4834d0d29c1a6868469e61e6b4b3a3acc10c39690af14e1167784497e918c15acd502acb50b9aee354b6ad234a7596e1ba3549187296917737453ceb2dc26cce9e6bd8684eb0eb48cd78bd8a75dc192b78bb8c947d69047aee2acb534c23e298b487596ece85b91e12e658c13bd6105f9e6354374b72d21e63bc5f86991e32ceb021c4f8bba9e2fcd31365b434c6896e869820bdb3ab085ec9f59c67459cbf5b52355c0b716727d8d11ad0823cd355c38c7796b1632dc16ec39e6bb85a84e97e30e304b70b71e65485b94e11a2f46d84696e5c861d570d365cb78b7b065dc61d7b2e64f9d638c9f1562a4698b713616e1acaf14e1826ac5b9de1775b47dd873466bcb085ddab33ec591e0d32e4bdace2da2da5cd9d2ce5fa4616155c61d8b0ef67c342abaf208f34c34c6858d162b6877823d8b34d610cb5cc5f8479871872fcf32f2b78c097b0f361c38c79b16a78b69a13066ccbdace05b9e6b6879af63bd775a5250bf1d647c27c578c68eb2dc4db2e17647c5cc7995e30e5b8c397e1521e65785d8f327c48c9b079a3e5bb3a23e27c2a4bf2ad7b0b50d55ec48c7995e2ae2ae4d8b5b0e234b197eb685ccbb97b48cc19533bd07)
(k 9 15 0x6e86eaf6b58eb0674674eb48c11e918d79875d4b9aee5baae2ae0c716ab599d16b0b75dd5721448cbb86757b156d78c58b35cdb117b0cf13eabaea7989182246e9a12dc91b062464756b0b10d334ad79a13cc1365a8be8d7b3a5cc62cce8b361c5596e33a5f4b99960b75d4eea32bbac21af5eccf836d831e623ab597d5bc2f6918699562eabeaee17b5dc142799d6c38cf9c930eb984f867aee15226cf355c1d65b8cf1b6b1a0e1872e6bb85b9731a63cc34c79ad616eb1a0e1775ecc382749b67c654bf853aee13629c5bb0eab8bd8c758d2335426c48d250cf41c29e79875a4a5ec54d072a455c5647583ad5936d252a62ae4956b4642e66d87592654c63475a4677a6e23a1a2608b69aa04db16758479a62f659a4a16609762cd30d326d070c1ac259cbf860ada5ec2cd1932c1e61e6bd99648c5ecb32bc31c59aee33c2243d9d6928bf9872f65b84d9822a6166bda0e17741d690ff2ee31c5eceb1773062f2bd97f6945e441d7f2f62f645ad265833c2dd2331c32c37467d2331cc3ada1a21aa45ad257b3a1771960b72f569584ba85b5691b11691d65dd9d5ec5b4b541c24661d6d1695ecf31822462fe356b69d63565a8b6b3e079ada75b0e0eb4dd7b495810b691931c13624634cab166838ce9963cd7b04fa0e75879907079aee2dc1f4ab3548c96aa4849854ade11e4f85dc8f136678d299d33617ec3af617e17f27c48c8f0c12fda52f65b8c58c5a0e24a75841d8b67438c69aee1a6608928c116ec39de16932c6bcceaee5e4c58c146430e918699870bd16e2c5230bab023059b1a11d12fed29872fc5dcc3ad2ce8bb9872d2868a98e31e610e698d98cdb461aa718f36958b16917b3166986cd692fc3ad875e56d55d47)))
(br 127
(k 9 15 0x6d85596d1761366d85a4dd2dd3b1812daa384a8b90b796e1464645ba9e166465470c72da3ad3530426a28ce51ce1927196ab085dca09ba2c45e8648bd28c558a0a325c4dd0dd38ca90a93c43446796a19e19ea085e9d6ba86e85e855971374a916b2d42ccf16245b4ba9822324ec9a8448e71d626a608b32d46eac265846826a5996939c48d3b2d432c2cc9d06589b90a599ce2f210a599c613632c7195216325c2a4eb166152b49b65e865867a8e19611951c9a9662dce709a966688519350c0a6a1468ca8e26a9d88c90d53c2f49d94f2a4db3045ec458b31470a79965ccb533c608304e731c254db1a9173276b682cd6d32cd13c525011a65a760db3ad4f304718a785ecf11165883048d0c1254a901c4cb2e67896a28e5c99e08528e27460549464181524a9276bd8214a95b416a7596e64825c8d0b2a6e51c2dc4fa7618e4a9821655645051f2e62465653b0b4a762145cccb5b44644684d8428932349db165d4b92d42da34a3257b14931c8513b2d42d44ab2a2d22765256d0b56548d0658971662469d96a31cb92a4d10b32e62ac1a429d9d1625f98903888a234124c08d22923165fa7633ca48d2302a7b121373ac344678d228c850389d63125244904921451b2a0eb674674851496256d2a40954ec4ed9d10a5499219659432d4703587596914654b122ce9a8b710d1a5634b4ada9d81ecb289f4645b935564c1374f3)
(br 142
(br 120
(k 7 11 0x19e4a96d2d436c26c55cdb6246253b2da2ae69947304a3a8ebd8a0adaba859ad619eab85acbd27655ca7b122eeb885181bc8f55c5a947304cb0698589961b654a760a333c28cd30d330547067a8e38cb549428e608cf13b0bf55ca78609854dc9b09b2d233c50af62ee26e4b8a395733c2ad3b3bcd5)
(k 9 15 0xdb1564ec1f4759967782da7587d55c34c214eb14e1d64a81d642b623ea0e0eb20ea3aea54851c9d84eca3aae429d60af2de2de9d89daae7596b29e18764c69a8e4e96e08c9d66589d96e19641c9d94f34cb50c91b634c36cb30b498539c7785f9d6658698378d30b9136779b6838758a78b7093146779b631c69a4a14733c51ceb0cb0fa34a2dcbaadaab8a984d9750519563e89b98758cdb1a62821b69b93b28e75a0e0eb4ec10c5589daae6d855d790db13733d810c73ad47494a90224b729e2bce319634c16151cb705f9a6ab8142678bf5b43e99619e34c9ba4a7596a5e8448a3a0e1c65cc2f46389f20ec996e28e6785e53b04fa7628c719732dc5ec55d6d2f2a3ad20b933cd309b0892dc2ec3bc3bd7b2ac31cb741c2dc6c42858941c95053cef1895847d2f2b487985ed8314634d470839932ee778d316b20e146bb96e9da4a1532ac6d8c767c2258d3bc518c687907931c9b0a10a10f24daf628e2de51cef051a765ccb75a426c4b9a6c293a6a81572551933c13668d57054aaecb82a6c297a8c9b619355cd5157079a9e59cb982fa4a99eaba32738cf857864c956051916e1665b42cccb183604eb1aa19619626c4797a6985b4db16d3ac62cb68bf34d571a32ae2dc68d6d06d8cb46459b260bf46454b0629e699cea385b85ad6d28e07d936c9851ac65b9aa17a1d65499616b2fc3549f05b09528c5a8eb0eb2fc8f021cb50f32c27585f89517251ade14e27c6bcbf55c5f4d0977326a7a1a2d2584518b547cd309517214f1f6c48b4a3e4d8b785199353cb705193655cb48eb5b41465c8274a323e55c9b34cdb4ecc1))
(br 117
(br 114
(k 6 8 0x1190c09823125896e1825c8b72325a8c09522f45c8c132cb517a5f8e32a42fc47a462465886397211e11abc8548b996e8685a85b93629d59304464464a908c9ce4e8bd0832325c8c132d57)
(br 96
(k 9 15 0x18716f41c37e16f66d6d674d78698f30ef2de6d95319ec5aae35e33c55d6f0c1af21a6bb86999b62da505b8cf34db30af2f46916e1a633c8d0a127c2aed9953306378509f677862cd78146cda4abc892966c0a6a1e646996162c38e71b32a662d5719d17955d231072c255d69187187366bf99f306c08cf2a44d8bd13e2cc6ac598e72ae5a8434bb8c7494a117f3ed9b5b54712520e0ef41d530c599e54d7f18b12366c83867ae63365dd610d33122bcb99e61e665ade16d17720eac97a35e3ec4e8c914215e59b0221a658e751c27c62d6f1de2fc2a45b86db12508d389a95919219e6db365dca991e16e36c36d81435574f436c33daf0cda4a55d8b2f20a121ac9a8e21a55cf353c24c55ccf0cf54c55cdb2c619e1e6325651651e66d95353c1426797329e2fa29e5f4f326acd8799922ca15233677aae62424acda9e6d8ab8cf312312bf8ef48c3bc3246da321662546ea6aa9b021934d446953162a38c09930bea9e2a66cc66cd7a6a5f4598db604274678db2e51939c0b3464c90598929428c9b633c093275191662f4e716508717aa99de0bd33c8d565371b30c635e5b8ef05b8bb93e6984f8ef41c3bca79b632c8f16d13e12613ed09a617d34cb10a717e5b8698499526585b9b68685b8a79ba31a1a15bca3977584d33ed3b)
(k 9 18 0x509de6d88385f9a65b85f996312142a78e70ac90a2dc28e5f94f2e4d308116628e3bca794265a4a12ea989f3bc6988388393e5b8a98a49072dc9a91e20e5185bafe13e20e525772a64d5750b70d354c34c5baeeab8a99963cc2aebb8cb2a62ee79a326483ec3eac232c799620a7246b789197e5fc6bcbf857ade0c91ac7d8b327c604bf58455c8ca9e0612fc2146994e284578b10bf2dc649e61e61622dd6f0812fca7996018c9f0c92bd351a62359d09503ea7651d9d2dc2dc2fcd3176c5831c6f15e50a0e6e82fe7196e2a6598cb1570658fa166448678cb28469a4a5e817e6597a34d0708f2325c96a0852842159d0a1157214b71960b5604b6823d531f46757717127d0707d09f2a6838b69e628e1f4cb5d41f4bf9490a989332c12e29d5316d5bcdb0db276b1836cef17e69a0e2de1b6ab833d9b2469b8658cf5dc3366da9e04fb02cd867aee3365dcc751c32c2e4db4ed252f448c4f97f1493165f94f058b1628e868af0a717e5b8c91422ccf30c096d2fe8687d32c3129d85f8605472f4604b996ec589b8a38b71c45043e981214a10af142324215810db13e3496d06f15e27c7d67507374a9)))
(br 92
(k 8 15 0x17f3548386a8e72a6b0a7a1e641c6a883b6639d7524a3543544e8678e72d43165aaaee4839cab9aa3c8ba925604b4a8e0a155cb48c70d51ce5a86a85aa329b813e73a8e26e6d93a0af16aa391a0ef7343bd852daa998217f2d26a95720e0d32d5250c69692dc5bcd31a10db35e59cd316eab8ef3053d5645d4b090750418e36c8f8d51962dc4b8cf58451c13a698b539c0b739c869825a4db4942d42ca9b98279833c8c9e6aba9e0d34946a86985a4d51b6929820b4b12609e60ef1b61de6898283811e699820d3305770a916e305230ef15283aae1613941b65b82dd89354b698203493a21a6a982214d306da4a304799072a4a30c11472466a857897169224658c10612d213e609a24d8354918ae304354649066989295208d355072d53b)
(br 87
(k 9 14 0x5ad6f1935dcea86a8b5a0ecf88384e9b32de6aaf606796e5dd6b1e65a8a48b4b562d2ce96ad798e5a4bf96e0f33051906098e20eb49de1752fe6a86aa0e1a52d5255ed4726a2dc5e8c95dc3748d2ca0c90c95ec2e6bd93a919aa0b5304ce8d53cc3745ec1dece93a6a86a9828381362f65093a6a821cd51ce2ccc10a3073b4a5a9a292a7a1ce0cda46b5873b26608609aa41d370c9854b126e81e638d770e36ccc196eb086d83751f2ca142739e6193604799466086d86e96916a798cf32c23eb097f354196605471b61c6304e719e0d533cf34954f107083b2e2d65fd7b26e6a92516b16e2d69b98216ea7ac60fa37436862d775a58d1a23546d8fb123326b498204da4638cb72d465835468821cc13746d8cb47ca30b712304da466a96a16f29e5b96d5a4cf9363bcc096d13709f3bc5ab1a0db23eb6ad2608bb8891ba304b499616e1a23547d0d21b61a4c106a982b6946b08b681c4e32d4518689e232c5a4518d12f45645b826cb516e4b823c4d96a2352306d16a28c56569274d50478469695b45b9aa16e518e7077b5211e5196921a6d86d99660a4a1821362d4b68869826a8c90c496d09d5ec304a34340da608b48b4ada5482a58933a61d7b0c112a51a3e6e9e616e5587b17a2dc2dcbb2a417a255690ef0b7254793543bc798b689b2b237479ad26086a8469526582dab49523543546d3241ec6a89f0a95a4369a2047c9f304dd28c1365b8f319232cb541d3b)
(k 8 15 0x67cb1a3e5eccf85a97e1de9b8cfb0e918dd2d22c62eecf867cd50b71b6c99631a28f9822ee304cb0a79ba2d45a4d11691232d42f65b8918ab2d4b68f26a8614b505eb3a2ad771ba65867d770b753c2d66a8349b68f8695695b4c15841e234cb50cb1a6588a905b5230da15947c972d4d10d30b99a61aa27d8747c6585b50d0b747c4f9a219353cdb30413e30e13a2dd7b0a364d4f434dd3cc0b75ed231822f632d770d55a439c2ecd50c136d9f1770c11b6cf93e03493a61c789aa304bf0d50b736c6584b9a606a9b64786da1a60a9e928d19930d11aa3266d9821463cd7718b16914f64c4f9af3045f57734c2fc23c5e49f3545e4e517917e698db48c3043e8304b717e4dc2fc5b4c16942dad293e869baab8a084791f3043048f89f2a41692dc9d09d2f41262dd871565a8918f116a5f860cef17e29c8f8b530447c5fac66a82acbc9aa47ccb1572f658c3049f37507)))))))
(br 120
(k 9 17 0x28c7989a9b65b42d221441d351e6394bf0a31762fce31533126d860827cbb3542f427c5b4d52ecd11ce18227cdb06091e3bccb092ad214a41d6d2fc9b0519a22b25b41a2b6959354778e71c65d85650702ec674a3345075b4bf1b615a15a919a648a761aa5d426cbf0bf34c638cb16d1a661cad0d3304654c9027d9326c52af20a95b45284f8e726c3553d2d42954f4c409f1ce539252ec718354568bd29cdb0a7169494c709e8c929c569a61de1624792f32c26c918a300bb5c48d4d4b1494cf0e716936c2c4cf53c13e36c6595201b45d5b4910db2a44f49517d1f427c624928c684ed8d5b4d548c31a918b88a1ada9296733c8d07d5d4bb09f09b99e07a63c33c7148ca30694c69aa9193619eba97a13525e4eca31b6529a204f91a324bb18e14339ccb0658a1a4a5d85f491a865199e18e32ce32d4f50a7af22d4a788d04f91a68b1aac891a9231a3bc31a5a8bb98d29d435a43bc53c5aa860ad5f4d36d456434c4d853b1a60848ca7355a51432fa5ac2d29d9a2ce869848cad524b488d1deca804fa4633d7b5249b12316a33c68a8612327c6893134d7504f93636c18241c9f1362942944395a6885288f9072ee538528bf4ed950ad14ebc853868aeeb589189199e09b48c8393118750ca71a23e848c9b0d119ea196a53d6d01762fd3b674ef1a61a231e344bbad2b68699430c134cef26c5fa761a626d2319e17651c67aee2eea1adacc827d6d0bba767789196934c1b6b4a86c68d09476040da2d26d98233c66577102bc850d6d5d42f250d6d29e2dabbae29299a0c128433ccb19a17639c354bf18231c6683056d1692daa79b618253c5e99e4d86085185196a494cf07d0c4ad25b45384d96a7394732c648b49310b495a3e85a4c1494678a736ca90a31760db494a799614e9882b4db2944f4a799e778b68478b682fa9e96923ca912a5c4c1494538a98cd0d2ad26354f14f5e53134d1d)
(br 114
(k 8 13 0x48c48cb70d516e5d87784da46464ad0cb16e5499a196529472925b8cb05ba465c8a396548d2367486aea635311530eb51ccd2d61792fd3b22c5242e55930e36c7196e24c24d530c139ceb1531b632a5b8a19ce5e53107186d4bc38cbf16f25e418db4eca70e712f17532c5d4c098262ceb0638b799633c979d6bb8316ca95943419e51d0d5d4634c10870e726c4d58d2b430eb48d998f6053d4c461c608cb0c14bd3b2d44bca9860ab215a91851ca496e24c564bb94a668305652de3bc48c6097e5a53b34425eb1826ccf50c39cb587392f20c7354332c2fa9798f19b5dc30ebb92f2dc5a56b0b717e9d9462922a42953517d6043ad650eb6342ca54a1a1966692625e2fc2442fca51d65b9c62c664c63c739872dc214b782759366c66a863365493536d4f)
(br 102
(br 180
(k 9 14 0x2f4a738c49858c8332c5b4f316e06db0264424d0d14a2dc53982d285ab1aa78a98a99de3cc698b761c3ccbb8698ef54c2a6c6b1ebca621c61a625e61d6d2325a8b996d2d661c3bc2f4e31a667c1deb09d6bc91603cd776945dc876745dd8f17317516e36d6d4343466cc5e9875b469af216e7a9a2a382fd6316f48c17e3057912559c494494a717ec589284fb82b78c8a4ad7b22c683ac595e43047cb1618262c9b1251a2b0853aee4783e48f1d6382bba9e6983ac9f24a26c9f36c26c4f97611e19b23c58a4a698b70a71aac7a4a2d45e4d1316316c397e1a21a6928698db2a6478bf5bc38d4f02a4a538d2f5b462c62cbb9c635e17911ec79a6d9869b860db2b4658b7182d183548397729d533bd3b1532760eb20c3cc5bb162e261cd50cf41c34661c9f09f5fc27d1f0933463d4cf1535e5752d42dc918cf843aa64ec47d230c95dcb8b2a13b10736d9f1de47d871775e4a70db071b7633ed297f2f220e7a93e1b611e69ade2462ee7985648736d1f1773bcd10b71960eb2dc20ccb1a6bb93b05697720ccf0679a66da9e12627c26d5904fb36d0866c9f0f66d8b296f30e5b8ac8db33c5b4564d099b67c564cf91e1d6b78ac96509b654c699e2e258a4621a48c6783ad235d57749543)
(br 186
(k 9 15 0x31e5fd232a64bc5b88f88fa46ca8f948d772a64bceb0f96cc8c8dcadabb95334c12f6adaf316ca8bb97f2dc654d523e9185091f3cca9b0e5a8c38f915341c3cccf0d548c16f29d9d31669ad62b263c61d530f95ad790b69f213e13e798b75dcd15241dc16a6788b23c6885486a9365f8cc96b12319934c2dd7149448c27cd32d468869952d285e5311231a64f92f0b50f32e6bc99ebd8d992f30e0b134c3ac930b138d252d6344ef027ce31a6c381a63cd0722d790cf5ac1b633a91b32123664e31772f46990d4941c6bb9a10db13e839a2b6a8e08333c71831e75a4a49891af60db25e758f30cf48ca90e3092a4654c979d68ca6e36624620ea98eb654524b709b1a6bb827cbcaa633c8b0eb2a63cca39771b614e5bb0e0d321c23c43a4651c47c3e4eb17f30e30ecaaee5b85b814e7596eb885c52338c2b4c39a62ee8c93e1d615a699b32326796a2ee0d366ccf060b320cf644d0aee2ee2ee65d230db0cf34cbbb36ac93e2c435e48d7717f36c34c918c166d654943e4a98438f30f32dd7734543)
(br 204
(k 9 16 0x2d58d0bcaa6539a50b510718721a5e448c27d070d3196bbb3a20e5dcb995a68834d8b0d317e83ad60bc9aa8396a0db5cc66ceb1c6106bb87586db3a91826cd513e69a4aa38df84fa465dcbea4651cd999b0f35dd8706d92329d9506350767460af21aa5a86d86784f9d6a385c49f1aa36d230b75dd2550c0b763d251aa10631e9198767463c6898224a123344c11bb2ce70d8727c09293e699821824684f96e13e4d97e20e5dccd8a99827783cca91de3ac5d8b74bd3b5b42768381a25fa7679861ceb2dc36c3bd3b2b441c919aa05f9a23bd3b30467853853a6e1dec587596e9781d65b85fa461824fa7636c67a4a0eb246548ef1a6a986d8ef19e5e436291ae21b648d25068a0e36c4958b6743443449b16333cbc8a73054359412550c778d32ec568d1892a865b8bb8a1a4a5389bad60d16741b6918a199e17e33cb72ee928b58d116d2ca929772b43d0bb95a15a5ad9d19e1b6928ce9252dc530ce86a8ce91a5dc27c674b7695251cd2d5470ad4dc4942ee92afe0d31d658cbba4a678ef0b522c654a704493e68a86b885cceb1b62766981149b17f36d4314317f26c469a208d23e6896e2e650c54cd13bc5dc4dcd129c4dc77ad660ab20ac94e0a769d79674382ce8564ad3441c1674b9aeeb58ceaf2be8c08839775f5951bf0d118763cbc826d235ad9d2a61d65cd2f0c39791e60d148d8f675770c3a0e33cbb831e4fb0e13e5aa464bcd55b549)
(k 9 16 0x19b1652da9796b04daf630e5b96d3cc152979c625eb185c4f32ee698c78699a10eb2dc91af62f67784d89f32c6d9912a458c694f32465b987366a796e48cb197e2464f9a61c634cef5941a21a686ac2182b3856b82be8d78d2982bc86988d0d3724354b716b1a2ce8c11deac8cd8bf092952719870b716a20e2eec39a279863db334c345630d10d0b1e4785aa6217eb389298732a4f8caade91ada9d82d5310c39794c4ac96134c33a548d35b461cef54c17e4d8304eb1c63cc6d8cf2a4b0867a321b6047926b299e7788cab29b81de608b529eee8645652e2928ac84f9612b29d85aaa61ba24a759b62ca1a65a99e8682a660a1a5dcd116d0a90b91c64fb4a5e434a34aac93e5e448c8f97f35e4394f0cb5dcd13cc34c33d9b0871962f2679e61d667c66ce30d35bc8f84f91e24a67a462ca48c3749190611e6796e19b56491aa645a8621a3e45b4ad0d98f9594c6b621b354c54d5932ace8c690d5845b47184ed6d24633c8b0ef1874ec97aca08b11f5b46795a2a63cc22d231c634d9d52460ad60a93cc8c92f0852c2718b713b24628e7c8cf1714c4d320e2c2a48524839a64c47c8cf2b4b50cb2922624eca489193b2dd9d13b20e1a66d8868cea925b90a2629786d84f9c614948cb72323bc4ec6d89f2626995a29248d610dd1d648c1de34d652daa984da6e6094e12f2c67585b8c5a76698979c60833165c4a49a618722cb72da7984c5650d33e4db53c1b331e759a14bc3acb72ee1c691812677a6e6787181a68692217a5c8b295275a761a628472d0d2e2276549b61c648c609770734a15cd712c22a43163362a59d0eb4bc2a4c17a4285715b54749581))))
(br 180
(br 84
(k 9 16 0x2dcdd16332c798cf0f323a7382958b38c32cd098b1ba7586e8439921a6648ad1956242dcc14341466e851b4a3241ba2dda53051d0714dd6558d53c34c3254f1c618953cdd61c15a474474b6aa6648a7982bc8474c90f554cb54c41ce8e88e96d3ac6ccf52ea0ca96d1c434cad4741eaca8b6b0eba96a0cb1b68ead619668a8e1d632451c739ea31618f61cb725e1c634c609ce53817e6e8ce98b36d1d2c6b585ac62c5e84db66172b1b1e6d8e30bd19b09b62ccf0bd36ceb0bf8ef13e594db2d67aa4a1773d4d14f4374648b50dd14716f48cd30b732c738cd84389b344db3d42dc73ac619634c4d8b70b91823245b9e60d32dc718cb0d108734c648cb3cd770e717734ccf1b6a785e8d31ce33c6586e8bd182538ce8c12eabc836cbf94e3bc324b561c1735dccf0cb2dc6da4a18b3cc678db53ceb50c3442b4c39a631e13e689b62fc1892f4689b613e344bb1ba324344cb0dd1965fa0e0cb1a6538528b9344c108f19353c39d2f1de14e53cdb0379b66082d4eb3245acb6860b4a1316954f3742f22f25a9d64c453c989ba2b423c6954f304d347430ea784f88e9823e58f04bd9b3ac1b33ad6d20c36d4332c5f86d9de1b66885e4cb1b6718608b511d1824f86091d2dc2e4274569826d8c58c5aca11e8e97a2c4d34953b)
(br 96
(k 9 16 0x2dcd51ba29e16e3cd3b344286928b514e75843868906658a79b62da3ac6e8cb1de14f276799a216e6d84c4cf13632c29cdd1de36d8113c5b45b462c8396a7593a5e4a198b14f36c6953d04fa8634d0d2da5c89294f0da19ec594a16a21ab694f4c410e276929a64645b8929365ac3cad28e0afa10634d6d53d1d16d2e24342e44ec5ba4a4a86985c9ce1a6758cf62c3ad0709f19e1e6868869ba5c44ecbd26c34c4f44344a93d3ac7396a5ac17a9ea4a8e809523d3b494779b6c083cd4f0a54ec5e4a7a6216e1e63745c9a61a66da3a13d2da32c5e96a53c32d253ad6f18413ac08c904a90d4c45bd3b5e44eda509b1d62dc474d5196083316474f327669853981095694e70378b73cc869b6a78474d329eb589d8e709f16e48c53ce734c26c5b8869721a68e9aa29e6da4a2de27a634235a508d434ba97227a1de9d94a688e62861a650d531ce34450cbc8d30bf09b63cd14ec3bc6888ea7ab586985b85f9a63bd3b13b26c2549d9d612208d3ad59136a186993b13b50c918699b65c8a5494bb)
(k 9 17 0x1f214f34cbd15a3246e8a78beaf28e8e097d34a29d3d14309e94f2e44f8ad34c6a8c70ef32d250d30bd32c5b8ad1ba3259d03bcf921a324b919631c6a88e96e375950cb1de2dc32ce70cb37453c779b60b91622f54f13e29e8f9a614f34c29cef32432c39c11e48d250bf2dcd32f424a5e9b61a11b65b9ba0a70892467a97a4c48e88e8bd32c4ec9897e6a86a8caac264b4a3985f49e90d047a7629e5b9072f4588ad34c1725e9960b73e43bcbd36c29429ca79a63acc90a710d53cdd60423a5b823c839ea5ac910b73d48e9aa16e5c9a616e34cc70d518e79829cd33242f46392514e7584ec7594e6e827692b4241ccb0355316546553b13b5acdb0c927605ba3a9d9a65ac6d8649e6a7ade0cb34c31e4bcb70a70bf494d30d33bd3b0d50d50838d534c3bca361ca70d31de92a7a0cb09b3545ca4a26226c758b929d432ec232678c914f2624f4738bd27623e1a6688bd0bd3546543cd7d39c5b8b699ec58988f51d683827cf51962f42dc7398e1d66486999e1a62f4d54742545e87a90734c172699f21a61d68e992c08c214333c29cbd0b72fc6387a92513b0f52dd1d15a19e839a63445c42e4d335447cf3196b787385ca7a24634c5dca199e286739ea1ce0e733d43246758679231aa1b350cc79ce988b6a5e28632c34c33d43355530d118735426d8f16e16d3549f11d31e69861cd32da5f8344b74bd3b2ecb5)))
(br 96
(br 198
(k 9 16 0x18912f31e6cd710b2b66be9791a15b46cd7705c9af1af3cdb313163c32c79a5e1a3594bc96d4ec2dc6cd435dda50c79e631e6d92f2765dd811a31a33cd6f03888d3ac3accf0bc9a613614f24419e49972698b69ced2863ca79a633c694cb09319e5c9d618f29e698e711d35429e8e996c990a0b950c6981dccf13e2dcbf18e1420912fc5c88e93e6986998e7983ad7532c6aade5a8354b50428d52d46e8db4756b11d13b26e54919050a7a5ba3a1e65fd4f0a91362dc28d4f4c4dd18e3bc26d3123250c5b93e1e665827a8e93161ce713b5e44ec5b8e753c53cc73ac0a32dc2dca19769d8868a19765c9aa0c5a6a16e5e56f3ac2e53d0b953c54c4392312613e2c4b71ce98853c2dcbe8a7b1e27c834353b14f2c21b34356d13b4c4a984998f18727c5ad6f4f51d34ca70cf0f92ee7988d1530db53cb68695435649e9721962da488ef04d58f2da2fc911de5d823d9326c2e4a919319336c7794a2462dc244d3196b7a7668827a3988534c5b4bb02fcbb3549b1ce2ca6d86db020cb39c4f4b69b61aabb85b8b798f34c326a789f36d3b2e40ef29e7c89193e6d94a16b34c64c64d6d14f34cdb13d2765b8cb0be9b64dccf0b697664c4ecd339d1d0778a94ec53cc7854a5e498bc9232864f811e8ea765b84d493046a9e6994313e7389a89a91a2da508508ef26a9b84799b1af142bba7a26a5dd0d06f1ce48d4333c254584bca7629eb8864c85594da8b289aa1ac087794a302c789e93566cdb3ad25)
(k 9 16 0x246988b691d0b7434354336475a317a16e32d0d3ad6f2d429c7391d0a73ad872d62b25b40acb32d293a3462ec48c39a8633a4297a172868528b92a450ce48a390d31e4bda5054b365eada21a19eb68bd12f32d6f3ac0d9ada5cda551d1d49426e50d592da6884744d93134c9daca4c48696d0950834353d20e1a62dd8b2ea12a435353ac382684c58d35f4262519ba1353ac31e69aca3742fa2dd6562d0d0d196372c70593342b6866d0d2fa0d3435651a5336b69b6a788696d09daca698db10d1070eb5d56d2d57908f8c5a9e41c51ca9a3a5d427cc7a7a698cd8c9b1e6d8dd61c25436c33ca553d6b0153434eb4d43cd4f0a790610d5b4989614753b1872d69e9a617929e7589b0d321ccb0a9a3a2ce5b53b0b715327a4f9d626e17e9dad62fea79ba1a67781529ea3a5e4a79ce5389d864c4f8f9294382be96d27a2768697218f4f45b85cd475b411e33c9b34d1d36c2844d4cb1b623a6994f16d08f34d3b39c674b6820c6951d1375d4cf0a527a658a393d36ca10bd11d0c74f45e88d39c26c4f8ef36c6b1591611b63829a93a1f2b6833d371a65b51d05b95216e698bb8e719e9a84d4a51526da7a478316c799b4d409f20cd31b69d977434eb49581))
(k 9 19 0x2920a13e51d32c2e44a820d2f31c5e8bf0b8883292478b8ade0f35c45b97e53c8c8d185b59b474475af1af5252f32ceb0b68bf4945b85cdcd1732a68e87c9066588e8eb054a3a659ce1922fc5094a0b6a4a7597210d142758a517279823c658b6a4a758a316e7a99e2763aca78bf16527a2624ec9e96e14727691ada2da8cb9a262a498b38c1251965e90d11e7581d65f96e489230478a3906524c59d60852c42dc929228e85389521cf9075a4a4d89d8649d6276918cf2e48382146496e0b7435c515a9884f8bca8e1254f4cf018db32dca98be99ea48649530cf51d31179292918254c597733d073d4d30f51722f4648bf0d32626386999608c9226999e1773d4989c606a9995b4c68354718d309b2dda5435310989a68e820433c9f34c738d13d4851a316d1f48e90d07d0c9292b68b698b12f1f4a197a1721a64889bb028690a75862c50cd1aee7a8478c908f33c284cb0bd1431e668ca9a1ab892f16d464eb0d334434c8e9aab789186a98f0c39aabb850db339d3123a0d348c48c9f2a639c5c4cf3d433c50ce70cf0bd3252314326aa99d62329797606585a8cb2f2a3ada21a9a9d605b97e2a66599e2fca1ada65826cbf5e4b892f2d450ca70b761c6045dcc799b25eb686789f4d5253ac1d69b9530bc9f2684d3474bd0a71430bc996758e310d34cb54c429c5a898a3a2da38c38c7d1791314748b3acc905b85e8ad38c2dcbb0e328c4c4a73241473acb70a52629799628641c2ca5ea464c4db1ce1925dc16abb93e41c48c48c8396a494bd0b54c48e9a67a81f4f5344a905a96217e5e8928f50f905e9ea3ad6f1765a8b934c3e42d4eb39c2e4db0989b62a62d4eb324474d527575))))))))))))
(br 120
(br 159
(br 131
(br 105
(k 8 14 0xe72ba21629d6b0b497b39cd104d844aba244d51620b3354588c12343cc578598af39cad5140812b44dada2345e8498d513611642cbd0c713655ad61aaafabe399692b4c589b09b2f439d6350457c558e729c5045b54706f37e51d6b2bd310c70a708d2cc4d8af0b315a4085d85688d2da62926738c905b533163504e709b57cb597a13a192234ad0a718e2cc58c8b3542c6a08b1ad62d2c58b195e5ea167a8a48bd15e15a366458d13cc23499840aba2b25384587f15eb5a161a2af85596b31624a57a8e6685e86085049b2f4e71632be588588af51c3244e87388d13a548b13cceb)
(br 102
(k 8 15 0x16312f0c72664f98a2d257449460ada468b68b157cff2862c6859761592d6c184fabe4d82ba4cd0b31c18a63ae650cab057a1626c314589fe0c511a7f90b2ec15cbf2cc2845ec1fc468c393e7f96618e478468d10b3314568a113e4582d25748d2cc8592e166284ab0348a13148597e26c2d42d56d24a574af3cc2c49789986a8c95742bd4342cef0979420ae9e646966166528599621e62b25748d2be4f8798b125e57c4f98e0f65f89b0508baa922f4ff29ceb)
(br 106
(k 8 12 0x39c2c65f9162c624cc706293b2da5f9e60bd39c3bd3b08b0e65f88598e55842cc708b58cb593b2ec2cc2cc73a8a798b326622cbf0932ec5acc70f30c75acb4863abe9883784595f31d63193266055b2663ad61692da9dabaac93604984d9661a2b18b6a668589f31c56418aa39630c5a66ac96612a28a564b19664989d8bb27c1265d92526c2ec498c5966539ce7a8b195d068ad2ac8558a3ad27784d8b11cc5644893e14e195564b19a25ad7b0a71de2866896b09b575451672ba5a8315691715145154913b57418f5ac8b564f313116751416b2cd0b13e3cd591731e60735650b13eae96331caf)
(k 9 17 0x2a4950c0a5e5f85f94a0a92fc9f15f1de4981fc9f1634bcbb0c193327c799360c513eae95e2ba5981f56d2c41fe5e8f313109b2ba314ff15d564ab0ff2b24f827ca496a2e24c456426d815ad3d13117a5653304fa763fc2bc4f9d6ae9927489988113a7597e22c4b8b994e2ba5985cd3b0b32e67f93e26c2fc6ccb358c4cc5889b2ac63cab83cd575b4166b396d51c3ad5b0759daac8cd9595757f0730f558c9d8ba8204bb5b4559fe1661632ec599feae82a42663d9425f84094e17e58c8b1662c4eb0d417b18f675a512509a3d4b537ab68c28b332a4cd591951fe14e2cc4d8af312b68b9a7615e2cd6318b2feacaba468c486b4ad2d4614750758ff6fd5d0adb2a62c98875ada2e67a899ab258c8b0731ea58c2d4af1fe575670c496a2e6aea7609b2045984e89b166574eb15e2be31e999731667fa4ab49ce18e16931610aac9ce5984f97628a23e558b32b25296302b5451590ad5a4b1ada574b31de16611a4b89f16d2b2529e60858ef57447cb3244ab0ab2ed3b06292e1cc2d2dc8d98de286428b39592c6574732cc2f659c5496657cb19160de7785998e0b6963116469660867782ad6d31c931491731692ba4698908d27cb33cc5b4778b491a32a5742e64f8bd674ba8b21ea24c5a4bd0c7a765247a8bd1251648d68c32aa498e5d9fe2da2b42ce2feba97a2da2cc778bb2b46741f45685e8ba8fa738b55b5696e415a2f4e715942c8523e2e60a52ccad31c1bc1fe5590b31d5d2bcd1))))
(br 133
(br 121
(k 8 12 0x439a21a249898a921aaaea3a2ba66942638ab097098a926396616231c314589221a2669a61c610e4ccd509b8fe68810e98a92334c709310e2ce344c3a7653cd32fc15921d3129e1369d89516a2b4c70b52cc698bf0bf2b24f9824d8871265a8a90872b4599a28e82765f9a2276598c50c534c0d6568bf15d2845982f8b35dc5653131c9139c2d6575450acaba1522ccd116a34652a3a0b521c4d88f9166682942cccd2d44daee0e72ae8e84dada116ae8669a6a799e1492e2254a29410b4b2ab696a61c21c5c4514ad1435b4b49ce16abba9e29e30e53c6057f32e378c719730e53c8b326ac9972de61ca7866d595fc498c92d55d056a921c6e38d32ba5dc675875acaf)
(br 116
(k 8 14 0x116678db1c60488e367d5d2f62fe614bda9e16638ca796a578bd8a08c3a9e15f504ba97a1ce9986993ac28c0a7a27a5aa621aa2cc718d31929d834d9d30a5ad873065fc5fc99b0a17f7358104d91f36c5eb1223eb582ecd355d5d057b029e86954f30e17e998cf8bfa662feab860b82aeae22baba85d8af0bd14a6785297e1622bcd35051d0b79772d6ae83266db5631e1826d96b15ee08c5aba30e9e8a095d33d71067ad622cc394f0c95745aca516ac0869856a9e2d5910b55d545)
(br 106
(k 9 15 0x8f90e23e538538919221429b9692bc17764d5d574a787310650cb58538c9ad64995e08f2d650caf0af5249d9160ad14e4b8a28912bcdb12f2665f9de2ae0bb84a9eaab8729228f99329c59d6b15e69856cb315715724c6558f29c22c57cb195e688ab8378ab926b6a6611626c538d30af1a626c45b1ea78698b495e2aeca85b54f2442fc2ec6994e26d870b495e688b496d29e999b61931a6ab88eafeae8c98c9aae5fc4e4bfaba15d5d48b09328632a2fe389665a85795732a15aba857aba6885b5431a6a78ce842b162dabb85d8b555c614ae96d64d33564e716315d2fe34c6f1635642c6458a10a133455c9b15eb58574d32d6c9825c25d6d53c2ed6b116a18ac9690539675ad4514557428a5796a59855d6d08b1a229cf516758c26c6148b53c4dca795e9199e1693d4ac96d13d15a2b25b448d572ce5385b4d147447c1c4b3126524ab9232d45fcab99aca8675832ee047aea13764d7f1a657ab208f966bf957474a288f9672feb1aba3362f65dc33a57866936aca462460e657b0613610a1f4509451235243795e2468f8f52cc17cbf88f1230ded7891a3e24624ca117eb185988715e23c459a6b585744c54916d17f24cf55ac1674755d32a5b5574ccc7)
(k 9 16 0x31cbbad253c2d55919f2b214a5654f2c632a9e95a17a15e33e564f52b6282b195aba89daba2d657429e3448f9b61b619a999de0a7324669c614f3d429ea28a7ada8f8b699a69829d750e31a66556d16a19a6885b5814cc2d54531cad55c0bb29c4cc5a85b4ba8fe2bcd129e738689c627a3226f56d1575d4645450af28a36d4f3bcad19ea1829c6689b2f433d1f15e0a7564a79de1260d1564a290e2b2578a2a9e738579770af48cb199e19e5f8e506f36c69b020af4f433d6d0af0c548d9d0db2841a64c5812f4c713708b32634ca763c29c638bf0c736c5dcb38c733d1f5ac039cb55655d18e578a519a19aa7a72099936294ef14f27c53858c8309732658c9b1766782b4db1a2738438a70cf1a2669a60bb9a62ce5b4bf8b69425dd331362d6b1a3a63aae6085285e8b396b2be7a82aeba95a5297716b58c58d4516b2bcc713b15e5f85dd311ea0f55ad4315f2bc2aeb5ac6678638af19e728578cf2ea688675671312b62b656822ce359c31d6318255d7508502bc53ad671b3a655693352f))))
(br 143
(k 9 14 0x6294f1453442b24d855868ac6bf858c9b0b6afeac96629ea18504ae8a650cd33542fe5d8ae9363262b4d32867481cca18b3474c11890a798e11d2b453860936698a78919733264fada19353c2ea4e95a0c1474d362557060a8a564564b5aea30e15aa7adaa182bca70b68e60a75b4c726c28a578c614e57453d430a731c5b4ae8a794e26d5734cd50c7193504b58b5aae53c15e2455d2ae326a09a629ea19d26d8ac855ad615e1472bcdb18e0e614c47891ad615ea19562ba11ea09a66a81ccad55c3125ad4128a2d64585889d95634c2f45fcab26c2acaf574e90cd14e0db5145ad3b0a73355d056a8a334d1304ef0d10b68fe10e549b61a21a24d9ce2ae15736ca9076952b6866af60ed4c4528d117b334c5624d58b58e65eca3836d892daab8c496d2f6738fe5f8cf0870a11522d433454a9e2ce5299e1ce4d84d93e2ac8b05893e2441dc7393623c1524d8b133c1a21dca392226c475572fc2ae1da53c7727ccd34c34433c4d9822ba4742b68e95926cb305a93623a6895d3541a24d9921692da598bd8cf26ca199a2f61dab697e08b1a28e848a761165042b4d126c22c5dcd115a2eea1957334d325c2f6b38b68c2326a2811a33cc5192136274469aa37aba1a613b29e3798a1aa2a4db1672ba166b699e0812bab496d335410d519e11a33cb312a5a82da4698959c748ae98a3348b2bcf3)
(br 142
(br 121
(k 8 14 0xc118e2ea16ab88638a796753cbf0ad31cdb09b33c55c599aab482ccd519e31c136509822d55d039cab952ae9a2c482aea78a90b32d4cf0b519e6a8738a131c39cac96718e68af62ce2fc7186885096729e15a2664297e609b60bf284d515d14f39c29e50aee16aab8bb91e15eb399e1a5152c085a8ad39c2fc2a4a155cc70b397e33c3ac56cb539c5ad590a931cb35b455c55c7fae25b433d5904d9a23042d4cf16673a8615a30e2663444faae0d155c932fc588a795e1822ac24caf1523445885795a63853cc109b2bc548b133cd3)
(br 119
(k 8 15 0xabae21a2b6a860db55c9d91e1b64eca18abab2ce86886daae286a7b2662414329eab9b62ad7f068aaeba8334bb0db156a18a19a631d6b15728417523d5f2d60e30c723c64abe2b56d031d6b57c5688f5a42c49daba0c933c24c7393b2ec32424cad11e6984d85d4c923c5f8b495a6daae928478eb1a22ea15a61ca396b5a45ad5b38c55a5e17a2fc10a2fe3792e5085f8274732665e93628612e9994e2d25cc53d93286578bf8ad96b14c978aca622ba508c991e50cab0bd0ce93b5acc9853aae988af96b2ee4ec2f55723c2bc568ab17aa18a1849aae589a66a8574574ab12e26cc919e1922ac9997e1562ba4185fcbd4ccc709d8ee2be9e82f55d33c3256b2ec2eac19331332b25757f2d62d6176b8aae17155d4309997e2bc5dae66d87384a9aa2ac2b49d157276648b59472c455ccf34ce9)
(k 9 15 0x50467852aea0db6255d0cf5fc284748609a633c3a434cafa665f86794eab813e3256d1a65f8a382fc5389534c5a823cd32a5570b5624cf0284db66c2a4b6a8e1b651d572ee63a4a16a57d2f05b52533d430539332843121a2608a72a4db13615a2d4bb13318215aa78569a269826c578579666886897a26653cd31a6688af1562cc2aca716a14ea7982a18af8b692631c4d94304d98e56869459ada2da5685b4ad5d4ae9a21a22ccd30539a628451d670d32cc29eb6a861a6af982928498c71522b431cc115f28a68a5e29e36c26cae8a78cf5eca197a29e6985e93a17a2beae94212a0d35752526650c34d4f304e90ad14e2ce56439966166578c38b1a665585a93314e5d8a7b2655cb4868ac653c16ac5abab68ae94329eac85b4db0b524c63816692afeb48ae89355c50cab8b563d8917f2861262ed8f2b2bd936286af82cc5305e9060be4faae0ad4cd4309515aa786785eaae19ec994326c55c2554329cd3354e71691a216636c36cbd1923341ce2e663cdb19eb8868b3a6241d6d2ada19eba982a1823d691d631c2e66785698e2ba68b12059ae268af62e65597333c598eb02cd5d2344d9ce1762e65a4c136c30e7a99d2e6648b585992e302558e731d6d0d109b33d5f0694db19eb69892eaa1a4a2862ec75a5e15e2be26ca18bd33c3045e95916b5d45758936c17b64cb59362ccc73a4ff)))
(br 146
(br 117
(k 8 14 0x5487a99d1ceb8ab635ab1a8260456c58ca099aba8304ad975173655992e22b62ee32439d5b1824e8538812e26685385398a2743bca50a53242eeb89822ee54aaecead20c719ebb8c11522b66557117158c2d4608c755cc28778d30cf2d5814f419e0f32fd8704fb023d4a704098a738509771ce63a9e0c52fc33c4f8b998e0b3314e73cc18273b4e23d5b1a758c63c1265a8c7182738c785497e5c4638e727c2e6678a71a51730c548c99b32638639cebbaaeb689b18e678ff28e60c30267826d232e6604af5dc5dd3b0cd94733c9307b36c30455c6093b1a318ec0823c7d0a111a66b3ab685c48f34c9f0b98b998b18b2e6bbb661262ccd3ada28ebf98a18a4d8539a67381a724cc515e678c19cec48314b695e2842fe6296d39c6245f9774ec15e6285b4cd2cc24c468b699e26cb50c52a5813cd5d)
(k 9 16 0x53c31caf071abe3442ed432762e62cc2cd6931424c56cb315b34456d3b2ba4d9692cc6a8c10bf936628a38b3ab6469a22ecf50b331c57cae95eb694f39c2bc2da5983f85a91a1622da5aa86719ea11e6699e0638a3966344f513b60426c2b4598d13d56d0ad53c579ce2ae669a607394f5a4af14a15a1a6598b495e33c639ea334db0ae99a0a7ad2668a7aba5782d25c4af1da3354f60430231caf0c795e1662ce67b025cc2bc628aeae66399a10273ada0c514734c1226885798a599ce0e0ada39d5b15b59c5ed470d5b125ccc08b4ada12269aba5fa7679829ec08b495d55ccd1231231cea795e1ce24628e6a81a65399e28e48cb111424c574918cf2c42ed7732434c870ab9aa6d99ab68af82bc2144798e588a512f32429c53cb133ce30af1922a423cad34c334648a515215e6a8b495a6d86d8cf2961b6ab9767a82aebd8abb4a2aeafada2be1c65b466cd355d690a915e0d32bc4d96216239cbb047ad255aba9d9de2ba1664f4c70b896d2cccd05a55f2b6574cd18e5d85a53b2ba0a91ea5998e0c70c7624b31de498639361664f8a70c72ac31c5595e2d212eae84795f2c6574b392615a5784f9ea5d9a23263cca18798ab166c78c792615b2c6598b19767a8498c995629e918ae85a93756cb30b69692cd6309b57d8105a96d16d31cc49432cc574b19432ac5749b0c48f65dae66784d8b315a15d2cc0f65991a65429e3d8b35b426ca18b35a4c508d0b32d2c082d48d13e31d6d30456c5d4b39692cc1661664d8f6ae9a27383cd5d0930a93ccb198e126136b98f32c650d9f039cc3873b1eb6b820c15b456839d6d2cdab0cd6553318716623c23d9708f59c5cd4314339c2bc599e61e650c9b0ad31d6936cff))
(k 8 12 0xae8ad2bc15ab68af38c1570e35ad6d2723f8ca969314cd0ab91e093162629e616a749d663855c55c6246056d28455cc508d1572c543304eb0a53a42ce13eabada5742ba57ab226c21c598af0a153c55c9b3342a4b694311e29e2fe5cd5d2b2162b698a16d26ea7936759e667834ccd15e053cad61d6d0579c62ad7750c57c2eeb5ab218211e668578bd3ac9daba9c84b8a78a494e6985e8a736c17726c5709136c4995e15926ca798e18e2d69d9566a8e93bc2ea31259ccf15a31d390cf18e50c2ac678b99672ec574c75ac50c5dceb17731d6d3042d46785acbd15f4f4c716b61c26d4f3a453c5a942678558933143149b1a227c2d6a48c4aba5985a95e0b5a9262859cb32a4c73ccff))))))
(br 156
(br 131
(br 105
(k 8 18 0x1562f2a29ce4d9022acac98f2be409ea2bc1027a8af24c588458c29226195a1ea16658cb10b4962a2861ab20c32b4af234ae8282409592b49d057a1657c514f304cd592b45795633c9502b53308d575592c651433c498c326c30c589d6608408eb1862bc39c558559ea06922cc32745bc7586749157454c2c9351027a85655d2bc8d159055a264e8c35f42825f429ca0aea4095a6283bc9314157c564af0be8d22ee57c5745bc8b58cb392209d3142ba6292217d55c7156411659c912b4c30b1a820d22455d2ae0ab4cd590ad15e2fcc344c09d1c456ad216f5645bd854cc5a4b7a820e218f58d415d454cbbaf27a97a2ea5f42c429d7d2b2091564c36646345d5592fa5e8678c31561225e8ac95eae8588be97a1e6998c7867916574ab204cd)
(br 103
(k 8 13 0x7f9730af5142f25e9ea0619161ea1867faeaad8ae97551428aae95e2baacaf609506d2c4a11792ba0fa2c45f4ae9426197a15d2865087a98f26ccd0a293652830d43282122ae8aea8a5782f4c315e9798f2ee5757b05e8f53158918f15e4d8a095d42c5ccc797950ca302857342c5cd5f0cd1ea6298eb1826aacae62b2658ac9fe21650d630bd2942842ea5e9733bc6657b2c650ccd1451535e4b4866ab221650d633d42ba2ba9aa8a18ab182164d573575592865785d4619ea1ea1ea3bcc322c60842d5918a578afac60ed2faa28f50c515d33457d7d1daacae663ade28a0bb95d2ed99334334c10508c156427d7717a0a51e4c730c136768be84d8a131cc358c3b430c7919a186186b18c59793d59905dd7d3345755915d514c128d57)
(k 9 16 0x22617a5f459ac64b863d132ee19930d5915917eb18acafa998ab977133564b18978ac9de619761020815d5952b22f26148d1572b2be8b19690bb116be84d9a309750453858af2ba97a758af09f17e55cbf8af2c62e65dc348f30f25789b122bd9570bb58d3b08b09758c57cbb17b2c6578579630bbb3aac8ed244c30811662be458acafe2b6b18b195e304eb5745ccac9530b51773155d0eb57cb184f8c32c6ab828234aea1772b2504a9aea3e8ac982186ab8b395e186b197a638b389997f25c25c57c8b5ec07a96a4092e27c5e9630c3305571630b32c67f8449ea5d8bc94505e98e58c519fe2ae13e998a330c2b258cc3314ed15e17957c2356309b175116af9352d40a156d7517554cab82a6d4aeaaf850ab211a2842fc9b58cbd0a128a2cc2cd593045d43b57f0bd1dabb85d4ed5bc54d690ed25eb195717f0a15dc2047d5740faabafa33a2c6ae97d57c2ea5e86091aac98a759962b2276ae86593613e234bb8c355c11a27cbb17e196618c757c0ae902658aeaaebb8afafa58c122aeab213eba98a176a18ba8ae9755ec2ec638c357cbd15309790217d284c317d2c4c51990a119613e53abe2bab183cc61aba6291a2a62f6799360ff2de598479862be53a86758be87f8578c748d5d0ff4cc1f4858eb1462a699899b0e15d1f45397d55c5793e0a7102ab891aa65882eeba99556c2f4ba99556426e57cb9ab2ae8182b9aba2be5dc4eaaebe8a98aeab231c5dcaf48cc33bccd)))
(br 137
(k 8 14 0x2d672813e7faee639570c70c355c28aa79962ae6a9ce1aa9b86d86d86da9e63856855c935746d8574b1b4255cbd0d563c58cabafa73852c39c63ab6728ad95d36cff6242ae79855cf315e9b89b97e17a1d6c2a5e2ea13a54cad9591595d59d1a930a2ea54d9d1672eac48b197533aac8c28c78fabc97a2b21856f4acad258c0c15a54f52c304408bd55d7d18753cbf95725c2c6638bf92ead8bf9660f616959cb32bc23cab94f3ac1542feac8d260aba7398a30a2bc978c9ab22e6b5a6e54c19d2f5792d6ad8b9ac62ba54c97aee1ca4bcaeade638608a50c129c5d86392e14a18e60a6e27d570bf1372bc6da9e2ba2bc2bc564c10609964b8ae822c57982beac6a78182c9ab2638638ac98216a314638a79824b8608a792e53aae73a1615736c5741162ae99b5eb382b4608bd23d8f03d58d6147286093a2b2634bc97a1ca12e5e8c15f42c42ae6093a1225eabaa79ce2fcd3)
(br 145
(k 9 14 0x2e65fd5d19530cb5ab218d32abc9ea1862f45f4cd1dab18ac85785cd0b1732bd592c6638af9c6071136638c514e7586546555d3ac58ccd0eb2be1d6aeb161b35747995f0c9ae62baaba16ac8ba97b2ae58cf533d3705eaba2f63ac57c69c609d618b3d469d9d5656f29c2f4758d354c21d4b2be7a93b075ade0cb68c3d469ad60a13ad5f30d5965c2ba5cc32c30cbd19d2bd6f564c7169316316afb0e0619933ac51aa656cae8af0c30af186b796b5653701f4b10cb2f4eb14e0bd5ac3549d83e99628c18a3e9d6ae86a94e5786a8ce98a14e5e9ea24a0b1332928b597aba9591952d6be85e83e95e2e6538b7996ae99a19619a32c57432cad99ab780b266ade5d4f528c33428ccb3ac5ec518659d62d2a58ae97b564af15b0c511e5784d8ad11e5e84e8cd09d2f4569ea69823cbd1592b42b4a12e663986bb9de2b61752ec2f47a986af85ead21de5accaab2166ae814b28c2be59cac95a57b3a618579660ad30c57976728af8ac8c7a96538bda6e58c52cac9632842f56716f17952c2f5633d42965eca194e1823cd671365799e15d2b2b795b0a159c2f4568a157cc71592de1a3564b195d2b6bb852d7702eeba97a539d62f2b1abe26a0a7564eb0eb58d97027d5b19a6556f2b22ba56caf8cd5dcb198e32619d312bc8bc9daa589a98e58d6732cff)
(br 133
(k 9 13 0x182538b50a716a7a95d15d0c10c534ca716a668468b51772c43346093e1b57d2f26346694a0c7304b19421a658cbd30c31e478aeab616a26c53ad23043d4cf060afa0c12eeaeab22ea5a45a45ab1a33cad9eaaf9ce61d572762ae61ccd0af276b79850f52ba2bc66aee2de2aeab8bd29ccd045ade55d452760b9adeac8ac94555c2ac63aee6198215d182ab85192e0f528a568bd0a32ee30ccd18263ab607a94630cc70c757c29c304a3060a8a4d8539ea17630451986ab8ab8e39ea62cbb8bb986b799e7785dc5ac5dc618ba9165e4f531d5b28a1960c35dccf05cd75504618b9af263ac60b55f4bc852860828ce50a52f4cf5f4ad829462aee58d6930c0cd5f432accaf2bb94eaba5e2b616f1732deae95e4cc4ccc30a519eabab20b599ec68c6aee0cf56585051ab2ad831d5b0e3294334cf5d4f54dc2f432d2f1691854dcaf0abb0e22c186b78c7957196999821b62ee6585a4bb99a38d5725c25caf3bc6985786a8579b617a2bcd31452b66592e304e70af19615e7a81cebe95d2bc28dab5ec5746685dcbeade5e9a617a1cebe857abab187187299a1ca304394cd28c335630ae986334d307298618212e6194614a25c5e8cd58c334d35f55733d4f)
(k 8 17 0x67853ca98bbaae638c697d2c657432abc8669a65746557d55c26a3155713558c57829557305770f52aeb78304b18af18f5d4c54dccf3ac30456cab8598af574c5091684c38bfb52ae99132a1b32bcc2b123b43661a460abac686855d32ab485a8c130a26a5795d5f54f0b39872eeae8bdabe0adaba4faae2be32aabaf20eb6f4caad29d857c57d8d11a15a4e855cc7b1a5aaf20b56156915f5d4f539c2aeb598f0c32ee2d6c28578204af6f5690db0cf1a9304c3574574cd53c19aba9850c295ab482d6618ab9766699e7a8698bd97725c608618d35bc34c354628bb99a4b8c155d3b15d17d177574cf0c7aea55cb495d33433c4f8c311a2ba66982759de1a12eeaf8304cb8c7aee1b95dccb58d4315f286b481823354358c63ace163614638cf16332c304102e099a1eac2ad2a78136638db2b46082f2bd91a66ab607d19a6583bccd1b69d81f46396a304e7574ff)))))
(br 153
(br 131
(br 105
(k 8 12 0xd518a156568c93d41476441545d3d44897a1e64d85acab14917abb879a8e668304e7192758335671e637eb585e8c354c17aa989355c3545e89363ca397e16d2621867a861afa7385b4c35ac2a61ea54db339c54dbf0e769c11e1ea35222c8d1bcdf986b5b0e3160bd26c2f4eb24d8f02f4eb24d473bc18f5251302f99a2b2524f517d44d771aa2ac5e9ea334ad1aa524ae95744c6556342c1fc57423d6b44d470f50ab334b18eb54c11a7586699662c55c913cc334224564b5a92468314a31527a84585dd491dcab8b59125684887106f234bd30d6f)
(br 96
(k 8 14 0x5cc758688eb196b6828c468ef10b634c2ab29b816730d6d19aabab60bd11a5bd590ef27c2d24d865b1a9886a8c35b417a6894a17e13e30cef0c7ad2b699a0b33246187799a0ef2fe37996336b682849f1965f8e73ad530cb02ccff39c75875996cb85182c57d2ba759de3029a87f8e70b132c13e6586592610a5f9d62942fc27ccb0bd2accd5b54705aada58c2fa738b6ac67f8778598c339d591361ce30ceb07fad25b4cd50c09f216668c3284286344ff1472162c46a9de1fe42cc709f1de61ae61d64d41bc334ab13eb685b49f30c858619473bccb0d5027cb89de6694224c68b1e0b995b2ac8d1161564f8599262ee619fe152899a23ac3bccb39d45)
(k 9 16 0x10b67ce717ea294359c59cb5aba15a42c558619e615d2fa669fea485f8558c35bd5b0c597e26a3ad6f54c2d62d67faba37eb78c0ab654d3709f0ef1d66587597e2865b47799a1ea3bcd551c1592a6628a997a18a599ce06248d3fc569a25d8688eb2fc2f42ecf51692a6c58b4a2626cd50859de2b654ceb1e666b1e19218666824cc33545981fe5998a73839cf50d50a939d1309f1473bccd0a312e6199617b5742fc65a8e2b6c78514a19861865f98f59c186b38b4b5e17ec7aa645b561963243a4c30f5089ada6384f8971262ba509866a81fe4b98a1665586296211e618bb17718644ccb39c51c7989f1471471132442b4f51d6629ce1372a67396f30c2ba738b6a8e30c30d591472de1cec78ad92617e429fe16d54ca49591495f4f5344186b78e92ce638a38b68a3a265249113619624ca498631e54cf53548b04d98a18a10a589d61772b444c7f862aee15b3fd8f2ac1d62b25a4ff314bb09f2cc2da758ff2fc5cc3bd572ee619ce0c53d41967aada28e42d131361ea7784586293e5b4779866a8c68658a3a265cc63ce75b4156738c35dc15a618915645282ac930ab31a122bb856986738853fc6342a6c79772aeb694916d5641757d3d4d119d9905b4c798a7385ad6d3543fc799771aa0b3956689ce2ee39cb98b99aa6187787a98659ccd5142f43bcf50c79ea7385a4c53ac2fc778d5514514cd54c39d4306f57d2a6514d10c7a8a6a8be953334b682ee668d11aa24cbb0ef0ef3542b4cd30c2cc6a88b09b334bf5ad4909f1e607a98a5d8eb39c1de27d7d1911de33e4fada61875861ada5faaec38758d799663c0a4afe5f98e23c5fcbb42c2164b8c1865952136b58a4a165f8a18c769c34e858cfad6478518c75dcc306a9663143665f4c50c563c11689a165f9ce08f33431215a479a2618a306292e5d8598234a908b12e599a22825d9ce093314bf14916d504c73fd63)))
(br 127
(k 7 12 0x851375645cc5ea8e14962426d8d189524acb0a5e8b98a13128e828cbd08f34e738a4ad6ae8474c11422ba648394609364d4c718abf83bc4d98e2ba608779921ce62b2674817a4b9b6146598668b19b629ceb0c130c34453caf8af94f5b4c12c673a860bf98e39e0c12cc314ab64ce75745a430c629ce11e6d86d85fceb1ce181304db5b4a118f1ea51a9e073982b6815f5b4e7305690eb1695dd6350d2502da8e8ad63c6694219a182334db604f3)
(br 119
(k 8 12 0x2ae6a8a50a561429e15d53d5715950c53c285435b4c30b69af0c55a5572d61692aeb6a86668b5943514c10be853abe30eb7a8631a2f4e90a718eb5a620428cd2b42a67593134d5708b30e39c54c9715f2fe56531063ad6ad8b68b8ab60c319c334d318764d6955cd506194228a18e4b95a12a2b4c91412f42fe55ceb2c432455cc3294e90538ac96d2f4508a94c54347463475866d5329e066aae286a7982d0861860aa613ea38c593ea3860b36182a98c355ceb0e718254c2855f0eb51cc5b0ab6829ed091a28e6689715730654c32c508a951ceb5741b6ab861a962de32e658c5b0e16d1d6698c5b0e0c95b4c155d530cb53c53c2ae568b129e7a856982474e75a525)
(k 9 17 0x34c1825489b1a66d8c355c51c51d57196b590b0ada6e304f30db0d30b695234cc118a4d5471863a47985754703d8db5b45e49f186ab850a9e929d61821593542b260aae858e303a57f54ceb055c9b15214255cb19d60ad55c929a66d855cd35dca9a9e0a518250862a6e5244c4182a79525e4b690b55cf30216abab26094f57c2da30455c4f9a6928699d216d3040cb2cc2fcc15acd344c1d6608b58cb1523ad6d2be4d42fc4794f34cdb04f996494e30bb9d679a8e63867c2d4569891844691e09347498abe23a5f84d45084d4a1575891622b54f027d4529eb383054526e52cad84faee18e0a918e34c6f0d363d8953d1d05a57d2a42b460ace618eb3cc0c6ad26a8c795a4b8569810c156442c4f98f564d32bec682f4c69963a5a51312face82d456afaca82d4608b15f42a46998f0b198a35e69afa568beb2a675690bb9962d23955f17742c28e609ab2d2628859aa08932c478c0982698ad8d315f304e95742b4698b18cc95aca9ab0d32b66a853c4b30417d30459cd51b32b54f17d57c1a656854982c7ad2b6a26060a1613e698bf0c157d5d06591a2ee8585e8c115a69ab21821822a4cb0a735432cb50d30a95e47057d33a56ad21e616923c53829d6931ab382358d2ba509820d329cd50a786990a2d56933256ada8eaae2fa63c5a432d633d436c60898996a786a8d30d3186a781b632c618a753d450a7046b1aa7ab20a953d6d0c791a47982054ada5f4d2a620a7304eb17d5dd5f475430c795f0d353c2b57d5a42ee142ad82848d304768ad1955f42fa458c15a54f30c32c53cc708b2d45885a8ab34459815a60abe0ddab64585688d3042b4d353cc35b4186af94f0ad182698af8c38d515a30468a9e2aeccada16916a2d260a9e56c5dcb4aaeb88af8658d1182468599a6aea3a2da29c4d4a196a16d2baa39662842dac782857104594229c61c815b54f0b6a9e574a997e17d53d69314eb494e7))))
(br 162
(br 131
(br 105
(k 8 13 0x4a84d9aa12a5784a9521570eb2344f56b2142242bcb111a244d5093304f5224d511a2c4498aba162ae7395a18f16b5bc2c55733c2cd532166694e0ab5742545886a95e468a91672de0af59d7117158c538b492a0de5495aa082acd50711362453d3544692a09b2348998216b4f4b107396b24439c39d8f16f5ac62d473d44d95a16333c408678a723433c4096251c2b4f30c5ade366bd9566691611a1de6083a88d1126a82a47a8e70892bc6f0a91672bd6b2b22ce152ab9261165f42f6bb8bbad6778ac857ad6b7a92568b785648d1122d6569de2bccd30c047aee4899a04b2bc334ab2b43348d08f11a7985792615a16b24c7112222415e4499a0e22b48d30cd1)
(br 99
(k 9 13 0x5ad7d5e4e915aa487ab3a16265ade1aa34465ace14667c4da3e19a3a424cd50ad3b40d542c67c7fa6ab395b10b1fe30c778588509863ad355bc8b6ac2ac33c831772cc5dcf307a9564bd93085ab215644d6b0ad3cc37abdad6d799b30c28c64cab1862161bcd55756f0ae97d2b2b78ad2d6b983369ab565b41a2548aea6ac98658c995619e354b31e630d7b59caf2166a8ab19e15633cff0d12940ad2858108b5ccc30ab32c564216bcacecd90b10b354bbaba2eea98559811265cc65ad61261364f85594a76b262fe5cc27c61aee5bceb0bf1e642c1ccc30b533c66c1d69aaa615366c9b09b42c26c61aee4faae6081666796a0712d4e90a93442a50b0bd8b316a678a49aa2f268ada19e3545d0c31de09b2f2a49711a21c90b1791a2b699a2da0c356cab861ad65ccef0bc96d344618e204527ca92b47345ac9a9522b659cbb96b5ec2a6678a0ace5e56d3b5750d799e1a22fa2b4c317533ca90a104b9865e4ae9aa17e6681865099eb9a161fe33c859735b563)
(br 117
(k 7 12 0x135061942ae8a90c32cc51c30d6f22c8d1353b4c108b07d1262b655d7d5d4c32a46089b16f182468af2d42825985059d1f41f4b69472fabc96211618230e4f845865982469755b41fe59859986a18458a994e0a11595ccc107d5d452986778458458bb98261c9f26ccd)
(br 171
(k 7 11 0x3ccd11aa5f82b4778a939c226ba93e13e6096332c4d4cf90b2f623c3444f97e336b798615327668823c4f9a22a6778bf30c3b45883bcc130c30c4f977216ba861ac66597d1da335751632fc2d4b10cd0fa152b19861862c4790ed16a3345ccc3304cf28c3b46a8cf0cf1aa39c76ac61de58c4f9860d130c6a8e761c106bb8b1986186b58618d519a8586a8c339d7507699e42c344344ef19e618e710b19e39ccb304bb)
(k 9 16 0x3bc2accb3341771fe5ccef334c30f317e1ea618458ab11a658659826881a21ea5a8e219a3fc850856748b0be94a74850ced19a1965256d5d42845cc659866099e19a25e6885fce70d147c7f9661365f8738549861864d90b32c11e6886197e0d150c524c797e17e5485fada1a72eea1ae62ea30cbb8e95eccf0ed1532162eebd99e65946b1842ccd0b51470a959d7933c5e4d516730cc386588d0e25a8bcb3a27a748beaea2a420c5599a6784582b59d27a262b6a92177524b30cf254d55ac2eeb58b5ada0392b5590be8ad39c618cf1aab39a20fa0de12a216cead63263cd4735412ace8d53445dc6a96b3341f45a9d2ae8354a48a91ce5dcc3081179644ae8a19122ba1062cd6b0b330d7b0c12a4cf05ec8d33c8599618633c5f45683799e549a2b182c4cd0ac8cb2d6779861732ac14655aee1ec97850cbdaee2d637828c7d14a9a98668842c658aeaf61935dcef5ac23477ab22e63cc37b1e2da3bd4735416611cf30bd8de5185ad7b30c6742f2aea163229a8ceada4189a8cdada42d9317d2cea182248b1a226ac98b693509542ca30d131ea1956179286644832dab18ac89a8fa63450c8599a282b683fcbe9e64d55d5cccf5bcaf008f30cff56cef07a9deb590b0c350c3461debb91f26a5581fe44aee4d4c30c12341f4ba8ad9de11a6093e688e91ce2d62864990b35435426ce717508b354cf1861aa68826c58845982678618af34433c33d6b35473a861861160c7936458ba294cf1968581dc1123eaea174cf07d32ca958c07d2bcd10ba1de1da31ebc8769861ea1da5f5495accf0ab07d15e6785dc7d30cd15d403e96a678ca9ce3b57517527c4699619510226c589962ac26ced19a1a26195a0524b1ad6be8fa574e90b592a12aae82bc67ad62d6688722ba0cf22d6b174d55ecbb)))))
(br 133
(k 9 18 0xd35dc095354a72c6579670f507a865afa4b84bb1eb18af50c1623e8609c31bc63828d750a3304b50c730c3946094e05b05120c7d15d35e284618de27c5d4b52ec1523e83bafa38daf1423366bd671960ee4f9862ea32c508659ca5a85b5ab0c128c136548c158c2d4e317d15227cc353c30428cbdaea5392e1ea30c3543548f29cd355ccf02bccb0b30e51e6579aa2ea5f8579b6b78c397611650cbaac61aa32674859c6f11623a538af3ccd30e513e2ec0a31f4cb16217153cc10cb2d45cc5a976146304a733c2ec539b616233c324678cd29c609a6ab82ac589963042d4539aa63a3e1461965dc30d8750c2b661aea5ac3a4b5af62ee5d85ad6f31c2b427c6599e0a130c5398214a30e5dcc319e29e30c5398251833c528c15ccc706557517761ca71820c150d4f25d573bc3a4575630b52eabb8262a08e52b45a8d518215a1622b45a92e3263269897674ace0ad1a60ad22c23cb514ec9ace7994f0ad0af3043558750c14e0bba9e6595a4b8c71761962ec56cc72d42c426cbb1752d4cf0b50d3226a78a73055739c19e5ed7707295a4c45cccf31c33c5d47287199e2eabb8c131cc3ace2e2a785d86598e5bd69065830d7d1713d4970c35dccf0c330e578334beaf25ac33c2b57330cc758c2943bcc30a730433a2b4e50b9ad612e61aee304c7053ca51f45d46096a29c146538b53345cc1f429c5094a4b96b30ccf55d2f)
(br 137
(k 8 11 0xdb1d6608578a79d6658758b59661ce32d570739a26098e2ae15e75a5e075a5e12f31ccb2a415aab859cf32ae0ad5a52f2a453cd539c3cc3a57f2d60e51a2569520b31ce5493132cff5ec30c31c2f2b7a8e18eab9961fe28e54aea638a79472bcab9e61e632d6f3fc7583ad4731c5ad4f0d118eab9820d12d42ae3457532c14f31cf32c6262ab95a1e6382574b88d155c2b45a94f31cc139c182a79aab68c996b0b119331c2fc4faea07697e4f8ad1aa2c55717532657a8e0ad3042c4568a79821a23ad8f55c63c11ec7a8e55d7539cd3)
(br 143
(k 9 15 0x63833cb11821a656b262c618e2ed7b1a66a88e9522d4589363542c4d30d30ad93632e69996196b695a0fa2b4e9087305750cb0c72a52f02a4569a2304970872cc14e598cf1826985a9872ed430539a619326c698c984f9463361a28e9a61da345533045b4d555c10eb78af2960c164c3055355ccb14f157326699d214e2b4326539692cc60828d571a667a866d8518588678c157431cb54d44d452c2c427d7b1525bcb316d28cb1996ba82d2bd9962ec152b4ac6978304344af32c59829d4b36c5642bd7733d433fc09f55c679aa12e354c3a862ae97860ca999a2acc117918318351c9d9963067494330e458638af15b28c043aee568cd5d4cb0bbaa62ee54c73ad233d430a595628c5d863aa697832d2f09f54c294609b63262eabe99eab9a219a5b415aad9aa3a45cd2f50431c608af1530d35dc6d81a64d98267aae1aa19e588c388b1a62bcc908b304e9574ef0d10c38c995e6d8d55b4a182c4ae82c4cf3a45f8ac94735422c6a992334af5ec33c14eb99822fc2fd8706698229c1826884d9522ee4f99618226cbf1312b6c392eab8588097324588c12555d0b8885304688a93b42c48d06094e0a956c3255725cad26c3444a8d51520de22c53982102588608b133d1d0b113e2fc458ad09715a2ce5dc5693e6885f8609a22c427cad55ccd05ed6730e3782346495a5382b57764caf34cf3)
(k 9 17 0x609fe0b19fe55ceb32c1fe6598e063aea58ccb18218618675aae73832c54ac64b8af12f2ec21420cad136638ad9860a932cb304bafe6a9ce1d22ea5dcb48549666580a932c5995aba8e939cff14f02a4bc996ba8548e92ea1a2ce9e67f95719d1aa152ba8e939ccf0e738c2a4bc8b79e616333d570ff3a42c6bca5e75af60e939c09f304e718e12a30ccf14eab8568ab99e13e2b4539821ce33cf353cd30ab8bc92e34c0d33055753ccf0a7a5e57858c16abcaae679d61a21822c6bc8bc99eb397705a963304bbb0e2f2ac87583457f3042ea304d133d570d31712bc53869aee12e2bc5c58f07d12abe99ea79ce1792ce2f2b78bdad6578608196a799eb38e70579a2bba9616630c33cb999639c39c9758c5e4eb3fd430eb0a1068a86b98af28c50cad01ce5d95a30d8706d8cd61ca30a334c754b88679773457555c2bc75957027d57344d18759865ac15a54af2ba850d7729e0c93455734ccb0cf1772ae5d8a996b2ae19622c3acd30d333c618aa588ae8698699622ae5d92a294c9064ab61ce63863aee34cad3a45cc39cc70c39465d5570ad1432ae33c9534c53caf354ef)))))
(br 171
(br 117
(br 105
(k 8 12 0x47433c65962302474b69821825f83129d9961268397a19e39c5893b3143a428c28c8f3bc2f68398a17a5f98613e1362a426ca333c738bf3b431c4f84f8c72da608b10e930c778e717ea78314cf0c52fc2fc274ef18e08d5b53516d63c9d91e2ba604e927c28c4f92a6087786197e33c174b684d93a2da76aa613a11e31c5f9da4f8604c123410a7788f0c727c26ccf17e8e9529284794309f23a3029286533ced30423a6092a27a588738ef19e1626191a18230c9d0aca0e08f27ccf1b666839c67afa13a39d25077a4a468cd314a7)
(br 96
(k 9 16 0x12514e15229d5f0db26c9a8c52fc152618284c350c3b5350a109b18a0ed1dca111e91ada48cbd1520a948d4326a2624d8c529c57c5093518a26256429d6d50cb517d3124d450c50ca72f231450adaa784758912357c2856d18aae84a8a508d3a4a1813e5dc8f4d4a90bea6a03b91aa3942196a1ada16d2a4c5494cf09f0a130c324a98b12fc2a64c45093e2be498989866584f8c329d070c32861525f82544f82349f5b4549426785487129c2f42345485eada508508a926a988ae8379521daaf93527c4d48991e17aa199619e6745395d0a71da5498a73829d53050ada678618b52ba16a4d84d94eaf8c09471472842ba50a7a0a151d6d29e18653d312a453c7699d2ea16a126c0aba2c45282e86d5b4c50b6a6223c24cc516d14e2da4f8a549429cc318118a5b55d0d5ae2302ae862ada58d4f4d4c709f17711a27c418890a132cc317d06d94619eb984e94a28e2948d09d14a61b020db28eae9752e26683349f14723466ca517330d6d49427c6195329cef)
(br 177
(k 7 12 0x58833ccb6252325e0972f4cf32c284e911e152978b697e31c31a5b55f19a1ab57d7d15b2fd0730c19e274cb31228c32d7517d0935d42beba986196c4a0e76836cbf13531c31d2f0bba7a5c450d6d17d1922da5f4c59522da6285b4c56053533d25)
(br 186
(k 9 16 0x29d95042af25e95d0bd1126185e9da18a2c41f439cc52d41525f89f18e7683b4c530c2fc638c3474750cf1963140fa5b4cb18a1714749799e5a841cbd30c17a658cf14931451c73ada768a38a48ef0ed51c31c7d32c6d83e99e19e62aba508a395d0a917b654778ca95d315490c08fa9a98b18750d7d023c5a88532ccf17e3bc2a52f38c2a4778c5286054a862b65a8c566431d5d5b456cc886456f16f314dc98f342b683bd6d16d33ca50c5186c581f4c90ed2a41a16747d1a15b4c56540fa294a9605354941426580e25a8c314e0ed1c4bd33c58a861621252d4cf0cf2f5350bd09f17e669360cf0a199e669020bd39caf8cf32cc50c3050986574bd0af9861869284989f29c9799a19662861962778ce0cb17933cbd19a1072f458839c679422c420e5096d0973a4bd5746f11d15d19e6592f20e5e9422babe8658a738c2a68399a3e837aba589962be838f331c41c8f14e20e286286be8d1abe6588f39c17a2a49a9962f2a188e91e678668cf27c2f44c51d19a9796a14941c41c2ee77a926683e8cd18aae8678ac97d19a8397a33a8e8225075b4c307d33a18e33cc50a719628e62a0e18e286838cf5b4ed0508c93bc628ae9525b419aa182845a8a750d6d0679472b63b56d2a456c54d9d575992e213e18e07b10a678c71f4659520cf5b4b514a9aa4a2a826a928c52fc3cc3787997e17e314e741c39c8f0204c517a738cd0bf36ca70e726a1521969aa0e4f8548c54bc27c41cc30c31b619230d3549436ca73bc9d)
(k 8 14 0x5ecaf89b18a1d230c294324931b62fc2fc33986929de2be1d27793e09f3241bcbf1253344945f9868384f88f17e0c5494bb1b617e619ce1761792ba5899e0a72c4bf08515f2864d4cf17e3a4b51072da17e4d9431de668748bc9626184a8ef314122628a115d2e21862fd6d08131433d4333439d432da56c4d495081314cf1864bc5f86793e5aa4a18a3bce91b6334628cb5740c9574659d2bc84d4bf0bf214ed14e30c2a41deb88bf4d4315812f21de1de5f8a90c31ce62aba27608f2ecc913b314838e70c52fc54877a86b4a4a4eb321250769868388394e0c33bc7989b2fccd12517628c478f318624a3bc618a34bc2a413a929de4f85f83a49d27c2244e9868399213e334334a304d5252da4297e1862ec2a6779351865f9d21de494a736c08f31453cf329c3147997e2ec41cc339d87)))))
(br 105
(k 9 15 0x13130438d2353c85843853a3a42c7a8cd08311e19a234a718a618548b119a30c9b12538ccf0608ae8be97a31a56a462fab58ad9b6a7851d230ad30d6f44ccb1a22769285691268a76ae913113564c126209e982899da0c113e8e86088f14e89b1e1a29d8d15a461844d7729cbb9a244c6188994e6085a5131691133056d22415a618b69da5e53157c3a425ca718f42c14e6186a92531e4bad212e30256ab60e0ada2dac6874aba89829d692ba5b51d30431aaca62a78a785e8539822a51d186679ce13d0cf53cf315b12215b44ccd23a4c5471c65f827d3b0b68c5866a869d8a1a9eb49123022760d2c596d182112a7ad26186d8cd04f86f1622444dad29d866d6953c9716d1ea29e6699e09f5dc29e23d694ec62c30c74a7a29e30d4333c2766894f19e30d5b16906a93a2a4c314e98a3a778c688d0f32b41e6568bd53c30430426cad3cced10b0c133c224679b604f95a33d7d2daa7853aba14e16d2927993e76879879aee1826d90b344cd0b894ebb99ec697d0c69e6b4879adaa79950db13129d7914b5743047995b3451d0d515a1aa539ea8f82165399a60451c2b50b1ce33ca73d40c929cf5605b30a717a14e7389e99e14e66aee1a211a4f44e8bd0d128c569eaac87a833cf529d8b0314e719e7a9361433456316d31a0d533c73a7a274468cd4c434423cc794929c57c6a8bd48ca384f55f39d130cd17a16719a98866ab22ee2ee9896317117a345596345642f4acaeebe833ccd1522f648cbd2ce15abeadaa181a27a8a92343a8234f52f45649d4d423cb78518ad1363445899a5745748d17d2f4146224ef15a2f49d524354468b10c12a40ee24ca9292568498389524e826c712f53d30d07)
(br 99
(br 114
(k 5 8 0x8989895b39c38d5f0c34d44f44ba5e27a60a260bea928994a2de30d591593350b0c319a4c4ef)
(k 9 18 0x564b8b2a5b45f4b6a4a1595f48e96d5e4564669da2f25b54f16d2b25c4bc89a96d53c294549dac68bb8524d519a618508cd564a78ad8e91e68e85084d9aa0de628b115289aba177262568a496d33444c8e82c56b33415a7194a3e86a8b11d233433d1d5742b65687b15b23c518569e619a83841ca115a6a98615a76839ca3ada475256642ee4c45a4c339c528694be96d26a29e4d9ce30d5b24647c678899c61262a42a4cf065aa66285b4cd2fa2a61869e97d1f44f52515318676936838c99230718d11862d656b5e1a2b3a7a4d50b58c19aa4892a6a03ea6ab68b69da39a674b697a71996838629e62da7790b16d21661854d0726e4d841d495dccd02164d5cd2f4929865f4b6ac6107334be9692da7a8ad82a56f48cb48a484faee838a50658d551d6d1694bd1312514b674b6889a8e8e84d56b1790cf5adcd033d6b2f45a8e35b48e89788396a292b599a988aa2fa1af525951b30919075249b8839420ed5257930d590295250cf59c5098651d6d0ef2da35e7a841d6d4d4a3aee2921d29aac609f28ed78a3ade5fc56cb4a5e2469ba260cf68452889a8e5dd1d0738712b45e80c3675af2f430c719775b5490738e31863ea6a4753110c3665dccf10719e113575232f69b862a8e2a4204a50e322648cbbada1862a5310678a75f4b695d0ef18a6685accd4c41c65f47795a574b684d8529de6698619a314ed524324588c514a9a8f2ba89e833d072164f42849ea6a3bd590aca7abb8be99d0b54f41ce56ace1ce3bca15b448c39cc31e61b64da9e06a96a36c9b29e20e294ed04d9da4389e816a67a0ec69752da39c77986988438c31b61b615a619522d64f4ae89b986858ae89e8a71428589e8a129eb69e611e1b68f9368e8618d1051cb51863f94f06b3456d06d952c48b694f26c0d14dd7f2de1a24f92f42c2b25a839c39d592d55d1475b45745f56d344c544cc1))
(br 75
(k 9 18 0xc136c23a33429c7a85a99abc8529d23057d1422c65e56703e9caca89f30c1d2618619823355d0cd2a4588a51362da508cd58c11eb18d530c294be8528be936b185e89f30c6698218612a4d8cd3954f33c09f11a6185a90e0bd30c9b0c11ca17a5b4c6ac6a789e94f2c68e99e29e3351f32d0b0cb11d2f65b49a9472fc5b46684da622f234430d9517d29c4f4a196a136aea3a6783b53104d9da344cd47cf304397710b53c234394b51e60bd94a729d261861ac6494cf07499e3cc56a6e7186584d9760bb1b6a18679c60b550c719967a9631795641432fa7a99638c304db53c9885d4539a230453c608d136c2d47289d2a4608fe152628408988538e65ec7f57c3045a91e16a3144f4a94bc36c40a9e2ee17557d312f45d4ae8629da304a793e65a2629e1da2ea62a5e0e917d5f0e95ec929860c10c1286a79b614336c7989b34426c689862865d85fccaa7a18657cbfa760de23cafa8e2b64c457ccbad29782755b17d0e256cc153c18253d131e64f99628e05aaf26892550c2c665a9e07d344564bd30ccf474e70cd1aa27c2f47484f82463493627d5f16713e379aa2462fc29c58c932f66ac234bb57c4d44d55f2a61829d93e2eab79a261854c9f07d57c3145e9363547a844c9f0c12f4cd05f97a1ab2f6768a327cc31352be19aa98668f551c9d861ac6689960a98628a91a2182274bd44c3456332d7f0d9889b46346a996332d5f15f2ec344c30c323c0fa8993e73a0e0bc94667864976146498c38ad1466d8669c61ea30e5d51d34433c524cd57407d2da5e4ad89332c6a8e3182aea7606d9eacf82ecf514619e71aee1ea36d8b06d9ea52836cf50c133c9b067a865dca999a0e72ec6649f14a2a64d8bf0cb24c346d58a536c1765298214a71a7692842ca306799628c6da8624a2b4e31430db28cc153cef)
(br 93
(k 9 19 0xc48b19963541f45eaea1d25e8c126c5a8a908f28c2c65e9422464f9861823a4a509511e2844d8618b18b56553d16d0b56c459d7950d1d143334cf42c2a49a88ea8626a474668a494a27d0b0bca3a65a3e1315d4c48a538c1968997e169224ad85a925125354569ea30498826c255253541262a4cb0ba99ea18d52d413e929820cb50c6d94e8e86092515a619ce0d14bc2245098611d19a978cf12f30c8f03e9ea4749d93132c29c5283957730c27661ab65689d856c529862b6aea3a2ea30d313a413e4ecc326218627c5399a608668618cd5b430cca87ab163346091d06198218232c9d4ed69050d754741351f44faea6199e0c35d4678618cf0cf4d5a313e13e608324894ed7706653b5a44d56d295253bc1ec858bb8fe4ec334345130d14ec1e49b15f2267693e1aa146688349361a29a824662a7608d48c9b1234d448d0b0a48d193691868a6abb8bb9355cc9f00d24788d1266a97a11e68824cd5149324988368d14d43053d27d5f30c4ec4d97e1a21269d83e8a50a313e2b44693b344c31960bdaee57cc30c350c052b56af986186bba762764f99a7783d89f2ee29250d7507d26c6647917d1a2495630b391a1ea508548f22da608524a115f4f56315915f58d370891425a9861ea1ea9b9630749863b54929430461876ac6122ba82857517530c7d0a50bd5d46196a98835549050a8642cbb89b5d42ea619431e430cc1061a86b1848d594dccd33c50cb18568c117509f26cb514e988be8b517329cf508312223433c2f95217720c4d8933bcc339d07)
(k 9 18 0x14f17538ccf14f36c26c53a3e1960afa3a65b6667c474a98f31c6bb85e8539b66185a49d17a16929cc51a209f1a26598217a61a2673838c6d99a112658294c327432c619827784d8989232f4294c11432da66866818268a261a28e8b699a06716d304d12940c5334d15a43b5312fcf3053a5e61848c4f9b644c97996044c85ad253a5e718548a511d26c2a460a623346183c85f4bd19aba8e52c6136334c136c26c5089e8f529ebe85f13d29c5aa865d4a78b69796257d58c2faa18b5474539061ea53ca1b3627a6180c153d7d11e29c624a130c0d55b4beb32286ba9ea17d30d6348c1ca58d4f33429e2f4c31ea2ea8e88eb263353742c1992eab59790bcac62fa72a9e858cd2627199e32612f30d4f0c30c32faa78b699a1ea5b4a509e98667ca7a3aad8618334c329577056a3a2d62d6bb84eafa294ad8a130c32cb107289f186b489d14f56ccd15b11d27cbf22430c9b84743358b19c42c19ca59ea4dcc366423a619590c33d430ccd0f523aad9775d429ca7959394cf0db1791422fab68b694a619590d11475b424aa3aee21636d4f13730ccd30466ca78c117e17e66cc3066986c38678db0c313a5d4d518253a6277866827d3b2a61de669a212617a66830e305bf16f5dc8f0de1824f85b5532fcd11530cd5dcef30c51c18a3349f13613e619da18628e6685d49f1f4b193b344cb0186c497d24a1e4f52b2cc85f450ab20fa2925e9eaba85e56d3042f454cbb986b185e467575284284284c33045d5634c45d442cc32ee0832f44f9820c32f563334cf41ca3))))))
(br 146
(k 9 15 0x18ea7831c9b86299ebb866857b0263d4f3cc18e5785086395eae830228c52a6a34ccf13e18257a8e15e604bc863813533d776046d95e15eb9aba9b8b486484a98a5789f16931d2f3ac186ae857ad206597357432cc7aea15e48c48ccb31eb4aee668ae832cc32d248c574db14a33d4f6045cc1b609f5dcc92bc1732bcc91f466aee51ccb0a130e918cf1b660c27c50a8e60833d773158157418265ade0c92bc2bd770c919a65ad275815a2ac2946d9232bc8719d17d31e65d8b0af5dca70a51775f4c75a4192b4af22ee5a5753d4ef0bb8c495e067922578c16855d0684af5758d0ad1a11b6aeb0a19ebe8684c7b1a5746d869afa2ba302be84e9b661ad20b529e5389b0c12cc304604a79964e8a19422b629e33c33d812fe166a3aba1a157569314eb0bdace1a256d411412eaaf84d86ccbe96a126618d531eaf8d30c2abe60ad20b32f64d85d8c309333d5f0d534c12651d5f3055d4742ee33cc2ace3029e8c2abe1a6ad868850ccf59ccf869b1e31ebf85ec952fa2fa68847b1e36d5f18f1bd5f54f5a4605353d4e7)
(br 151
(k 6 9 0xb19962d25d4c54c42be2f2b4a627785a4ab0ab1de638bcad2c196f2b658ccb1732c65d9fe19d5a409330cc38be8935a4e706399e5a4eb57d1d)
(br 161
(k 8 14 0x31e15e31a79ace15ebb8b78a315e17a75875aee2be1a2bb8bf9775a42f2bbade14ea7996057abe5bca730c2bedb8ba9a75bc8702f25089363c5599e15e3d4c31712f233a5c460ad267571312156b49791fc344af19b1da5e57532d670cf0a7ab2658c799d1775f4c494e1d619e2bc608cb0a7345775c450453aea29e17532d4159d1d3fc057d6936caf21c6787f848cdb0c133d5914f1753fd6929d1f0af1460ff48cbb9311d6538df8a7071aeeaf96f30c08732c21ca314e63d7753c35663d710538db14930c911d6afb0e7781b12d4b88be97b59d3d0eb2face8b8b121a2665590b8a8216a408bd8b52f45ecd10bd0eb57c678c11a2d89875d51d0679772fe2eeaf9870af30eb383445a8bd5646086d4af5c54f4758d14f5a4e7)
(br 121
(k 7 13 0x7f8a70ff2bca794714f08b29eb38a79ce51ccf0cb15d53c574af19d0a7574be833c810eeba8518af1961dd7b0d1624ff26e2821da3357918151c2e6608bf95e2fe15ec0a8eae8aea6e17d6f4ae8c0982a78cb85bc872f67f9375d4c70b491e2bcc786f0feae89f13a2bd7f0aeb2e30ec7aea33e5fd7d0a72d215ebfa9e7398a0c09932bc21ccb0c139d4f0c4a9239ccf0af51cd30538b532c302a798e2bc53c2bd6f18f3023fd6733d35)
(k 9 19 0x5a8674ac9823f8bf9d62b2b485e97d4c4346bf868b3a282b38a14755f0eb23a0bd34d13057d135fc759cea38b189313623aa399e26a0ed4d5770c09dab383f8eb039da34c4b396a346688ac9da33a16ab3aba0b5615410e728e59c63af2af8142bf977674d79791b1282989675ec23c51cb3ad21dcbf8a319e629fe0a317f3ac63aee17f3ad4714722c0cd6c475aee619de13654c282668739a726d3115f2b2578625830c72ce919fe0d326c6d8608a33fd1d0629feb1a3e15e14e638575592621595742bd4f0af29d2313131cef0a333c4c42bcafa3a738574bd98a28e126af95e898698bf8989a658d5f15918e0c131cdb057d31504c395d34c4c4c547c5740c15752319eac8919773d415e2f463af261c274c30c7335313bc57431e628538458c10b54c4af57c282b49a673a26ba9aa23e18547c31cff1131fce715e2fa574cf0e326e0bd13e5f4cb3fc2ba7f93723e53cc70cb11a33ce75ec53c8f88f98ecb85f54f4d419ea388ea3e09139c27cc70ad1ce6d8cf53cd314f2ba77869cd1873b0e6657d0c30ad17a638e753cc3ab61feb7b7a37ab8856cb3b7aa08282deb0ace8295416345c4bea6a05f4e753c9ba263ac6a4b1828d1f1f433c913fc226226ad8b339c778cf1d636c7fb02ae823457dab0e76048f8ff57415a57436cbd39c7fa828eb121461fe19e51a3e38c1368e9ce18e06f314e744c15ea39d60a332c6788998e2bc31ce753c67430eafb0a1876158d18562439c7faba2ba62a821fe23e6587f98e1fe26c57889a622cce71373acb5051aba5647586d8cb146a79debf82be639873fc44c3fd8739c3fc44c7f8678b539d591d6bc85e8ef30e2de17aaf98e26a61d6726e1fe8e832cbd8b52f2af9ce61813a2d4c13fc18a34c639828f82d4c115f2245ec628c15fc474b339c3fcef0355854747f99e28e57c7f9d6ae8a38bb91319e3ad5f13147c57cff18a3bd415d4e9))))))))))
(br 117
(br 156
(br 131
(br 102
(br 174
(k 8 12 0x9d89b9fe27c5fc9b96e5d462c13ec5aa631626e5098613e4dc284c35cc2dc61ac62e630410dab27d530c130cba85b89b58d7957c3cc9d823cc311a2dd5f3141467f89b8acabe5dcc31731865b861a7654c26ea99730c357cdb3bc14e6d8b70ef30cbd861abe69834c9f9e62cc2cc659fe0b31467f97a35a2de3bc478698febb8af9774ec4fc4fd372c656c60aca5b82aecc975182bc8bc91e0b65e4a11664f82f5372c60cb2a57916314e5087f9661423bcc530d97)
(br 94
(k 8 12 0x4fc1f4c314315722c6ad5f061a86186afac6be8be8beabe6f42fa329822be5ec5954358d790c334c1a64bc8b5e4458d35e55b14e2b6618c1595ad17b17d50c5f55f17d3049f8999a6ce85b9791532b2778b1af61425ec9f8c7ac61633fd970c5ac65baca1b663cd349454caf8c796f2bea185b8c334c2deac9652c25e4af8bc95f55c34cd7876abe3fd4330416676a7ec686995f179054986ce98317917930d5f56c142618b296e16e6995f5645e4698ce9792a45bcef54c27c2c55f1335dc27c7f9862f2b295350d75)
(k 9 16 0xc1125186186608deaf2b28af96527e28613eab8bc8c357c52982c68de8e69bd5e44953f2042dcd37042a64f8c30ff50c50cdb16e2f650c3b55f0bd96f286b295f2dc186ad953286ba91611a28a5b8b798f50c5e476abeb18468ef1632dca1876abe9f80ea2245aaca5b85b91a11a589a60db3bc27d430509de58cc30db0a11ea61abe1656347687faf24448d0b291a5e4b11b45a45ed610d58b70b758d7915b49424ac1a7eb297d15b09bab6bd8999de0b5595430b52f2afaea2662d4d3205ad0a106306318a509862b6594ac96e0c32e677853a8617d2855f27c314a50ed09130cc10c319d14e5084d8674c32852504898619d56456cff16e9282c96ab28928ed3048d2ca1fcada4a24a5a8ce9da1c10b77956565465476a8a0ed24aceaea1da18d4947691a3697d2244441429b850ac6d18a98bea86ca9622860ef0a750c5a84449b1149f07d18a619422dc1543042a8da2fa629620c530457ca1294304304db97b59426c50ac613ea9850aae13618650abe045b3a2c9452c48d5e40c52c456c9f5943d454c629da2bee68769cd6557515f1dabe8b184597b56c22d5308b2faab82c65b8b12a64597557c3ccd306291a2b65b85ba8634cb55e42f6ac856d755dc5ed790b72b636d651650b7565630db55c3bd534948166434cb48bbaae2eeb1858c6986db66bcaa613e5a413e5a58f17957c34d7755c09b91a768d30cb2be52af2a9b1a37e5dc4ec798db0c130d5714315730d635f45bc5bc69ab61a61a6bc8698c36ad570c797956c136bcaae6085e4c118f6ad6912f2662ee7685f986b1a8a14525e5dd630b70ef2be4f876a5e25e66cafaf2111284c356ca184b8b18c0af2af8d31de50d535d4a9)))
(br 110
(k 9 17 0x4f82497609f574c72842be348c694a1a95747d0ff16357ce91a62b2595432f42fa22cbf62c508c55747a8a530205b91626d5d5140a33fc4fc9b96eae98104fabaa282f5632babe8fa0d30d23143e93757422d532be538ad8a998f2c6b48a9b0a2c6ae8ae9435f53315d15d674c68ad94a515412a42825d8c30ac91213e2be4d9353a4584584d4989574b28fa1655646f57d1652c5432f40ff1a4a18f52b25e91a116186578bb2544fc578574bd13e3e85da8654899857cbb15eae84fc4988b2f44fc5793e63822d5f2862be12ea1ac6286579865082a861b0212629c458d21c4504ae850ab2578ae9812a4282c78a1afa4d4b13146d0b70b71574d45655f3a42dc4fa861fe2b2508cd8a11fe2b2af91611615e7f85093ec589b8a12de57c2dd8b13e6182353726a35208d2dd5969469822c61ab22855f3a424c348ac91a62aba15f06189313ecd8d60a93fd8b0693155d16f50ca70c0abe15f55c9b18b4d4604a29521772faaca8617d2a4c53b463c5646285cd59674c096915d0c5142acb0acb8bb99751416331ebb96f515431451435643fd635f42eeac8aeae6614c08605575f5354ccc1)
(br 109
(k 9 13 0x618928c32e44dc368a50d28ef4f5252f2608605252b229cc50d30d321426aa98e70d224c1149f3fc9f9570b19febf9832de1522844fabe378368a130cc10cd8d212e27ecd84d06d5fc910a7122408c58254550d2ca96313f4eca90751ce27657c6306d66c4898262aba2fe54c4d5831375bc60c60d7f17f1fec4ac63060976ac931a654d5f0b19420c558c910b18f6548b79a61de57cc130c57c2beae9795bca193f29c56c3156327e27e31e69869ac6428348c483f98aad8cdaae2c6a99521122842a43f8a31a4528b33052517517557cbf834d8b5bc2ca5d4d695d5fccf8c4ade31e1422dd7517f5755f58c5fcc58489660a957c5bb069fa825e8488a995b2fe1432e42f2c0b56af85e95f312314a1adeba81bd7f0b718b26c2a5796242e4bc8bc88f2a55f09b07f07b2fcaf88f2a45d4af9225bcc518f0bb57d4358c3144282dd4317f32a62922189574af96330254a7e17e17927d351522f22bebf98f17d55c54d6326c2a457c9b2dea189f847ac6152bf96f2cc24c2bea991e1261a4910a939cc5304ed)
(k 9 16 0x4fcb31020da0c32a436aae5657d0931722340d2459420af15b4fcaf96322c5646d244a9abe2beba8bf099aee5ccaf06715ebf8799734fc1343695b58c8108b08f24cc117f08f3045fd3f2cd5d0304b92cc29c598538b3574910970bb9635d4be95d1b457453922408b18ccaea0f626c58c8f5741ecc31952c609b54d812ba11ebe926549da2c626c0d25f91625e25e2ec7f1632fc2665f8ce25e2fc8b2440c64d8a916650d3f099aee5fc5494309158caf15b1532feba8baabe31eb295915e0ed31eba98113356463d6509b1dabcac615e5fd5d0afb525fc25d595f49f8da5e82c6abafa15f27c2ca608c50912d42847d2dc57c79aae0fa15f5ccab96a61aba15d1f42dcb54f42de578428afaa62d57527e15f21461ac60d2302af854c951422a6998c3564c12f4c7054c8b23458d7d2ba4f42cc851da2fe0aabb96f2be2d25d454d6f0ff57427d5718157c8b13307f2e4a08d78fa574614ae97d314504e692530a276ae95f1575f57958c2c65c8549252945e40bebc91619c57c5bac63e8b79632cc852f41da4083e98a2a655cb984bd7918aad85493518a2dd6f0c0b56af9161793b410257ced3143e8978bcabe1522855b2f57515d2bcb501c5812f41943894a26a768a28529524689e8574b928a1532be4fab2468a50c08fe3023895f0aa0e25297a508574a92cc5742e45291a6298265857c930b296f2be6096e0b7aca5dcaf96e16a2042ccc139d3d0b51821721266092a6185982bce90f5254f318616a2cc4a8499d25b8a29851692d4635792a430c738998952dc5998208b3cc608459862d4c5234634ca979179514599630ab8e72d4619532be9e96213332655cef0998b5282b78af2dc18a136c5aba12e24d4116aaf856d3f16625c2a62149b1fc63caf39c2b2b782446716aaf84a81c495091314af5dcc32f4d3))))
(br 155
(br 119
(k 8 11 0xaf36c38d3f2f454c69c2855711e28cdb0db2dc2ae6197315954c234a30a11465bcbd33cc10ae8912845486798218f33cbb95328c5b98a0c330c67982ac98f1fe24c5dca98a98bb9fe6194611e28c23c4d8a9304db17314624c6196e6682c45088f1a711e608b757c5dc19a5885798a3165dcc167432628c5baee5e85dcb7146b9aba1ca2ba234c504694211a5798218624a30ca13345dc6185bade5eab211e28c608ae9622ea314608c764c5d46097a146304c354d23)
(br 175
(k 8 15 0x2fa26619ebcaae19e24c5f867aaeae85e9775d45fcaf0a7afa2a6bab020db31c1fdcb1732f60c168c5cccd6acc09b324c142b79862ee604ab8af4ccb7029e6083f972508a50be91625cb133c2845887f31c4cc30c41b765786188d2fc30c31d331265b9d20be9754cc5f5632a6c08c68c6a6668d8f0cf9a32ea604c30a91622b26298158c5d45d563302a99ce2fa5655723c2a4508d985e942bd8cd1622859d1365e8dd1ab15e5c8a162c33a4898aae84fd5d2ea538538358a6314b51812ca7d85fc5dd9d2f45796f14e3158b02dd8b594a15742bc3fca130c55ced0af16e1812a4cf0b731cfb30416355c6a55d1e533a5e982bc85089317a0c691a6784697e15733c314972f57917931c5b8678c73ec2fc55cc72d4e906d8e513d15d2dc4698231466aca126c08bc8bf97d5645e58155c7a8af23d23)
(br 98
(br 189
(k 6 9 0x2c60f525e6696e15d44c434ae922675812ee2cacaa4a58ce715d17d2ba5d4b194629e63c44d772dccf0e91462dcc30b70ceaca2c6beaae57523)
(br 217
(k 8 13 0x1229f82b2c78fe6686085b95d5ccc09773ccab97f4fcc70f51427aa7eb29572a66386d8bfaa64984996630c36ca723c32a6142dd773029f848830d5731e56c8b23c2dd7f07698e2cc458c358c0c6ae8bf8ed11a11656d5d23c5747f27e609ce16e9783264cc6197f56430d4b0b75cc5fd6515d584b19ce5781995e57d55cb095d0abb56b9847ab621a1575f4ed08f2945e9222ca5f4a949462447aba091162478604ab91e548e21727484947d9225bac61855e412aacafa0b939d5d03b458ac6be8beab218b66c58aba2fac0aae1592eeae9630b198b3029295d55d6530456c5657f31615d624c2ac62cab98b09731251dab1aee9f824c3daba1821ec5dd935646bcbb92f52c564b72bccf)
(k 9 18 0x9f9166689fa462a623c2ca9f8931161bcf31232dcc717728c54cb315313f2dca714f30c55d2f15e29e3cc29656d752c62fe5e4be9da1864591e0fe5fca79632dc31c598bea9e6085ba5e18225e304b92bce71732de16a6f4ab8af0d0a1a2f5635e42a5650a7839c8f29e4bd632a57d011e73a1a1465eaa6594a581da54a1aadaea1ce1bd5f4919a11da54aba2fa14a508509751ea27e2846917d294f31811da1572a57d07d5748f07a8beb025094621a1576057d0bc94ac295d1c429433c2bd8128cb11b43023685d5251632ca5b97a23467456d652ae33a5f4d09ce36d5d02f5cd5d46f57d3b49106d89103199e5c8bb9ceae824433ca510d2e5575f42c6b98e75d45756514f0abafa54d0d33a59581305890dd0dd2dc17d55d93057aba5657715d44c574ac8acafa3b5730f513f5ccb28b9aae7985b8b08bbab2c981a57d28c2ee769e644d8f0ed1861ea478b718228d6333c1ea5f4c09592845648110d186ab9753025ccbf98f0d0aba0f6ac95b5dd2513f1771fc76861ab65b8684acaba5f4f324409130286ab65a863d5b1572b658c8f2a4574336488a111a458bb9663e454982738ad85f8cf1822f260460a9e29e5757f69c5fc494c166c5ccb096563c2f53f36c1ba5f5592ca17ab18565732fe594bbaba2ba0bf564ca8cf0c358d7d2ca5e55748c55c5f54f4bda5)))
(k 9 16 0x16629e538ad92f30c2a648d631772469f8c131c31ce712f186578768214b90d391628c9f9572f42ae4588694e10d5e4ae9da2fa2aeaea9e2ba7d9826785fc5197a15d2f2a78638bf15e9985f9da609b617e15d2fc36cc730428caf3743b460853cc107b1e6304479da2c6304518a12f4db07b24630ce31253162fa86ac62ea458af1634fcbd0baae658c5d55b29e574ed1752b6594b18bea9e1652e55d30462c5e464d4f30422d810ed6549f96355ccf0beb02504b283fcc1574dd2a5890ff05fcb317e29ccd2146786e831aaba46574cf3a44bc6e8495572ba53c7b2a430c978728a917a7f89195e15258c4597515e08b55c54a466794618f2147f8931ce18933d2326d7b0bb8bb9862c453cb19ce1635dcaf05e9822bcadaca6389f9230af30ce317d17d57421460ab215eb29ba2b22ea9f85dd595bc62cadaca0c35656315b3164fc1fd7307f27e5eaba2ba5bcb1a9e31e4bd5733450433a918bbb66ae94f09fac625e5955b5d42c2578dd63c17a428739521da2144bcbb97248ccf15d10a58cdd0a930c2bc7395715d2f448cb9395a102bc918ff37448ccf574a795762d7b053d7b2ae58c39cab9ca6189f8e525e4cc30c9795e13f2e4728a91821365e9ce2665d4f3246638bb8a0ac617319d2f577282ae8579632baa782bd4127eb286fd731252c653c7698b5dd590b1aee63d5b16531e62d5733c5dc5dc674be8a11f55d2c263c30c395775642842bcc1594dd0bcb7e0e519edfae612355d7f18b2e69f8d3a9e29e55d8f16356cdb6940c5afa5e85ea82375630549da2c64fcbd16a2c64fcc71ba30260ab60dd67439cc115b594356bb8bb9fe39cbd5743746786d8ce0db25ec5886a9e266c09823169f862d7d58d57624b7))))
(br 115
(br 159
(k 8 15 0xc794e2e44d8549662fc2eaad9e637414ea189dae616649824426d5b53c53c8b14f2a413653d5b2d45f9e6628638bf0628e25b8f61da31c564b51622fc5e85b8c72e46785b9ba4282dcc716a2b62e4d315d165204bf97b31e29c8116ebb8c79b3604baa1a34a6242cd7f574584ed24420424d5b1812dcb5314062aeeb496550c5b826c852cc6045b9a65ea4a2862e61a6598a1853d5d2a4a73b40b534ca70b526c599ca2842ba5d9ba29e1893755d2c40b731ced19e34cb94442ba34cb30dd50ca78af97e11a50cb914314334c5994e2be50cfb06354356448846972604a115d314c1)
(br 151
(k 7 12 0x2ae2ae53cbd14f3745a4b294f1a12f2594baab615231eb297955c53cbc8b358d892ea2bcb517a13d1f4a90a92e42c4dd05e96e2b6549662f25943755b2ae50af60459522ea5a99616e6082a4e530d971790b9604a7876ac63755f0dd0b72f4c5)
(br 171
(k 9 15 0x2c416217e5b9226284f4f5048a1a56cc528a18a7696a16e6ac11e508bf32ea78915cd9911e538b73142f4dd04d8da4cc33c23db317966423d5b1da62866559302af96a17b6ec6f4c5053664c7862af2514b104798a18a5f8d58532b6514cb1861693025f4c52be679524585f8768be90d2a44297214230c5f9ba2c42145b97a29e2f2be8c30be952768cb16e62ac614e27a5c8c085b89b2e46bca79965e8b1010253afa6050d1e601eaf25748f0bc96923c3b57d53ca931429c196628a7136a7821aac886b022fabe10d63c1022e448a1a102ae98a1da9987a886b024ec3b55957c8f053abe26c9f2d4d303894e32c588a18d319630c5f91e1a619e2be699624d86758128a2d4b717a19660423cc0ab611e1f4ed33a0ad99630c7d5e42fc6908f0cf04190265a1aca9452a426c2c44b8a90cb24c3b4b70d329c2a423c9b56d0d2e4e509f1960dd2a45b94216e57ca705e899952234a16743745c8a714257c6b0268d35742be5749f2f276834c9f1ca4686d0cfa7a3b4469524786e8368a92842f4658a794292872972a1822c4996a1815f46e81a4c7116ae9422ba588a9314c1)
(br 167
(k 8 16 0xaf8bfac618a58d610868af2e43a9225744098a2ba3e8b11ba21a5ead217a6ac314d30af57577023cc516a6985646d0fa17a34cc9922578204b917a7285e87d18a2e43149158d7d0394c318e34cb10458539a611ed5963434468538b10f311e579631b4c504d8d30fa574e52e42fa629112a409b34c8506d10a34caf2f4690cb031c618a94345b9ca5c8a105496323c34cb1aba2ba58ca116e62808f30c5ba1ad5813662a1a6996a1426e8698c704d9a631450a4a32cbd56c2245c8b714e2f45f45b9520c72445b8bd15d1832222dd7d2f254ac609b2f458ca916e2d4d33b41f4ae832ca13754515f15f16e498bd16214e26a1a6468a923c7d8a116150c628be95d57de70c514211e9a95f0a118a5b823d932a42845e8c55e4c70c511e2fa574c294218e54ac62f217f5749a89a9a55f4c532e34a5f4b1862ad25e4a917d08f4d55f67c314574af8ac98a3687d8bea866e8ae91a2bab18bd2bcc1)
(k 9 14 0x50d7518e58c50cdb0579422c4549ba16e2c6a19820b32342cc891720bd2dc548599826e8598b715226cc705d5432c6428a198218254996bb850cdb17728660b1e18e15d744910bd18a16a50ab216a24414e4898a2c4244a12f2d48bb8539ca18a395ab0532bc699720e263cadb021720b9394baaee102172428b1142d48172ba8e5152bcb021421425aab26583665c9521862ea5f5792f4588a094217276ac62b22040aa44b526045485a9222842d252c6ad7733e604e517733e605752e4394619623023b417d1545f5a53945089108d2a4b958c20434857ac61752a4b19721432a6bb8a9afe2feb19692440da61863d7d2d4aeab22c60dabcb026291e0458a932c8d1350da5a85dc36ab29e82b25aafa5e41f59d2ba7289e9ea15927aae89995e2f2574d32c65c86384d9a631c8f08b2245c8538f51724096a58c224e505baea5f456d812a427c5dcc094e2a448846972609da18d4ccae8b10fb0fb09f57467ca75643ed81304dd4455f)))))
(br 151
(k 8 12 0x19e5dcb518e50417ac298d53c5ec3057955c25d970c7163504ab8678bf15ea78678abafa2bcb53142bc58ca7996306638c516316333419aad98332e458ad96a2fa60c459570c56ac374af53c970bd0c553c5a88b2fcb715709733c56d7716331c5a54f05faae2b62bc25ccf29ebb8c75ec56c53caf0cb29e2bca965c3b468cbf2eabab12d78d796aad8ad9860c155c55ccd5e47d86e862cd7ac619abcafaa796e15b17e1ca5d54b30c7d8394c297aa79de2fa11e674c08da847b9a675753b417e2dced62c1c6678ed0b91162dccd19f19e6085f5832a65aaf216324c62ce30c760c3357953c33cfb57d11)
(br 127
(br 187
(k 9 17 0x2346e98219e374638af98274852857ca530c548999827289f8ac98212e578aca4615ea58928af14b30d630999425e55f6040a93945c8c1142618284a705b2f22ccb1a4a66858d4333c16e668e515d304c70ae9826eaca15e1e62c64b9233346e825d0d163176286538a1966166798a3334266609ba50b1e05a8a505654325cae92a3363e88d0951622d54b394c317d2ba5e430c53ca78da588a95f429c618b15745284b8a51f4e515d2e4182a196a6783049b072a1a538b91422ccc715d15b12e53ca905992e5b8a5850986061ac65092e2cd430a58a5aca166b4a86538478a18be9756ecbc94e2ec638b757ccd1330cd93e57ca70b114a50c304a130c35e6096e13e13e5099a2ba59830cc131cdd44439457891ac60c628c718dd18f2c62865999a428a7838aba29e51863a661cabc8b31af266b18728af2f258d430bca961425189730c5ec9a86755950c50d6309996337466abe33a221ca37430c5199e31c778494cf186a185fcc757ce91af0e326650d5f08d3940d6af95e28657d231234fc2cc335252663b5632dc30c214a186191253850ccf26c2bc4d9d215950c6192a0b758c575231594cc518c30b714ea19ba2f20c350c67ab216ead833d2517930d650b758c0fe538b757c2c63f87712263942336599825e8a595f0812d41434946194133450c52d0d09b56cb50cd57450c56d251860faae97a19a2d4ed5d42342c48f123296282af94a1862a4a112328d6315f2962ba428a92bc19f695431432cc1663bac60c36aca796f66c538539652de286b095d2c6918868a71da53d4b0bd05ea8653abe14a27cc7304cb)
(br 203
(k 8 13 0xaf88f15f2dc15b25d1119b0bd48d6f16f2465b85babe72986031ea1a7e9187792316e182a1ade538778588ba96a16a9f81ec47962cf94e30d5f05baca30c5885b8c30b129c598aa16e30c574b290a15f29cb13942dc2dd430c323c799164b99a1623045785bcc10b2982ac860860966ae860abe538c15a4b7860ab256c3055d15d246b18ac95d594b715916f0c15a54f0b496ead8c2ac62c65655d2ca5e86086097a12e5bd110c12842bea195e59425d6330cdd0b7a461161fd5f16f17f5642eab7a862ea5bd5b2c62ba3b448ca196a2bab1abe4383b55f15d2ca1231056f0a957cc103056f594ac95f5d4a719b15d186af95e6582cc594cd8c3564a2ade5ec196b796556c4cd7f09f96e126bf8cb58c2227288b093222284c118358c304cb53c444162624658a14444cd8124c9186251158c1422458130c5e56557cc7)
(br 211
(k 9 15 0x14b17d2f2a782c472a2279cd6afa6244ed7930448d8157c29628648d5f305610a5982b28a5aea19e66453d791669a8b096550c2f4ef30430ca19ca14b50c7799a36cba85e52357d6f0b7abe38c655432f62f650d8317b2cd3f16f0dd68c10e66a6638c6185fd3b1b753cad8bcb1657cbf15b5d424d3f14f19e14333cc106055f304b79ba7d8284fb19a126095304fb3745fac61891629d830466a7628461abe2f25ea465b82ca748a933c17b4948d0b12a4cd1b60b7334b28c49b630cbd1432be4d4549ba2ca15f574445752ca668c30b31866d8dd0c32ca16eba97a2a819accaf21c309b5d4870e22b6bc8719331f6d5afe19a564b29751bac7857ccf17e36c6185e96eb18c09110b72f54f19c3345493517b33c2fcb7036acaa18ef08f0bd29c5b8bf03d99a7185e9ba30d5f1432be37448caf8931e667b1e17a30c2be58cbd33c2c6a19793354f22c574618c094f24c29e2be5b99a36d3b2ca2f22b6ae8bc94357c5a8a198616230cb197953d11394971590c12665e55f16e182bf8ac8a12be2b25853f15f5fc1269a8ef16362418249abe31257ca153d810b19a51835742de7285bac63357953c5ed590bc8a796299850ac61264cd8957d1116f2c62ea5b8b18c12b6bf95f594c7)
(k 9 15 0x33a239110f3042b126595215e3957b16317b32d7f1592c62feb28bfab65b85ba7e2b25fc6251116307124ccb1635955f0a7a2215f52c3bcafade578bf96117f2bead8c98b0a6a3bc60d5f53cc10b29e657d3f0246578fb50cbaaca58469464d611ab5a54f099afe5d425d8f56c5a4be872af65d4fb2fe30c504adb66f1af617d394bab463326adc317f4cda50678cb182d58b61814cc4cda321c2ea99b1eaf8918638889ca3889d95f0c148c8715b0e557d8f15f286ba8ae8a190e18621d5f28263ca295e3165d4b35bcb771c196a783cd6f16332d3514f152bd8b79de2c653c77afe1521c45942fd111ec2a4cb17f2855f0c1a8656499a7660cca98b282779f6d787daca304b4a8651423461ab2b78918bf31224a4cc4ecfb28248d7f58c62c222bc89db4a7282d88893b3ecc10930f35a58f07da2232cc78c497ab1a9e16f31262d231af60d3f0c7604a79ba3d93b14f605ad0cb604dd6247113321c8d0fb17f5749994f2c4bc94119d0fb50cbf8d4b065e56514f15e32c509862864cd8f1912fe50cbcac6af96e2c252c5b97b02bd2359459575123565430999831862caa1982376c097b2dcbc97f2867288897f11133a6857d2ca605990c30fb50d7502bd7f3466587d97917950cc148d5f0a19ba2861dede99a32c1963cc618b3374af135091aca17ab4a86286778b08ce96550d5f1432ccc1065a6a57c3ed435d457c564afa222dca19cab785f99b1353362dec48ef28660811ecd8c3444e50c33462f25f4e557d4f0c1abe2ca2f4594c11b6a1857d232dd3f29db7))))
(br 119
(br 171
(k 7 12 0x91574508a90a30cf24434ca95f45b98a0c369ca9902acb3a116d999e0d31a49f2ee19e2fd8f0d9aca30cbb96e668cd862c359360cf1b6c794669821462c9134c672f427a1a663c8d27c5746048d0851592348f18e678b996e30212abe98f36c5dc2259d19d63c1c57d34a13e254468a160426c678c79b6348912f463c6d823d5933c618b7334c105e55d27a30c469820fa0fa2c460aba7286094f18b574305792f511)
(br 187
(k 8 15 0x1232c254c08f2c4c10c50538b72c4cd0b10b129cc148c54c5387d334628519a60fa6585098e0b7334a748cbd0479823346993e17529c3947d33d5d06082dea199e72afa5754f0c10679823144694e0b918a698e515b24660aba0b93947d19abc9410a99d22a62469f99a19a658334b731448c6385d4b790e658669732dcc10cd048ccb5bc48ca9b3e608af27c2caa19530bd52c1966054b18e60860b362869f860ae667a4a1723141965497a22228c6d0a104897a638cb3041b43147d17a578b782bc7765c548cf234304182ba8cb14618250a462dccd08f07716f2dc8d0b10fa2ba468a18a32f5113942a458888982314304225112f423ccd34cc3)
(k 9 15 0x48c18a5753b2c25b8b2b1eb78bf95316e63d4f04999633c618d598b29e604b757c27c1963349f5bc30462afe12616f21cbd0c11a63349f4ec2c432cbd57c57c6098f19a5b823d6f2a657cc31590d31822ea19a4f828c8719661830ccd1ca5bab214630c21ccb52d6f0cb1f63044b8c72fe1f65b8a70c5182bcabe91b2e2e60a315919766c8704397a30ccb48c19650c874ec286918be9b6c782b29194e67ade2ca1861ea2f427eb299a3955d2ca564564872f260a462e650d8f5bc5bd5b2dc3ec1825b853ac252c4955919557523016e53982918db6fc1c65b8a719ed998f5fc28c25c3ecb74ec6d8678699b6c7a9e16e5742dcc30c32ba658c713f29c5747d9793042e45885397a2ba53cbc98288abedb844466d791795f55d2c256c14e28cbd0c127c0d344451b36678ae8a711aac9612a615929ca333c54cae9629185652309d91e2466094e246638565235f439434c34ca32f43944a88d3051130c2b26789d99a2467296e06694e698c136d6f17d0439a62a6146e599e0b727c53a76195585231b6b7b1e17a1522ba589ca18e2dc60487304302c697d2ea1720a15f4c51ca7d82f58d0bd30467d7d5e45645e458a76aea46af8444cf16e2764995f0b1053ab2b7853af65d42dc5eac2302afa46091b360bd48d8129cdb4fda7)))
(br 159
(br 99
(k 8 14 0x2c601ed73315772f63661b35dcbdb4e6999e11e11e36cbdb4e0678c55cc93166bf85a4b997b33d570d35dd9b09b60c2bac4977125312ab8478b5162698bd9852e6628366c2aba54a4616628432ab99751066796f162bb9970cd5942ca928ed604c514f1da2b659443557165574c5624284172418cd314314b30a93b57b03a49f2d44a82e4e92bc3b4a907493e2a4c10b92c42bc548b10af16255d0d1813b4c534cf30c18b32ee35e65cf31bc18a1ccc1aee24c1acf30c1aee65cb35cc15ca084793e29e588db34c5dcac892aae58c21cb78d2b0658c31573575232dc1daac88f19d32e1c6f1aee2ee177574baa223d432ebbacadd87a8c8977444b2b4e32e2c624676b4ec08bb89e8ac9da635a30d19735dd5d55d5f)
(br 91
(k 9 16 0x17f6cc0c11bab4b06d28628cd494d2892b1eb08ed2b2316ae86958f316a7b9630272d5f0c0abe63c34a91afe0ee312604735cc32a6252362ca79261655cc32a605b3584366b0b1616963d4f15d60cafb621a61ba6cc694ed63cc186cd5d48c3b4d18dd624a195f58c2c2928ed08f34c23d5f29e0dd19a918e32e628236662ca729e23cd31661585a5a562db32e6ae85aac23b4539a614f34c5cd6133c59462d5d57c48cc56c42cc6287d0c0ae6929411dab1aee0db594b08f330607110e7997e0bf1c4e30bd8c1aba564ad97e598930628bf1bcd7ac618f2eeb096f18b53c5bd5d2b62ea5756317b2c656d6534c2ee604ba9da6c43b49328258c24d5d57c5dc6258b18b58c312aeade05397abbac25642224ecceabaafa46d3857dcb1c629e57c57d8b06791ee597b34c5ec334e595d5fd230d993b594c78c7b125ec2c2c7b1624629c718cf316315770c5abaafb6230262c356bf82b8ee1a63146e94ebbae61a348c314d7b123026997b18157c3465755f62cb992624a594334c58c565476ac6ab8548c09593043b4ae84589312526c58d5d5cccd05952519529ccd182918bb8dd1da598598a70b9aba6e9ca38c2c44a8af94e0a748c57c9362c5742226055f2765389d95f38c16cb94341dc579d21da2ba15d3b2cc53c60872aba2ea304ed0c091a5c83182b85516c6ccf53162bc16c3190e5a91e6986e9230f51261dcb531597)
(k 8 15 0x7186d8afb4e338628db1ec38c21c4ec9f34c2beb99b60ae8de22c690c529c58cc11da91aae13656cf305bcbd8d3215a71115fc3d9430b2858a46d394330418b34c48db31c6d38c7a864784942848f314315632be24a2f59d5a44db52b2a4aa58ed2bea18b295f29c7183b4aea226982d2928ed50c79ae6bb8b1879b1211e625231952d25dd4319b18f3164358f316b096315b595810c7ad2595890b09da574a798b5dcd31811775755f14f14e3b57b0c59da49453819aafb16aeae6ab99e07b063d2552c50d731436cc53cf32c6222698699c6bb99e65caf)))
(br 167
(br 99
(k 8 17 0x698a995b05bb4a2f4d30d332c54ca10af92632ce560431228437650b2e3269a8ad8a1306d285b8a1306af8cb2fac4874b2e2c29a83d9836941ed5f19613e5b85b9425e857cc18931934d50d5e5813042fe34a11ec485f49357da715f186c19536042bec096eb18182868434f31a6bb8bb9861862fa564cf66c326699b6177694b717f376af85b95f34ac18af9832eebc85f55f58d812bc314374af0d795f54d631a67a84d8af15215e5b95f17d06957460caeabe1a357c6255d2ee4d847a6a34a5b84d8b75e4c10712fa4d433c9b16e17d57c30cb75e4e50bd0b769c6d8be8be8aeaf2c4abe2be4d55358d110f316e09a93e10634a4d99e4cd9b16e30c5a43157d16e798c49a75e4c1079b7e17d27c5f42f49f33d9b0cf10d2f26db1216e588c334c1a5314f313619e6983ccd32dc304c35dc172c48cf16e30ce518958d57)
(k 9 14 0x5e43b4f30c5b3664cc518b4d4a9862b1e1a566ca98b096963c334f534c15e79869b36bd87195357c584ae8604c157c2856f0589ca2ba57cc1444312b18bc98f1352fa575632f434c2f53505ea6ab19892bec08b18b1abe1522be589ca8892e2c650caf8a706692e699ead382bcc99e63561266ada56dd610d31a5585932b256d8f15b1261a679af615e286d3ade1c650c38db73861a6bdabe2262fc6d8c297d17d4d458bae57c63c9a9a50db624afb4eb196e16e32632c830e918a518c315d0c5434f308898f31aa5a8630a31e444b109a8c552d8109aa9650c6286f1066583bb3657cc10518cb14e5e8af0cb136d59a52965ecc59c6296c98c99a566c618c99690d4afab799550d113942dc604af18b2a6c78f534d7717b31e19b5a466d6f2f2de863d3509aa96c985f4d2aee63cbca862fa5e4c6862cf3326aeb1221a18b32686b4acd98231224c418a58ca94525c304831b6a18c4b360b75dce314330ce5079aee2f22f2be97769c3025f5a762c2ee79af62f25ecc49771955a464cdd8e497962c2c27c8b12eee9afac7863d692fa5bc63c62c1a57d2c2604bbb4a8697b66cd31790e49f2624c09612d26458f58d57))
(br 177
(k 7 9 0x57cca92323ca19963d91e8686bd7d5e57721af2afebe8869792fccab121356bd531891650b2b5eaf9535e463ca997e458bc88f17d48c3b4bf30cbfafa528bc94262862b5e5957923c8f5fc69afa54863daf2fe5b8d38bfb1e63cb91da2f456cbc973315776942fa6556118f6046bd8b0d2aeeb9a6a08f5e4d78e5afe2ca6458f50d25)
(br 114
(k 7 11 0x31619a6759507d33a0fa66af209518b1f41f5790e6aeea1afa768bc8668a91b362c7d0bb95217957ccd12a2d45891e3a55d0a917d15f2ee548be98276862d9519a3055d076aeeca95f1ec654bb91a3022eecab12302a996a0b75dc305892be32aa9af217d5e43355d2c50d)
(k 9 17 0x9f30ccd0a195f3348d0cd2dc4d462cb70b72be8683348128a13d3d48692aa186697b2be1025baf25a8204cd122628234cd18a514b10bf35eb98b714550c3b58b2f20ed6055f2b65a8e90afae65f457d790c5b2a5e57b3346045e4c599a514b11592ca2b2be9810ca92a6cc76af221ac595b314644675892f619b5857d18f11e32a23d235e42f2b7ae662c5e55f18b1951955ccbc8a9b16d883b92631e66ccfafa18f594cd8ed2a6ac9456bc5ccd89453165fb561da0768c6c895b4d42bac48c5aca4d8c5af231e5b85bd652f22f2be8d7b16a1862d6918b5bcbe83b4be891b665486d5e430d5b315bd22c33e6bd8116e50cc498b0bd59416286886aeebe94501bcc50b957d771732fa2bebfab20d998a57d9b16e2a666c478c62222dcb162d5d14305f8be94a2f25cb1616e2fac495f6050d062d892eebe88d2f211aae98a7684794330c0cb4d441aee16f58454d7f17734ab997931432c31ebf9770bd5f55950c2e6d2820db334a62b0218f50c6cca191e2a45ccc0a6a3364d8d99731b366ca716ec5a4a6082244aa1a23462c5382d489434cd1613165cc5a4b99612b65a98a2fa5dcce98b17d50c5f42d5591bd60431ab097d3050d189302584c53b42342a4ed19a618cd8beae66442a466cd7ae6ca8b299b0c12a62fa14e86b1eb497362c2c29a94318f62d6f1af2e633a3a462854b5e2b6e0b36336b78b48e0aca182b08d2ab6c7b0292819a172aca1a32a62ae61b3655611950cd18abbab6312366376cd8beb966844357757c0de318379263366cc7995322c1c443936d78335112c58b5742a6d798f18d18a154ed10a234a916a2c59515d153312869952e43045e8ca98a1862d453972bb8204b53d42ca5e83044a8b11522f45ab1a6550d0bd0850851c63144a8d2549dac085c842b16102ca853aee2c42e45dc799522c42ee5494e348ca91a669455e4d3)))))))))))
(br 153
(br 114
(k 9 17 0x564b99490a798257c5a4b939c5a4ff1de1ce6582b29f96e0ce98f4fcb757c2bcff28e2be7382dc33e549cea3996ba80853353f5dcc48c315d1522fce70afaba2be5d4b10d3177234afad22ba31d894345dc2d40faae97d2a4e70ef54c619961771a116e4790d091172c4aba4c43342fc63a1abc82dd3f04d91916e4298e39c77ad22fa06194e2dd5d674cc81225b9ce2fc77b1a14a2dc4d8b55d5593055709b95e31a61419d57cc48ce96e578cb0b117e36d575750d17a74857c1da4d90e5f8b31521352fca50bf2ee2625648d2dc26a57c57cc196e15f5747b2fcb10af98e17e588b72bc1b615324cbd14a2c46185896e63a9e0d3306244af9831a13355d05a95d5dd8d177122ac91a17e3d85748d62457429cd30a71baaf8b49752ba669625b82f43d89b2dc539b60bd16ec494718957c2dca396216e57d7731d3f02cc34c892d46e926162578ae87d0b1234a70be9625749508d0bf18e5a89f966488ac8bb8a195f5a58d0af976c29792ea08d16eac8539221194fcb3574c10c687d5a4ba85f8cb07d2cd5d2a4e70c7149053a9e51d7f0ae9b63348f2a45cc575490b796961d4f17756c5cd592dc5d4a7853d930bb14e2cda72f22dd5d0b758d3517f09b30429c2547117f26cc70db18e5d81ecacb765fcbf08f0911525399a11e34aa78a79225babe2b25f41776355930414ea597314f5a45a56f30c14eac969335433fd11)
(br 102
(br 131
(k 8 16 0x17e4593f1470c1316cf95730459860aa6bf85fa7e0ab97e4d82fd5754d8f30e2e661d770cb0b330425cc3aa6cb825d5315702fc5b55d5330463c64b0e7794327c51c5fc9f85653f2b6c798727c4fc4dcac860ad2a39632345ccb196226e61c698a48479a661cc1adebb96e1772dc5b55b08b0c12cd4716315b2c6b9a8a1450b75c45e9823369f963062b36baab215216629c4f97a19d2ea9fae6ae85d5771de2c461c2fc77aea4f8d295d2ea58ca91752c6a182c5750a96756d524ff0b916e28416e5c84094250c9f0294a131cc518726c5d427cc116e314bf0b11162da65c4593e13e609960478bf2a423cb52342a42fc5a91a408b705bade589a67981434448b5bcbb869aae6ac2fc4456f1433fd631492a611e24b0e0cb5145bd5313e1435dd5730455c27d9f17e1875dcff1833bc5b5530b6b3669c525832ee54d6f5d4c3)
(br 136
(k 8 12 0x19155d5f27c5242d2166aeaee0c9575835cc14e2cd7734c09165c9b0b11225395d15d23d5f1832be5f96e13e5a45a4a90af98b27d5d0cb13e0f613e4daae2dc2f4b48b72baaf91610a57c3056d15321c6ccb7046952799a610e27c9f1521fc1ec4f9363cd6d16e57d7515705f9975d421aca99d5a462d5d2dc2fd5f4fd4718311922c58d6d058ac6af8b68b7136a38b784f96d2a42a44d8b8afe16265abe2fe57cb75d465cc1827d9b050b2ea38b98835dca91733065dd190675315d46356919d5755f4fcc704b98753c61d3f0b916e0f6a49872dca714216e59853ca927e61c8f060aba2dc8d65c29c5d5bb0b111a11a47b4e1635757f14f2dd5f14714761c5fc478c096929c5b982152ba854a92b68ac94b2be0afa7e538b98972cd6950cff)
(k 9 17 0x4da8e0f6a98619de0c33bca7033ab99875dd3f18751c16311c1cca74fc4fc5e462ab29babe17226c34caf8a74fc9f0a398f22c4dd3f11d186c38c13bc6744748503d93e475471865f96e0324b1abe5dcb74fc57cae8afaea1b6c78c11869b86197e27e11d24d5f0a554c57cc33bc8f0538598870b314e4f8c35cc29cbd3fcab823d5f1de15705d57c4694e15f2e477aea2cc4d9692f41664fcb190a3bd7303baeaa496ea1813e2da3f8c5152ba84f8d30c19361363d8875d4bf0d31165ba8e2de51c55c4b8c310e51c5babe28e50c51d5722c5d457d5734c609de658c38971861422aeb68d32fc18a14254a7e1572c4bb8ab93f2a451d6d5d4c71371370772fd5729232cb73cc3cc5e971065d375c450cff1de16e5eaea1de6987f8c096eb181535d4ef16e5e8baae26082fd8f0a760429d873fc638b716330661a9e50cbb95914f2eaa989f8c319b36c5d55355c214798ef0ab97ec08ba8ef32c5bc1163db365dcb998e0bf55c17edcaea5dcc10ab8c5b024f88d2ee5ba8eb6822c9f98e2b60b1ae6bbaae53cb718331e15211e32cd318b61c55cc154c5b9de0c0ae263cbba9e50cff5a418214c31c7b1965e83fd8b2ee60cb70ef0ef3044dc8b0bf4fc69851cef32d9d1370b71fead9632b21fec18c58b751c4dc3045b93f51d7f1471febbb021fe16e60d3f5cc27c1de4f8c751c54cc90bfaea1a65d44f84f953304ef36c3bc22cc730c51cb70c75dd5757525)))
(br 96
(br 162
(k 7 8 0x65d5d2dc9a8ef11d51c739963b5750e73cc2a4564bb1590af52cff18f1feb794f1dea185b8ae9a63b44685cd4717f54c35e4faee5bccb18f1595cc5b50d8f1432ed9d13e738af126c58498a18b72bce92a65749f12630c18e2a5972dca137507)
(br 174
(br 171
(k 8 15 0x53cc49972de8e8c336d371775cc22637436c9b4dd5f0afa6e478648872be14210e26cc511d2a44355f13e6d8af8afafe2be302cd8afaf2b698b51c26e6d8bea8e5b97e0d32dc9b94e2ee15f5b57f19b1a736c5fd470ddadaaf843aee9f838a9e2be26c5b4c091d284749921862eea38b6aa657d7904d8a936c3126cd7f54c53cc30c4afe5bca796e23a4355f4dcc715315330c54ccd93e1e630d77054ccb27d4741c0c92b232c6d93ea995f0cd93e69caf98613e13ecd8b151c5b9de0c523c3158b33a2b628432647ada5f4d78cfb3a1a6c58b4864d715b4ba8adafa34e14e2fd9b62cc56ec18acf95f18b14e9f818acfada33aaf98b2fc8714706993ed78314b533e564b6abe18a2d4cfa9ebc8604a92be2e446862d3f29e2fcb70638a711e29e5b9722fc2dc254bf23469d5f15f54cc54dce7)
(k 9 18 0x302a796f2dc778628bd5d44dcc9ae6326ce85bcafaea3bca78a98d7a8e7399609b9b615e3bcc31fe19757cb717a32ce913767473b1218a57cb68ef2ee54c3bc5b8a3abe17e18a1b6af98e3127f8ef13f13751cb7604434488cb37a1fe51d81674e90bb95f3a5735fc17f51ca78b6a7e18e578639fe2dc3bc3bcc74dcbd0bd07f97a5bd590bd5b42a6b799609f32d77674336638639fe0db66d3f1932fe2fe63827d8332c5ba8e1a71475fcdb0db2dd3705e89f31d776043369b87faee30618e3fd774fd730b6b0614231662a9e5cca595305bb1626a53d9351c1963fd790a7142a7b2e29e2dc56ca994b17153cc54dc18e53d930b318ad389b84dc950c6628b32dc65aee73a4a0bba7e2f2a79ce2bc2a6508b717e0de508d39266397713e29c4dcb71772bd4f14b26e7f867d4f39c1cec48d38c496ebf9830e75dd3f28ec089f8ff0ff16d4fcaf0934dc73b3a7984489f1590d351c51d6d2f451c3cc6916d26a0b3142a39924f8c36046045bcc30c727d5315b15b4dc5e459857b2e2d2b68d351c4fd632a6738468930bfaa64f84f9ce2de619961fe1fe4f8e7186b9a0e0648c766d7f0659630cb16abcabe6bca59ce2f23256f02346d91e2c65086daf2cf8a904f85a91e5e51917928432c509851fc2e4509522be17e6d9366386e81ec4f9b630c7398e578324c75dc39ca7060cfb1ce58cc717e19218ebcabe5ba9e2be2c62f263826d6d16e64a9e29eac9fe29e5e4598b702fdbb1bf5a45a4b35b42cd352be6e826d7904fabe234a10a12a45b4b332c4d45b95f0a9136112598cd942b699217e33662d6f34d470508872c66384f96e2cc5cca78bb96329e639ce1591665dd1916357cdd11908f57cc9066d5f2c616ebb8478b32c6acb0a1812dd730e762cd34fd11))
(br 180
(k 9 18 0x5386593127c5a8c50e718a2958502090a62c325311f613e5dc73a86314a90838aca4a2221525bd070b339d8d34c09f2140ee444a397e2cca934d6d06355f39c54c2a4e755c5b54716f059adaa3a0e6591a2625fc9299331c31cdb15e2be1ec6d96e4d8a995718e2dcef14e27e598b68d30e736d4319613613654d3114e2a66585d96630630d4341cbd02c64d84a992638a70c79b61b6a38429925faae3fc11e1b65f85398aab862a8e7389f863aae39cf303157f51c18aa3abe65a3a0bb90a2cc29c54b1e5b85f9e619b2ee57d4f0db16eab98e51c50ca39fe13e14a1524f98e65a1a23257c28e54c8cb0257d851850468892a4c984489f0a1a0e54b7e2be4fcbb5b41474759d75429e16357c54a86738a194b3fca395720ebe8aa1ce17f5b4ff11151c54d0705b97a43557055cb1912bea86de85fd110acb16838988b7b32ab851cf32ae5dca9a1a20e3fd9313f04f9ce2dc674c755d1d0b71773fc64dad0a939d432146742dcdda225fc63d571572a6838ac8539833fd430c0aae41ca1ac61433fcb3634dd)
(br 186
(k 8 15 0x30229457ca99570b932ced0629da2e82fd4714731d0d0b795f1dea9831c77aa6a38ad963316605572f439c1526596f2864fd5f1891da4fb9232cbc82e535604284c097a0bf72c5e8bb98eb786d8cd98e868619771ce5daae2be5dd5b0838c751c20e64d8f39c32c5e9de1ceafaa6b685e90d1575b4b796315718f2ae73a860638b54453f57c1e6ab8af8f32144345bd57152588475af08e9964355f31d470ff0bd11d31c3fd0d57c77a969885a87398a316296cb869b0a33a3ec32d7118a222c2abe50c1fe928658b315326d9d30a9a9da16a49457c296da96ab898547463c3ecab9112a632c9aade15f664bb30ab68398af9422242856f1572de24a5b4852a66486d9532ec20c748af9422da428a731c26cd31471de57ccb0c313e4d43bcd328657d4b2f559)
(k 9 16 0x53ca3854afa889933122a68391d2ae10a52ca39532aece8b194b17d21a21a88886af2a78b990d55d3503d10a10a468de87053f34c6f59723257d1d09f89fb3ad394f6fcc794b28e1dea99631a732ea786bc7fb3a2f5776f41ba838afa224946d0889da5ab0a1972e6e098b1bd38218a34cb50cb5dd2503bdc1495930abb82798cba0e11953d1133abe82eedea4a67462d5720e9aab20cda8e39d5705e8dd284468a50b114a2ae4687a39d4f0f331e66d5b14720e55c778e754c382ab9530f353c55d47053a9e1baa395744451c1ed4f13e92827cdd41c41c54c54aae44455d2539c6d039d2504f92531c538e766d4f20e14f61d3f05fa222fea7a8e1bb53d5f189047b0ec787053f18e19673abe3165cd4715f54c28e5f8a709f41c27cef0af8e76ec5098ecdaae4280c5494e753c4fc618cd88d39d5713f57c0b955d2509b196bfa8e2ae2ae5bd0754cb55b466cb998f2c61dea98738ef52c50d4f030acdb023a4a1a9e29eb794b14357c604b187397753d5714f2c60e74455f5e5350dd84959b64c435892fea796318f0509ce29c77863c7797972cb196eaf857ce761c61d4f50c5dc37411e5b85098eaf8f31b69f879a0e2be77823cb113e2ec5381b4b890a2eca11310a750c478a12a42fd1105d08536c2349f18e5c9ceab863cb7a0e1572bec794f39c77aa6b684fc465373cc2fc4649a9ce1421cec9b5618e6acaf9372dc12a2be509ce2dc8d08d2e47795355c36e1769f94f39c57cff0ff5dc39c5caae3bd4315315732c2ee4285bade6994341c62c1b446a8615727e5dd4332e286afae22ee2dc27cd32be5e85e95f5b45dc2ed5f615115658d)))))
(br 90
(br 186
(k 9 14 0x26e55c0e23d8a38e73d43b4afa2214226cb720e3cc1fe9a8c3038a6a5e8868bd302af83e838838b021624886147157d5d17a5b9d2638afaee47aae50c24d3f2d251cad95341c5642a6cf84bb1e4fd6d05c48167c9faba9289f8b70b13a4838488e73ccc73141720bd6ccbead24455f05eabe5f8548f524c7386392e21d5f15f5bc5fcaf96e2be0b957d9f15f5fc2a56f2fc2fcaf51c04598ab7931076afed78de16d2625e97e2ba57a0e65826caeb063144445babe3cc3a462826c27ca94942f51115d3a44455f1e663a8e09298e8c8b78acb1e4fcb72be9b826cb70bcaba888c50b75b42f4b9a867f82da578f63fc5ccbb96e2c455cc315d2ae56c9f16d13527cd9aa650d0732427c2bcc70f32fc32c24c889ce1ce5babe1e6b7811e52c54b1e738738b757c27c8e97e5bd570b795d1742bcbd41c1e6488a709f1ce24c604f313c444af88890751c738488b93cd5d0f315f6642dc494bd0bd5b45b4ed0b496e3cd0d6946646656d5742fc5b86a51157c838599ce3cc5cb024280ea7998e39c2f5070a397e29cb711157ca94fcd3)
(k 9 16 0x31a2b2798a38639e639c32a4589ab0e1929f83899534cb71d2ab89a85f557524ad8e941c2f486834ced56413f6155963434d7d06997a9aa2214f1574348eae20f353c435574d420eab883ab6beb120bd0bd34c3151d5652518929e51cbf8a3853c9f9a67982dd892a62e4e755c1312fd4715739ccb18f13f39cad862a8e1a6a9a0e0698ad98a73a7e336315470d31963142e4509ce3d54f4956d0a994771427e86851ccb18657c1a6659ce27e51cb77155708e98a2da34c6490a798868b697d7154310d17a3144fc739e650c53ccb0c517d55c5e81a6b6b1e2f55341d890a994734c86873857cd32f58d0bd5f43fc5f47f97a64a2229e31e16d41d6f17ea9883aae2ae2fc29669b1e16d17a698c396d34a62a9e738a79fe0f334c39cc514f32463c31d7755d3f495690cb02c495173204e73147488385e8a382544098abb86293753ce74948887f91117141c799920f353d3518a6395f0afa9e5b864d3517f57c5ba8e1932dc7f8638c551cafa6e18650464a0e7495e047aae12253c50a4a2ae8398a4444dc2454f14f3fc4455f3a43a4e30ababe1263cc73a9e41c2f2b88c09113b54732c26e3fd251e613eab86054f1fe55d113248b027da744427c5e4bf316ab8928cb1d224a5b879aaea7857c42aae1222e52522273855cbf02548f30c5bade839a61372e65b95f0b718a588628aba0e1891a362cb985b8a75dcc5494889ce0b751c2dd5f38c312524f31d208f2dc738f31d2ab862ce741c2445ccafb0230aac977172889a616e11e5fc0fa7496e88823d113cc3145b89f2da838a395f2eeab9929faba0d32143b40d35bc5797f32dc541c0af41c9f8d3574e910750d45))
(br 174
(k 9 16 0x8d5dcb718674830c4445090d2dc4f92a1863e88531c3522543e8b709530ce936c0b334d471fe1667387b0598fb34c6d96e0af96e9f83ec50a8e1f6a798e3fd1104d86b1666989f41cbd05f86996e1de34c624b71734d4c73a434cf32c42ea53c9f9ce524578638ce97539c57c4582fce74fc21aafaea5b87155c3cc23c16ed285b8af4dc5988e16d5dcab89fb165cc730bba7e34c57a9e73a4a1350ba9422cc470598ce5cc458c5a7e398768ff624e741c29e638b706396211a5baae29e579493a4c50629af2be638628629af51ce70b728e77817273aea08b39d530c71de2fd4715328e18a739a619261826e5e85eabeba85e4bd34c51cbb99226e6e851caf9ba2e46d8bd1772be64a7e5baae18e2fa638e734c458a795e21aba98a27e1ce32d7510a5c86585dd3f34cdd137324f30e718651ca98a39162fab199616f54c5e5472ee6997a19651c7f8f31860ff69c69d3f1967398a17a0c715eb68d3214658604bd0c55b4710429a762c16c9bb3a5b85b4d290a0af62c710ca96e16e306c5ada9f93e6e8ba8d315e1ec34d5318613f604ba93e1fe13ea3827caf2eabb8c32a63e8658bc93eb69928383e8508cc9792d2428cb47413e6486491614731263a7e2bc4fc4fca115e6d8a388391665830d4f1b632d6314715316d316a397d55c54ccb16e6997a17a30c7982fd691e623cdb15332c6046d3152518132a3a6b682dd4f20eb187f9160a120e2dd631fe1531928395f5d42fc648cb51cbd041c7d324af01f57703e9422dd953245c8508b31726da7e04496e17e8389f1965e9a609f9ce2dcdb0a393f614b190d09530aa78b1ada6382dc604bf4fcd33b5112a418e2fe649351a6748a385bc2dd3f0e213e578c59a658cdd2a45c8e941d45)
(k 9 18 0x53c9f86c44fc698c7aa6ce9ba1bab18ed41c58c6590750c17e2b6779d22b25b86e96d3cc2b617ea98ce8a9ada62ca516332e50943374748b19622e5072141990fa648a99628e864ada3b416d34c5bccb5043fc31464a0ea185e85ea2204f97e39ccb086ada2fe8e98e26a31cb751c1ab39ca3996a1abe2da41c60c73996a489f92507fa92888bb8e741c39ccb56c4741495f47d26228e4f8cb474cd8c32be18ebbada648b9077a0e2fc51c838ee2625b4b911d0ee5b81924f96e28e658db5fc20e2dc5f8c34d52516d15f28e9898b444bd0cb0cb1ce2fc9297a1ce41c92ada6282dcbd0bd32c62a1a16d2dcd78bba8628e41c674b697e39d910e769c34c5fa1a76aae16d55c9282de9a98e17e6985f99630a3cc5fcc75b4494ef51c9b8889571e6738648659350bf996b68c90499de2fcd32f418a649da83aa654aea1723246e85dc41d5307f0664f8ba97e09b444928ca42832d0724a628ba9720c71b6be8c505b8f515321453caf494286b6a2228e27ca9a0e6485b8779860c55b5471ce658a38839253159d1f42be6586596e0bf51c738a98c549428e5f96eab855d3f3cd1d08388388ea8e659ea46812a5b97232c3ccc743434c474bf0d315716d3265fcbba8eba9960cb16ea78214c79b65dd570ba9dea9a4a24a3fc738cb50c2b629e5b9fe55c5d45d4c71a6a382fcd319d36d3f44411228ec88bb9472dcd318a07b2a6c885f95327cc90d31535d45d5772c665a0e5e8578e705dc6554718b63c29d5f2dd3f045a8e3ccbf022cbf14e5b8c539d571471991e658ce732c28e27eca96ea1854cd307d65c0cb1f5970f31472dcd367454ca39952fa628cc9571570b7695472a62a6c585dccb3156d0b1aee60d4341cdd2a569))))))
(br 159
(br 131
(br 174
(br 105
(k 7 12 0x9d11ecd8ba9c334eadb364d8cd9662dc69ca70448c659466c5058b36c22c930c529c3165b96aaf84e89b16630a56c933163165ba8e023d9544457ade65c66d5706fd976043ae4986496acd9a756c2d4b2ae6798578c108b2a424cb50c562c314bd1472cce7)
(k 9 16 0x5a99b0b2abe7f816e4799215f3245b98a9d8628d396e356af9ce16f69c62d470c50e76259b2cc16e16e2fca918e3025b4c13742ec479525f8c709f3043049b0a90ed2746096e6d85f8b70b757ccd1952ca4ec594ef165302af827d3b5b4c90c906eabe152648cd27c5b4374bf51c11e0e6639523024ec4ed9d27c2a4a71366d86055f2da7390605397a14226cc10a131cdb0a90710a1274b718b142609ba32a30e2a59718157c61cef1872beb6992498ac995316182635890b7136cb85486d982b68cb99a19224cc72cd830b3065d3b32a60cc59fe39660c33ac1a763eb4a04f98e6d8b30c19952e2d296e548738b29973fc126b0a76628668c91b677832a6e83e9921832764f99a1922ccc167460d8b13b3156d013eceb1a6686051114e2225d8d896e6e8608cd16e374629b617e0e24f8a916a2dcc909f16e0a11d24f8b7604c70db0a937460c604a1304594c50c92d49357d7318517561c61d571492225956f19516eb98ca873b4e66d7f0d8b2a32a7fb0606f19a324b315e3066386388f1ba4f87484d87492ab286691e19a5986691a19a12a74a3a5b84987f11e1262e69d96e2cc66cb98b52bcc565c56c2dcc70b709309d284c50a11a72766289f2a41da4f965304db0c513b1fe69c60565304dd0c72d58904f8b313660811a5993e26ccd0cd2e42a4de8b315e302d398a19a2ccb5192b69e61ce2cac482a4b3189314ff039c445bd17f59583694cb8c1b125b8594cb8cbae65b96d0e76253b0ff1260b7375890b732e6d93b18b04eac2629ce2e260c3565b8c539c3fd1127616eb2b4a0e7276d2adad38d8862cdb6243a4c58d7926d38668e90b73056505b98218162c26d6d69cc557d63))
(br 90
(k 8 13 0x604f31363fcaf82cc4d8b2902b48b29612dc548e616ec08604604a71cc59853952498b08205a3136498b30b48f6a19767398a2be17e3a41ea53abe2be4984e962604b70b108b2dc5486290215223c933cc12a4298103992a498ba8c5204604bd09b14e314a908128e599ce69831c9b1432da598589a62de6287f97632a2ca8e84d8bb5b4b70b72a456cbd8af15b2c25b96d0b6b06af8af9a612a24cc51652cd810cab5a136176af84996e126628499a68e87a847a3a1822dd313029e84d8c515f2c255c8f18350d6d16128e59ad2648ad94909b20c25eb297557c2fc5b86385b94e5482e942b98b68a10f52dcf305a5612344d96616209b3ccb73142c24f84f9fe30e13e5d8769feaf84455f2ea05357d650c9584b750c2dc5894734ccd)
(k 9 15 0x508398b91a628a564b09ba4e84685cd431a66d86d8f62e660cb71733fccd1bf2765a455ccd2a42f4a186d93b2be594b098a060abe5b8739622be498db34c2be5cc9304e9b6698afb0628aa19ba0b757c04327d431666d859a761422c2599fe66b0e0bd36caf8698b909d37456ca951413131669963069b1e1f4b18b1b166e8c72a42a46997234a0e71759d17a5d4c5058cdb16618b2a4b79a65e87985d2c232ace98a1a6152c49ba4ead2a0862c6d97a3140e755c1263cca94744681cce724436d6d3143166982cd9d3166d85498a5ead204998a2f428e699667389f18e2e65c4ba9b35c4c188917a27d692c616626c7389f5b458462aca6d9822ca0c52a56d09daae25e1a34ecc198f4749d09f25e60d6d08e91e2ccc15a4c9026c478c55a423c23d6d27d5b2c62e263ca3aae1b61a63cc9b16629c26c5b8b9ada4faca0b718d234b31de5b4c586d9a62ca62ac266a4a2865c45cd5f0c1abe306a1ab25bc57c4f94318aba8c28cc9856346345997ab685b4c594336c4bccd9921571cec6971304a90c71922be39c548ac8ad9e62b6c195f16d2ae5857327c5b4549592bed38614690b0b4e7398a60b0205f9ad2dc66ca918a35aa18a49634bd750a517e25e598a71431995cc5993e0834bc20c9f0bd2fd755b45ec2c2b8a8655c2e55f2ea13e224528911711ea468a95b427ca185991aacb1a668214b69752a4102286509766e8b986e95250c5c454ada6085498e1022865082a56d2e2608c59435d4cd514ed)))
(br 96
(br 174
(br 121
(k 8 14 0x2cd0d3fc6382fc22cd499e8686d9d217e29e638cd91d3025dccf28426c6d966c48144144930a11d49f0ff234738ba85aafe8e8588911722bcd595b26e6eb0213e6d91d09b17e67b120b327c3348d1621422cd1d65cb70638a92fc2e45f8ab99e16ebb85f98e8684ecbf19e1731dcb73a4d30bf091aae604ce8bbae6508698b999e31c3126e97718e57860d811472c4bf4343125dc668b14344f8b518e39cb35b45c4b99750475656cd7f1732fec084355b1235fd891595bc1ce284c716e2bc4d8739665a85f85fb0e1665a8605470b56acb7afeb685b8b51fe16e57b2e0b7b12b293b2ae39d4f05b9261b633ca13b412633cb7b3661c3025b8c765c5957322cc5)
(br 171
(k 8 13 0x18eb689f14e1190ba942c495f33d9b18b08f5b4b706b14e57c20c5398a7393b0cf1b339c33c4d8bb14e19e4f88696ebb813e8888899e3246d90635e2dace98b18a19e86926afae60cd9b6bb8b113ea398e2b65f8a70b914e738748bf14e5b8302cd98a5dc22c5b8a710ec597333c0d3b0262cbbb3657ccf0c0abe302bb8cb8932c4b743465c9d89d96e2da16ecbabe0632dd770ba8584cd6059b3165dccf23cd30db13e09b22c538bf2dc3364d8bf97e2da5d8bb96e16a33c930ceb365dcc70bf99e5391e17651c63831c9f162538ba96d2be5b8ba8c68b9b02af99e868648db0bfb1257c11e4fada6786794e1ba5b8c099b2ee13e5dd7331ca119b3122fc33cb10932dc5b4c731523)
(br 136
(k 9 15 0x638e7177024ca139d7f60c51cbb86794e31d232e62ee5fc2be5dc5891e63ac618e10e24ca713e69839d8532e17e1ce5c86794e2c65dc6394218e478cd2a446827cc71630a160ce718329c2ea6389f14ebba3219236c679de19236c6785393e69b761fe31c7397f2cc2fe5f8c714e3122c4cf0ff1b639c2fd231cc39c439061ce14e3385098e498738cf58c31c6786d84399e918738af99eb18a613629c33d8b34c10e678db0c724c648538c760c18e6d8af99eb1865d8113b5dc21d8b34c8f039d8b2b68c83ec379fecb8739a659b4e12217212286aee30617291a9e19e2e4498589a6c5848977316598208ea4e89511a34e51d8b12308d1048719232e5dcc598330e13e5dd732cc192919830db274698b30b32348f0e09892be2e48515f1a64685c92a1724e8234bb9a648a1ac0834ca709f2fc27cdd09f2cc19c8d0a72c424ccb8b326ccd18518357ca796f1195fc30aba8d35dc13e918e70e724c698b362c34ce197565d591591731756bccb9661b611a5095f26c2345891e08b3346987b16239d8b58cb7)
(k 9 12 0x5bb0267460d7302dcd34ec31d831832c67f8b199e3066db120db2cc2dd835fc678ff624624b734e66c3758116a22c61cbb8c5977604b748caf0d307d9362dcef08d5b4bd0a72ee2dc5dd634ec2dc2462da8696e3fc5fc9f0b733d775cc624458c59772dc2c65dcb72cce7584604bb8778d332eb28bba7614ec1833c93077aca91891aee0c548cc596d48cbd0ef366c0a8e60d7f0b284fb0e91831d235dc9d86db0617f33c63977306a3b761b32ccc18628d992651cc1afe2fe8c8d339c31c539de1b6b2b363369d866cc539c60c918b30cbaca49848cef2da2ccbd1ce7f91906daca48c595632762c648d771b31a6a384f8a39b6c1b02d388e89f2ca26e48d771772ca1664fa76166314e72cd732bcef24d9759448cb297ac6ac6cb987316b88c6a762cac18b08c739cff057aee39d190b1b4e2e66bcc3b0613e59427cb2b069185cd1d2ca9d8b88d396618ab298339c61c5998351c704334638629ced99975dd812dd25))))
(br 146
(br 180
(k 8 15 0x31e5dc1575c49d14b5dd810c72ee52c4694a16e1723fc4799e2dcbb95723c73b022cc5dc27c604e734c2e4db274274a5634302ab9432ca5dc5297a31639c604cf1922ca60cdb069b161b6a186d9665c8bb9832953d033c62b1e18a7391a1cebb8c78c79665dcbd15b60d6d0b29810b7302c78a507caae5dd6d33d0d05986396e2fe60c9b56c2dcd30bb966b18a58b50b5694b298a0c098756c63d6d32e62cd30b74342fc86ac62c634cc50d298ab9aae8e82cc9f0a760c1230d34355732e4f92f16ec7829c5b89f434628a1966b282dc67a1a2cd7708694326c598a72f47042dc59aee2eec789b2a46744d862d4f634bb8b197750c26cc55c4cd)
(k 9 16 0x67aeeb9862cb293661cbf9772e6ab826d6d56c5b45b98316d26cbbac61dea58b68b28b6aae4d8b1aeeb886990d0c728e28e5b9776b48c866cc797a1365e8b351cc79776b42dc629da19e27669a1ad288e85e8698cd2fe1771b4c56b433469a1a3525fc69a3ad988e8db1a61a686b2eb28e686299a3828eae219e3061612ae91947215b90dc96148ccd091b725a98f28e69c7c8e763d5734c39cad9662e251c55d8f18f584c5a462e269d630e728ec1b4a3661a6d18c5a4608f48c499b6366598428db60d871472c22e2abae6b6848cb70bbb4a678594ef147694db1a514736ca90d6ae65c451d232ca60d6d0b728e1d25955734d3d6045c4ab8d3866aae19a34d97197086b2e2cccd2dc36c468b73bc0c66782cc5399a7f8e71b6a1aca0c619a36cff18709192634d0d14250c73a9e58c4ec17118da509f48c8c99e1632e66792360450c9f16ec793b25e246bb85cccf302b899a2ee638a19ce2463e4db55d6d06db1e0b763c9315e1a65c5570d31a55c4e705994e39c34cb70e736d3b04690d6cc4356d166b2ac2c6819e1fe2d51d50c6a4bd0cc8cc9fea199a6056519d28e13e5c8e719e0c56a4c0acaad8316c7b3237212365d65604d08c0b36181665471635dd570604c756c6bd435c451c1a67d8b32f42ee73b0a2ee7c86687d97acd85b97743418aabae206d5b43ec6997a1a65984e98a2e22f4cd07cada34d0d63c3356558575))
(br 118
(k 8 14 0x157342a198914353c286bb8a1abeac8b6ac619921ab68b6aeeabb1a31608693e39d5718718f2150d17aabb124bd6d60418157c23cb184faee69ab2c2855cbb96f1891a6ad96d604c29594f4294dd2349e8a915f67581444a196d0d316e36aa185bb2eaca22624564f31435b58d098b1a314ceaaeb8813e698628a733d0d06e97a0a757c31c3025399e4f93b09f2be5ba1a5c58d1cab082beb0a461ce5b86148f044b0a5996d34ca186656d3146b455d892ee0f65dc6a45b93eb0a1aba945)
(br 125
(k 7 13 0x9e9750930f948c9d827cdd1ce11e678ce19e31c9b9470a75dc7b4eca71ec2f4ff13e33cb28af92316634c9309d39da7584053a1a678baa8e3e49d87c9ceb0afe09e99224c2c6bb99e478ddaea0c76ec57ccf1ec5c4af8c5869abe5bd8d2c619e302b18af926b28564bd5d5a71692ca5657f4440d61233744f94e7f8b681ed8d5bcbf8b98af04d8850cc4194e14e88846431b1a5d4a102858d444675dccf0cf13e73a861612cc5dc2ece750d2f)
(k 9 16 0x324698ad8c4aae5ccbf8dfaee2225958331c34c5b94e18a2fc539ce0da17a5b55f27a2d2c585fc97ada284a1a3a36a3e5751750a715f2dc7cad28685e93d21ab090a08f33c5b84994e16e33c48c3e55f29c24ce70cf5dcd36dc26cb684d9922ae2dc508b99231235b58933c2aeb69592c28c88685b8e662821abbac21f223a4a8b0a1a3664353d07cb1eb68bd55c55c5b8e70c73cd5b34d8115f0a717534c474b718ab2829cb72f433c5954328431a4f55f18d564b2a22b7848caf92f31c31ccf1ce28653a960bd23a5b8b696634c2de79911088ade4ecb728e5f8599ce1ce62834d5f0ce9ceb084984c4e734c24d5f55c4453b0b72c2e18c585b8bf99ab094b07056d57c3357518aaba4660c5a4c18c196e2d25b52350ca761c5a434a3a4a19ca6e8286d6ad2668584cd0c4b9a6eb021fe31e6784896e14e66833d890af2dce50ff0469e648cb730626c5ba4618e376679e6246b185bb0663d890c715e1e662b2e34d814342aee0831eb0a4618f33d571a52ae69869b0e868c398a18a1e6312ab8ff1575dd0d5a42eebf98950d6d0cbb025b40cf16ec7ac2445a511110d3cd696145940db595235fc18f3364999e36c24c31e67b4658c6d98b34c12636cb70b729c11e5b5c11d22da8699e2da604548c094263a46ab833d0d063ada5b85b8c765c34686886ad20b734633d0d18f1fecd983594b8b1212618966ccf55cf3029cbbb1e2dd6d0bb96e24667aae1fe2466785796e36d6516939d430d3a1a50c1a6868930f350c6db1e1a731e335710a196e5e8f90bf0cd33c638b7435230b796e34d3b049a1a18f13686b124659b09324650cb8b16b0b1a5154f)))))
(br 121
(br 90
(k 9 16 0x1cc23c6b18a16e21a2fea591d2da1261265fc936cdab09356cac8c397f51d5d1c52b61661265bb66296c79590b951d810bf2a430e86886ab62a44e8bf95b57575314e708702498a498498c539c1c4438c7a9e17c9b17723c24c2b2444e931c9f04089331cb79472bc3a41975dc571262eaad868cadb02b791e5b87695b1622de69c6c4a4b0e4387482d91e21ca495b0d65b8438e951cab97e6983b4bf053caf0812ba499062a4c50b68c52fca105498a0ed2b62ca5d57f315370630635bcad96e0c51529bb1e0f5142cd80ed284a93153729634c88aee478b7820d7718f52c8f50ccf0e918a12a7f8cf18e136314af0d315e1a66385896e4787695d2ccc90c504dca1126628318a7a96a191e34c4d85093e11e15250854850ada4385d4a13149b97e0874444988511e08d51cbf0ff4dcb30ba9ea1ea444b304787524c24c24d752040d649961244c50870da2043585d4369266294263858891088a92286ba9ea1753d4890910ea1264098a0c5524bf2dccd)
(br 162
(k 3 3 0xce97533541)
(br 102
(k 8 12 0x5b8bf55c5a4b2a8618a17e869435845945f8c096e8882dd112c20a1173314cf13e2cc314c71472de18aab89b8b15cc674bab2e2e2c196e45aba0c52b25b5750c55845b5811752b25858d0b31525b4284c5574ed031c5b926b08315615fc0c2ae8b69a5244162ae9652e2cc823c588bf2dc59ad20935a4b28b6aba54b3a5d54105098a4089f08728e5485482cac390ec0ada5f8549a608761c25ec397e2e6bb85f91e2864f9372cc2ee4dcb918116d2ba594c528451c605372a4284a396d2fccf0a517e2da5945b4b48cdaea041926b2b02ad822247b2e050a6ecbb02ae9522e6126b2857493137594574b698121c529426298e1370c1a9e7a91e0c613e4993610262810215493234338632cc0a923c5991ac083b88113e2ccbf2dd25)
(k 9 18 0x2b6067ab68698a92869434a39cc7a1aa791d31430a214c496d31aa797232429e5b9ba062a1aa78c91ba4586282348696e698bb99e1814748698e325255a42b633d6d2927682c453ce705b972578bf0398a795229e459ce14b39d2531417ea094f0c0a4a504b736c296504494a916e22cc50c553cc70a78c52dc53cbf37433a92992b493a0c72dc2dc55cc713b1425f8af0b90ad972c08468604932e45fcbb9029288b39cc50e71812dc3022c5892fcdd1770ed2dc589920c097e748b919218e1025f98a0639d245962698c081a4c08624624cf276248498e28e8de06058933c691815dc17f31c931893025dcb999e8ea4a0b9b0a624cf3022cc579166282ee678b998e24a624ff1892ea7385c57330ec088b31446ada0e70a64ecc52c4276654bf18e2dc32a508bf33c34c628cf6041426786798ab69da1b605952524cc718904dc5d6052533c1bce715e6286d9665c85f8ce96e2da428738d31232fd89374a90678c72c4694c485790a27433c9b08b19e468ed2e423cbf8c29752fe3a57f2c255cc39752e6d98249755b45fcb69736046f18119b302b996f09361c8b0e92eacb8d38498b75945bd231fec482feb28c08c0afec48a3aee67859837b4220461cc0a8e0b3604b739d250cf3b4c52455d))))
(br 136
(br 102
(k 9 15 0x2d4472cd2f0af90e5f82ae5f91a4644d93e2be678bf85897725e8c8aeabe63846859a3226ca715709f2ca5f82e45899e539a60bd16622cff1b62ae2ca5399e06529c29cff21c1dc5393ea182c8b914e2e67f84657333c51cab97e09b33c6382e4c72d42aeae97e2ae30609333d5733ad194eaf81735dc9f3fc26cab8bb94e57ccf50c7b0a70bf14e2c44f8b34642462464f97e3fc8d09f26c5dc2c4a70b10cf2845c9fea18ce0871b624c4f98e2960b914f284c70c729d2309798e36c53b0618e59a320cf0ba9526396a2ea76853abaaf810657d77177634106bb8c6ae2ab8bbad2678a59fea1860c4655748c5997e2ae0bf172ab99e29cd323c302b082d5775a4588548af96161c0fa524f517126c5396a3061ea58d2317ea7aca0329222a4ed2ca15929c29c58ac2595950b2854b0e538c22c25943b55f22c1362be86922204b56342cc6d840ac2b0902434b79632ae488a9634434548166d690d245616043162049b09b3245482048d1a6598c19772ca538bf5a4634c08cead22a57149434c588bf0a717e1222c49b0910a496148c8f14e3e96a0d634c9193e122b28931650652c4bb952538b90d32fc59b0e35a5dc5852f05c89b65c59859af6b28bf49423c5dcb317276aea302192235c12ca5dc26c274bf14e11a598478b33242ee1a9520c65cb4a11a11a58c64b061925649f0c189b234b305989b15d774640dd1f41f48d2cc34cb914e13e4db2e1192cc5c89b0b329c2cc2cca765cb104894e2e45f83163e9622e64393616a6485c89b58d5f574b7)
(br 114
(k 8 13 0x2959517a0c69952dc5eaae548698baa1a14321a69b0e5882c5875941a658861ca718e7382742348f34cb70c3895434bf0c72f421a5b85b94e6796a05499eb28b296e306638d28c09261652dd230b758c54b0aa78564c08639225a8638bd2cc2fca50b72a4ed0478489666387399507d5dcc484e826d59204bd10d0fa2fc5985987d17733cc2b025481f4a90479a67496a14e0de34d811812d4b10cf1520b529cd307d2745e8699660a717e699624896e1760ef2c41ecbd31c59855cb10b139cd30a91892f4db17333c8698b09b1dc3e8ef11e918638e62cc2cc539a65bb7e05f93a2cc5885b95e29cdd05f8b32dc5785b94e55cd34ed5d)
(k 9 15 0xb13a457c5b90d33c33cbd10d08902dca7434913b4214298b72f4d30bd3241a355c4bcc398b2b6a48d18fb57cbd15707d2dced0fb1dab19652a42f4b28638cf04899e635190c70c955c2f4bf1ce4d86784f49b166649520e61622be6492611e33c1f4479929196e0a96343a448c8f08f2dd3d0a92ae06788a4891e768245612ae56c19ed995b16eaca1a0e214c5b97a6996ac08152698cf634588698ab9362dc5c4a70d32fc4949d0b70d328616e5399e19ec696a0d3494c714f1251ecdb2f449430a5a8c29525e99215e2042ec7d995634dd5a41622dce917a1472c42e4b70c72ae3025b97a698624bd0bd2dcdb0429362844f8771f49b2c61dc6f14e5b848d1926c5b923624af9732fc26c2325b9892fcb31573122b2604b70b3464c70c096e2bc66c5b97e2c4d33741d258858afe04395ebb8c71a64784793e0fa38257d810d31bc18c48c48d832c65cc5707d5d57712315f1ac5c88f1d24f96e0b931c1f4508c09725b8f66485089d0fb08f2cd810bb09b2bc48ccf1663e85085dca111e3e8b29665b87d84f8cf1b63e97a14236c5b8d32e41b6604bf07b37e6385099e30a3026796e0b736c254cf2e4ed2a412a6786785996e5c857ccf1de19e578bf07b19e5b8b32f43ec21a5c8b33b45898e16e1025982fd5716e2ccbd162698678b70b736c276588468b12dcd33a4910a91d257c18b57c47a462be23c8c8b724ccf0c71ce2dc2dce90c715b2fc33d8b13d29c3a49b55c3b44689309d9224f8cf23c5c9a619e30611e3d98e19ebf82be4798eab8605832be5dc32e3eb2a3a4b709f2ccc92d55d)))
(br 146
(br 102
(br 66
(k 9 14 0x1666a55d322249411772765d4c6ac216e36c584d4aea575650978d6aeab682c2d6ada6486845b5713255d0aeb362da97972e482e6d68c797a2fe86ac23226342dc8d5940832f463d0d5d56d09b17e2cc4649f18b33c21cb18b32dd5d24436c2856307f9472344ecb993e4bcbb8c797333d7717731c61c698a72dc978c397eabada16e25eab94b2b6ba82dc9b0245432dca71432845ecb68c7a863fc598b727c284539b619e1a65a8bf1432cc26cb7325650ef1a63065dd3b2fe3165fcbbae619b51cb28b9aeeababacc8c5828ec5b5ab0811ad6ac259860d6d4341665b8cf5745b565077aca13e3fc31cdb28e30e97ada5085b8ff0f61a64985b8b6b4246848c8d1a626c5b99e16e594db2e58103b9761366786785a9fe5389f16613e33c9797e1de26c5390d16a34c598bf2dc26c5d84d96a29c638c797e1fe14e4f96621a2da5e94a09b14e2c843a1a2ccae96e4882ec9b17e31c5a8778bf2dc5dc638b72cc8109b09b2dc5988f04696e24c6d94e14e7f82f48331c33cbf2e40ef2f426cbb17ece85f91e34c1fe478918ce93624c7d2dc0ee23c9f136a186397711d2dcb332569)
(k 9 16 0xb18a795b24d710a760cbb82da5099e172284a763c48c29cff050b6666c9199e10e2fe9b8c736c2fe3bdb30ef31cb6863b2e36660ca70ff61c935944bc5dc50cb916a1a65399e18e4f9ea2860c727d230d1a4620d6934c9f0d347427d751911b35a5652c2c78b48b0b021a6b2869893316bab360d32c2cd8d98c0b3638cb19430a934d8f5c4cf0cf5dc31c66ccf13e2fd2f55c21c13e34cbf55c3fca72ee9d8c189f1360fa1026044891a598631a62ea2b6cc8ad8baaca28eb0ae628260c166c3acab48b884f96548c61d8328eae89b8d310d18d664595695cd8f16521a2e422c488b32345746160493049a8e2c6bb92f1630cba6e0fa6496331e49acaab8408434ceb1aae8b696312f5a4699651645ccb1aee21a574574c558458cae977067584b34ec332ba82cc4d8448c79772456966411ab6b0209b6646649159459062c8905926c8d0892745a82da4d9126484d861205713d4136469610b930217e34c915d460459aca16d2cc60459b3a28e60cbbb16ae84e85952326c48ca708d2e44bcb31a63025fad25e858ca18b31871ea0eeb99235dd6517a04f8ca234b9059446a467a87302b9ea6991e0ee34ca70c90c18b2a3a3b91a598b22ca574930b531ca92dc12f55c4f84d862ac2a397e36c17e5089f2ec4ec7f89194327c284db29c58c2dab19062ee718bb852d77594aba862ae3024653724c5cd4733c10610d20c58c918fa5e9732a48c89193607d5ccb19ea1721fc2445c4b94642e441952498418b19652e64998a63849849a4631416326e549ea1dc2ca919264782f52329c1572e25a4f548c60ca39264d84f8b916d171172b49653d42e47708131424ca75cc48cbf2dc7b))
(br 174
(k 9 14 0x36c698c18b527626e1a65a95e28431c4ecd3274b716324648d472ee1262c6bf9362d4778b299b28e07d9c6d9aee624a933c60c5fd891831ec6741ed8b2a4db0fb16662cd31230a938c699970d362d570a907d26e488930cf48cc1848ccf58c60431ca936c302359a61a65996e5e848caf07d23234c9f09f172ab8578bb9724785c82e5231775cc5dd832dc7b050aee1dec1a3a2e205bb06de86f59919d6c57708f2ae2ee5b8ceacab48fa11e28459947306332306e0aee8e9522463fc3eccf15e2da0fa748bba3a5b96a6486051d03d85091e6db364ec0c72e4509b64ec918b76245fc172598b8ae65b9ce0b995e64891aae2d29d98117a2e673aee1372c61266999e18e1a75956336c5952327624668c58cb999e28e36cc71ec3fc4ec3d95e11e67aee5487f848c8f1651651ecb9926678b88b297324ce704eda324c20450a46604b72d41022dc4999e1892dcff276181594bb8bfb127386782ca5b99ec4a461ce34d47244c5)
(k 9 17 0x63c531d23165b82bd2323c17324ce70b0ae65b98a1895b45b8ad96d51c2dc5cac20e312f24db31feb281ecbd074ae24f8b748cc717731211e2dc8cac25c46256516531438c63c1c4b734c34d471575cc23c5ba46b699e14318a0c950db7594b794711d52c625810cf17aad8c58d32f61a6868c798a635610488e7584cc831d7731eab85cdad18f55cad989306c0ada0ed2dc1a68e862a1a17f16e65c4359155cbd0d30cca3a648bb99ea1aca17a4346cd8156c0c92dd8f17a3d4c085e8978698bf63cbbb321c96e4a3b02ab8c08b9b12adada54834d611b63249d5d428608150cbb0bb24c5cc53d431665b98a27648c2dc29e5b94339c4993b2e4629a60e652c16ec68c52e4315430ef1a534c604b70b93143fd432f4db14309f23c50d2f0c51ec172675772dc55cbbb2a18a2dc314ab91e8e99231eb28af12627a7a8b31c65b86d94e1b6ab8bf04299e13a4f48696e698c709196e2caa18bf17731c16e919632ae2ae2dd8f2861f6bb99e31e62c48c9d871b1e428b2a866997a0af1265b45b45f92318f4355733c5284748f2da11e639b61b65e98a0cf55c55cc516d50c29450cabb3a2ae9e8c1838d575dd6d1570fa8e90a0bbaae9e8ab848d5733c578c71f46749d15b15758cc19774748f07a89d23c5dd6d23a23a4a8bf0c7a3a5996e649521ea39c5e8bf0ff2465b43665b4e724cc51570c75dce30bb99e2ee5785498e648579430abada1923d54333c738bf0a912355c2a52f136638a19a642848c34c7a89363ccf1fe2fc63848d570cf24cc50bb11d12f5b4cf12f2bc474c73248f13b19e5dcc18950c79a63d45e94e26c5c4b298f0dbb165dccf38c3028697e1c63d4c70810711ccb7981314694de847a3a5b44d8c5324b72d569)))
(br 116
(k 8 13 0x26c5b85b98913d55cd309e96e55cc918a17f3145089f19e10205b1bc3e962284b717213e3126d82cd892c65b9812be51cb71b60b16253b34c16e51c5dd3b34c6daae4e8af8d30c70d3604b72d55d18d21a246324bd03b93a13e31cbd21a5b85b8434c717f32434c9f1b64e85b96aaeaea1592f4564b717ac293a16e5889d95e0c71a65889d97233d5d0bd2ba3e8524b29627d819ea7b025d4a50c4962295410af12a2c42dcc717a5a9ca2ea1732c42dd7f57545)
(br 91
(br 151
(k 6 10 0x6786bcaf98e71847ac268c6055f38ca199233457ca198a05b38cbf049b0a3943065dc56d955d5490cd6346742fccd0c399a5987196ab69da1663342a46695f5d541)
(br 161
(k 8 14 0x18a5142141b6ab96937465cbd2ea54810acbaca246ab8428428b134d4914905d4db2155761c524bd3341572cad89ce2aec394917a72ae648c8e936648a497639c192919c63943d44a8bb26cc904a99e5e8e71cad18464a70c79c62ee57c2de25b1e5388f72c919a62da5d45d4bb3143d46294911d16d48cc9306c38a48c78f557c5251928a2ea0d32465390a2ea7ab2a2ae10a5854961ccd2d459412ab29ca2c6b686d8ac9692de594e5036d235a4a96345c4b696530e584cd28aa78508911ca1492c6ba9522c20f6ba99a514ed)
(k 9 15 0xf66cc35e3bc5faba17e768a757ca38db06248e88f61c5d53718f39da309b1de316538b6b1262d5d0cf2ba324b50b288694e4299a165574e503350d65c474cf5d5a357c9308f1da0632764786b2d462cae9471da56cbf29e26210a47824c8f0b14c4c5b465381626eaba3b4172728588c59ca2ea769521724e94e2761262ba4294e6681875b57509332eaf849b1631665c7129cb5434d30e50bb93e624ed0c5ada18b2ee698ba97e1b369476abe8696a0c924c435b361c39463d6953c6249d8afaee126c386e9620a95dc10a6996a2be638bd1ba2c4710d32be64937574e30ed2eab1865432ace90a2d265575334654435752a463461cc4ada35e35ed190d177312604435875b57514918d5d4628b6a1aca96a0cd594c68e090d5a4b88669815b54f02eabb9895b431a679475fdb316d2ee624624b69775fdab05d5995dc5dcd08ceacac38525776042d472b1218a654b29b30bb356bbafed18ce8af9a10dfabeceb021b131463aee2eecaae6aea460638fa7285747d334292668ed0cd13aae80d65c93a294244cd3958b0930c90fa7181f257d8138d8b2d412614e6999a1c6528428912c4574c96745cc1ceae93a2d4126ae99a628a7861d810bd19ec58b698a5a86285eb16136314b506296a3e862c6296a18ab2b0e048aeaa487c93713e4994e6698132a648b11722f432a5c4c92d41a62e49d16ac589d82f58b5c452429d9d5dccd09d11a1266689d92209d32466aee19a5898a0db2444e83e9bac4aba918244e72d20fa234e505c9ca4285dd491262929d99a598b48b49a6122c084898e093604c50b30b534c6e93a1221663025a98a1626eaba053962244d30910af0a7214b138c2c49d9661622d49339407d2745ab962cc6385058f0a748c29cd31661735055f24ccd43561)))
(k 7 12 0x19215f5b4c72820c72cc16663a821573b4bf33419a7687698e45838c5d8b333464b0e3ec31431c1575d54918b5b4a93b45045b42854131c599870b1983166b69412fccd1f64786788518130eb0849ab618f2fd5746431c1da68cc723d5f38c17531c5d8bf3346485d8bf0d8abe6391ec18214584b68a531c5b421561325190af14931c712cc166648c395e11e67a860cf50c324b3314b5))))))))
(br 162
(br 131
(br 102
(k 9 15 0x4f9367695d2245a8a3863d4354c7f94217e2d48d18614e588ce81b6a994e77829c61b3ab686d85a9e64d8538c78ed16a4f8c350d8705cd5727c5383d4b761c3cc7783091a136234798a561c588b29b10ff13b61dab31e51c9796e1431de4f8b11b132e9db0e51c51d2f1625b826cb71662c48d6648522c0a906730c5b8b113624b3a16eae9431363bc564ad96e11a2dd6f0ff16ec391616e7684f94316e26ca72149d0f30db0ff29c58a8613e28ebd9432b61b6a99522a636cef0ac8b7aca56c8b15b2a4b70c3942112778b70cbade5a4295532a4c30a91da61cbc854da32f255d990bcb36a4adaba81da1163b4b76c4851861433b42ee7696e0973fc978bf30c54d6d5d5630c79b62d428e458a72ee5b83bc490b72a4c318f1de589a613b2a64f8a513b2de5b8798a51792dc2dd5d15d1432b6c3853877abaab93e4582342e2ab93ea1827ca908d1964dada13e5b9da0ab9652a65dcb99de508a90cb16316f2cc770ef1fe5091a2de698b78ef15727c8330cc1)
(k 9 16 0x2bc5485bade69830d6f25e28e5799608d02bc5390a46af21de30cb793a10aa08989792d4cb2c414e30e9e90a0af2cc6991a0c39415b48513a2e9720e7126698498e729c2de6989f0ab9de54cef2dabf8b19fe65c594a9ade6d88d57404e9dec383b8835bcdb08d13a6998617e10ab78e72d42844d41575b45b56f1351472de54b3a4591abc84e84f96613e5084f8af1470c9aee7f97f5e43bca12de46aba1572ee2eead8578775bc8d0ef274c332cc10598469025d45c89784dafe5bc6bcbb846ade9a982182509960a1aea286b1858d6d5fc286baade5485f8ab91e224508cb94327c1bc5f9360738fe27d9709b5b57f0a15bcc136ced0b50b52825882742eeb996a58cb70931de2dc9a96209d2dc5753527cc709d09db0e54cab9825bc3e84ea826d827c3b92a07d5cc56cef02bcb55bd3531c12a5a9a6619d202bc7393a5f8698af2dc4d44a9863882743cd7b1a65b45b4a92fc2dcaf12f2ec850b73162142765d85db6231ca91f42eca084582fcd32745041ad5d2dc850bf08d1ac1b61745b8d65382055d1162bcc38fa0af30e34d6d504a90bb0cc94a34c8509d12f2ec22cbf15d2bc2dcd32a46191228258b3a0549da5d8389860e258a8615e1024e96315d0a3aba658b19972dca90a3aba31e4bcbb18e30d7b0a950ca10504b728634c9d3a416d2e63793e1fe5fc9304593e7487496e13e2dca10c392f2de5b99715b2ae5ccbb96f11a15762cc08e29a96d0bb2dea187f92f0ce5bc9d30c4d4b68a10b75bc63d8b2865385482a57d16f5c5432da1632dca18ab9362865096f62ced304dd))
(br 151
(k 9 14 0x67431cc399a29e61c76982182588bc8b50cd0e96945c4bd90ab18b1ada34a5b5650caaea16a1962fa6493a116668bf5e412645b0e1af5d433464a9276aae2c62d47698230e1da3745a8c16bc2bca10c11dabc8c384e96315e4b8c13a42924284798266a9e5b858d791b92d2a786557955c3757108559419aba94f16f2c676833ced1ba4286696f6757b02d57917930e3b57b55ca98bdad2d9855cb88ab99a594a78dd2dc55c2d4e70a153ccb0b730457b2e08b53c39ced0ab9820b7182649871873348b71453c76ac618753c6095e0b55e433661cb53342a65ab46316769415d40b72fc334c922d9d5b4a916f34616ebd9430b117e31c5b85b96a2ae50c5a85f89d16a5b9922d24599d2144e85bac6116ba99abc8c58852ae274c919abc8af2c61922d5752a415e648b50e916a5b8306779165f8dd61c2de15eb48b70b70a95d41265bb0e10a2a4af594c90b29522a65d9ba7d82dda3032473acaa180c950c95166b296e7d9820a919d3357501f4a9324711d216e62c58c39d6550cc130d1d)
(br 171
(k 9 19 0x9d193304bb99b0f330c13e699b61e627c574e90a10d35e4768f31d25f834c9f1791da15222cc395d5b410a6996a5f9820ae97523a4fb5e5bc3b45e46cd1322c5d42f269a3a5a97e5ba8e08b32429c64a860c7a86458daaea5a829653a866082a4cd16a0c129c5aa866988e85a91a0772dccd14f1722d4538bc9966085a8468cd0f95b4b9ab25dc5658119212a30d7d5740daae84f99a11630c8d5e464c63d43186a798204690e6094615d304b728419211a729520e22daae96a152ce9750b733418b6bc6655b33aae8be8c799aa7866d5d5b417ebe82546d5745745a8c32341864f8d3335793048f06696e16e728fa8c850cc308b2f650c853a4cf07296e10a5d4cb0b70b72141c4b13742fc2fc3957f19b10aa79962ba32c2faa1a9e6e8538dd3b4374f32a409d32cdd2841f47682faa78ed0c5a32aeb622e8a790a5c8a18638539a62fcb70d7aea53c8e9965a85e57330e23a13a1a6ae98722c618699da17e5ab5e23a2865a8a71dabf8768768d327c23cb50d31dabcb1e09331c6185c8898d316e30c8f14e50c50b42186c585f46eb7241863db936d4f0468c794229c2faa786cdaf08b23d5d2551933cc139c5cc6182845395b30cc106198228c5ccb733cc78658389863053b0c32f219e29c30d8b09f16d30d75305530db1861af2f2648669866582fcb991630e538c32dd1d03e8698950fa61c45962ae8c33a4ef)
(k 9 16 0x275772f62ee30ea99de15e2dc2c4ef16a505470a398e36c5b8cf1feb78c3836d5d27432431d7b15b3bc58cc13fc2b2bd8ef0659de5ed5d51d7f051ccf64c13ac996ea78a083fd7b26abc8ed1793bcb685e51928e5b477afe159296bc87fafecb8a08a59fe16a3b461b5e39ca3aee2825e4a38a3ada3bd6f07f8214fb51d1d1471de4e9d2ba867456d7509d0bca326096d14b2bc5d57b5fc5fcba85986094e30d9d0c1196bc8e95bc2d58f15d17e1662fe6d98230c6bc169304a72ba30d9d37466b0e7f82966395e2f67382d4d316d13a2f26998e16a2bce71d2c985b8a71ce19e39d930b7326639822fec3a9e0aeb3a5f8182aeb5617ec3afe19d504b68bf1621822fce70e72daa796e0bf3b46755d0af2d4a7a6aa39e60c919a1522c413a5b992bb9de2d20bead2738b71c4428738be8dd594c153c3ec29da70fb14e3359706694e2dc7680f65b9927db6e19e334970fb0a732c6d9ce19630c25c2d45495e274c914b3345946194232c738bcaca3625e4af52cb68bc96d6dc2a56930419e5b8c319633474833cfb30476ac6bb8276b19925b9f63b45a8549863346585b97707d96eb294b30423a6094b29cb4ade19606d305650cb39d4f3fd43))))
(br 114
(k 9 21 0x30c28c539fe0c11ba2d45c8bd5dc7795e33c73829c464c70a733c2bd370cf3bca38e73056109326a464af8a794314e678a31ce18677aae1260c096a16a2fa4d98229c1f4a555ccf05a99e0b514a6794157c504af51c16a16aaf9021664484793a09b5fcaf97208f16aaf98253ce70aea462ae274c319e779962f20af14e6d8c353cbf8a3ade16a2f452814e49a9e58abe053abedb80e2c0aba316182a1afad384188993628c4d4e31692caa18c35dc2b6448913b43e8a32f43b4a507130c294a70ed2d42d4950a711e608254a72c5570cb15d4d4304ae936a399e14e31a5a40e2698ac93129e659021024a8574a799630c7d09b19e2cc912d408694eaf9a633c23cab986588578b313529cc139c0ee618c194e0af926538c308d1ba5186191e9a8305790c3162a784a96aa1853c539872f42c4cd17614319c479867183045d94e14e53ca399e07b29cc70712d49b3fc5f426c6597a28e17a638cb18233d5d15d14a3e82f41b4b133ca70c714361c53d970a709528c2c48f0a532d77153058afa2757755cc33bd1115d05888d30d790b10c096226d230b936c0abab64d97a146608ab94a67855c2c48f31c2ca6391117955cc092e6186d86399e30caf53c2ba678498cf136af8679412bd470cf4dc2f413628cbd33c28c12aab96261830d23294ef057c58d4369c28c28c7708f25c25c28c7715ea1aee4dcc30ef2ec1771dcc330450cdb15d16212a618a51826784d44db4e09353d9309b5fcc73fce90c39de18e2826685c9da8c8618cf18232d8501876251130c50cb51f619a38ced584a0b1a18d186a78fb5a458458587077861a86b4a9e3b450cb55f41f433a618cf2346e8bd1721622cccd5952f)
(br 96
(br 119
(k 9 15 0x2f4286c39772ae4f85e9fe051aee5e99e2fe2ee3a45fcc39832e6b08de0d361ccb850a8e2fe6386757529d110a114e36c1bccf55d5d16530a17718e88867aaeae83b93718331c6f0cf157574a70b294e6684f99b0a732e5dc638cf48c31d831b6c6a9e1a64dca38a7029d432a6bb94726e6784798e7d855cba8ee1465e8af1570acaaeae942142594c3a8614297850c43843aeabb86795b55ccb1122343249514a10e4e8a12ba5d577050aee2ee6592f65c2944e92f31c11a6995d0ae92a64b0e1122ea508be93aaba22618306b2aba584b482f56904d8a314e678639862224f9222ba192b499abb866413e46b1ab2961091828d9b2f457866996bb833ccb5cd5d6a417933a5ead2584ba94a2d257414eb497a11a15eae8b993a2f5a91471372ee51c5399e10e4dc5389d30c911610db5a4a5055ca393e428ab965284528285752d25e8528bd29ccd62c0b7b3a2eed297a704cc9855a42ae15351cab97732c8893a27cab93629c10ecd942142488ab853aa628e4f9122de55ccb2ca5e82ae4f97a66aea051aee64ca79975944dc5d54709f5dcbf97a2ee65cb29962fe6dc639972ee8884fae613e2ee678678ba98627d9b09f51d57575590bb8bb89d32cc3069a8e28ecd9830c35dc9f0d319629c14a658b78af1e329c9f186bb85298e9183b832d9f2ae5bd7718e17730c66ca34dc91829cd313728c91851aeec7848c3794655c2e6b7996a399e0cf55c26c3a49515d28462a8e2e630d3736c28cc18b29832ee618ab8c75a52f60525)
(br 127
(k 8 16 0x12653cc71112eabb8aea6e0a71b6b0b0e1e61632e6ae873b0eb092f16125eb4856453d6917357414ec9aca7984347b11a5947395d58497b4a18131c3ec951370f35947399d575890c71b66257531419ebb8c716515d1da30cbc99618e32c508cd4357517f10d1a35f493073b4e23c659860be97a538c748c29ccd5840c726d830fb29eb184994e88abe1963a42fa65aea0b897d53cb1b0214f23cc5865af213ec9aba21a674bcaea88a6a06e8ee142142bc996bb82c29b99e37495049af232c334a11ba11d33c9529c30ca79b606b0913155d0c5274274fb11d2846e98e8c83743b4a797932d8d04f9961dd690fb2f25781dc9533c30c67aea2f2222ac96511d32c9f036986668224dd2c44a88e99e7db6ea796f2be2745958f15f2ee63cdb965564bc8dbac25eb1a0e21772f50d0cd27d6906687f2f4b798f13eba94e1da2cabc90e0a709f14ec18f38fec697539d43)
(br 115
(k 9 18 0x18f13eab8a708f19631453a9e19618e32d7f1760b949431c24ccf2d46d91e2fe59851cb52bc5a4ae96516653816ac789f55cd3092ad29786d84e92a0c5274d30499653155d17a2354f69414e4786785a51d13acfad25949304996aab977494ae91e11e5782bcfb12515b5748f0af17d4bcb34dc2cc79867aae5398ad9847829d252d2bf831e4991e29d570b9a4a5785a469d5d24c53a9e0c711e2cc65afeba84f8a705749d23c4f8a753cd30cb2ca2cd2f65c33c1bd5d0c7023926678b32d43ecae95e0931575751d0b52748f067aae5945994e2baa78ed0c791e53cd312f1fc1653ecc38c31575751d2358908f2fe1bf5fc9f06d91e2ec13eba94ec78b08cbaca9786792f5a463453a9ea186794705c48f33d57088ae2a78628af08f28e316ab99e11e177494c51115e54f166ae8a797963c31463c5e99ebaa6a19d4d4b09651591135e4d485c8bbab26a4c0afa3e4564a16345f4bc9652b2cc86e8f914e1592745eafab48196e1a22ae83ecb90ed6d4509850a10a72f59d18aba84f8658a118a5a8c18baa867d8498abab22b224c3694e6195d4755f)
(br 103
(br 155
(k 8 14 0x518b10c3294e908f29c2ee594b998e0a76042e4c5abaab83d95e15e302474b5173574a7848acad28ba95d4d4c5047a4a5d4c08c504728415d19a62b02a78378a35947f15d15d3148d0574c513529ec09654944d575029d6529e62aae4d829c3ec59450957574584a74747698a2ae4db1212a2bc3166392560454d572ca62495284564284b906d244c502d4953142d418e495812e655d5d2851d0284b298aaeaea1420b2aba316ab9792849563459417249aba2ba5099d0b2942c691a33519)
(k 9 16 0x1190b296a628c0861acabb8a1a222220e2315812ca12adb84a8cd17ac78565650d30c526ab785395ec08b78a75a459488aba159574768c98af5f49a827d9332c5e96504a95f5749aa223c650c79b1e33aee0c526a57c76b021351ecbd0c51794446045dd192be5085dcd383db268c95f12531565574c753c314196ae8519a61962e450b4a928474c52ba5a8ed1731a67d8574b50a13b47dabe24a1935e4ceaba9aa8e09f214528d30f64f8368e25385e84f93111e5391224a2623897a19a4786d29c8309f14e5747c97208d23c1944693e29427ca732c286388a191e286468b2847aba8c83891929ca1010c8f1c44751909334c63434c8c9434942f4498b915f0e250aba0e22e4b50d329c6725429e418a712516a29c8f3142145e8951754c49b04f88517a538cb054c9b076bf88317513657ca18519731e650d7f17c464a728428462c9b05e8ca53a620f62844688e85291a0c3114cd27c2546d09b36c284f923c4946d89531487026d253a426ca109b16a628c7a8631a0864d84dabaa783a49f0c32856f0ba8c097563caeb4e5c82ea929d22e417933aaea325082e49314226cc554c27c2325084f92a3145fc9b14a928ae89b1a6a782849f2d43b0c68cd2baa78314a109f48c4d49308d34c08acc869aba11a9a93626a52a4a119284c306d0369266296a4789a8a106509531e1da86314a71dc57417c5293605ea4a4d8b109b254e90710da5382d45f46d23d790a71366353118117147476826c1b4930d2488b1574c504d84da3a8c84dabe314a131d57))
(k 8 16 0x6d832cb29871ba3b86e8619962d48726e978a705aa6ea395e0951da2d55f24a142494374c34643748685944355734c55c6d92f2ca6284351157d7d30a17a0db34caf9195941863cc24cdb34c705191714d557634bea221c4bf96112660c24d6357c57c9f26c342798b8a4617210a2749f36caf9a635a8c81ecf30db594589772be628ab8de9b5444be99324a5e5351194bd8106f1650db0db5949369c14ed396223264c65cf31a71e66993e2ae2c6465a730c43455c8f1426242c4c548c1b630279a324d58305398348c464f318abb821ab1a22afabaa782ee61b3605a90e0b51bc935fd530aba6a2eea78a798a798c0a5e9b82bd5d24a3b42cc27d2504aadebc95d34c27c9b1811255d4674af1255bd350ed0ed60434cc1abaaf8fb51cc7)))))
(br 102
(k 9 20 0x3029291112f081157465250aba3251c5389b4459917711117d69c5e45c4b555c53b32a182053713746428d4712306191e2d46191e338a71f228d1955c28c8c9371fc23c8c92f12551db30316aba228caf615717f4947b12523c519361866cc33292853b1e5fd571575bd4305aa222225e557286afaea24a2223cd4714728c4785e8494e32d4628b10972e417a92936ab84284293e539a6678a795f1194bc444445b11974941726288c96223226c314598929364084bd2528458892ba8508c209b5d45d519175315690c504798a3cd37157464315472be0a11752c5194bd9915451c24a7998a14f32d5f1250ed24a30c7f4bc0856352f0c3196ba8a7a222ba92a324e98e17730ca3891afe186ab85398750c0c95d4c34bc19e21ca715730e4f86655930218661d65175574a10ba89d55ca509789f2ec6183e9872f430c33c6d8c325eba94214a1b6ae8574ba9a1284bd13e13e4093a08930c5e9a651814a6797636c4f8a70bb32409111229d8b5d4b485d569274c082258b3026997a4286644f902112284bd0a513a61996929de16a2142846297631c1dcba9862ee2d24e82f4b2aee63cb7aea29e30d6311918a3bd2f28c58c5a430d992c6a196117f1462e424c4e98e18e50862a8e119286bf8b4abe53aea658bc830c63aea628658bb986a19873cc61c4e95d1631775d45e4a709f61c58c31c9d19d5d4c3aba8c82ed8714e5d45dd6357c2eeb48274c30a12d59917758d43444ff)
(br 90
(br 186
(k 8 16 0x4d4f31861ea204314a106498f46462a4a28c6cc11d68d7131ea18ed07d07a9427691d1f28c847892a8617a3e8d1a629a8718a71726984955d2fa62aae6783a41da5c99e1620fa679969a89a95e0f31963b4cf1872bcc50888f333cd31573024447c832d5719b444c757c44434ce927d4719714734c4d463cc5286678af15b0d35e44c4204c695917abc8c09110815a50d32c33d4357c0af14e33c479e61873cd9715306f51ccb31422624ccb306af86795f50d7f39c2f4199474c919e19e73a86306638324678c747413ebb8c73b51906493a3b4c54bc102538508a39265bc5789d314810284933144d8628b9274c71351365e99617732c8f0c526a464a30cb4bc2b69a85e9368881f4659362fe57cc70639969a8c53a42ca2f5770ed2ee658e750cff)
(k 9 17 0x444cb31c4447997730630d4f31cbf84954f33c11abca8e2ca9b95e0b298a9291139c1ce478638f318629d4f13eab85fca7853d2523ce71922227fb0e13e047b16ab977222678df9ce12539c172739e618a2ca9299ea795f34c31421573165494a4823c7998a738929960c486995b494c533c0cf1592a6bfa4a628f339c33cc955c51c738ff44418e7f87fa6e74b3229e24a32c8f0c52de15b39c8f0c51964954f0c53a4c713e1e618e749fe292978678b89ce51c31433ca3b6619e8ca4a29e51ccb04d9924651103d8c531c7f9d218a4652f2bc3fc624748af32c1223b5891d27988ca5e1920c926c2751931c464cf4441226289795e1426583ccc51d2638244c533d256644bc7f8e30928b339c11e25e598c339c7f8a73cc7498ac3862c538c50911f247aae18a53cf32ee0953cc51a8e44427c44455cf311e67818a6789f11eabade1d2af8498c308f48c23ccf2bea798e31e18aa781724798a2bc23c62d4f33c1c40ea4e8ab91a214b963ca3a4a14f2c453cb932c63cafa22739a6c08978659fe062996ab8f325e444a19ce19e2fe7f87fa861713cc889ce18aa382752530a2f4a1a5e29e4bd192bc3e42ba4098a57c286af8204ada4a628afa2273862a8e1927f88ea5ecc818a798cb2c26386794e1e604a90a12a63cc595b23c5ea4a12a18a53c830f529cf322267aae222a38579970cf13e04a90d63d2523d570cb5dc65d472be444e734d69))
(br 174
(k 9 15 0xc906498a7485c93512531469888853aae18a92a460f623cc30478e954d370b914f14f55cc91372ae629e61113a55f01ecc92bc3cc5786f31432d350cb34c2e4698699964f869abea398e14f1da65857d352ed5f27c57863a9e889ba15f15f5d4cb10a5c85098a23c34cbf94f0509860931ec59afe0f65783485c8c323c69a9e29e6598a9286281bc5798a11e5c8cb5fc3141ecb90cb234204d3162a79e6738c08ac8b944462854ca10a130c4f8b907f2c4cb157032d232a65cd770cb30d2504ab022e451ccb18623c0572bc32c9f1532ec7d1232e467cc35dd11324172a98c0b121962e415ea39533246d93e749de18a186588c90852e431432cb90bb99664aea0a33242f45c98936c24cc70610fa659d21960b931c31cbd19674830cef2320625c95f057a3257d8132415e65861962324639ba889fe0ba91e29c53caf0a10af0d251c9528ccf0b491e14e678a795e0f6bf9ce29e9a8baa8e55ccf05195e628ef0a99de0a330277a8e698698628f663853cc310a136699ce5e8a98a79861ce678a30c71472bc7b0594cf4dc738678e753c2ea67aae5e97219e21a638a395726c578baabe2be53d6333c6d87d9a617728e55cd30b12ee55ccf1b67785d4fb0af9f6698ba94258cc72f51102c4d314f1872fe479ce14e34c2c54f33c51c30ea78b339caf17728e28c588ba94e61c4e9fe629e60afac64dccf1de34c24c698ef26a6381a651c9526e1a6ab83187f1f4cf0af0d2aae698ba8fa58c4e8b18d357cc70c48fe18e4d9fe34a274ef0cf234b906da6e51c4dcd389baf637eb295f0af53c34d5733c778588c49462c2579933fcc53a491)
(k 7 14 0xbb8ab98a18a55cf30f31b67a84989f1626584d95f44453c31418a34cb923c15e629852fa5c9a62f54f4943751114f32c5d488957286af9ce1b63cc3cd771ce1415dc374a729e658618c70cb14e5ea227f85d434cf35054706d97a28c64865d2317730ccb09197a17aa98409962ae314db0cb29e6486289185e95332cc90c930d77494ef0579bd4945d8bd09517a618b90bd0bd172929960fe3bc7d83bc550fe928c5324186be9853752f))))))))))
(br 114
(br 153
(br 133
(k 8 15 0xb499aab94934c05688d3a45134caf0b715727e0c10ad30a9cab22baa795e29e272ac94e6da6e2b24fca48cb1591732ba4fca4a6e1aa0d556537272bb95e27ebf8564c117f3749f9772c6ab83545e55727232d592c6af98e0ba9aa28656860856abe9cab227eb18af8b309fa8a55c50c2d465939305592b44fcbd2e434a4e4af2aea7814e32d4f0a755cc11ba2ce59a267386093f033ab795d2fa2dd374e44e55f2bc6598218233432cc355c1ce6095f61450c30d570a55bd690af1ce15a5287396e15e60a7eac85b89f9432bc618c78579ceb48cb0ac935304ae97d55c30465b0a1965a4a553cef)
(br 137
(k 9 12 0x2a4699571961366aa8e29211eaf865a8e61ca7854aae6d89aab235454a6e34c4dd5f19d1963555f2d64e446454aba5253736c18f36ca386dabe9ba9e5786d95f07195e55cc329c5ac66c9b95736c26a6da8e28e1ba6d9a66385695d19602e48532d4706595aa5abe26a296af98212630c5488c99614b2b4d30c49525f8aea96574b4b3a2babc8bcb1a296beabeab83b46eb4a26a2beba8478af34d4b2bc538b315a53c9ab262d25d4a90a90cb17e4495b1ba122232ac9822cd5d44415a2ba4d4be91e2ba54860af2a7832c63a9e0d9a6ac989a91e578a29591fc0ad63c8f16632cd359c23cbb8be8ad34d574e4e718f2e66245643055d15d15b2b29a97a17aaf857cdb63c26c6243d9b62ec61ae618e2ba61a927486256915b5245dd591890c4986bbaba2eebd98930aa48c2a9e21a51d692a42bc624bf0e32c424ce714f36c5dabe2fe5d4574c4a9656c37460a9e29ebe82f55b5242b6598c15e5354442bc56cbd1ce16915213660a9e0a930c5e8c756d890c702a577444c315d2b25e8e75ec1ceae8c4863aba5e55b1871ceb18c7ab2159222638e708f08f39cc35dd354e4ff)
(br 119
(k 6 9 0xaf953334e74fc52aae2dc55cc10930a52dd6b0669261825b86755328e658e75140c14dd6b16b2ea574b4aae6186186a8cb5fd4f)
(k 9 18 0x14731c9b8624bf9aa4e45b97e0c69aa5c8c30bbad218d15a9f8c10bd0fa598c6abeac856a8a1a5564b4a9e34a2ecc305998f28eac9630a2b1e2a42c6c7976b385d95957c564448c99823754f2bd430bb0a930c176568cb0ad30d591431a62ba61a9eab815a60afa3741672cd7d31a1821829c859ad23262ed8d2b42fa608be9a26eab204388d2cd590ad2ed7705d939565630b31ba53cbb859ac6ae8286b385645ba6eb195e26e55cbf1790bba723757d2b2614375a508cafab48588b5182ae86096e0fa54a9e618b182bcc7856a7ec68c6b5a1a557d9d0af375691772ce176c2855d8d6955919d5e4baa62889ce38c30c574a19822865b8574caa82624bc861aea748b494b17515f28651d692bcad81d2af9892bc5babace850caf2725a58f15b1a56741763355f5d42eea597563451d852fa1821ce6a4b1334d49825dd4f2965ac3355f5f41863359556c58cadb0a2b62be66aea9c8ce8bb0718a35f461c2dd7d30c6244d95f17d2a58553c61c2a4e70e757c624ca97d2dd5b0d10ab31c668d295257d471772be2354b052d7729e61831665d7d30c73b7a14e66829cc31b639c5bb2aa1ad21bd58c6e8bcab60a956c5ad772de1bad2afa05f9865e8bb99aba8295a51a51ba5b8449762622345e952c2a922ee18e6182ed5f1ce30c7f1770c11567386957730d430c10ab0c350c39d5f6348d0cd07b0ad8f6bb95a2f42e6bb9660f26e82ad8d0c30c35dd9d2341fc3d88d2e650caf9820fa2cc4682acc1374e72dd591950910c3655890a715666831c2fa61aeec493618628c316a595e15ea38234dd2fc2f4c70c719b5dcb30a939d7b08d1ba17a36c5a8ad9862ec598fa186488ceb2a5e53516914f39c4fda513f07b5bcab13f2b25dd732dc2f46d8bf18e3344d8ac8cd2ec2ecb757d5d444ff))))
(br 156
(br 127
(br 136
(k 8 14 0xbf30e61850ccf52c2966182cabba965643125e56353c5e56f28c5bcb18cd655d50b728c73afaa1ac659c6bd6516357c28d5d0cf1860bf53ca35bc50c598b54fdb10cf067af245838d5f14b50cac94e2265a8a184b8a1a96b18a59752c6ad8a1ab26185a8bb0b54fd5d0a1ac65743bd5928d9f1650970a192e6195f07d0dd22cb758c28628661ac61c6af8c9aba578ad9632ee57cbb0db176126d19631651b6a1a7e29e0cf136a794e1c618677866a86bc84d96aa5ad21620a1b2a5a8a19675ac44c22ce312626d4f15932aae99e2ba22c5a97e0cf2b4458a183e9527185b97e0a922cb30549c62ec2a4bf146ae99a03dab62dd6304daea5d84a9462ce1ce2ca4baeea1861d5b57412ebb96f2ceac8ad96914359c1a95f54f5dd4b30d7b04daf21467795d17b0b59861de5186094b26c668a55e430cb753c16e86ab22f22ed5f053b261fc38ace2ccc7)
(k 9 14 0x17a39c28cc30c385d8b52a45e4c756c5a454a9e14633ec389b2c631d5d6242ec33c30cbb17716b2b4c726c152a294b2ba578638a91651526185499e51af61672bc53cbb829cc114f2b56731c56d870624bd53c53ce70e75756306794630c5e4ce98e19331c6785198657ade1790e756cb39860bb5e4518af33c2f2c098ea5a6a0b756cb385b93f53c2a5632961831c6a596357c6544fca59361f6a18a91432dc2866d85b9c630e61abe32a9f95929664c30c5bd9550d6915f2de50cbd8fe2b252ca3061abe63b3a5785b856caf97226cc705c96a58c8f05d94b2c62962ec890da6186396618e5f8db2b4e717b146152668b71b62ec5f42d55d3053b43461c2f6b38c752c9f9690c31dab19590639da61cbeabe0fe31ca58afaf214b294669955a4ae830463abaac8c395f2b2c08b48a316a52d8f2bc2ec5acc70a311614663831d775ac23c518bb18eae8d22d61baae8b519a4682a831d7922cb585a8c7146ae96214b19cbb96752cb191e1fc975ecb4b3a17952c671a711ec0abe2de51823da3146ac8afad617752d4330cbd0b70af97b5745199a9d8a5857428c28cc350d6f05babab193f6c40a91f4cf16319d5bcc39861c11f458cc3335690bb16e1465f83e9372f259ccf16f18752c59cbb0a19464b85196e15a2c45dd4316e2a4af30d7b08f15a3045b8bf0af17752c5e85eb0e5bcc32d424c26d93055ade4fcaf9792b65b84fc9b5ac30ab789b28cc759523))
(br 137
(k 9 15 0xbd85fccf8bfaae1652faab95d166b7a161721b61b6c0a6a30d4f0d51865dcd331c13536c698c353cbf17316b5bc15e63aba1a95757b18126a26e66c26cc731e5dd7b05ea160af42d7b0be9466bd35196b784b8c498eb1863d351356254b1ab07495ec09a6a78302644be98f4d431e579a6a7ace67828ccf17629c2de679862bc28a578a732c0a52d45cd6b56c2b6b58c112e2d55715e32a28ab599e19ea78ab8ab98e53ca742d2f0a7a220931363754f2b42a4c31aa0af59c2bc26c5789333c42c4b9b61792faa2996a78bc94f22d6309b0d0952658304a92f656c4798613653cbcb2e25e5dd7b32c608549b61366192e1b611e65a16ab8a782f57914f14516abcace9a865819e56a9e4b83554f2bd7b52c55c25cb914f19615b58c53d9323c23c65aee33a2d45e54f5fd351931792baaba16638568af056d8723d8f0b555c2d41a426ccf0cf25cad0ad0ad15b23c892e42ce568b491e5785682d8b523ca70a732d4f34ce7)
(br 133
(br 167
(k 8 13 0xbd95e658618e305195e5e9574dc1a6d79772b60cb5ecab92e17238cb49a6604d32bd8517a1a6ae8cd15d36d3f0db304b70cb0970bba865b8c104b9c651851986ab8b497b2bc9f9de15e0692bc3e8cd185294bd05dcaf38c2bc28a5795a699530b715eb1b020bb95e6993f04d96eb1b1e2c612e28c58c831161962fa5e8be95a2fa869c6528bca860ad38c4d85f49750c1f4539466680dab18bd5f4668a317d4dc17b1a57d2ba26a5e916618434cd07719a569a6ab99e065ac633c9727e08f354af18234c61455cd314516332c55c6a96e5f421aab9a64b8c12e4e7)
(k 9 16 0x62cd307d33419ab298e2d611e5ccbc98b30c5b86198eab85b8ab8b730c19a8688f31c31caf0d798e5ca5e13f1827d95739c32223cb984ba5e2bcc318e39c5ac574b715e32c28cbe851aba7782c64dad62a4204a333c38c3bcbb15e19e61c9794631c2ec63a7e27e57d7b0cf2be6994e15a2f43041dc6395a2945baae2bc6598666aee0cb1f456833cad2ba27e3bc638ab99e5383bcad22c790638ba99a254308692b44ea7ab58fb0cd13aae95e27e2ba18e4a9025a833cbaad626e5794a09ea7e2fab79f60c74fca713f2de5a8cd0558a32d2578b504a89a63957574c10e90cb1232bd6f03c9a626c518d2294cf0ef304538b718eab81825796a146cf85798e0cf14a304c58d2aba6e61857ce727e16a0c71ce8689b99a9f821ad9886ad25386394aabb2a21a27e2143e9ce1de4dc64ce72fa569f61573bcc32e55905745a9a639cb70cb57c5fc9faae10d19a698af93f39ca70d515d1ce2946096e5784b8658bb11630d570931c69f829cd519630d7b3bc2823ec614c358430c1865b99a2ae538b095eb28c5afa97a7614a0bc97d2947d5ac2f2b5936136ae89e96a15b3224798b2e66186594e15e15ebb832d6f15e638b78af61c2c45b84197333c22c5383e99e668c3986ab9de12e1775ccc39762e664cb18b1aee5785b8b9996b7864cb18af5ccc705f56b33c6585399a31c62cc88c5ae661aae9785385d8c70ad2ba678304a72e55739d45))
(k 9 17 0x57834c60cc70dd2d2614c36054f05f8d34fd3b0810bf1aa2dc63a9e06aa7e4d8ba8af50c2ba65abe047b465a8bd957654d309304998e55c659361aaa18a914134d630478adaae5ec5a9a631c05334cab92e5ba9e5c82b44d85b85baae5c9a62fc2e455cac98526cd50b916a172ab86e95b57ccb4ec2c431cb90b38b3af650cbe92f044ad2afac60af33c44a9e568698b90a5a8611269844af656ab20b91fca59962b253cb730ce7069ace5bc15b564e70e72d2b1abe1ce06d39caf14618239cc753c2c6224b955cdb0b395e1622a459cad33c16247aae2ce5ed2f2b4ae8b3a965a45a4bdac62baab89a8b731c15aab85698eca82bcc30ad31cdb196a78224af1a30ab986ca861a9e5685584495729e6188117515e4d96a28660ab22d6286af9770cf1972ee52cbd8cfa6e4486394b3045f55715715e30a51856aba5f45698254c2545bca333d790bcafa3e811667afa316b4a86a798615e2d2618bd97619b30d57061a865e4d34ecef14a2ee22452cbd8c597955c61c11e638af52d7714b56cc338c66a22057ac618617d38d5f565370b527615f2e44d8b298e7d83e99a07dab2718af85b9c6ae8678d35ec1627d98e13b38cb52bd3f0bd0c599f2f65c8c70af3055d1f60ae95e2ba638ae8a32dc7d06598e28ced33417a2bc1c14dcbb89d28c5dd690ad13a2e4c75656f30e02b4e931d5916f28c57af62b2a5986021cc35dcd305baba4b85b8658b75bc2dd7b2bd3b3bd23))))
(br 159
(br 127
(k 9 14 0x58cab15d2c65d8b30549750a959465cb7344608d787731d2f0bd8bd8bd9ce598d7877166b98594d12f661ce32dc1625a4b71952b416e5298216e18e2dcc1605890579c626c49abeb0816e5598e1562dc2bce31366785b97674859cab12e2bc097345650b1156669c61af12e2bcafaca5ccb704b96616e5385b95673a861363bc59ccf17619ea1838c4ba862cc0ab59c59a86678bb1932ce638678a1982ba95a1691f45245785d8c75acd116a16aba96e16509b17aba99e3ec2ea5e82f49b1627d98e0b726c26c26d4931d4f05b8bd594b53a5230a90cf26c2ce31e4d9ce2d453a861a20e6609de16a1260b6a19633441cca72dc2d46895d2d61ec24cef1632dcc70ac9750af12eb498d344214b2af65d47d0a91bc50cb515e6786794e19eae8575930852dcb598e5982ba2cccf1f462c4342dc8f1cc0b65b8c724c5ec4d966688668c71665385d41f493344574b32be2be2dcc72d4bb05394f2d64d8b287d193574574b3093166539521826354336d11)
(br 119
(k 8 14 0x9786a8b72869186883994e26d0b0a1a165d8ab94334c9e9ce5946359518d3ec3a4a197a2de6a8a75ac5d4c68d55ac635434f4d10e9123304fb2bc7685acc11720fa2e4675753542bce957455c12326c2bce31f4d518221629d433355908896b48c2dcab96b24c304fb15738c18e399d21ce2b2578578cd0af19a71acaa18569a6a7860cbb0c9ad63b4ab28609d444d31c6988444d316b0913ecac853ad2504d517b06aa465ac42d7b2b45ac5acad5a4362b58cead234cbd0cead25accd594ab86a8718d355c3ed5f2820c155c8885f8fb355590d512e6ab4e39c4455719a1aa978d391f2b4608c98e323e5bac2c685b82bcd55ac2ecc10ab0ab2dc23ec69a62ed110b71a6ab85b9d2aea760ad16e19a2dc60a16ab87daea4998715738c15aba9a633a505830b75cc64c3ed7309b60d7f057a16b59aa29214eaba5e1a653cb595d3a42ec3225c8c119e858718bb12634ccd50d45)
(br 133
(br 102
(k 8 15 0x31aa78a733c29c17629c7d09753ccf1a6ab817558c9b48c58c831261a22b453cc894e19129d7534c33c5991f2f65a4532ae0ad5ecab8c22765a4ab94e0cf29c598ad1a2489a62c663ac22c636c3457550cb716315a18729ce305948538c38c53ac25785394133c31c5396e9781f56915914e232b0b1a2caa28b0965091091564a728a21a29e3ead231d950b70d329d870cf0b129c63824cc726c57ad6026ccf16e2c6639223e8a29660d3244684acaea53aba6a85784d99e344c1)
(k 9 15 0x1f607d9675a431ec69955843ed653541a66895a7382fe738d2aca9e8b293d634b702145d97555cd12c2638584b71d2a0869868b2a18d55cc6b2a6a89eac221aba8c998d0d3604ad0b527a609ce0c155cba98e2860b750d8d0b910d15a6886a9752d59508d0c150c749f61613444f4d50b717b18eba95a2d227a638c096a6086a87499e1812d4b76356b0558ce92231cc10bf886b3a21a6759310d5d4911826aaba5785ac5ac48cfb16a6095e15e7482dd9555ca55641ce538c0825d57354749a623e1827385e9c61b63f824cd525c2c263cc0886aaec682f5616142f56534cb7031a71ac20db635572dca50a496948c18d55ce325c25d6333c11e4345a4635655acd50594c3afe7182d4489a65b831a5baca1a6c2ad67483a53730e34cc68d12ba2b4c39a61a238c831265b96358463439d690b719e2d2634e7595432bd4f053aae2ae6d83e87385d8d31c64b95a6a8539822941c6ab99e23e1a61c634d4f2825c96e30218124d6b17235e2d45395d55cc70a497516355cc717719b5ac47d9314355ccf1930cf50c3ec5d9932ba6a9ce4d81932447d5ac195565932d4a78b594f30434c678a098729e5b9d21c631c31d6b19158d2f18714f39c58cdb0db2ec36cc114f2d667a8633a30461ce9574af5140b314f0a7316a08d12ba14e5992214e2e4c5aae5b8a08c395d244e934c0b53a4d32bc0e65381aa488e62ae122b09a61a60e66a95e25c31a6894a5b9c617b20cb186996634412e2dc2dc2b4b929cd355c584c10a70af1762cd7f1a515964d610b7574d539d3b))
(br 125
(k 7 13 0xb32c657a3229418e8c9720bf4656b0b09b629e58ce714f31d89039d59464c495f5d434c21c2453b1631a65c97e5ed2325cb197e23e698a71764d8b19225a44c4bb1635ec9b2be28a5a42b4c984b97a5ca3273834cafa62639aa1590932ac6ac971452b226cbb3543446d95e17260a860bf18e9184d91f0b9936639b62ac9d86d95e748af82fd5f0e717e989222941ce1c65fa765c86895e5152f)
(k 9 16 0x1652d22a41062d65b94b64c31c5bb0613655d731572a5890af232a28ba9650d551453829c9b55cd30ae95e2462fc8706a9a6538ae8539aa041b1ab0a825b84a89b15e2a4538d35953b0c70c718f13a5b8579d219318166d6555cd30c9aca574b48c49652dc604c4aae918464c70c72dc53b06a78b28af0a78af5954550c15729c6a8558b712e569a614e2fc609b6034ced5840ae1d561344ae8a72dc6096612e2ec2cc6ead22442ccb53546886a9760b564cd358412216e5d9aa604ad0ad16eab9360731765fcab829ec995a2a45a8c996e14e5da864d8c151433c6385b8a736c3b4548549b62ac5990e1a54341ac2f8498b71c4505632b4222568b72cc2d458864ca73548734c34c2d5430baa1a2d2c394f16217543458cd29a6489aa1a63261aa5a85d4b50b32b4d316eca863a9e8893698834d0d10d53c2d4514564b52b424c6da9ea182be989450549662fd63504538d14bc2f6488d316614e15668a866a86895d3045a450d652be18d2ac16616e6996a28664c6994ecaab231ab18c2a9e2fe18e53c69b262c65baba8895e1a62cc12e6996310626c574688ed2cd1f16323e6387690d27a2b429ca78ac8539562ce53c930972dcad34c3b42bd4f36d430274a734c4989b0c5ab2868c99a228a6054f0932d4d318e36cad55c0bb464c716e978574db15623259943304126868ac85a45aa1aca98729ea18b48ae96e16a53d4362412e5989b19530e53d435ecaf82ecba9452b51911f0b54342d49d94561c55cb096928aa785690d50447d5d34cd52e4e714f05ea9e574b70b7053d572dc0b1604b73a4910b71aa4ba762b22d2a794a1aa31ccd0488d12ba5acbb93b0b753cd52bce3)))))
(br 165
(br 127
(br 136
(k 9 15 0x26c5d9690c494326c50cef2ac5f4564585691b469473af6136638368b115a234584a5634c31430ad9351655ed3717b1ce29c4ba5e1375ec28c9b69c286d3ade618bf95f1de6384b825ca75a45dad29b9762d2538369622d2528bf9372ad8d09b99e15a1c4b492ebd84b8cf1692ecb517f09b5ecaf98e68b462fa2ea2feaf9616342ac0e24b8459de618bf95ebd82ee61aca5189a96ac380b133c604c35ec33c778bb936b48286b49861866796abe89a864d592c25a4bf9366384d8c48ef28c604b5193316b4acaa785bd9933a2b2be8ad85a8a1b32bb993594564b297b6f431c4e8b50c159464dbd33ac08594ef17d50d690c70d12be28c618af98e4d9890bd4d42f4ef5d43044d86396a11e3bc2ce5697750c5dc9b30c1e4a18a19622b26085a8c74d4c4868d6957ca70a51595dc5645648d3046f5693458d5e415e71825da730c30ca31760c9aee28d9f18e53c31cbbafe3165fc60d7718b64da70ab0af39c5d8bb8c733c69cc35ec9b09b0bd36c304669760912c4579c6af828d8106197a304910625bd6744886eb02bd829ccf03eaee61cb39865a84d8c09ba63a6a0cf2c430cbd18e16230ca317314630cc13bd5d)
(k 8 14 0x1860c347da718e08b11f16a4b98633c6d87386195e8984d97603d8e26198eaf8519830a330cef0e319e36c2c62745147130c2c6b4a82246bc95e0a7112618e605e986b391615608f2bc23d770bc95e3b84894e23e5dc9730c6d8af9ce60836c5e83899e18347cc329c2de618af5dca350c1ba518688c32b428c61c594a717331cc33bc0c730cef62425c186504af5dc2ac25cc339d434bc0712ea3b8468a1abe4d457c8f59c6eca19770a29825dd7917761caf15f0a362426d632f2c4aee29238abe26da725e2ee5e54325c9b9860972ee518bf9a726c28c28cb1574a08136d397925cb393730c28c4dcc3282578d38618ab59c8b33c26ca19b617917530caea6a2d416730d355ec30cbb86192e2d55f0bb92e4d97614648c28cc315611f28ebd85ed4728cbb8c9b1231216a3885e93ad385dd895fc9b07103d87130c9b57c2ba5fcbd2925cc2d4568b95e53531ce9))
(br 137
(k 9 14 0x478bcade04d9d291a9e14724d7f030c4788748ca39a6ab8688b5076b0a8c8316888cb464ba84d9192bd5d0aea2260457476aea9a87688896a698c7b4e64cc485fc8f2ceae8b3afa2ba59d355757728c2bd5f136136639351695f57944431c2bc8cace34d6106194614a2f4588519a730c970bb9361a626ca331ce953ccf0355472bc25c25cb504d92ebd84459b26a578444588c32a69a98e29e444222cdaf65185e85dd592f22eeba965444166ac9812ea31e5d5652b417abc95d3051933d3706089329c29c4b84b9312d4cb06a9261266087b2bc304659860c76246257f0cb1112f2c4a9e2f60cf53d112bc0ad33d1105e92e12eab84796a2e4cb0d12bc4c4d557c9b05383e96a678ae9a215f2d4cb15d31c344262af9960b54445e99eba8618cb11131c8f1672225686398d14518eba9829a857d792ba19ea78a789888f29e63cad55c21c4c4b115e15b2d4af91e2ce67a2204096a2aca715f23ccb34ce7)
(br 125
(k 7 11 0x779720e751c6da8a0ef30c232b18ef30415e60cc131cc3026cc147cdb1cea7ac21370c10d34c41cec7ac68f8ac9de6aaea0d336c186af95e25ca39d20af16930c5d9cea181695d4d529c5d94f0d12bc5ecc28b4a625945d4b29696045a4ba9655dc584b4afa6185f4c35152f)
(br 119
(k 9 16 0x24655c30cab83e996ba8519694bca186a96109195e12330651986888444c314e19e30ca34bc48c182578dd986888678c3182b08618e755d790c30c4986919d217216930e9195e33c55c9a8b4aca634c350d4f0ab9611d211162c51a5e618b28618c73a52312f0c319eab961335810a70ae95ea38344af2ee558698c139c1826699e26e33d111ce4789b95328c65888a9e57c22c518569ce19ea995f15f3055715750c2ba2fa5185195d6ec5ecb298d50d1111132c196aeaea14657433c60af2abaee6186885e8b95741aaae8bf8d151c28e63868aeebc95e0d55dc25ce918d50c63a9e0c74440a35e421c63b765d51117532d7728661a46ac8c79772a630c738c18a3861aae5fd531795dccb0bfab22f25fd8f1692f25d54706699e30d57354306619d219ea18c08d0aae59430c60d415a52f5141ceab830ecea2230e8f8b4a5e57c445770d0aea2b25d5a355cc30b7865aeeac98930a76819a5eaea635410bfb0a6354f0a08d5186ba830d7750c54d570c70c317754c2955909b2f6abb1a09d2c455cc35d5115e531)
(k 9 15 0xa0b1a0a71a6bc832d5f505750ab99e464584624624c1326418b098d3268c98e0de0dd594b0a325786385e4cf2b464caf14e6986785395ea1a9e0449aa1861aa538c1465750ad55c2f2b296950d450d50a79362cc344d34441a6a7a862862ca584ab9a608f936244245436345046884dabe1a269ad211f34cc758c15757ca79a60d563543564b90ba85a5850d19362d57532d5f0a7aae21a14e888ab95a16a2b48f996ba9a606395abc9754d456453ca0ad209b635791875d5434c434c3054305697b3542ccb48c797d25d4326d450498af91aac8b52f613134c9128a1b65f4ac94f5a54314f584ab95a1452ae4b8af96a658c10b52ae17d53cacad219e53d77065b3e65cbb95702b4910be96a4bb1231d4f26c67c67855c48abaa7a6a26215a6791f34c12e22c4d85f5432bc65a9ebda22619ce1961a753d5f052a9e23c34cad55c5645d45e45aab2ab85886349119a30c9715731c30cb51352954f33c5d450d4f2bce3)))))
(br 133
(br 151
(k 8 14 0x302594355691811675acc717314159c6bd6b29e668619af5f4b38af5ac5ad750c75cc32d690cf0c3374b48b4ae6b297618e17331c31caf5ac354638dd5a424d6764c0c31bab2976c38618b98d0ace2d6a498e16931caf0af2d62d6a496733c30ca08a314131c28d6b32d6f0af0a50c32dc2dd4f052aee5796b32c294618bb8a792e62d651772bc08b2dd4f47cb999e2e62e66191f0cb59cb598eb18334e30e308b20cb98c58b532219aa79466785f56319b28cb58a72e6658b5865ae629cbb089851b36b586eb2216ab998e17633a644ba8c8aee2fac592e5cc08b30467b022a45dcb196530211eba98b2f64b82dd652d65db5e61861864c6e94e718bb61d57)
(k 9 19 0x2d6165186558fb143326186bb95eb786bd6b2ec5bc658b9ad6638b78bb9432bd870bb0a532c578db19e19e6985bcb1aee36c58ccf09734c2dc2dead9672c6528a994e0cd13a4b986658c39633042b63e8b395b2b41226199a6aaea15e25c0be9751aabb8b725cc358c5398750d1f05c8d52c68f815a65972b38c10bb50ce703a4b795e19ab183a56f3026999e2fa12eb78659de0c792e32d6315e6785b8b915e73a86a7822c17652906146cd84d85387d19326d7916a1635f45f4a938cb194a6054f25c2d4458568a731c22c9b5cc5f55d1535bc23c7489b191302a795d244354568518b71f429d433342b44d852906136294970a709707192e528bb3a447820cbb336568ee15a1dc4d8a718e5bd73059ca51521523e87191a4b996618568cd0ad3a42b4a708d0d2479a667809b25cb52e42dc25cd5182c784599e57434c50cdd16333c6088b53ce70a79792945386a9a612e58c1166e9a65b85dc3a57d25c6e8c114a35e163374d32e65b9861732dc699b616317312e61ab61866e86198234cc70a52fa2fa6054f09709b22ccd19311628ca716a0c7116b9aba35e26a196be92e66c5f5730c712e28ca530c2344582b5350de619a667a3e0b71960a75dccd25c61cc30c729e29e6585dd7330c2dc66b0e5284b8bb1163265cc9b1731166185394667839cd7af22f2b9987173574a78638bb0cb5cc2ed8730cc13bd57))
(br 140
(k 8 15 0x54c618e7030cad39ca985bade36d1f0c10bb2e41367382ccad2b65b8569b63351f069aee778778ab1832dc7d8569b633d6f0c6ac6032ce747d630e726cad13a44c6098ec988f9135bc2de7799a1ce5dafe6a85ec32d6f33c7d832c354af5bc33a274d515a698bb3bd6b04095a14e14e698af5bcc38304a7b261666982fa8f8d3a9e1823558f58c15a8f824cad1aaa79a64b8618608c359cbb39c59ca799ea180c130d810f90a937467853cc330432d9322c11660aba0ad31c618ba88f2ba276bc9964b84b9810932b4ae8cf34c5e4ae8c31825d9ce12e2e46093b0a31a32a615a699366786a8cf24c5cc234b29465b82dca32a65283886a86695a2f2be99e0790e25694a3022ecae8bc99a608bb8a5274c33bc2ee7785b98633c33cd538d57)
(k 9 16 0x768af1632ca4b85794e9795718e0af30c31ce93fc2ce2c6598cb2b46a86e8cb13625d5739c2ae0a712f30c25ccb55ca939c7f82b52f12f1cebd95e29e55cc765c06a99eb595753c2ba5bcd51b61aa6385a99ea38659ce698a785799e0c75fcc99472d62d631d6f32c63c31d490a795d2bd4707b1632ba588b79867f9d29a8594b1848aee37460858d7f3541aa306b28c11653226aaee2a460b66b1aea1462ed2f2dc4bca50594b75d45dd350ad34cc30b717616eb182ca56cb70a734c971761721723b5631a61724b8a958c5d825c8134c9b18665aea05c966b18bb4bc0b30569a24bb26699870a90b91362fa304c30cb186bb8a7b1e4b856976b1a8673858c51af60b317558d7b1975bcb705199e15a618619362c60c764cfb0a35bc4d8b19761635d4c32dce90cf0608a316e39d6317317358c58c972bcc350cff0a99692f656c5ed7331c5cca997614630d870c19462ee4eccb0c754c60ca9986b78a98c31d269834d530c99a61fe2dd6f594c3a863260a512e2ecb71a6bb897b6608b2dd470d30d35e44bd730831461da698418d35cd7733c28c294bb54c54c334d32fa2b6b98d089aae61795cd7d0770b713ad79732ec2fa4d56f2ba69aee61aae7785cc5cc4ed6f64cb70b755c2b41f6c99d21122626186699e3755734c2de59ca9b26182ae8619530b798e65aea2a618e29c5f4c366d574d42ca698b998716934d6f19355d4336d1f)))))))
(br 153
(br 105
(br 131
(br 119
(k 7 11 0x30e7a83d539244bd2ba0850bd2a49b2baa38c595e31e2354731eb5866ab228eae8668b795e2ae588be1392345155d15a2d62f23a8579022a66485e5312c4cd26c26212e66aae28e564af05c91a2bc568933d58b3cc564ae8ab8a90a94c42bd590a915e15e56a8ad98244a91451525c8af1455758b39c5242f433454a92b582a4f51592f5531450a2a92568b7aa62625e96d01eab5a9254da719266b0e06f1ce548b6aba2b29c8cd55cc3)
(br 115
(k 8 14 0x1450d9a8a08d13d7717c15a234a917a17a2b53958c0814e4ad1522342d2448bb8b3ac69c97a2a659cab98b2d4f50df97d204ab8b71669c85b895604ad05a4812b4a91571721725497a8986a8b1a7217660459cb1a72568515672d451411aa3ad22ceb686343156d63d632a458c262a3ad24e423d591672d4bd2bc2cec686346cd6d2a5630c3aae172172acb1636669d634c415a5b4b95145b4568bd18b2d4f51450892b45a4bd1672d4af4fc69c4e42d5452bc2ee57ac617a2d4c314744d5d)
(br 122
(k 9 13 0xbb3546495362c93286524a916a5e84da8e1762ee17aa9a7228a18b54cbd2a42725688d21459ca99130a926cb52ac1b75dd590d5316a98bbace30eb599a2d654cd983356b2da346a9866ab259d770ad0b3956668a996ac59e62ecc09632d21811753356b51411e1a25599a17a9cab2bb819a6aad6156bb98b51c5642acbb1e651c6aace145186b384e4cd04695930c798ac8cd2ad455dc2a43cccd06a956a2a8edf859c2341accd51c10266ab20a916aa285a8a95256b2ac28aac854a928583356b18104499aa2ace564f363caf11313919ab59892eaa482fab6bb86694914519a2356b2bc1523344695e1aa5a43357744d470b68d517d531390ad11a548112b591e668578a495323cb52b4548be96a1522d4a314e1524683355914e4489c8b517a1a26691ebb98613955c2d6a496a15658c5aaa60c954ccd0488952ac354ad04795e5c8668b930c30c469522fa5aa8a8580be558a30ab29c64aee0a30a923c53aee468ac8d50cd234514dface2cea395e27215e23cb508f3342b457952619e6b78d784795e2eac58638cd09b2d45b4b79670f9334af19b1f2549e602356b1226aa8a16d55ccd0af2d45155942d3f)
(k 8 13 0x186608524c79564c5752b25149113f26c10a8589316e51cb90c13022dea293930c0f2618b51632dc31eac9674e4af2b41869c84d89318612a57a8a6e86a8b917e2dc2d4468a492a6193f05ca722445dcb52bd5d0898af2c618b28e1525595e11a2c4cd5145146686696b2bcc3374f90ababa604429390932b4578548ac82a460ada88ade2b2579861522ae1524da7e28e57a6217e16227ea485497e4d85697232c2724686a95a12a6e850cdd2a4af09115204695eb78a952415e6eb0261a8a15218b12e6891a11a408a38c7aa630c2ee16a2249b63d4923c3f82a4c311123c11e618f9116156408be15a2ac5482b57918a23ca35dd6f1490d51623248893617eaba7e08f2045b4a28b8aee2f27ca8e216ac826c47ad6a4862aba136234478892a4af334f3))))
(br 119
(k 8 13 0xa999a32c87316b789f94719616d2f465982b587a85bcad514ae8c115b53cf30c11693d45b462c9f3343cd4f0b499a0cd5645e43897a608f930d570af94f25c7c93f14f13662d5929e51c9f1b663ca98b6abe53d9716d61c57c4b8c594f27c224a79b6abad21aa36c55d4715d3cca7a7e668a196f056922334b6aae1cea7832427c739a7565571572e62aeb68e757c62d4f3047c9860971aa11e29c2f5872ae25ccd0c7a9e1b6ab9532a5690bd2ea2a4f90a915f5a53f3d5250c50799534949713f3a42b449454ca315332c54cf32864b82f5751e69882ae56ca9ad2798a316928e659f2548798b98f32d657d3f28e14f1e69faae12e31eabab608533aab8ceaea7c8428cb0cead209a2157155c2d6659571573cd75175355313342d66594f0af5bc3cc62d6b16b50d3f5151d)
(br 115
(br 159
(k 8 14 0x5f046a9e4744755918b2862cd6d6941668885b8a70f92e417c9f1227a8b92b5571711da172569d22ce1722f9e6c0850c8723a2222222dd810d52222dd6924412aab8b4a865c97616e5a42da7a85ba3a0b38be56972ab87a9812ea888bb94f3cca90e911158c5494f18517153cb50d518b16e928b99d218a79a3a16e1e65a95eae85b8a78344972b41e44a8bb095214d550c10a244ba95d2e4e90ad8be53c2e5673cd45088b1a6143b4872da1661762f87c94e57427c174a70b494e5a90e2ba2a54f4745a45a8b193117130a59d591592d22b54f6341664b8bb14f2a56d0d3976a282a45991a16ab6b0218b29ecd8cd98d14762cbb8ac8a717753cb390eab8b71773cd5d2e4c1)
(br 167
(k 9 14 0xa188e96d11d157172ac96d25dc90ac9351daab84d4e0aaebe82b4b949462492adac082865dd8d30aaca966080868e95216a2f42a4ca9a547423a658c095a2d57d07192eb6aae18e0ad25cc0b162a4989816343445eadaab82d4c6aaea598231a60452d7d14b22462c6285cb0237a6342f57d52cc149415a5484b982182a5a86b481822a4f95c43e4608ad5f45c5772da5a54501724b95b244e90c312e1e65c821ce931cc115b1d216e3a497171302342bc8d7885ad2c48705690c55b59b15b17918ab4856cc53165c8dd98b0b923ad9847b36d7afa3361da3a8b71795f577305570c5863b0a116b484a8b113ed798218616a5cab62162e408d304b91624385e8c130c970972bd2557461456d5d2fa15a17d23cbd15b575690408a916716e172be97abb817a8585caf2bbaba0a93141a5494be972314bd15ab4817254996196568ae95b69c3a4b7614970be97a7c8548614ad2fa2e45ea2615a5745c92218e2f44790e08f2b411eb3b0a5e4c330539)
(k 9 14 0x1472b258c3cd772623e4286a39660a990eb385d49c8b51e67a83549c91e32d1323abb83b4a91762fa444630c512d77216898898c15643058b1754c462c2d2574a91823cd7747557057435567046a22b4a8e4e48f0b496751cf315928a2eaa3a8657b5e30218518b3045f577565750f354c17a478f30af22688ad218251450d391431434e46a9ea3cc2b29c8b528a3ccaf22631617a899451456042b489982181444a917717221c5dcac9632bc2962f4a2856ab2e7a269c91eb385a825cbd16a2ee58cc10b55b4b916d16a8e829cc144c2a4568bd0bd3042b44e56744d8d0b5272be860ada5c89c89c98244d6308919d16a2a5691f27a85b42d5693044b8a94748f169062d4b4757709c91208f52c549393051327d5763c3a4478444748b7614971312d25745d4ad05caae5b85c8bb85ca261728eaea6585c96950ca91752da15a2ea50d7d34a2eab6a62262c28b68c89591255b489143143255af5a4112baab6143474f92d41635a4f504792e2224d4769ea30d7704497a33aad8ae8bd5dd594e42fab18b690e15aba836c468c715d2545f0d118ebb8b6a620be50c21c8f58cb9063c5f2e45dc4990e58c13ebaa868e84e4ad17a5b48e82f88f12a172ae96a618ba8be9812eaab8ababa0cb172ba8bcaae13e5751152d133055f)))
(k 8 15 0x37513055a2636c43ade3cc26d5f057c9b0876ccc591e1721366684da627984f95716b38d132fc0b13cc599132fcb70ae9d22dc8884695d1ba334f30bf38caf02baab8ab982748fb1a70dd16ebb8fb4e43026083125f4c6a3a3365e4bb97260aae7998ea7863849abe27c438af2920c16254f61ca386084389b334334b508753d5711113119a475571362bca9047b2e2deb798723caf0af1dc8719a2e43344195e22247aee2de5f8a48c39772de578c79a755d4f2dc066aaec797e2bc9f056cc108515ac08a94c4624c094953c13e2d429ecd97721d5747453c17cb50a79222d55d152578498b917727c578ad1772a4f531cf305791e50c2e4604ae8bf244172639823341745f83a93653c579522ae31c9f0af07c95e55d4f2dcf336c7187a96b0c09590b52bcae8514ad524c73cc15e3e57514f6242bc5ead6524b70a4857aba5b9d223a0c12e4b71ea3355742d3f))))
(br 119
(br 131
(k 8 13 0x28c28c574a395e26c27e61c9b1372bd6b2dc55c4f9825f8bfad656d492dc26cacb8e1ccbf12e34e638b76cc13e508ae95b2ae65b3e17e13eabb1628e0b117ea3ad22356b15d51c5b8bab1ea486aab227caf3cc28c30226c1cc50b165f84d89732cf354c31e27d6d14509b5b4c785fb66146c5aa628aae826c63caf1426485f84595e17b2bd8f1966a8b993e2940c6b1e9b95e5ccb75650b0a305196e146574af2342bc519620beb0ead8a315e4f8b996b2d211a5895d2b62b64f9767f822cbf0af08b2fd4905d549564ae8a4ab6cd8ba9835cc0ff5d55b0ad2eab59430f50f30569eab5a925c4b4a8ac3845828d0b27d57063906a9814aca8a35d422cba96f2e618e3fcaf564302ac8f556cab9534dcc3)
(br 159
(k 8 13 0x24c55c2ae574a131c21cbf15e798aca8614f0e629c5fca192e6d85c5573ccd514706751d644604588d52d2b6abe11d5a5750b6abe0b153d8128e126abae215e2d25d8d392614223cdb0db35417e4dd813cd5d4942ec21c4d87c95e6d98209657c5749298119509b15e5dad63165647faea9b89b95715e79898943324b70af16e17a34eb598218b5ac2bd4316e5fcd50438b756431c5b8af574f30ad1c35b4cb9916ccb5862a9e62cb718b16e66d5934e17631d5f55d0b)
(k 9 17 0x2fe6a987027d6f69c54caf9aa4dd75175137604f31ab16d61c4757555c9c8a28798c68b750c8533a187635571aa19d51c34e33aa3996af8798cb55c55caf8af92e2f4a495b2dd754c422c56cf31a7031d5f42d3128e2e2524f35d42ea5c53115aab925294336ab8a18a3ad62bd450ce9e655d8114f3029c8c389713913934e4b89cb0eaf8a194e2be5b831ecea62ab865a8eba9f20cb25c618ff0a18a1b66afb0e0c732d470e38cb57c32c54c9318b42c5c46593e30c5c4d51e62dd5728e1432725b8a194f0f554d2509f1b60e65b8c33543d40e65baae79b0e2a8af9970b729e16e32d7f25c14a5fd5f29e639471b32a666ca386d84b99631c5b8c357c25c4db1eab831d5f1c732cce9315c45c49b13e62c65cc309f16e548f955ca3aea24a13923c27cad1aa31e79853dcb2b625cb755c49436cad1aa3cc619ea2ae2ae5dae6c38f214f2dc4e43cd4f2d6cb98f0c7196b7863d4f2bec3830ed9abe2be2bed9864b36618c79e60d9a9e4ba16ab832d751e650c6cd5751c8b04bb2e5645bd4b14b092a96cb93957c16e9c862a4a16e31cf353c24aa785f54f4e4a2b0e16b175674cb1aaa38225c70af92e3cca3b0ea195eb48b694515f2a6ba85d5452fa634c08659595a46755d2dab5809f26d5d0c36355916e2a6b6aae2f219b53caf85e97551d6d2e21864e446981564674e098b2f2ae819261aae3fcc58c598f19d5bd5916d31a62d4f5a457c55c52d3730c7f84f8a990e65b5e928ae9532be10657c2f58753c514a98d3a9e14f61d4325c50c50d4f2e65382d2b694f25c11ca783cc475649f0c329d5705789753cab96e0d15653742cc1)))
(br 127
(k 9 15 0xba98a13f3156917557cb6a2215f5a4ac89fada9284389f96925d431370a191e4b84fc970c130eb684789f15b0d64b95228e26ead855a7e629b613f06b0ba956549a2b683c8ab13f29627e5dc83956ba98a6382d829235b0e14961c8f15b2925644792e2ad1113f24cb70971595d42a5492fc28e548a3a86579e618a5b45b8ac8a59475a4aeb3a1162342bcf308d214524b7146b5857d8d061abebe95d4e4186ae8bf0bdb1a1492c57d17d17b5cd5d0a5040aba46b4a5b88682359d5242bc31c7f51d6d0db57c5f4102b4ada62a2218e1521863e854b16bd8790fa4587d20454824912d289b93f62cb70a9284574c504fcc70f32bc5245797e1a5524c36745658b5b5071730c118628c558af17f2dc58cb325ca38548c31691864f8b741c1b62b4af27e21a6094ea19ba1862bc4fc2f457abe9280f6538af57d11055aee61c4fc973cc28e0b351c58c57aee2eeb5aba33a15e61ca7adab48538af57c5658d44414e17aa7ad256412e2ba53a7e2eea3ada9291a1ea17a4795f15e0bd56c2f53f1a72d61ec5eaee11e57a4a1475a44957728c11e5795b142798a495d10d30e051b3aba96d1a52ee61d0d51cc5ad22d2524b308707b4dc34e478f325d5b444a905b4b89ba57c970dd29c5d4a48a74fc67457c5e8a795f445975a40af4456951c2cc3f89f95627c5189f94e1111acaf83ba962acaf0afaea0f315ace98f2bcb19490c315e8892ebba867185f8c687aa9e29ec0827d8129ead8549434e4302598c1050ae22865eaeaaca4a0bdb3aa48ada8a14529261ac617aae82f6cea9246823ca90baa921823f96633a3048d316b6827cbd19d5241ecbb89f11a13e18246977214b32dc284c505188b30d4341ced)
(br 131
(k 9 14 0x2b21422345dc5b48d23c4d98611e18e284af2ac2ac54c648baab26193e0a39165d49f1492bccb0b707f13e30c25c4f96e16e478a98c32165faea16e25c5b4bf0b71fc13eb6996608c584bb3e1fc5f4ac95327cc791611e18e4b8a495627c5ba7e08f22c5a44da8e0daac82356b5248b2ba578bf0a115a2fcc70196459362bd5927cd53cc0fe658568c125c459964f84f94e186558bb14714311a6185096d152314a1956578b18c32dc13e858c30a12acc717e1695f45a4578b4b1a15e3055d5dc6342a55d272525810858c32eede8bb95e0a142c5b868a86c682bca15755918b19d2342bc4fa8642c15ece98b2dd450b38bf93e608c791617e9f85ba862d62d2a195e1022ba6086595262ada799ba145234408518732a455cc593e26c13ebb88d2dc11a7983f95611a314c189b27c58cb796e13e0c11fcab16ebb85bd6d54ccb0f30ab54c2ad771af0f24f854c9f26c2debb89f2dcc714304597e46815d632a417a479361363b869d9f25c638a18c55dc5b8a18a9aae18ebb83cd572a65b5871593062ea1467aaee3259f0c93049f03048d23c69cc52ee31c22cbf0bf2dd6f30ced)
(k 8 17 0x1f257c7182d28c97551caf97e04b9b6a78ba8ab9b63554731c2bca795f28e5b80888fea7b8638622c6b126a789b61c20c4d87711e4384d88725c524ab0b13241dc1594fd1d30249830d594445dd494dc524a78c910e5796e1820a91ba5785a4d99a260a8e29253c5654708d59c0d6439492f626c4754f2dc5a4ba98a18f6b4a08869aab6a7e5f822cb705fd6d1fc9baea2da5782ad772ae5ace184b847a6e5ba7e1472dc2dd3f5ec12e478bf26e08f4dc7929e2da29e575111571dc445810971573449329219d5a4b69ea16d36ca14fc1c69f9472bca904dd814fc4fcb68a55d44fd690c0a7e2b25b57516d2944fd6921c4fd3113f08895720cd15dc4fc345690f2a78af314c73cc2ae798bf14f2bc6382bcb71810770a190aa78358775fc344932dc579e61e61693d43d56b18d2eeab97f354c74fd0b)))))
(br 131
(br 122
(k 9 15 0x5c93a16e3165595a31e2dc28ccf33456c59557047b1ea98cf2f433c0b923d8763c7042ee5c8bb99aa99595bc2e53f17911a20419abc99eab83348f57c1532444e8ba9022a59d165334c529c4f428c24c4691e4a84a8bd08f2e553614af844857c8f0b25c9364e828a5dcac93ab795f3742b25a45a4ac91a3c98a1121b6564564c6a6a5e4792b42b42b462ade2349e8af97a13a234568bb88d1265e9de2bca90ad16f2a41e48d0bbb622caca9592242b4634a9112112478b496eaf99a61833c254b1ace05319e4ab1611a5498523c2b57905bb1634a234d68a94f4316c693a2c84e96618f24459c4eab609b2455f09b0d2a7a5949109154c33c26c9d55d8b0b4aa655c5e4c0abe5485bd531535942aec58c4acec78478a957c30ac79892756305ed5f26d592f41232444497a31e5bcaf8c7aae678488bd2ac224c30bd36c56cb70db08d63c5d46dabe2dca917b19d2f559335250409222b65a4af93a0f230a4891a0408f22f2514c293a13a42b5a5c8b4858d695d4bb8bbb0a31c6445d58b16762416eb2aee15f6756930a4897a30a6ea821655dc2aeb295b6542cac7a8a0ab24454b0230e63caf95717a10254af22de17aaf85e95f2ee246b798b54c2ea62ab62f2604caaae08163c5ba8ae68b784089359c5bcb384a8bc9024fd5b2b4a98bb8952a62cead8c7a8a468204b71792755f0ab0b799e408a195b2dcaf99a0ad9795dcc59852045d4b79672be5a450d652445dc5958b224bd6b463c2ad7728a2eeaf824d4559c61c33d771771774456f0cf62d530c5b665953f05e9232345dcd98cf177316468c31bd576345dcc48a2ace2aeb495b0558cf186b796754c22424c5dc2e9562865b90210226c5918e15619e2ac8d2cc2cc5b8a98c7aaec59430ab186b392a302112bb83795762c6a4812f5650bd2ee1263166ccb75a55f4f4b5)
(k 9 18 0xcf3a42ced982dcbd594274e95042fa73831d5f2465dcb757434a5e95d24a6d8749770c73742ba628ae8639ba2b4e917aaf8574e92fc182748dd2222f56f30c282574e92bc18a3f8ad96f23c2d4cf15e13a6e85e57d15e77833c919de0ef63d5729c2bd633342e43bc73855ce71b65c8c7847aae4da4a17322219eabb161e62de55aee2ae7396307998a18a7395e12a6e8bb95315e2c67397a18b55c62d5f2ee4daba1e617a2ae6da4a0db574a73340e72e6e79770c515a3345e99eab833d576fc55d972ce1ce3a46747395d08f0cb9ce4897a13a2f581332634be8b9aba7798213a668dd0beaba74aaeaf857ce958c0478e2608cd13a778ae8ad1112741c4bd3146e8608574c11dc579d2b7986ac819eb18ba855acec7a822ceac833ce90b5056ad25ed8f39c5fab60569ce1ce5e8479b6c78c355c5dc186ac861aae74853830dbf31eab9b6b7a2615e23439c1872340e2c395a274ef1575bcc3055cb29de5687788b23463c6d936bc8778cf13630c33ce75742ba5c85f93639cb53042042542ca378d89533365dc95093274b95742754115d16e24c2ce4e95e15e2dcaea7a5a82d45944aa825c8a09362bcad02544888a30e08aab96f4d4b195a619d22de30e538b51862bc15a6184d8cf0af2ae6194e7799a2ee15ea08a194e12a58c5dc5bd671dc1e4b195e274499861655058f37545))
(br 119
(br 167
(k 7 15 0x6d463ccd15e2fa7c866a7e13e30c9109714e4e8af354548ad16213f2a44fd5d33428c7c98ac58ab8a919a2ae19a628f562ccf1351571ac314c699a6082455f18d07ab1a568c699a30ebead25acb7a860c15645bd5d0af5f4e9)
(k 9 18 0x67430d7918a50c9f8366c6ad21f261866acaab85e4c327e55d5b18d0cd32eb28b797b57c31aaf8afad2c38afa7e16b63433d6516506db1ece8b58cf6356955d8b0f917955c19e3e5575a41f2abaca0c555c7cad654c2d2abb0e19d0c35e4a5a4633c5a55f0cf55c2f4669f2b786297956c11e5d55f18a5953f60418e25c65af631a14ebdb6e2d2738888c717334e1ea6398614e578c992312e19e3049198ee383363048748d8b5bc5d4be98d0cd0870bd31cc30c3634578c695d62d6f09f5ed9702bcc594e3162bd975bd8f0cf0cf0c118b33cbd33433cb918115d2de3166085eabeb48254122c597a388674c597abe8cd33cc355c2f4568bd8b7aba55c7d97239c1ce5395e2ba66a7eac85aca709292210e504531da22c244fb0b12bab4985286608f912e0b950c50c50d8b2452308731e3f850c3eca1922608f90db2be31523048a466157b69ca75bc32ce70ae8c98c990ec68f92460fe5744892eb795b65c122d3818262aba316668c59a70b13ed8d5acbd823d6f31657cbd92e173574ac8b9aca5ed971ce9f8c899d28617a17a574668d21aa4ab162c20a711e4986f62d3f0658bb162448b964cbc8ae806f62d691525e8bc9aa314334b14947692e0b7ac265cbe84884894e14e4d853986c5a4a17629d6b0478db26c684c3172bc98215218d5a45e84eb026185a4c097a489f21795755b55d3b28a08f15eae8ed05e91218a29c29cf325c3b429cad33cf50ed0f22a42f4274548ad17cd49122ea6a4c12fa618bc95d0b104897aae8de0915f4ae8ae90e768ad95730d3b13b06a8ae972172244c54ec0f2244c509f2b4f529c0c523c568c11fc1fc56af615a2a4490c50711dc17a3148f1d2438be93b2b49118e0f52961eab7b36604a330c2d2478c514631610e588518f511e6189f29c27653aba66828c871960c517a2a6c6aea31a2b651af27a8ae98d4eced48d77))
(br 159
(k 9 20 0xae82f64885ead662cbf4ec3549d8ad2ee578568ab97a17a5c8a90b718b27abb89f15e5a9ea0b5b166799a1da18a5a85f855d5d2e42d5771362d616aae95eac8478b38cf18e19a5b861c5ba1a57b0219e2fc2dcc78bbab25caaea782de8695b2e459cc39222e4930932dc16ae996f21c3f95b2fc59c2e46696e478ab95b26c05c8c2b795b2fc97024443ade56cbf27c1225ed6f08f65c5a87f2bd3b17718a11eb385c98e04f9066386798a18e5796a1523745c83b55923c614b598153cb73d4f30db1262ce7988f10e2765782d4af5642ba6d831e8699e36d592765c9f62ca3ec57431cfb14e1d210e798b72d4abab2074aae5b8798604e92dcaf0af2f54f0629e62d4538ab9c6668748bf1c63ec5a8ae8b70b738c574e9244668a702d4b73a42dcf32bd3b0bb96a0c555ca715708f29d6b047b1aa7847823cb54f46a84f96b1aa36cad1412f4c70b51720b562c6354f1ac538ab89e85aaaeb58ab94e504564bb98118d17a2a56953c8f15b2ccb73d50b0b3850cbd5ecae85ead22d2628c999b2ee63a9e29c4447984496e50cb514f58c5046845b85b89331c6d868d6910d5dd57086ad22d2c2b1e1b663d8153c38c2f42ce8699310d2dd8553c29e3265aa1aca8c68b39636155d564b90409e62d43a4b70db14e4d8c08a789b5ed5904d9aa30455ce91662d45390e15e17c24a5990638c5945ed592b46282c2868a916a7684d9aa1aa2ccc5654314798ad16eb49220ab9b6b385e98d2ba598ae98d2b255c2ecad8de0a63f8b714e868538b31025a9729d82ca5d4c093b2f6ad96916e564b196653c31ad38b2aae3cc69cb359c30e5a94f1daa185394f16a3b4c53d4e7)
(br 115
(br 167
(k 9 17 0x2be86af636615f1b63497a02dd0d11e5eb665785755756c2bec69af61d690912be0ce55db315f61c2b25e8b92bc30ced15756d77062aae18a408ab97a3665f5790c55755715761c769522a663818a274b96cd8505490e354b943443465d5d3145683597d2ba5e869d872ae8586950d23cc50a92b4c7963434ae8db3541ac1ac8f2f45bb0a18a769221862f25dc64d812f663864d8107196ebd9220ad17a2ba5cac22eec485c9955e4152cab02abab61022f2ada8a18e08d1024798a18a56831d85056c912e50d3546cccb98712556c32c478c542c1acaf2f56925c2fa89856a6a0c544d5d0c509d1062ba62a2611e568569864582e4c9b1a24456d571855a4db0b195a1722b656a6a1222d22e5572c6ae98e2262ba172b4b0a548898479865e98204095e478a715f26c15e4793a2a43025a89d2c429cc108f2d22c232ac097d04e8b523d69434c5057ad25148d047b1a11ec285796e2d2be97a7c862830cad20cd38a297b63cbb85144797b58ca192e2fa3024797b31c2f6a195e0ce2faa18314bd0ad31c8f52c434538408910f2568bd1822265482f4c71822c411e639721aa304434ad17a2449720c44c3d4b510d17a5c89105aa26ae98a1676cc66c26db377c14cc728a57b2617230406f214b92f424a5c8a7152d082f28686cc5a91e2f57d04188f6cd5d2e4c516730c2a4588ad17a20c9b55ccf)
(k 9 13 0xbd16a0c35dd431e630e514799f21a12ea3b4f5187159495430af3cc15e9d94511364cb191ed7856d931fcc391e1935dc898d991323cf50c997752c29647a26578928b495eac8608ad5143b56363c5e476823d4b604bd861443a4a3665782cd9357461ab215d2e4768769ea34e61ac618611ea08ac8ac96323d5d44c674504ad514cf0604be8b395b5ed251da17719ebdabaac82447c9772b6c387c96a2ce3e57b2d29d82d2b19222c61794d5772e458d810c50bd2d2448bb97b56c6785e982ac98617b56431ac095b2764b84799e58c29c768bd15230c3b48918d1525a87699ebb85e9f27aabe2160b544d770244c13145a84592520d3b11326c4945a8c1053aee17ab485a9f27a8bba8a136b187c8c12f22d51363c169244584c11690a9304b94ec2e42e5691a35dd59169076aee4b8f93d55f0b38ca94e2e6aeb665dc3142f52516a3b42e4628b517abc9ea14ea283d4ed58ccf0cf11a274628ad17a19e22c5a46797a3e48f30d57))
(k 9 15 0x16acaaca172c08c6af219a19a5a89b04b8d79362555d19529cb95642d4668c530ca28668628cd30cbc95d16a29d7702b5b33d4e30e913d2fa56462cbc9c6928b514e08d3a4568bd30c0b914e428a338c29cad18a1067999a0c33a5450b517916a4a84a89e97216b2ee2053d0815e4b50c6af26bcce8c7b16568ce830d6b62c21d792f48f1650cd5e4c53d50b0af16718d2d463caf0cd2f631e868bdace4a9452bcbb8f5604604bc98d2fa63c2d2c48caab235e63d790a75dc2c57d2e5573cc71863c1d2c7aee578568bd34e17abbb020b52042545c8b71642d469d6323c629ea254e915a14e31674a1a1d2be8bd08b18a6685c9b615a15a4285c97a718468569d22f4c30235af3160ad25579634668bc97a314f555d0b0b39c636c58cb70579c63a5810e963c30ac08776846dace16763ca723c23c972b4204cd05a91e5e8b70b55e4629ea8985b83a46ead6c08db0acb360b133d6b2f42bcf301a45899e798ed1ba1e66d8e355c0c35dc514c28bd08f17ac699e898679ba7a8fb31d4f)))))))))))))))))
(vacT 3)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c e0 e1 e2 e3 e4 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2, e3, e4]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

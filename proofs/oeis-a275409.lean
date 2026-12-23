import OMAStatements.S_oeis_a275409

/-!
# Two representations in OEIS A275409

Source https://oeis.org/A275409, Zhi-Wei Sun's conjecture (i).
The projection onto a ternary form of discriminant 43² uses the idea of
sunidhiashtekar in Left to Solve note 1801112. We give an effective
construction using reciprocity, integral reduction and five explicit forms.

Let m = 43n − 2t⁴ with t a positive integer. If t⁴ ≥ 21n, representing m
by F gives a representation counted by the sequence. When m is positive
and nonzero modulo 43 it is a quadratic residue there. Choose a prime p
congruent to −43 modulo 8m, with −m a square modulo p. From a square root
construct an integral ternary form representing m with determinant 43².
At 43 it has rank one. A minimal trace argument and a short finite list
reduce to five ternary forms. Congruences modulo 4, 3 and 7 allow transfer
of representations from each of these forms to F. Two choices of t give
distinct quadruples. For s = floor((21n)^(1/4)) at least 3100, it suffices
to look at integers in (s,s+18].

For smaller s and n above 50000000, split by n modulo 84 and remove ranges
already covered by two good t. For the remaining intervals, fix w as well
as t and put k = t² − w. The ternary slice x+2y+4z = k admits integral
reflections if 3 or 7 divides k. A single bit obtained from a positive
reflection parameter certifies two different representations. The low
range uses the same slice without divisibility conditions, counting hits
with different (t,w). Compact witness lists handle the residual cases.

The bit operations here are on natural numbers. Every table is defined by
its computation together with an equality proof. All finite checks are
kernel reductions. No trust in search heuristics or external data is needed.
-/

/-! ## The counting set, distinctness and nonnegativity -/

namespace FourSquare43

open OMA.S_oeis_a275409

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def lin (u : Quad) : ℕ := u.1 + u.2.1 + 2*u.2.2.1 + 4*u.2.2.2

def reps (n : ℕ) : Set Quad :=
  {u | IsSquare (lin u) ∧ 2*u.1^2 + u.2.1^2 + u.2.2.1^2 + u.2.2.2^2 = n}

lemma fin_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨w,x,y,z⟩ h
  have hi : 2*w^2+x^2+y^2+z^2 = n := h.2
  have := Nat.le_self_pow (by decide : 2 ≠ 0) w
  have := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have := Nat.le_self_pow (by decide : 2 ≠ 0) z
  change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  omega

def good (n : ℕ) : Prop := 1 < a n

lemma pair {n : ℕ} {u v : Quad} (hu : u ∈ reps n) (hv : v ∈ reps n) (hne : u ≠ v) :
    good n :=
  (Set.one_lt_ncard_iff (fin_reps n)).2 ⟨u,v,hu,hv,hne⟩

lemma rep_int {n t : ℕ} {w x y z : ℤ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : w+x+2*y+4*z = (t:ℤ)^2) (hq : 2*w^2+x^2+y^2+z^2 = n) :
    (w.toNat,x.toNat,y.toNat,z.toNat) ∈ reps n ∧
      lin (w.toNat,x.toNat,y.toNat,z.toNat) = t^2 := by
  have he : lin (w.toNat,x.toNat,y.toNat,z.toNat) = t^2 := by
    unfold lin
    simp only
    zify
    simpa only [Int.toNat_of_nonneg hw, Int.toNat_of_nonneg hx,
      Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz] using h
  refine ⟨⟨⟨t,by rw [he,pow_two]⟩,?_⟩,he⟩
  simp only
  zify
  simpa only [Int.toNat_of_nonneg hw, Int.toNat_of_nonneg hx,
    Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz] using hq

lemma cs (a b c d w x y z : ℤ) :
    2 * (a*w+b*x+c*y+d*z)^2 ≤
      (a^2+2*b^2+2*c^2+2*d^2)*(2*w^2+x^2+y^2+z^2) := by
  linarith only [sq_nonneg (a*x-2*b*w), sq_nonneg (a*y-2*c*w), sq_nonneg (a*z-2*d*w),
    sq_nonneg (b*y-c*x), sq_nonneg (b*z-d*x), sq_nonneg (c*z-d*y)]

lemma no_negative {p q B n D : ℤ} (hp : 0 ≤ p) (hn : 0 ≤ n)
    (h : 2*q^2 ≤ D*n) (hd : D ≤ 2*B) (hb : B*n ≤ p^2) : p ≤ q → p = q := by
  intro hle
  have hsq : q^2 ≤ p^2 := by linarith [mul_le_mul_of_nonneg_right hd hn]
  nlinarith

lemma nonneg4 {w x y z : ℤ} (hl : 0 ≤ w+x+2*y+4*z)
    (hq : 21*(2*w^2+x^2+y^2+z^2) ≤ (w+x+2*y+4*z)^2) :
    0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have hn : 0 ≤ 2*w^2+x^2+y^2+z^2 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hw
    have k := no_negative (B := 21) hl hn (cs 0 1 2 4 w x y z) (by norm_num) hq (by omega)
    omega
  · by_contra! hx
    have k := no_negative (B := 21) hl hn (cs 1 0 2 4 w x y z) (by norm_num) hq (by omega)
    omega
  · by_contra! hy
    have k := no_negative (B := 21) hl hn (cs 1 1 0 4 w x y z) (by norm_num) hq (by omega)
    omega
  · by_contra! hz
    have k := no_negative (B := 21) hl hn (cs 1 1 2 0 w x y z) (by norm_num) hq (by omega)
    omega

lemma nonneg3 {x y z : ℤ} (hl : 0 ≤ x+2*y+4*z)
    (hq : 20*(x^2+y^2+z^2) ≤ (x+2*y+4*z)^2) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have hn : 0 ≤ 2*(0:ℤ)^2+x^2+y^2+z^2 := by positivity
  have hq' : 20*(2*(0:ℤ)^2+x^2+y^2+z^2) ≤ (x+2*y+4*z)^2 := by simpa
  refine ⟨?_,?_,?_⟩
  · by_contra! hx
    have k := no_negative (B := 20) hl hn (cs 0 0 2 4 0 x y z) (by norm_num) hq' (by omega)
    omega
  · by_contra! hy
    have k := no_negative (B := 20) hl hn (cs 0 1 0 4 0 x y z) (by norm_num) hq' (by omega)
    omega
  · by_contra! hz
    have k := no_negative (B := 20) hl hn (cs 0 1 2 0 0 x y z) (by norm_num) hq' (by omega)
    omega

end FourSquare43

/-! ## Projection onto the ternary form F -/

namespace FourSquare43

def F (A B C : ℤ) := 16*A^2 + 15*B^2 + 11*C^2 + 10*A*B + 4*A*C + 12*B*C

def reaches (n t : ℕ) := ∃ u ∈ reps n, lin u = t^2

lemma distinct {n s t : ℕ} (hs : reaches n s) (ht : reaches n t) (hne : s < t) : good n := by
  obtain ⟨u,hu,hus⟩ := hs
  obtain ⟨v,hv,hvt⟩ := ht
  exact pair hu hv fun h => by subst v; nlinarith

-- The projection used in Left to Solve note 1801112 by sunidhiashtekar.
lemma projectAux {n t : ℕ} (hmin : (21:ℤ)*n ≤ (t:ℤ)^4) (A B C : ℤ)
    (he : F A B C = 43*(n:ℤ) - 2*(t:ℤ)^4)
    (hd : (43:ℤ) ∣ 11*A - 10*B - 4*C + (t:ℤ)^2) :
    reaches n t := by
  obtain ⟨w,hw⟩ := hd
  let x := 2*w-A
  let y := B+2*w+x
  let z := C+2*y
  have hl : w+x+2*y+4*z = (t:ℤ)^2 := by dsimp [x,y,z]; omega
  have hq : 2*w^2+x^2+y^2+z^2 = (n:ℤ) := by
    have h : F A B C + 2*(w+x+2*y+4*z)^2 = 43*(2*w^2+x^2+y^2+z^2) := by
      dsimp [F,x,y,z]
      ring
    rw [hl] at h
    linarith
  obtain ⟨a,b,c,d⟩ := nonneg4 (show 0 ≤ w+x+2*y+4*z from hl.symm ▸ sq_nonneg (t:ℤ))
    (by rw [hl,hq]; linarith)
  obtain ⟨p,q⟩ := rep_int a b c d hl hq
  exact ⟨_,p,q⟩

lemma project {n t : ℕ} (hmin : (21:ℤ)*n ≤ (t:ℤ)^4)
    (hr : ∃ A B C, F A B C = 43*(n:ℤ) - 2*(t:ℤ)^4) : reaches n t := by
  obtain ⟨A,B,C,he⟩ := hr
  let r := 11*A-10*B-4*C
  have hd : (43:ℤ) ∣ 2*((r-(t:ℤ)^2)*(r+(t:ℤ)^2)) := by
    refine ⟨6*A^2+5*B^2+C^2-10*A*B-4*A*C+4*B*C-n,?_⟩
    dsimp [r]
    unfold F at he
    linarith
  have pp : Prime (43:ℤ) := by norm_num
  rcases pp.dvd_mul.mp ((pp.dvd_mul.mp hd).resolve_left (by norm_num)) with h|h
  · refine projectAux hmin (-A) (-B) (-C) ?_ ?_
    · unfold F at *
      linarith
    · dsimp [r] at h; omega
  exact projectAux hmin A B C he h

end FourSquare43

/-! ## Transfers among the five forms and F -/

namespace FourSquare43

def A (i j k : ℤ) := i^2+43*j^2+43*k^2
def B (i j k : ℤ) := 4*i^2+11*j^2+43*k^2+2*i*j
def C (i j k : ℤ) := 6*i^2+15*j^2+23*k^2+4*i*j+6*i*k+2*j*k
def D (i j k : ℤ) := 9*i^2+10*j^2+24*k^2+4*i*j+2*i*k+10*j*k
def E (i j k : ℤ) := 11*i^2+14*j^2+16*k^2+10*i*j+4*i*k-6*j*k

def five (m : ℤ) := ∃ i j k : ℤ, A i j k = m ∨ B i j k = m ∨
                                      C i j k = m ∨ D i j k = m ∨ E i j k = m

def split4 (m : ℤ) := m%4=0 ∨ m%4=3
def split3 (m : ℤ) := m%3=0 ∨ m%3=2
def split7 (m : ℤ) := m%7=0 ∨ m%7=3 ∨ m%7=5 ∨ m%7=6

lemma mapE (i j k : ℤ) : F k (-j) (i+j) = E i j k := by unfold E F; ring

lemma mapB0 {i j k m : ℤ} (he : B i j k = m) (hd : (2:ℤ) ∣ j) :
    ∃ a b c, A a b c = m := by
  have h (v : ℤ) (hv : (2:ℤ) ∣ v) : 2*(v/2) = v := by omega
  let a := (4*i+j)/2
  have ha : 2*a = 4*i+j := h _ (by omega)
  let b := (2*k)/2
  have hb : 2*b = 2*k := h _ (by omega)
  let c := (j)/2
  have hc : 2*c = j := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : A (2*a) (2*b) (2*c) = 4*A a b c := by unfold A; ring
  rw [ha,hb,hc] at l
  unfold A at *
  unfold B at he
  linarith only [he,l]

lemma mapB1 {i j k m : ℤ} (he : B i j k = m) (hd : (2:ℤ) ∣ i+k) :
    ∃ a b c, F a b c = m := by
  have h (v : ℤ) (hv : (2:ℤ) ∣ v) : 2*(v/2) = v := by omega
  let a := (i+k)/2
  have ha : 2*a = i+k := h _ (by omega)
  let b := (-4*k)/2
  have hb : 2*b = -4*k := h _ (by omega)
  let c := (2*j+2*k)/2
  have hc : 2*c = 2*j+2*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : F (2*a) (2*b) (2*c) = 4*F a b c := by unfold F; ring
  rw [ha,hb,hc] at l
  unfold F at *
  unfold B at he
  linarith only [he,l]

lemma mapC0 {i j k m : ℤ} (he : C i j k = m) (hd : (2:ℤ) ∣ i) :
    ∃ a b c, F a b c = m := by
  have h (v : ℤ) (hv : (2:ℤ) ∣ v) : 2*(v/2) = v := by omega
  let a := (i+2*k)/2
  have ha : 2*a = i+2*k := h _ (by omega)
  let b := (-i-2*j)/2
  have hb : 2*b = -i-2*j := h _ (by omega)
  let c := (i-2*k)/2
  have hc : 2*c = i-2*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : F (2*a) (2*b) (2*c) = 4*F a b c := by unfold F; ring
  rw [ha,hb,hc] at l
  unfold F at *
  unfold C at he
  linarith only [he,l]

lemma mapC1 {i j k m : ℤ} (he : C i j k = m) (hd : (2:ℤ) ∣ i-k) :
    ∃ a b c, F a b c = m := by
  have h (v : ℤ) (hv : (2:ℤ) ∣ v) : 2*(v/2) = v := by omega
  let a := (i-k)/2
  have ha : 2*a = i-k := h _ (by omega)
  let b := (-i-2*j-k)/2
  have hb : 2*b = -i-2*j-k := h _ (by omega)
  let c := (i+3*k)/2
  have hc : 2*c = i+3*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : F (2*a) (2*b) (2*c) = 4*F a b c := by unfold F; ring
  rw [ha,hb,hc] at l
  unfold F at *
  unfold C at he
  linarith only [he,l]

lemma mapD0 {i j k m : ℤ} (he : D i j k = m) (hd : (2:ℤ) ∣ i+j-k) :
    ∃ a b c, F a b c = m := by
  have h (v : ℤ) (hv : (2:ℤ) ∣ v) : 2*(v/2) = v := by omega
  let a := (i+j-k)/2
  have ha : 2*a = i+j-k := h _ (by omega)
  let b := (i-j+k)/2
  have hb : 2*b = i-j+k := h _ (by omega)
  let c := (-i-j-3*k)/2
  have hc : 2*c = -i-j-3*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : F (2*a) (2*b) (2*c) = 4*F a b c := by unfold F; ring
  rw [ha,hb,hc] at l
  unfold F at *
  unfold D at he
  linarith only [he,l]

lemma mapD1 {i j k m : ℤ} (he : D i j k = m) (hd : (2:ℤ) ∣ i+j) :
    ∃ a b c, F a b c = m := by
  have h (v : ℤ) (hv : (2:ℤ) ∣ v) : 2*(v/2) = v := by omega
  let a := (i+j+2*k)/2
  have ha : 2*a = i+j+2*k := h _ (by omega)
  let b := (i-j-2*k)/2
  have hb : 2*b = i-j-2*k := h _ (by omega)
  let c := (-i-j+2*k)/2
  have hc : 2*c = -i-j+2*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : F (2*a) (2*b) (2*c) = 4*F a b c := by unfold F; ring
  rw [ha,hb,hc] at l
  unfold F at *
  unfold D at he
  linarith only [he,l]

lemma mapA0 {i j k m : ℤ} (he : A i j k = m) (hd : (3:ℤ) ∣ i+j+k) :
    ∃ a b c, D a b c = m := by
  have h (v : ℤ) (hv : (3:ℤ) ∣ v) : 3*(v/3) = v := by omega
  let a := (i+j+k)/3
  have ha : 3*a = i+j+k := h _ (by omega)
  let b := (-6*j-3*k)/3
  have hb : 3*b = -6*j-3*k := h _ (by omega)
  let c := (3*j-3*k)/3
  have hc : 3*c = 3*j-3*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : D (3*a) (3*b) (3*c) = 9*D a b c := by unfold D; ring
  rw [ha,hb,hc] at l
  unfold D at *
  unfold A at he
  linarith only [he,l]

lemma mapA1 {i j k m : ℤ} (he : A i j k = m) (hd : (7:ℤ) ∣ i+3*j+2*k) :
    ∃ a b c, F a b c = m := by
  have h (v : ℤ) (hv : (7:ℤ) ∣ v) : 7*(v/7) = v := by omega
  let a := (i+10*j+2*k)/7
  have ha : 7*a = i+10*j+2*k := h _ (by omega)
  let b := (-i-3*j+12*k)/7
  have hb : 7*b = -i-3*j+12*k := h _ (by omega)
  let c := (2*i-8*j-3*k)/7
  have hc : 7*c = 2*i-8*j-3*k := h _ (by omega)
  refine ⟨a,b,c,?_⟩
  have l : F (7*a) (7*b) (7*c) = 49*F a b c := by unfold F; ring
  rw [ha,hb,hc] at l
  unfold F at *
  unfold A at he
  linarith only [he,l]

lemma selectB {i j k m : ℤ} (h : split4 m) (he : B i j k = m) :
    (2:ℤ) ∣ j ∨ (2:ℤ) ∣ i+k := by
  have hr : (m : ZMod 4) = 0 ∨ (m : ZMod 4) = 3 := by
    rw [← ZMod.intCast_mod m 4]
    norm_num
    rcases h with h|h <;> simp [h]
  rw [← he] at hr
  unfold B at hr
  push_cast at hr
  have h₀ : ∀ i j k : ZMod 4,
      ((4*i^2+11*j^2+43*k^2+2*i*j) = 0 ∨ (4*i^2+11*j^2+43*k^2+2*i*j) = 3) →
        2*(j)=0 ∨ 2*(i+k)=0 := by decide +kernel
  have hc := h₀ i j k hr
  rcases hc with hc|hc
  · left
    have ht : (4:ℤ) ∣ 2*(j) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hc
    omega
  · right
    have ht : (4:ℤ) ∣ 2*(i+k) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hc
    omega

lemma selectC {i j k m : ℤ} (h : split4 m) (he : C i j k = m) :
    (2:ℤ) ∣ i ∨ (2:ℤ) ∣ i-k := by
  have hr : (m : ZMod 4) = 0 ∨ (m : ZMod 4) = 3 := by
    rw [← ZMod.intCast_mod m 4]
    norm_num
    rcases h with h|h <;> simp [h]
  rw [← he] at hr
  unfold C at hr
  push_cast at hr
  have h₀ : ∀ i j k : ZMod 4,
      ((6*i^2+15*j^2+23*k^2+4*i*j+6*i*k+2*j*k) = 0 ∨ (6*i^2+15*j^2+23*k^2+4*i*j+6*i*k+2*j*k) = 3) →
        2*(i)=0 ∨ 2*(i-k)=0 := by decide +kernel
  have hc := h₀ i j k hr
  rcases hc with hc|hc
  · left
    have ht : (4:ℤ) ∣ 2*(i) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hc
    omega
  · right
    have ht : (4:ℤ) ∣ 2*(i-k) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hc
    omega

lemma selectD {i j k m : ℤ} (h : split4 m) (he : D i j k = m) :
    (2:ℤ) ∣ i+j-k ∨ (2:ℤ) ∣ i+j := by
  have hr : (m : ZMod 4) = 0 ∨ (m : ZMod 4) = 3 := by
    rw [← ZMod.intCast_mod m 4]
    norm_num
    rcases h with h|h <;> simp [h]
  rw [← he] at hr
  unfold D at hr
  push_cast at hr
  have h₀ : ∀ i j k : ZMod 4,
      ((9*i^2+10*j^2+24*k^2+4*i*j+2*i*k+10*j*k) = 0 ∨ (9*i^2+10*j^2+24*k^2+4*i*j+2*i*k+10*j*k) = 3) →
        2*(i+j-k)=0 ∨ 2*(i+j)=0 := by decide +kernel
  have hc := h₀ i j k hr
  rcases hc with hc|hc
  · left
    have ht : (4:ℤ) ∣ 2*(i+j-k) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hc
    omega
  · right
    have ht : (4:ℤ) ∣ 2*(i+j) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      exact hc
    omega

set_option maxHeartbeats 1200000 in
lemma selectA3 {i j k m : ℤ} (h : split3 m) (he : A i j k = m) :
    ∃ a b : ℤ, A i a b = m ∧ (3:ℤ) ∣ i+(a)+(b) := by
  have hr : (m : ZMod 3) = 0 ∨ (m : ZMod 3) = 2 := by
    rw [← ZMod.intCast_mod m 3]
    norm_num
    rcases h with h|h <;> simp [h]
  rw [← he] at hr
  unfold A at hr
  push_cast at hr
  have h₀ : ∀ i j k : ZMod 3,
      (i^2+43*j^2+43*k^2=0 ∨ i^2+43*j^2+43*k^2=2) →
        i+(j)+(k)=0 ∨ i+(j)+(-k)=0 ∨ i+(-j)+(k)=0 ∨ i+(-j)+(-k)=0 := by decide +kernel
  rcases h₀ i j k hr with hc|hc|hc|hc
  · refine ⟨j,k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      exact hc
  · refine ⟨j,-k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      exact hc
  · refine ⟨-j,k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      exact hc
  · refine ⟨-j,-k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      exact hc

set_option maxHeartbeats 1200000 in
lemma selectA7 {i j k m : ℤ} (h : split7 m) (he : A i j k = m) :
    ∃ a b : ℤ, A i a b = m ∧ (7:ℤ) ∣ i+3*(a)+2*(b) := by
  have hr : (m : ZMod 7) = 0 ∨ (m : ZMod 7) = 3 ∨ (m : ZMod 7) = 5 ∨ (m : ZMod 7) = 6 := by
    rw [← ZMod.intCast_mod m 7]
    norm_num
    rcases h with h|h|h|h <;> simp [h]
  rw [← he] at hr
  unfold A at hr
  push_cast at hr
  have h₀ : ∀ i j k : ZMod 7,
      (i^2+43*j^2+43*k^2=0 ∨ i^2+43*j^2+43*k^2=3 ∨ i^2+43*j^2+43*k^2=5 ∨ i^2+43*j^2+43*k^2=6) →
        i+3*(j)+2*(k)=0 ∨ i+3*(j)+2*(-k)=0 ∨ i+3*(-j)+2*(k)=0 ∨ i+3*(-j)+2*(-k)=0 ∨ i+3*(k)+2*(j)=0 ∨ i+3*(k)+2*(-j)=0 ∨ i+3*(-k)+2*(j)=0 ∨ i+3*(-k)+2*(-j)=0 := by decide +kernel
  rcases h₀ i j k hr with hc|hc|hc|hc|hc|hc|hc|hc
  · refine ⟨j,k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨j,-k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨-j,k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨-j,-k,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨k,j,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨k,-j,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨-k,j,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc
  · refine ⟨-k,-j,?_,?_⟩
    · unfold A at *
      linarith only [he]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      exact hc


lemma transfer {m : ℤ} (h4 : split4 m) (h37 : split3 m ∨ split7 m)
    (hf : five m) : ∃ i j k, F i j k = m := by
  have hD {i j k : ℤ} (hd : D i j k = m) : ∃ i j k, F i j k = m := by
    rcases selectD h4 hd with h|h
    · exact mapD0 hd h
    exact mapD1 hd h
  have hA {i j k : ℤ} (ha : A i j k = m) : ∃ i j k, F i j k = m := by
    rcases h37 with h|h
    · obtain ⟨a,b,he,hd⟩ := selectA3 h ha
      obtain ⟨u,v,w,hu⟩ := mapA0 he hd
      exact hD hu
    obtain ⟨a,b,he,hd⟩ := selectA7 h ha
    exact mapA1 he hd
  obtain ⟨i,j,k,he⟩ := hf
  rcases he with h|h|h|h|h
  · exact hA h
  · rcases selectB h4 h with g|g
    · obtain ⟨u,v,w,hu⟩ := mapB0 h g
      exact hA hu
    exact mapB1 h g
  · rcases selectC h4 h with g|g
    · exact mapC0 h g
    exact mapC1 h g
  · exact hD h
  exact ⟨_,_,_,(mapE i j k).trans h⟩

end FourSquare43

/-! ## Reciprocity and the auxiliary prime -/

namespace PrimeJacobi

/-- Reciprocity at the odd part. The sign from 43 cancels the change to -43. -/
theorem odd_part {p u : ℕ} (hp : p % 4 = 1) (hu : Odd u)
    (he : (p : ℤ) ≡ -43 [ZMOD (u : ℤ)]) :
    jacobiSym u p = jacobiSym u 43 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hu hp,
    jacobiSym.mod_left' he, jacobiSym.neg 43 hu]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hu) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four h (by decide : Odd 43)]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul,
      jacobiSym.quadratic_reciprocity_three_mod_four h (by decide : 43 % 4 = 3)]
    norm_num

/-- The powers of two contribute the same sign on both sides. -/
theorem transfer {m : ℤ} {p : ℕ} (hm : 0 < m) (hd : 8*m ∣ (p : ℤ)+43) :
    jacobiSym (-m) p = jacobiSym m 43 := by
  have h8 : (8 : ℤ) ∣ (p : ℤ)+43 := dvd_trans (dvd_mul_right 8 m) hd
  have hp8 : p % 8 = 5 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨j,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hm.ne')
  have hmu : m = (2:ℤ)^j*u := by
    have hm' : m = (m.natAbs : ℤ) := by omega
    rw [hm', he]
    push_cast
    rfl
  have hdu : (u : ℤ) ∣ (p : ℤ)+43 := by
    apply dvd_trans _ hd
    rw [hmu, ← mul_assoc]
    exact dvd_mul_left _ _
  have heu : (p : ℤ) ≡ -43 [ZMOD (u : ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact hdu
  have ht : jacobiSym 2 p = jacobiSym 2 43 := by
    rw [jacobiSym.at_two hp, jacobiSym.at_two (by decide : Odd 43),
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight, hp8,
      Nat.odd_iff.mp hp]
    decide
  rw [jacobiSym.neg _ hp, ZMod.χ₄_nat_one_mod_four hp4, one_mul, hmu,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left, ht,
    odd_part hp4 hu heu]

theorem choose_nat {m : ℤ} (hm : 0 < m) (hc : ¬ (43:ℤ) ∣ m)
    (hs : IsSquare (m : ZMod 43)) :
    ∃ (p : ℕ) (v : ℤ), p.Prime ∧ 43 < p ∧ (8*m ∣ (p:ℤ)+43) ∧ (p:ℤ) ∣ v^2+m := by
  have hp43 : Nat.Prime 43 := by norm_num
  let : Fact (Nat.Prime 43) := ⟨hp43⟩
  have hco : IsCoprime (-43 : ℤ) (8*m) := by
    apply IsCoprime.mul_right
    · rw [Int.isCoprime_iff_nat_coprime]
      decide
    · rw [Int.isCoprime_iff_nat_coprime]
      change Nat.Coprime 43 m.natAbs
      apply hp43.coprime_iff_not_dvd.mpr
      omega
  let N := 8 * m.natAbs
  have hN : (N : ℤ) = 8*m := by unfold N; omega
  obtain ⟨p,hgt,hprime,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 43
    (q:=N) (a:=-43) (by omega) (hN.symm ▸ hco)
  have hd : 8*m ∣ (p:ℤ)+43 := by
    have hh := Int.modEq_iff_dvd.mp he.symm
    rw [hN, sub_neg_eq_add] at hh
    exact hh
  let : Fact p.Prime := ⟨hprime⟩
  have hne : (m : ZMod 43) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  have hj : jacobiSym (-m) p = 1 := by
    rw [transfer hm hd, ← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff 43 hne).mpr hs
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  refine ⟨p, r.cast, hprime, hgt, hd, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow,
    ZMod.intCast_zmod_cast, sq, ← hr, Int.cast_neg, neg_add_cancel]

theorem choose_prime {m : ℤ} (hm : 0 < m) (hc : ¬ (43:ℤ) ∣ m)
    (hs : IsSquare (m : ZMod 43)) :
    ∃ p v : ℤ, 43 < p ∧ (8*m ∣ p+43) ∧ p ∣ v^2+m := by
  obtain ⟨p,v,_,hp,hd,he⟩ := choose_nat hm hc hs
  exact ⟨p,v,by exact_mod_cast hp,hd,he⟩

end PrimeJacobi

/-! ## Integral basis changes and a minimum of the trace -/

namespace Ternary

def q (a b c d e f i j k : ℤ) := a*i^2+b*j^2+c*k^2+2*d*i*j+2*e*i*k+2*f*j*k

def det (a b c d e f : ℤ) := a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2

/-- The data preserved during the integral changes of basis. -/
structure Good (m p z a b c d e f : ℤ) : Prop where
  disc : det a b c d e f = z
  pos : ∀ i j k : ℤ, i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 → 0 < q a b c d e f i j k
  rep : ∃ i j k, q a b c d e f i j k = m
  lin : ∃ r s t : ℤ, ∀ i j k : ℤ, p ∣ m*q a b c d e f i j k - (r*i+s*j+t*k)^2

variable {m p z a b c d e f : ℤ}

theorem Good.diagonal (h : Good m p z a b c d e f) :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c := by
  have x := h.pos 1 0 0 (by decide)
  have y := h.pos 0 1 0 (by decide)
  have w := h.pos 0 0 1 (by decide)
  simp only [q, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, zero_add, add_zero] at x y w
  omega

theorem Good.changeBasis (h : Good m p z a b c d e f)
    (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℤ)
    {A B C D E F : ℤ}
    (hd : det A B C D E F = det a b c d e f)
    (hq : ∀ i j k : ℤ, q A B C D E F i j k =
      q a b c d e f (x₁*i+x₂*j+x₃*k) (y₁*i+y₂*j+y₃*k) (z₁*i+z₂*j+z₃*k))
    (hn : ∀ i j k : ℤ, i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 →
      x₁*i+x₂*j+x₃*k ≠ 0 ∨ y₁*i+y₂*j+y₃*k ≠ 0 ∨ z₁*i+z₂*j+z₃*k ≠ 0)
    (hs : ∀ l n o : ℤ, ∃ i j k : ℤ,
      x₁*i+x₂*j+x₃*k = l ∧ y₁*i+y₂*j+y₃*k = n ∧ z₁*i+z₂*j+z₃*k = o) :
    Good m p z A B C D E F := by
  refine ⟨hd.trans h.disc, ?_, ?_, ?_⟩
  · intro i j k hi
    rw [hq]
    exact h.pos _ _ _ (hn i j k hi)
  · obtain ⟨l,n,o,ho⟩ := h.rep
    obtain ⟨i,j,k,hi,hj,hk⟩ := hs l n o
    exact ⟨i,j,k, by rw [hq, hi, hj, hk, ho]⟩
  · obtain ⟨r,s,t,ht⟩ := h.lin
    refine ⟨r*x₁+s*y₁+t*z₁, r*x₂+s*y₂+t*z₂, r*x₃+s*y₃+t*z₃, ?_⟩
    intro i j k
    rw [hq]
    convert ht (x₁*i+x₂*j+x₃*k) (y₁*i+y₂*j+y₃*k) (z₁*i+z₂*j+z₃*k) using 1
    ring

theorem Good.swap12 (h : Good m p z a b c d e f) : Good m p z b a c d f e := by
  apply h.changeBasis 0 1 0 1 0 0 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨n,l,o,by omega⟩

theorem Good.swap23 (h : Good m p z a b c d e f) :
    Good m p z a c b e d f := by
  apply h.changeBasis 1 0 0 0 0 1 0 1 0
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l,o,n,by omega⟩

theorem Good.flip2 (h : Good m p z a b c d e f) :
    Good m p z a b c (-d) e (-f) := by
  apply h.changeBasis 1 0 0 0 (-1) 0 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l,-n,o,by omega⟩

theorem Good.flip3 (h : Good m p z a b c d e f) :
    Good m p z a b c d (-e) (-f) := by
  apply h.changeBasis 1 0 0 0 1 0 0 0 (-1)
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l,n,-o,by omega⟩

theorem Good.sub12 (h : Good m p z a b c d e f) :
    Good m p z a (b+a-2*d) c (d-a) e (f-e) := by
  apply h.changeBasis 1 (-1) 0 0 1 0 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l+n,n,o,by omega⟩

theorem Good.sub13 (h : Good m p z a b c d e f) :
    Good m p z a b (c+a-2*e) d (e-a) (f-d) := by
  apply h.changeBasis 1 0 (-1) 0 1 0 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l+o,n,o,by omega⟩

theorem Good.sub23 (h : Good m p z a b c d e f) :
    Good m p z a b (c+b-2*f) d (e-d) (f-b) := by
  apply h.changeBasis 1 0 0 0 1 (-1) 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l,n+o,o,by omega⟩

theorem Good.add23 (h : Good m p z a b c d e f) :
    Good m p z a b (c+b+2*f) d (e+d) (f+b) := by
  apply h.changeBasis 1 0 0 0 1 1 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l,n-o,o,by omega⟩

theorem Good.subAdd (h : Good m p z a b c d e f) :
    Good m p z a b (c+a+b-2*d-2*e+2*f) d (e-a+d) (f-d+b) := by
  apply h.changeBasis 1 0 (-1) 0 1 1 0 0 1
  · unfold det
    ring
  · intros
    unfold q
    ring
  · intros
    omega
  · intro l n o
    exact ⟨l+o,n-o,o,by omega⟩

/-- Choose signs of the second and third basis vectors independently. -/
theorem Good.signs (h : Good m p z a b c d e f) :
    ∃ D E F, Good m p z a b c D E F ∧ 0 ≤ D ∧ 0 ≤ E := by
  rcases le_total 0 d with hd | hd <;> rcases le_total 0 e with he | he
  · exact ⟨_,_,_,h,hd,he⟩
  · exact ⟨_,_,_,h.flip3,hd,by omega⟩
  · exact ⟨_,_,_,h.flip2,by omega,he⟩
  · exact ⟨_,_,_,h.flip2.flip3,by omega,by omega⟩

theorem Good.least (h : Good m p z a b c d e f) :
    ∃ A B C D E F, Good m p z A B C D E F ∧
      A ≤ B ∧ B ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧
      ∀ a' b' c' d' e' f', Good m p z a' b' c' d' e' f' → A+B+C ≤ a'+b'+c' := by
  let P := fun u : ℤ ↦ ∃ A B C D E F, Good m p z A B C D E F ∧ u = A+B+C
  have pl : ∃ b, ∀ u, P u → b ≤ u := by
    refine ⟨0,?_⟩
    rintro u ⟨A,B,C,D,E,F,hg,rfl⟩
    obtain ⟨_,_,_⟩ := hg.diagonal
    omega
  obtain ⟨u, ⟨a₀,b₀,c₀,d₀,e₀,f₀,h₀,hu⟩, hm⟩ := Int.exists_least_of_bdd pl
    ⟨a+b+c, a,b,c,d,e,f,h,rfl⟩
  let R := fun v : ℤ ↦ ∃ A B C D E F, Good m p z A B C D E F ∧ u = A+B+C ∧ v = 2*A+B
  have rl : ∃ b, ∀ v, R v → b ≤ v := by
    refine ⟨0,?_⟩
    rintro v ⟨A,B,C,D,E,F,hg,_,rfl⟩
    obtain ⟨_,_,_⟩ := hg.diagonal
    omega
  obtain ⟨v, ⟨A,B,C,d₁,e₁,f₁,hg,hu',hv⟩, hw⟩ := Int.exists_least_of_bdd rl
    ⟨2*a₀+b₀, a₀,b₀,c₀,d₀,e₀,f₀,h₀,hu,rfl⟩
  have hb := hw (2*B+A) ⟨_,_,_,_,_,_,hg.swap12,by omega,rfl⟩
  have hc := hw (2*A+C) ⟨_,_,_,_,_,_,hg.swap23,by omega,rfl⟩
  obtain ⟨D,E,F,hf,hd,he⟩ := hg.signs
  refine ⟨A,B,C,D,E,F,hf,by omega,by omega,hd,he,?_⟩
  intro x y w i j k h'
  rw [← hu']
  exact hm _ ⟨_,_,_,_,_,_,h',rfl⟩

theorem det_bound (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd₀ : 0 ≤ d) (hd : 2*d ≤ a) (he₀ : 0 ≤ e) (he : 2*e ≤ a)
    (hf : 2*|f| ≤ b) (hall : 2*(d+e-f) ≤ a+b) :
    a*b*c ≤ 4*det a b c d e f := by
  have ha₀ : 0 ≤ a := by omega
  have hb₀ : 0 ≤ b := by omega
  have hc₀ : 0 ≤ c := by omega
  unfold det
  rcases le_total 0 f with hp | hn
  · rw [abs_of_nonneg hp] at hf
    have x := mul_le_mul_of_nonneg_right
      (mul_le_mul hd (hd.trans hab) (by omega) ha₀) hc₀
    have y := mul_le_mul_of_nonneg_right
      (mul_le_mul he (he.trans (hab.trans hbc)) (by omega) ha₀) hb₀
    have w := mul_le_mul_of_nonneg_right
      (mul_le_mul hf (hf.trans hbc) (by omega) hb₀) ha₀
    have t : 0 ≤ d*e*f := by positivity
    linarith only [x,y,w,t]
  · rw [abs_of_nonpos hn] at hf
    have x := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*c*d by positivity)
    have y := mul_le_mul_of_nonneg_right
      (mul_le_mul he hbc hb₀ ha₀) (show 0 ≤ 2*e by positivity)
    have w := mul_le_mul_of_nonneg_right (hf.trans hbc)
      (show 0 ≤ 2*a*(-f) by exact mul_nonneg (by positivity) (by omega))
    have t := mul_le_mul (mul_le_mul hd he (by omega) ha₀) hf
      (by omega) (show 0 ≤ a*a by positivity)
    have s := mul_le_mul_of_nonneg_right hall (show 0 ≤ a*c by positivity)
    have u := mul_le_mul_of_nonneg_right (hab.trans hbc) (show 0 ≤ a*b by positivity)
    have v := mul_le_mul_of_nonneg_right hab (show 0 ≤ a*c by positivity)
    linarith only [x,y,w,t,s,u,v]

/-- Trace reduction for positive integral ternary forms. The discriminant,
    the represented integer, and the square congruence are preserved. -/
theorem reduce {a b c d e f m p : ℤ}
    (pos : ∀ i j k : ℤ, i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 → 0 < q a b c d e f i j k)
    (rep : ∃ i j k, q a b c d e f i j k = m)
    (lin : ∃ r s t : ℤ, ∀ i j k : ℤ, p ∣ m*q a b c d e f i j k - (r*i+s*j+t*k)^2) :
    ∃ A B C D E F : ℤ, det A B C D E F = det a b c d e f ∧
      1 ≤ A ∧ A ≤ B ∧ B ≤ C ∧ 0 ≤ D ∧ 2*D ≤ A ∧ 0 ≤ E ∧ 2*E ≤ A ∧
      2*|F| ≤ B ∧ 2*(D+E-F) ≤ A+B ∧ A*B*C ≤ 4*det A B C D E F ∧
      (∃ i j k, q A B C D E F i j k = m) ∧
      (∃ r s t : ℤ, ∀ i j k : ℤ, p ∣ m*q A B C D E F i j k - (r*i+s*j+t*k)^2) := by
  have h : Good m p (det a b c d e f) a b c d e f := ⟨rfl,pos,rep,lin⟩
  obtain ⟨A,B,C,D,E,F,hg,hab,hbc,hd,he,hm⟩ := h.least
  have ha := hg.diagonal.1
  have x := hm _ _ _ _ _ _ hg.sub12
  have y := hm _ _ _ _ _ _ hg.sub13
  have w := hm _ _ _ _ _ _ hg.sub23
  have v := hm _ _ _ _ _ _ hg.add23
  have t := hm _ _ _ _ _ _ hg.subAdd
  have hD : 2*D ≤ A := by omega
  have hE : 2*E ≤ A := by omega
  have hF : 2*|F| ≤ B := by
    rcases le_total 0 F with h' | h'
    · rw [abs_of_nonneg h']
      omega
    · rw [abs_of_nonpos h']
      omega
  have hall : 2*(D+E-F) ≤ A+B := by omega
  exact ⟨A,B,C,D,E,F,hg.disc,ha,hab,hbc,hd,hD,he,hE,hF,hall,
    det_bound ha hab hbc hd hD he hE hF hall,hg.rep,hg.lin⟩

end Ternary

/-! ## Construction of the Gram matrix -/

namespace FourSquare43

open Ternary

lemma construct {m : ℤ} (hm : 0 < m) (hc : ¬ (43:ℤ) ∣ m) (hs : IsSquare (m : ZMod 43)) :
    ∃ a b c d e f : ℤ, det a b c d e f = 43^2 ∧
      1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 0 ≤ d ∧ 2*d ≤ a ∧ 0 ≤ e ∧ 2*e ≤ a ∧
      2*|f| ≤ b ∧ 2*(d+e-f) ≤ a+b ∧ a*b*c ≤ 4*det a b c d e f ∧
      (∃ i j k, q a b c d e f i j k = m) ∧
      (∃ r s t : ℤ, ∀ i j k : ℤ, 43 ∣ m*q a b c d e f i j k - (r*i+s*j+t*k)^2) := by
  obtain ⟨p,v,hp,h1,h2⟩ := PrimeJacobi.choose_prime hm hc hs
  obtain ⟨u,hu⟩ : m ∣ p+43 := dvd_trans (dvd_mul_left m 8) h1
  obtain ⟨h,hh⟩ := h2
  have hp' : 0 < p := by omega
  let b := 43*u
  let c := u*h-1
  have hb : m*b=43*(p+43) := by dsimp [b]; linarith
  have hu' : p = m*u-43 := by omega
  have hc' : m*c=v^2+43*h := by dsimp [c]; rw [hu'] at hh; linarith
  have hdet : det m b c 43 (-v) 0 = 43^2 := by
    dsimp [det,b,c]
    rw [hu'] at hh
    linear_combination -43*u*hh
  have hq (i j k : ℤ) : m*q m b c 43 (-v) 0 i j k - (m*i+43*j+(-v)*k)^2 =
      43*(p*j^2 + 2*v*j*k + h*k^2) := by
    dsimp [q]
    linear_combination j^2*hb + k^2*hc'
  have hl : ∃ r s t : ℤ, ∀ i j k : ℤ,
      43 ∣ m*q m b c 43 (-v) 0 i j k - (r*i+s*j+t*k)^2 :=
    ⟨m,43,-v,fun i j k => ⟨_,hq i j k⟩⟩
  have hpos (i j k : ℤ) (hne : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) :
      0 < q m b c 43 (-v) 0 i j k := by
    have hsq : p*m*q m b c 43 (-v) 0 i j k =
        p*(m*i+43*j+(-v)*k)^2 + 43*((p*j+v*k)^2 + m*k^2) := by
      linear_combination p*hq i j k - 43*k^2*hh
    have hgt : 0 < p*m*q m b c 43 (-v) 0 i j k := by
      rw [hsq]
      by_cases hk : k = 0
      · subst k
        by_cases hj : j = 0
        · subst j
          have hi : i ≠ 0 := by simp_all
          simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
          positivity
        simp only [mul_zero,add_zero]
        positivity
      positivity
    exact pos_of_mul_pos_right hgt (by positivity)
  have hr : ∃ i j k, q m b c 43 (-v) 0 i j k = m := ⟨1,0,0,by unfold q; ring⟩
  rw [← hdet]
  exact Ternary.reduce hpos hr hl

end FourSquare43

/-! ## Rank one modulo 43 -/

namespace FourSquare43
open Ternary

lemma minors {a b c d e f m : ℤ} (hc : ¬ (43:ℤ) ∣ m) (hs : IsSquare (m : ZMod 43))
    (lin : ∃ r s t : ℤ, ∀ i j k : ℤ, 43 ∣ m*q a b c d e f i j k - (r*i+s*j+t*k)^2) :
    IsSquare (a : ZMod 43) ∧ (43:ℤ) ∣ a*b-d*d ∧ (43:ℤ) ∣ a*f-d*e := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hn : (m : ZMod 43) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hc
  obtain ⟨r,s,t,h⟩ := lin
  have he (i j k : ℤ) :
      (m:ZMod 43)*(q a b c d e f i j k : ℤ) = ((r:ZMod 43)*i+s*j+t*k)^2 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 43).mpr (h i j k)
    push_cast at hh
    exact sub_eq_zero.mp hh
  have ha := he 1 0 0
  have hb := he 0 1 0
  have hh := he 0 0 1
  have hd := he 1 1 0
  have he' := he 1 0 1
  have hf := he 0 1 1
  norm_num [q] at ha hb hh hd he' hf
  have h2 : (2:ZMod 43) ≠ 0 := by decide
  have hv : (m:ZMod 43)*d = r*s := by
    apply mul_left_cancel₀ h2
    linear_combination hd-ha-hb
  have hw : (m:ZMod 43)*e = r*t := by
    apply mul_left_cancel₀ h2
    linear_combination he'-ha-hh
  have hx : (m:ZMod 43)*f = s*t := by
    apply mul_left_cancel₀ h2
    linear_combination hf-hb-hh
  refine ⟨?_,?_,?_⟩
  · have hin : IsSquare ((m:ZMod 43)⁻¹) := hs.inv
    rw [← inv_mul_cancel_left₀ hn (a:ZMod 43), ha]
    exact hin.mul (IsSquare.sq _)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 43).mp
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_zero]
    calc
      _ = ((m:ZMod 43)*a)*(m*b)-((m:ZMod 43)*d)^2 := by ring
      _ = 0 := by rw [ha,hb,hv]; ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 43).mp
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_zero]
    calc
      _ = ((m:ZMod 43)*a)*(m*f)-((m:ZMod 43)*d)*(m*e) := by ring
      _ = 0 := by rw [ha,hx,hv,hw]; ring

end FourSquare43

/-! ## Finite classification with determinant 1849 -/

namespace FourSquare43
open Ternary

def upto (p : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && upto p n

lemma upto_spec {p : ℤ → Bool} {n : ℕ} (h : upto p n) {i : ℤ}
    (h0 : 0 ≤ i) (hi : i < n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    by_cases hi' : i = n
    · exact hi'.symm ▸ h.1
    exact ih h.2 (by omega)

abbrev clean (a b c d e f : ℤ) :=
  (a=1 ∧ b=43 ∧ c=43 ∧ d=0 ∧ e=0 ∧ f=0) ∨
  (a=4 ∧ b=11 ∧ c=43 ∧ d=1 ∧ e=0 ∧ f=0) ∨
  (a=6 ∧ b=15 ∧ c=23 ∧ d=2 ∧ e=3 ∧ f=1) ∨
  (a=9 ∧ b=10 ∧ c=24 ∧ d=2 ∧ e=1 ∧ f=5) ∨
  (a=11 ∧ b=14 ∧ c=16 ∧ d=5 ∧ e=2 ∧ f= -3)

def checkF (a b d e f : ℤ) : Bool :=
  if 2*|f| ≤ b ∧ 2*(d+e-f) ≤ a+b ∧ (43:ℤ) ∣ a*f-d*e then
    let c := (1849+a*f^2+b*e^2-2*d*e*f)/(a*b-d*d)
    if b ≤ c ∧ det a b c d e f = 1849 then decide (clean a b c d e f) else true
  else true

def checkD (a b d : ℤ) : Bool :=
  if 2*d ≤ a ∧ (43:ℤ) ∣ a*b-d*d then
    upto (fun e => if 2*e ≤ a then upto (fun v => checkF a b d e (v-b)) (2*b).toNat.succ
      else true) 10
  else true

def checkA (a : ℤ) : Bool :=
  if 1 ≤ a ∧ a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 5 then
    upto (fun b => if a ≤ b ∧ a*b*b ≤ 7396 then upto (checkD a b) 10 else true) 87
  else true

set_option maxHeartbeats 3000000 in
lemma exhaustive : upto checkA 20 := by decide +kernel

lemma certificate {a b c d e f : ℤ} (hdet : det a b c d e f = 43^2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : 0 ≤ d) (hd' : 2*d ≤ a) (he : 0 ≤ e) (he' : 2*e ≤ a)
    (hf : 2*|f| ≤ b) (ht : 2*(d+e-f) ≤ a+b)
    (hh : a*b*c ≤ 4*det a b c d e f) (hs : IsSquare (a:ZMod 43))
    (hx : (43:ℤ) ∣ a*b-d*d) (hy : (43:ℤ) ∣ a*f-d*e) :
    clean a b c d e f := by
  have hb : 1 ≤ b := by omega
  have hbb : a*b*b ≤ 7396 := by
    have hp := mul_le_mul_of_nonneg_left hbc (show 0 ≤ a*b by positivity)
    rw [hdet] at hh
    linarith
  have hla : a < 20 := by
    by_contra! H
    have h20 : 20 ≤ b := by omega
    have h20' : 400 ≤ a*b := by nlinarith
    nlinarith
  have hlb : b < 87 := by
    by_contra! H
    have h₁ : b*b ≤ a*b*b := by nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ b*b by positivity)]
    nlinarith
  obtain ⟨y,hy'⟩ := hs
  have hx' : ∀ t : ZMod 43, t*t ≠ 2 ∧ t*t ≠ 3 ∧ t*t ≠ 5 := by decide +kernel
  have ha' : a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 5 := by
    have ho := hx' y
    rw [← hy'] at ho
    exact ⟨fun h => ho.1 (by rw [h]; norm_num), fun h => ho.2.1 (by rw [h]; norm_num),
      fun h => ho.2.2 (by rw [h]; norm_num)⟩
  have H := upto_spec exhaustive (i:=a) (by omega) (by omega)
  rw [checkA,if_pos ⟨ha,ha'⟩] at H
  have Hb := upto_spec H (i:=b) (by omega) (by omega)
  rw [if_pos ⟨hab,hbb⟩] at Hb
  have Hd := upto_spec Hb hd (by omega)
  rw [checkD,if_pos ⟨hd',hx⟩] at Hd
  have He := upto_spec Hd he (by omega)
  rw [if_pos he'] at He
  have hfa := le_abs_self f
  have hfb := neg_le_abs f
  have Hf := upto_spec He (i:=f+b) (by omega) (by omega)
  rw [add_sub_cancel_right,checkF,if_pos ⟨hf,ht,hy⟩] at Hf
  have hpos : 0 < a*b-d*d := by nlinarith
  have heq : (1849+a*f^2+b*e^2-2*d*e*f)/(a*b-d*d) = c := by
    rw [show 1849+a*f^2+b*e^2-2*d*e*f = c*(a*b-d*d) by unfold det at hdet; linarith]
    exact Int.mul_ediv_cancel _ hpos.ne'
  dsimp only at Hf
  rw [heq,if_pos ⟨hbc,by norm_num at hdet; exact hdet⟩,decide_eq_true_eq] at Hf
  exact Hf

lemma five_of_prime {m : ℤ} (hm : 0 < m) (hc : ¬ (43:ℤ) ∣ m) (hs : IsSquare (m : ZMod 43)) :
    five m := by
  obtain ⟨a,b,c,d,e,f,hdet,ha,hab,hbc,hd,hd',he,he',hf,ht,hh,⟨i,j,k,heq⟩,hl⟩ :=
    construct hm hc hs
  obtain ⟨hs',hx,hy⟩ := minors hc hs hl
  have h := certificate hdet ha hab hbc hd hd' he he' hf ht hh hs' hx hy
  refine ⟨i,j,k,?_⟩
  rcases h with (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  · left; unfold q at heq; unfold A; linarith
  · right; left; unfold q at heq; unfold B; linarith
  · right; right; left; unfold q at heq; unfold C; linarith
  · right; right; right; left; unfold q at heq; unfold D; linarith
  · right; right; right; right; unfold q at heq; unfold E; linarith

end FourSquare43

/-! ## The first reflection, for k divisible by 3 -/

namespace FourSquare43

-- d indexes r = 3d = 0,3,6,9; i is the excess of the squared norm over its minimum.
def marked (d i : ℕ) : Prop := ∃ u v : ℤ, 0 < v ∧
    2*((i:ℤ)+((9*d*d/21:ℕ):ℤ)) = 6*(d:ℤ)*d + 7*u*u + 12*d*u + 3*v*v

lemma reflect_four (n t w : ℕ) (x y z x' y' z' : ℤ)
    (h0 : (w:ℤ) ≤ (t:ℤ)^2)
    (h1 : 20*((n:ℤ)-2*(w:ℤ)^2) ≤ ((t:ℤ)^2-w)^2)
    (h2 : x+2*y+4*z = (t:ℤ)^2-w) (h3 : x'+2*y'+4*z' = (t:ℤ)^2-w)
    (h4 : x^2+y^2+z^2 = (n:ℤ)-2*(w:ℤ)^2) (h5 : x'^2+y'^2+z'^2 = (n:ℤ)-2*(w:ℤ)^2)
    (h6 : x ≠ x') : good n := by
  obtain ⟨a,b,c⟩ := nonneg3 (show 0 ≤ x+2*y+4*z by omega) (by rwa [h2,h4])
  obtain ⟨a',b',c'⟩ := nonneg3 (show 0 ≤ x'+2*y'+4*z' by omega) (by rwa [h3,h5])
  have p := (rep_int (t:=t) (n:=n) (Int.natCast_nonneg w) a b c (by omega) (by omega)).1
  have q := (rep_int (t:=t) (n:=n) (Int.natCast_nonneg w) a' b' c' (by omega) (by omega)).1
  apply pair p q
  intro h
  have hxx : x.toNat = x'.toNat := congrArg (fun q : Quad => q.2.1) h
  omega

lemma two_from_mark (n t w k d i : ℕ)
    (hk : w + k = t*t) (hn : 2*w*w + k*k/21 + i = n)
    (hs : 20*(n-2*w*w) ≤ k*k)
    (hd : k%21 = 3*d ∨ k%21 + 3*d = 21)
    (h : marked d i) : good n := by
  obtain ⟨u,v,hv,huv⟩ := h
  have hpar (z : ℤ) : z*z%2 = z%2 := by
    rw [Int.mul_emod]
    have : z%2=0 ∨ z%2=1 := by omega
    rcases this with h|h <;> simp [h]
  have h1 := hpar u
  have h2 := hpar v
  have hp0 : 7*(u*u) + 3*(v*v) = 2*((i:ℤ)+((9*d*d/21:ℕ):ℤ)-3*(d*d)-6*(d*u)) := by linarith only [huv]
  have hp : 2 ∣ u-v := by omega
  obtain ⟨j,hj⟩ := hp
  have hk' : (w:ℤ)+k = (t:ℤ)^2 := by rw [pow_two]; exact_mod_cast hk
  have hn' : 2*(w:ℤ)^2 + ((k*k/21:ℕ):ℤ) + i = n := by rw [pow_two, ← mul_assoc]; exact_mod_cast hn
  have hs' : 20*((n:ℤ)-2*(w:ℤ)^2) ≤ ((t:ℤ)^2-w)^2 := by
    rw [show (t:ℤ)^2-w = k by omega, pow_two,pow_two]
    zify [show 2*w*w ≤ n by omega] at hs
    linarith
  have hw : (w:ℤ) ≤ (t:ℤ)^2 := by omega
  have hcast : (((k*k/21:ℕ):ℤ)) = (k:ℤ)*k/21 := by norm_cast
  have hcast' : (((9*d*d/21:ℕ):ℤ)) = 9*(d:ℤ)*d/21 := by norm_cast
  rw [hcast] at hn'
  rw [hcast'] at huv
  rw [show u=v+2*j by omega] at huv
  rcases hd with hd|hd
  · obtain ⟨b,hb⟩ : (21:ℤ) ∣ (k:ℤ)-3*d := by omega
    have hb' : (k:ℤ)=3*d+21*b := by omega
    have hmod : (k:ℤ)*k/21 = 9*(d:ℤ)*d/21+6*d*b+21*b*b := by
      rw [hb',show (3*(d:ℤ)+21*b)*(3*d+21*b)=9*d*d+21*(6*d*b+21*b*b) by ring]
      omega
    rw [hmod] at hn'
    apply reflect_four n t w
      ((d:ℤ)+2*v+2*j+b) (-d-v-3*j+2*b) (d+j+4*b)
      (d+2*j+b) (-d-2*v-3*j+2*b) (d+v+j+4*b) hw hs'
    · omega
    · omega
    · linarith only [huv,hn']
    · linarith only [huv,hn']
    · omega
  obtain ⟨b,hb⟩ : (21:ℤ) ∣ (k:ℤ)+3*d := by omega
  have hb' : (k:ℤ)= -3*d+21*b := by omega
  have hmod : (k:ℤ)*k/21 = 9*(d:ℤ)*d/21-6*d*b+21*b*b := by
    rw [hb',show (-3*(d:ℤ)+21*b)*(-3*d+21*b)=9*d*d+21*(-(6*d*b)+21*b*b) by ring]
    omega
  rw [hmod] at hn'
  apply reflect_four n t w
    (-(d:ℤ)-2*v-2*j+b) (d+v+3*j+2*b) (-d-j+4*b)
    (-d-2*j+b) (d+2*v+3*j+2*b) (-d-v-j+4*b) hw hs'
  · omega
  · omega
  · linarith only [huv,hn']
  · linarith only [huv,hn']
  · omega

end FourSquare43

/-! ## Unary square tables sorted by residue modulo 56 -/

namespace FourSquare43

def SqCert (c mask : ℕ) : Prop :=
  ∀ j, mask.testBit j → ∃ v : ℕ, 0 < v ∧ v*v = 56*j+c

lemma sq_add {c a b : ℕ} (ha : SqCert c a) (hb : SqCert c b) : SqCert c (a ||| b) := by
  intro j h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha j) (hb j)

lemma sq_none (c : ℕ) : SqCert c 0 := by
  intro j h
  simp at h

def sqB (v b : ℕ) : ℕ → ℕ
  | 0 => (1:ℕ) <<< ((v+28*b)*(v+28*b)/56)
  | i+1 => sqB v b i ||| sqB v (b+(1 <<< i)) i

lemma sqB_spec {v c : ℕ} (hv : 0 < v) (hc : v*v%56=c) (b i : ℕ) : SqCert c (sqB v b i) := by
  induction i generalizing b with
  | zero =>
    intro j h
    rw [sqB,Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    refine ⟨v+28*b,by omega,?_⟩
    have he : (v+28*b)*(v+28*b)=v*v+56*(v*b+14*b*b) := by ring
    omega
  | succ i ih =>
    rw [sqB]
    exact sq_add (ih b) (ih _)

def sq0 := sqB 28 0 7 ||| sqB 28 128 6
def val0 : {n : ℕ // n = sq0} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val0_spec : SqCert 0 val0.val := by
  rw [val0.property]
  unfold sq0
  exact (sq_add (sqB_spec (v:=28) (c:=0) (by decide) (by decide) 0 7) (sqB_spec (v:=28) (c:=0) (by decide) (by decide) 128 6))

def sq1 := sqB 1 0 7 ||| sqB 1 128 6 ||| sqB 13 0 7 ||| sqB 13 128 6 ||| sqB 15 0 7 ||| sqB 15 128 6 ||| sqB 27 0 7 ||| sqB 27 128 6
def val1 : {n : ℕ // n = sq1} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val1_spec : SqCert 1 val1.val := by
  rw [val1.property]
  unfold sq1
  exact (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sqB_spec (v:=1) (c:=1) (by decide) (by decide) 0 7) (sqB_spec (v:=1) (c:=1) (by decide) (by decide) 128 6)) (sqB_spec (v:=13) (c:=1) (by decide) (by decide) 0 7)) (sqB_spec (v:=13) (c:=1) (by decide) (by decide) 128 6)) (sqB_spec (v:=15) (c:=1) (by decide) (by decide) 0 7)) (sqB_spec (v:=15) (c:=1) (by decide) (by decide) 128 6)) (sqB_spec (v:=27) (c:=1) (by decide) (by decide) 0 7)) (sqB_spec (v:=27) (c:=1) (by decide) (by decide) 128 6))

def sq4 := sqB 2 0 7 ||| sqB 2 128 6 ||| sqB 26 0 7 ||| sqB 26 128 6
def val4 : {n : ℕ // n = sq4} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val4_spec : SqCert 4 val4.val := by
  rw [val4.property]
  unfold sq4
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=2) (c:=4) (by decide) (by decide) 0 7) (sqB_spec (v:=2) (c:=4) (by decide) (by decide) 128 6)) (sqB_spec (v:=26) (c:=4) (by decide) (by decide) 0 7)) (sqB_spec (v:=26) (c:=4) (by decide) (by decide) 128 6))

def sq8 := sqB 8 0 7 ||| sqB 8 128 6 ||| sqB 20 0 7 ||| sqB 20 128 6
def val8 : {n : ℕ // n = sq8} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val8_spec : SqCert 8 val8.val := by
  rw [val8.property]
  unfold sq8
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=8) (c:=8) (by decide) (by decide) 0 7) (sqB_spec (v:=8) (c:=8) (by decide) (by decide) 128 6)) (sqB_spec (v:=20) (c:=8) (by decide) (by decide) 0 7)) (sqB_spec (v:=20) (c:=8) (by decide) (by decide) 128 6))

def sq9 := sqB 3 0 7 ||| sqB 3 128 6 ||| sqB 11 0 7 ||| sqB 11 128 6 ||| sqB 17 0 7 ||| sqB 17 128 6 ||| sqB 25 0 7 ||| sqB 25 128 6
def val9 : {n : ℕ // n = sq9} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val9_spec : SqCert 9 val9.val := by
  rw [val9.property]
  unfold sq9
  exact (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sqB_spec (v:=3) (c:=9) (by decide) (by decide) 0 7) (sqB_spec (v:=3) (c:=9) (by decide) (by decide) 128 6)) (sqB_spec (v:=11) (c:=9) (by decide) (by decide) 0 7)) (sqB_spec (v:=11) (c:=9) (by decide) (by decide) 128 6)) (sqB_spec (v:=17) (c:=9) (by decide) (by decide) 0 7)) (sqB_spec (v:=17) (c:=9) (by decide) (by decide) 128 6)) (sqB_spec (v:=25) (c:=9) (by decide) (by decide) 0 7)) (sqB_spec (v:=25) (c:=9) (by decide) (by decide) 128 6))

def sq16 := sqB 4 0 7 ||| sqB 4 128 6 ||| sqB 24 0 7 ||| sqB 24 128 6
def val16 : {n : ℕ // n = sq16} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val16_spec : SqCert 16 val16.val := by
  rw [val16.property]
  unfold sq16
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=4) (c:=16) (by decide) (by decide) 0 7) (sqB_spec (v:=4) (c:=16) (by decide) (by decide) 128 6)) (sqB_spec (v:=24) (c:=16) (by decide) (by decide) 0 7)) (sqB_spec (v:=24) (c:=16) (by decide) (by decide) 128 6))

def sq25 := sqB 5 0 7 ||| sqB 5 128 6 ||| sqB 9 0 7 ||| sqB 9 128 6 ||| sqB 19 0 7 ||| sqB 19 128 6 ||| sqB 23 0 7 ||| sqB 23 128 6
def val25 : {n : ℕ // n = sq25} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val25_spec : SqCert 25 val25.val := by
  rw [val25.property]
  unfold sq25
  exact (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sqB_spec (v:=5) (c:=25) (by decide) (by decide) 0 7) (sqB_spec (v:=5) (c:=25) (by decide) (by decide) 128 6)) (sqB_spec (v:=9) (c:=25) (by decide) (by decide) 0 7)) (sqB_spec (v:=9) (c:=25) (by decide) (by decide) 128 6)) (sqB_spec (v:=19) (c:=25) (by decide) (by decide) 0 7)) (sqB_spec (v:=19) (c:=25) (by decide) (by decide) 128 6)) (sqB_spec (v:=23) (c:=25) (by decide) (by decide) 0 7)) (sqB_spec (v:=23) (c:=25) (by decide) (by decide) 128 6))

def sq28 := sqB 14 0 7 ||| sqB 14 128 6
def val28 : {n : ℕ // n = sq28} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val28_spec : SqCert 28 val28.val := by
  rw [val28.property]
  unfold sq28
  exact (sq_add (sqB_spec (v:=14) (c:=28) (by decide) (by decide) 0 7) (sqB_spec (v:=14) (c:=28) (by decide) (by decide) 128 6))

def sq32 := sqB 12 0 7 ||| sqB 12 128 6 ||| sqB 16 0 7 ||| sqB 16 128 6
def val32 : {n : ℕ // n = sq32} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val32_spec : SqCert 32 val32.val := by
  rw [val32.property]
  unfold sq32
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=12) (c:=32) (by decide) (by decide) 0 7) (sqB_spec (v:=12) (c:=32) (by decide) (by decide) 128 6)) (sqB_spec (v:=16) (c:=32) (by decide) (by decide) 0 7)) (sqB_spec (v:=16) (c:=32) (by decide) (by decide) 128 6))

def sq36 := sqB 6 0 7 ||| sqB 6 128 6 ||| sqB 22 0 7 ||| sqB 22 128 6
def val36 : {n : ℕ // n = sq36} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val36_spec : SqCert 36 val36.val := by
  rw [val36.property]
  unfold sq36
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=6) (c:=36) (by decide) (by decide) 0 7) (sqB_spec (v:=6) (c:=36) (by decide) (by decide) 128 6)) (sqB_spec (v:=22) (c:=36) (by decide) (by decide) 0 7)) (sqB_spec (v:=22) (c:=36) (by decide) (by decide) 128 6))

def sq44 := sqB 10 0 7 ||| sqB 10 128 6 ||| sqB 18 0 7 ||| sqB 18 128 6
def val44 : {n : ℕ // n = sq44} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val44_spec : SqCert 44 val44.val := by
  rw [val44.property]
  unfold sq44
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=10) (c:=44) (by decide) (by decide) 0 7) (sqB_spec (v:=10) (c:=44) (by decide) (by decide) 128 6)) (sqB_spec (v:=18) (c:=44) (by decide) (by decide) 0 7)) (sqB_spec (v:=18) (c:=44) (by decide) (by decide) 128 6))

def sq49 := sqB 7 0 7 ||| sqB 7 128 6 ||| sqB 21 0 7 ||| sqB 21 128 6
def val49 : {n : ℕ // n = sq49} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val49_spec : SqCert 49 val49.val := by
  rw [val49.property]
  unfold sq49
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=7) (c:=49) (by decide) (by decide) 0 7) (sqB_spec (v:=7) (c:=49) (by decide) (by decide) 128 6)) (sqB_spec (v:=21) (c:=49) (by decide) (by decide) 0 7)) (sqB_spec (v:=21) (c:=49) (by decide) (by decide) 128 6))

def bits (c : ℕ) : ℕ :=
  if c = 0 then val0.val else
  if c = 1 then val1.val else
  if c = 4 then val4.val else
  if c = 8 then val8.val else
  if c = 9 then val9.val else
  if c = 16 then val16.val else
  if c = 25 then val25.val else
  if c = 28 then val28.val else
  if c = 32 then val32.val else
  if c = 36 then val36.val else
  if c = 44 then val44.val else
  if c = 49 then val49.val else
  0


lemma ite_cert {c d a b : ℕ} (ha : SqCert d a) (hb : SqCert c b) :
    SqCert c (if c=d then a else b) := by
  split
  · subst c; exact ha
  exact hb

lemma bits_spec (c : ℕ) : SqCert c (bits c) :=
  (ite_cert val0_spec (ite_cert val1_spec (ite_cert val4_spec (ite_cert val8_spec (ite_cert val9_spec (ite_cert val16_spec (ite_cert val25_spec (ite_cert val28_spec (ite_cert val32_spec (ite_cert val36_spec (ite_cert val44_spec (ite_cert val49_spec (sq_none c)))))))))))))

end FourSquare43

/-! ## Binary masks at stride 84 -/

namespace FourSquare43

def Mask (d s x : ℕ) : Prop := ∀ i, x.testBit i → marked d (84*i+s)

lemma mask_add {d s a b : ℕ} (ha : Mask d s a) (hb : Mask d s b) :
    Mask d s (a ||| b) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

lemma mask_none (d s : ℕ) : Mask d s 0 := by
  intro i h
  simp at h

def shiftSq (n s c : ℕ) : ℕ :=
  if (n + 3*c)%168 = 2*s then (bits c) <<< ((n+3*c)/168) else 0

lemma shiftSq_spec {d n : ℕ} {u : ℤ} (hn :
    (n:ℤ)+2*((9*d*d/21:ℕ):ℤ) = 6*(d:ℤ)*d+7*u*u+12*d*u) (s c : ℕ) :
    Mask d s (shiftSq n s c) := by
  unfold shiftSq
  split
  next h =>
    intro i hi
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨v,hv,he⟩ := bits_spec c _ hi.2
    refine ⟨u,v,by omega,?_⟩
    have hx : 2*(84*i+s) = n+3*(v*v) := by omega
    zify at hx
    push_cast at hn ⊢
    linarith only [hx,hn]
  exact mask_none _ _

def band (d s tag : ℕ) : ℕ :=
  let i := (tag+1)/2
  let z := 6*d*d+7*i*i-2*(9*d*d/21)
  let n := if tag%2 = 0 then z+12*d*i else z-12*d*i
  let c := ((2*s+168 - n%168)%168)/3
  shiftSq n s c

lemma band_spec (d s tag : ℕ) : Mask d s (band d s tag) := by
  have H : 21*(9*d*d/21) ≤ 9*d*d := by omega
  have h (i : ℕ) : 2*(9*d*d/21)+12*d*i ≤ 6*d*d+7*i*i := by
    zify at H ⊢
    nlinarith only [H,sq_nonneg (7*(i:ℤ)-6*(d:ℤ))]
  unfold band
  dsimp only
  split
  · apply shiftSq_spec (u:=((tag+1)/2:ℕ))
    have := h ((tag+1)/2)
    zify [show 2*(9*d*d/21) ≤ 6*d*d+7*((tag+1)/2)*((tag+1)/2) by omega]
    ring
  · apply shiftSq_spec (u:= -(((tag+1)/2:ℕ):ℤ))
    have := h ((tag+1)/2)
    have h₁ : 2*(9*d*d/21) ≤ 6*d*d+7*((tag+1)/2)*((tag+1)/2) := by omega
    have h₂ : 12*d*((tag+1)/2) ≤ 6*d*d+7*((tag+1)/2)*((tag+1)/2)-2*(9*d*d/21) := by omega
    zify [h₁,h₂]
    ring

def subMask (d s u b : ℕ) : ℕ → ℕ
  | 0 => band d s (if b%2=0 then 2*(u+42*b) else 2*(42*(b+1)-u)-1)
  | i+1 => subMask d s u b i ||| subMask d s u (b+(1 <<< i)) i

lemma subMask_spec (d s u b i : ℕ) : Mask d s (subMask d s u b i) := by
  induction i generalizing b with
  | zero => rw [subMask]; exact band_spec _ _ _
  | succ i ih => rw [subMask]; exact mask_add (ih b) (ih _)

def baseMask (d s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => subMask d s (k%128) 0 6 ||| subMask d s (k%128) 64 4 ||| baseMask d s n (k >>> 7)

lemma baseMask_spec (d s n k : ℕ) : Mask d s (baseMask d s n k) := by
  induction n generalizing k with
  | zero => rw [baseMask]; exact mask_none _ _
  | succ n ih =>
    rw [baseMask]
    exact mask_add (mask_add (subMask_spec _ _ _ _ _) (subMask_spec _ _ _ _ _)) (ih _)

end FourSquare43

/-! ## Precomputed cells for the first reflection -/

namespace FourSquare43

-- Each cell is a natural number together with a proof of its defining computation.
-- A compact list of congruence classes selects which shifts to use.
def Cell (i : ℕ) := {x : ℕ // ∀ d s : ℕ, s < 84 → 84*d + s = i → Mask d s x}

def inCell (i d s n k : ℕ) (hs : s < 84)
    (a : {v : ℕ // v = baseMask d s n k}) : Cell i :=
  if h : Nat.beq i (84*d+s) then
    ⟨a.val,by
      intro e u hu he
      rw [Nat.beq_eq] at h
      have hde : e = d := by omega
      have hus : u = s := by omega
      rw [hde,hus,a.property]
      exact baseMask_spec _ _ _ _⟩
  else ⟨0,fun _ _ _ _ => mask_none _ _⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m0 : {v : ℕ // v = baseMask 0 0 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m5 : {v : ℕ // v = baseMask 0 5 28 0xa73e6c98f0e0bd76ddab15ead4a5467ce992e4c88d161c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m6 : {v : ℕ // v = baseMask 0 6 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m12 : {v : ℕ // v = baseMask 0 12 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m14 : {v : ℕ // v = baseMask 0 14 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m17 : {v : ℕ // v = baseMask 0 17 28 0xa73e6c98f0e0bd76ddab15ead4a5467ce992e4c88d161c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m20 : {v : ℕ // v = baseMask 0 20 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m21 : {v : ℕ // v = baseMask 0 21 14 0x28cb8afdcb35a9d09b2a3c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m24 : {v : ℕ // v = baseMask 0 24 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m26 : {v : ℕ // v = baseMask 0 26 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m33 : {v : ℕ // v = baseMask 0 33 14 0x28cb8afdcb35a9d09b2a3c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m38 : {v : ℕ // v = baseMask 0 38 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m41 : {v : ℕ // v = baseMask 0 41 28 0xa73e6c98f0e0bd76ddab15ead4a5467ce992e4c88d161c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m42 : {v : ℕ // v = baseMask 0 42 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m45 : {v : ℕ // v = baseMask 0 45 14 0x28cb8afdcb35a9d09b2a3c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m48 : {v : ℕ // v = baseMask 0 48 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m54 : {v : ℕ // v = baseMask 0 54 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m56 : {v : ℕ // v = baseMask 0 56 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m62 : {v : ℕ // v = baseMask 0 62 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m66 : {v : ℕ // v = baseMask 0 66 14 0x274884f1b305490f182430300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m68 : {v : ℕ // v = baseMask 0 68 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m69 : {v : ℕ // v = baseMask 0 69 14 0x28cb8afdcb35a9d09b2a3c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m77 : {v : ℕ // v = baseMask 0 77 28 0xa73e6c98f0e0bd76ddab15ead4a5467ce992e4c88d161c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m80 : {v : ℕ // v = baseMask 0 80 28 0xa54264a8d1203e74e1a325cb14264480e1a2c5080e1420202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m86 : {v : ℕ // v = baseMask 1 2 16 0xa7363c36ed58ab528ce991a2c381} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m87 : {v : ℕ // v = baseMask 1 3 8 0x84d982a3030300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m89 : {v : ℕ // v = baseMask 1 5 16 0xa54254480d192e509901a2c28404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m90 : {v : ℕ // v = baseMask 1 6 8 0xa2fd9ad4e54483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m93 : {v : ℕ // v = baseMask 1 9 8 0x9cf182a4848300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m95 : {v : ℕ // v = baseMask 1 11 16 0xa5325447ce972c508901a2840202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m98 : {v : ℕ // v = baseMask 1 14 16 0xa73e4c782edbab5294f9d2e44681} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m99 : {v : ℕ // v = baseMask 1 15 8 0x9d21b2a4878600} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m101 : {v : ℕ // v = baseMask 1 17 16 0xa54264688f9c34509911c345070a} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m102 : {v : ℕ // v = baseMask 1 18 8 0xa32e2b34e84d89} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m105 : {v : ℕ // v = baseMask 1 21 8 0x9d221304878c06} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m107 : {v : ℕ // v = baseMask 1 23 16 0x992a3407ce192e4480e162838404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m110 : {v : ℕ // v = baseMask 1 26 16 0x931e1bd76d57ab3e74c93222c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m111 : {v : ℕ // v = baseMask 1 27 8 0x9109e2a3c60900} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m113 : {v : ℕ // v = baseMask 1 29 16 0xa51a24074e192c5070d162038402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m114 : {v : ℕ // v = baseMask 1 30 8 0xa315fb94e6ca8f} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m117 : {v : ℕ // v = baseMask 1 33 8 0x9d09e36486090c} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m119 : {v : ℕ // v = baseMask 1 35 16 0xa13203e74d192c4c88b142028402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m122 : {v : ℕ // v = baseMask 1 38 16 0xa7364bd76dd8af528cf932234385} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m123 : {v : ℕ // v = baseMask 1 39 8 0x90f1b303c48606} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m125 : {v : ℕ // v = baseMask 1 41 16 0xa12a33a70d172c4c80e101c28202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m126 : {v : ℕ // v = baseMask 1 42 8 0x8ae59ad363c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m129 : {v : ℕ // v = baseMask 1 45 8 0x84d982a3030300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m131 : {v : ℕ // v = baseMask 1 47 16 0xa54254480d192e509901a2c28404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m134 : {v : ℕ // v = baseMask 1 50 16 0x9f363c17ac57ab4a8ce97261c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m135 : {v : ℕ // v = baseMask 1 51 8 0x9cf182a4848300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m137 : {v : ℕ // v = baseMask 1 53 16 0xa5325447ce972c508901a2840202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m138 : {v : ℕ // v = baseMask 1 54 8 0xa32dcad4e84783} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m141 : {v : ℕ // v = baseMask 1 57 8 0x9d21b2a4878600} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m143 : {v : ℕ // v = baseMask 1 59 16 0xa54264688f9c34509911c345070a} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m146 : {v : ℕ // v = baseMask 1 62 16 0x9f364c382edab14a8cf992e44587} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m147 : {v : ℕ // v = baseMask 1 63 8 0x9d221304878c06} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m149 : {v : ℕ // v = baseMask 1 65 16 0x992a3407ce192e4480e162838404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m150 : {v : ℕ // v = baseMask 1 66 8 0x9715fad426ca83} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m153 : {v : ℕ // v = baseMask 1 69 8 0x9109e2a3c60900} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m155 : {v : ℕ // v = baseMask 1 71 16 0xa51a24074e192c5070d162038402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m158 : {v : ℕ // v = baseMask 1 74 16 0xa73e1c17addaaf5294c972634585} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m159 : {v : ℕ // v = baseMask 1 75 8 0x9d09e36486090c} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m161 : {v : ℕ // v = baseMask 1 77 16 0xa13203e74d192c4c88b142028402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m162 : {v : ℕ // v = baseMask 1 78 8 0x96fdcb34254789} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m165 : {v : ℕ // v = baseMask 1 81 8 0x90f1b303c48606} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m167 : {v : ℕ // v = baseMask 1 83 16 0xa12a33a70d172c4c80e101c28202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m169 : {v : ℕ // v = baseMask 2 1 16 0xa54254480d192e509901a2c28404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m172 : {v : ℕ // v = baseMask 2 4 16 0xa7364bd76dd8af528cf932234385} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m173 : {v : ℕ // v = baseMask 2 5 8 0x9d221304878c06} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m175 : {v : ℕ // v = baseMask 2 7 16 0xa51a24074e192c5070d162038402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m176 : {v : ℕ // v = baseMask 2 8 8 0xa32dcad4e84783} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m179 : {v : ℕ // v = baseMask 2 11 8 0x84d982a3030300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m181 : {v : ℕ // v = baseMask 2 13 16 0xa5325447ce972c508901a2840202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m184 : {v : ℕ // v = baseMask 2 16 16 0xa7363c36ed58ab528ce991a2c381} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m185 : {v : ℕ // v = baseMask 2 17 8 0x9109e2a3c60900} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m187 : {v : ℕ // v = baseMask 2 19 16 0xa13203e74d192c4c88b142028402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m188 : {v : ℕ // v = baseMask 2 20 8 0xa32e2b34e84d89} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m191 : {v : ℕ // v = baseMask 2 23 8 0x9cf182a4848300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m193 : {v : ℕ // v = baseMask 2 25 16 0xa54264688f9c34509911c345070a} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m196 : {v : ℕ // v = baseMask 2 28 16 0x9f363c17ac57ab4a8ce97261c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m197 : {v : ℕ // v = baseMask 2 29 8 0x9d09e36486090c} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m199 : {v : ℕ // v = baseMask 2 31 16 0xa12a33a70d172c4c80e101c28202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m200 : {v : ℕ // v = baseMask 2 32 8 0x9715fad426ca83} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m203 : {v : ℕ // v = baseMask 2 35 8 0x9d21b2a4878600} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m205 : {v : ℕ // v = baseMask 2 37 16 0x992a3407ce192e4480e162838404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m208 : {v : ℕ // v = baseMask 2 40 16 0xa73e4c782edbab5294f9d2e44681} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m209 : {v : ℕ // v = baseMask 2 41 8 0x90f1b303c48606} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m211 : {v : ℕ // v = baseMask 2 43 16 0xa54254480d192e509901a2c28404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m212 : {v : ℕ // v = baseMask 2 44 8 0xa315fb94e6ca8f} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m215 : {v : ℕ // v = baseMask 2 47 8 0x9d221304878c06} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m217 : {v : ℕ // v = baseMask 2 49 16 0xa51a24074e192c5070d162038402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m220 : {v : ℕ // v = baseMask 2 52 16 0x9f364c382edab14a8cf992e44587} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m221 : {v : ℕ // v = baseMask 2 53 8 0x84d982a3030300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m223 : {v : ℕ // v = baseMask 2 55 16 0xa5325447ce972c508901a2840202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m224 : {v : ℕ // v = baseMask 2 56 8 0x96fdcb34254789} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m227 : {v : ℕ // v = baseMask 2 59 8 0x9109e2a3c60900} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m229 : {v : ℕ // v = baseMask 2 61 16 0xa13203e74d192c4c88b142028402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m232 : {v : ℕ // v = baseMask 2 64 16 0x931e1bd76d57ab3e74c93222c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m233 : {v : ℕ // v = baseMask 2 65 8 0x9cf182a4848300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m235 : {v : ℕ // v = baseMask 2 67 16 0xa54264688f9c34509911c345070a} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m236 : {v : ℕ // v = baseMask 2 68 8 0x8ae59ad363c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m239 : {v : ℕ // v = baseMask 2 71 8 0x9d09e36486090c} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m241 : {v : ℕ // v = baseMask 2 73 16 0xa12a33a70d172c4c80e101c28202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m244 : {v : ℕ // v = baseMask 2 76 16 0xa73e1c17addaaf5294c972634585} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m245 : {v : ℕ // v = baseMask 2 77 8 0x9d21b2a4878600} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m247 : {v : ℕ // v = baseMask 2 79 16 0x992a3407ce192e4480e162838404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m248 : {v : ℕ // v = baseMask 2 80 8 0xa2fd9ad4e54483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m251 : {v : ℕ // v = baseMask 2 83 8 0x90f1b303c48606} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m252 : {v : ℕ // v = baseMask 3 0 8 0x9d221364878c0c} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m254 : {v : ℕ // v = baseMask 3 2 16 0xa5323447ce9c2c5088e1a2840702} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m255 : {v : ℕ // v = baseMask 3 3 8 0xa2fdcb34e54789} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m258 : {v : ℕ // v = baseMask 3 6 8 0x9d0982a4860300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m260 : {v : ℕ // v = baseMask 3 8 16 0xa54254688e1a2e509901c3438504} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m263 : {v : ℕ // v = baseMask 3 11 16 0xa73e4c382edbb55294f992e4468b} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m264 : {v : ℕ // v = baseMask 3 12 8 0x9cf1b304848606} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m266 : {v : ℕ // v = baseMask 3 14 16 0xa54224074d192c5098d162028402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m267 : {v : ℕ // v = baseMask 3 15 8 0xa32dfad4e84a83} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m270 : {v : ℕ // v = baseMask 3 18 8 0x9109e303c60906} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m272 : {v : ℕ // v = baseMask 3 20 16 0xa1323407ce1a324c88e162838508} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m275 : {v : ℕ // v = baseMask 3 23 16 0xa73e6c17add8af52951972634385} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m276 : {v : ℕ // v = baseMask 3 24 8 0x9d21e2a4878900} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m278 : {v : ℕ // v = baseMask 3 26 16 0xa53254480f992e508901a2c50404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m279 : {v : ℕ // v = baseMask 3 27 8 0x8afdcad3654783} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m282 : {v : ℕ // v = baseMask 3 30 8 0x90d982a3c30300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m284 : {v : ℕ // v = baseMask 3 32 16 0xa13253e74d172c4c890142028202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m287 : {v : ℕ // v = baseMask 3 35 16 0x9f263c17aed7ab4a7ce972644281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m288 : {v : ℕ // v = baseMask 3 36 8 0x84f1b2a3048600} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m290 : {v : ℕ // v = baseMask 3 38 16 0x951a03a70c972c4070b101c20202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m291 : {v : ℕ // v = baseMask 3 39 8 0xa3159ad4e6c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m294 : {v : ℕ // v = baseMask 3 42 8 0x9d221364878c0c} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m296 : {v : ℕ // v = baseMask 3 44 16 0xa5323447ce9c2c5088e1a2840702} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m299 : {v : ℕ // v = baseMask 3 47 16 0xa71e1bd6ed57ab5274c931a2c281} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m300 : {v : ℕ // v = baseMask 3 48 8 0x9d0982a4860300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m302 : {v : ℕ // v = baseMask 3 50 16 0xa54254688e1a2e509901c3438504} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m303 : {v : ℕ // v = baseMask 3 51 8 0x9715fb3426ca89} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m306 : {v : ℕ // v = baseMask 3 54 8 0x9cf1b304848606} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m308 : {v : ℕ // v = baseMask 3 56 16 0xa54224074d192c5098d162028402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m311 : {v : ℕ // v = baseMask 3 59 16 0x9f363c382d58ab4a8ce992e2c381} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m312 : {v : ℕ // v = baseMask 3 60 8 0x9109e303c60906} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m314 : {v : ℕ // v = baseMask 3 62 16 0xa1323407ce1a324c88e162838508} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m315 : {v : ℕ // v = baseMask 3 63 8 0x96e59ad423c483} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m318 : {v : ℕ // v = baseMask 3 66 8 0x9d21e2a4878900} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m320 : {v : ℕ // v = baseMask 3 68 16 0xa53254480f992e508901a2c50404} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m323 : {v : ℕ // v = baseMask 3 71 16 0x9b261bd76d58af467cc93222c385} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m324 : {v : ℕ // v = baseMask 3 72 8 0x90d982a3c30300} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m326 : {v : ℕ // v = baseMask 3 74 16 0xa13253e74d172c4c890142028202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m327 : {v : ℕ // v = baseMask 3 75 8 0xa32e2b94e84d8f} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m330 : {v : ℕ // v = baseMask 3 78 8 0x84f1b2a3048600} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m332 : {v : ℕ // v = baseMask 3 80 16 0x951a03a70c972c4070b101c20202} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m335 : {v : ℕ // v = baseMask 3 83 16 0xa7364c776dd8ab528cf9d2234381} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

def sel0to17 (j : ℕ) : Cell j :=
  if Nat.ble j 11 then
    if Nat.ble j 4 then
      inCell j _ _ _ _ (by decide) m0
    else
      if Nat.ble j 5 then
        inCell j _ _ _ _ (by decide) m5
      else
        inCell j _ _ _ _ (by decide) m6
  else
    if Nat.ble j 13 then
      inCell j _ _ _ _ (by decide) m12
    else
      if Nat.ble j 16 then
        inCell j _ _ _ _ (by decide) m14
      else
        inCell j _ _ _ _ (by decide) m17

def sel20to38 (j : ℕ) : Cell j :=
  if Nat.ble j 25 then
    if Nat.ble j 20 then
      inCell j _ _ _ _ (by decide) m20
    else
      if Nat.ble j 23 then
        inCell j _ _ _ _ (by decide) m21
      else
        inCell j _ _ _ _ (by decide) m24
  else
    if Nat.ble j 32 then
      inCell j _ _ _ _ (by decide) m26
    else
      if Nat.ble j 37 then
        inCell j _ _ _ _ (by decide) m33
      else
        inCell j _ _ _ _ (by decide) m38

def sel41to56 (j : ℕ) : Cell j :=
  if Nat.ble j 47 then
    if Nat.ble j 41 then
      inCell j _ _ _ _ (by decide) m41
    else
      if Nat.ble j 44 then
        inCell j _ _ _ _ (by decide) m42
      else
        inCell j _ _ _ _ (by decide) m45
  else
    if Nat.ble j 53 then
      inCell j _ _ _ _ (by decide) m48
    else
      if Nat.ble j 55 then
        inCell j _ _ _ _ (by decide) m54
      else
        inCell j _ _ _ _ (by decide) m56

def sel62to80 (j : ℕ) : Cell j :=
  if Nat.ble j 68 then
    if Nat.ble j 65 then
      inCell j _ _ _ _ (by decide) m62
    else
      if Nat.ble j 67 then
        inCell j _ _ _ _ (by decide) m66
      else
        inCell j _ _ _ _ (by decide) m68
  else
    if Nat.ble j 76 then
      inCell j _ _ _ _ (by decide) m69
    else
      if Nat.ble j 79 then
        inCell j _ _ _ _ (by decide) m77
      else
        inCell j _ _ _ _ (by decide) m80

def sel86to95 (j : ℕ) : Cell j :=
  if Nat.ble j 89 then
    if Nat.ble j 86 then
      inCell j _ _ _ _ (by decide) m86
    else
      if Nat.ble j 88 then
        inCell j _ _ _ _ (by decide) m87
      else
        inCell j _ _ _ _ (by decide) m89
  else
    if Nat.ble j 92 then
      inCell j _ _ _ _ (by decide) m90
    else
      if Nat.ble j 94 then
        inCell j _ _ _ _ (by decide) m93
      else
        inCell j _ _ _ _ (by decide) m95

def sel98to107 (j : ℕ) : Cell j :=
  if Nat.ble j 101 then
    if Nat.ble j 98 then
      inCell j _ _ _ _ (by decide) m98
    else
      if Nat.ble j 100 then
        inCell j _ _ _ _ (by decide) m99
      else
        inCell j _ _ _ _ (by decide) m101
  else
    if Nat.ble j 104 then
      inCell j _ _ _ _ (by decide) m102
    else
      if Nat.ble j 106 then
        inCell j _ _ _ _ (by decide) m105
      else
        inCell j _ _ _ _ (by decide) m107

def sel110to119 (j : ℕ) : Cell j :=
  if Nat.ble j 113 then
    if Nat.ble j 110 then
      inCell j _ _ _ _ (by decide) m110
    else
      if Nat.ble j 112 then
        inCell j _ _ _ _ (by decide) m111
      else
        inCell j _ _ _ _ (by decide) m113
  else
    if Nat.ble j 116 then
      inCell j _ _ _ _ (by decide) m114
    else
      if Nat.ble j 118 then
        inCell j _ _ _ _ (by decide) m117
      else
        inCell j _ _ _ _ (by decide) m119

def sel122to131 (j : ℕ) : Cell j :=
  if Nat.ble j 125 then
    if Nat.ble j 122 then
      inCell j _ _ _ _ (by decide) m122
    else
      if Nat.ble j 124 then
        inCell j _ _ _ _ (by decide) m123
      else
        inCell j _ _ _ _ (by decide) m125
  else
    if Nat.ble j 128 then
      inCell j _ _ _ _ (by decide) m126
    else
      if Nat.ble j 130 then
        inCell j _ _ _ _ (by decide) m129
      else
        inCell j _ _ _ _ (by decide) m131

def sel134to143 (j : ℕ) : Cell j :=
  if Nat.ble j 137 then
    if Nat.ble j 134 then
      inCell j _ _ _ _ (by decide) m134
    else
      if Nat.ble j 136 then
        inCell j _ _ _ _ (by decide) m135
      else
        inCell j _ _ _ _ (by decide) m137
  else
    if Nat.ble j 140 then
      inCell j _ _ _ _ (by decide) m138
    else
      if Nat.ble j 142 then
        inCell j _ _ _ _ (by decide) m141
      else
        inCell j _ _ _ _ (by decide) m143

def sel146to155 (j : ℕ) : Cell j :=
  if Nat.ble j 149 then
    if Nat.ble j 146 then
      inCell j _ _ _ _ (by decide) m146
    else
      if Nat.ble j 148 then
        inCell j _ _ _ _ (by decide) m147
      else
        inCell j _ _ _ _ (by decide) m149
  else
    if Nat.ble j 152 then
      inCell j _ _ _ _ (by decide) m150
    else
      if Nat.ble j 154 then
        inCell j _ _ _ _ (by decide) m153
      else
        inCell j _ _ _ _ (by decide) m155

def sel158to167 (j : ℕ) : Cell j :=
  if Nat.ble j 161 then
    if Nat.ble j 158 then
      inCell j _ _ _ _ (by decide) m158
    else
      if Nat.ble j 160 then
        inCell j _ _ _ _ (by decide) m159
      else
        inCell j _ _ _ _ (by decide) m161
  else
    if Nat.ble j 164 then
      inCell j _ _ _ _ (by decide) m162
    else
      if Nat.ble j 166 then
        inCell j _ _ _ _ (by decide) m165
      else
        inCell j _ _ _ _ (by decide) m167

def sel169to179 (j : ℕ) : Cell j :=
  if Nat.ble j 174 then
    if Nat.ble j 171 then
      inCell j _ _ _ _ (by decide) m169
    else
      if Nat.ble j 172 then
        inCell j _ _ _ _ (by decide) m172
      else
        inCell j _ _ _ _ (by decide) m173
  else
    if Nat.ble j 175 then
      inCell j _ _ _ _ (by decide) m175
    else
      if Nat.ble j 178 then
        inCell j _ _ _ _ (by decide) m176
      else
        inCell j _ _ _ _ (by decide) m179

def sel181to191 (j : ℕ) : Cell j :=
  if Nat.ble j 186 then
    if Nat.ble j 183 then
      inCell j _ _ _ _ (by decide) m181
    else
      if Nat.ble j 184 then
        inCell j _ _ _ _ (by decide) m184
      else
        inCell j _ _ _ _ (by decide) m185
  else
    if Nat.ble j 187 then
      inCell j _ _ _ _ (by decide) m187
    else
      if Nat.ble j 190 then
        inCell j _ _ _ _ (by decide) m188
      else
        inCell j _ _ _ _ (by decide) m191

def sel193to203 (j : ℕ) : Cell j :=
  if Nat.ble j 198 then
    if Nat.ble j 195 then
      inCell j _ _ _ _ (by decide) m193
    else
      if Nat.ble j 196 then
        inCell j _ _ _ _ (by decide) m196
      else
        inCell j _ _ _ _ (by decide) m197
  else
    if Nat.ble j 199 then
      inCell j _ _ _ _ (by decide) m199
    else
      if Nat.ble j 202 then
        inCell j _ _ _ _ (by decide) m200
      else
        inCell j _ _ _ _ (by decide) m203

def sel205to215 (j : ℕ) : Cell j :=
  if Nat.ble j 210 then
    if Nat.ble j 207 then
      inCell j _ _ _ _ (by decide) m205
    else
      if Nat.ble j 208 then
        inCell j _ _ _ _ (by decide) m208
      else
        inCell j _ _ _ _ (by decide) m209
  else
    if Nat.ble j 211 then
      inCell j _ _ _ _ (by decide) m211
    else
      if Nat.ble j 214 then
        inCell j _ _ _ _ (by decide) m212
      else
        inCell j _ _ _ _ (by decide) m215

def sel217to227 (j : ℕ) : Cell j :=
  if Nat.ble j 222 then
    if Nat.ble j 219 then
      inCell j _ _ _ _ (by decide) m217
    else
      if Nat.ble j 220 then
        inCell j _ _ _ _ (by decide) m220
      else
        inCell j _ _ _ _ (by decide) m221
  else
    if Nat.ble j 223 then
      inCell j _ _ _ _ (by decide) m223
    else
      if Nat.ble j 226 then
        inCell j _ _ _ _ (by decide) m224
      else
        inCell j _ _ _ _ (by decide) m227

def sel229to239 (j : ℕ) : Cell j :=
  if Nat.ble j 234 then
    if Nat.ble j 231 then
      inCell j _ _ _ _ (by decide) m229
    else
      if Nat.ble j 232 then
        inCell j _ _ _ _ (by decide) m232
      else
        inCell j _ _ _ _ (by decide) m233
  else
    if Nat.ble j 235 then
      inCell j _ _ _ _ (by decide) m235
    else
      if Nat.ble j 238 then
        inCell j _ _ _ _ (by decide) m236
      else
        inCell j _ _ _ _ (by decide) m239

def sel241to251 (j : ℕ) : Cell j :=
  if Nat.ble j 246 then
    if Nat.ble j 243 then
      inCell j _ _ _ _ (by decide) m241
    else
      if Nat.ble j 244 then
        inCell j _ _ _ _ (by decide) m244
      else
        inCell j _ _ _ _ (by decide) m245
  else
    if Nat.ble j 247 then
      inCell j _ _ _ _ (by decide) m247
    else
      if Nat.ble j 250 then
        inCell j _ _ _ _ (by decide) m248
      else
        inCell j _ _ _ _ (by decide) m251

def sel252to263 (j : ℕ) : Cell j :=
  if Nat.ble j 257 then
    if Nat.ble j 253 then
      inCell j _ _ _ _ (by decide) m252
    else
      if Nat.ble j 254 then
        inCell j _ _ _ _ (by decide) m254
      else
        inCell j _ _ _ _ (by decide) m255
  else
    if Nat.ble j 259 then
      inCell j _ _ _ _ (by decide) m258
    else
      if Nat.ble j 262 then
        inCell j _ _ _ _ (by decide) m260
      else
        inCell j _ _ _ _ (by decide) m263

def sel264to275 (j : ℕ) : Cell j :=
  if Nat.ble j 269 then
    if Nat.ble j 265 then
      inCell j _ _ _ _ (by decide) m264
    else
      if Nat.ble j 266 then
        inCell j _ _ _ _ (by decide) m266
      else
        inCell j _ _ _ _ (by decide) m267
  else
    if Nat.ble j 271 then
      inCell j _ _ _ _ (by decide) m270
    else
      if Nat.ble j 274 then
        inCell j _ _ _ _ (by decide) m272
      else
        inCell j _ _ _ _ (by decide) m275

def sel276to287 (j : ℕ) : Cell j :=
  if Nat.ble j 281 then
    if Nat.ble j 277 then
      inCell j _ _ _ _ (by decide) m276
    else
      if Nat.ble j 278 then
        inCell j _ _ _ _ (by decide) m278
      else
        inCell j _ _ _ _ (by decide) m279
  else
    if Nat.ble j 283 then
      inCell j _ _ _ _ (by decide) m282
    else
      if Nat.ble j 286 then
        inCell j _ _ _ _ (by decide) m284
      else
        inCell j _ _ _ _ (by decide) m287

def sel288to299 (j : ℕ) : Cell j :=
  if Nat.ble j 293 then
    if Nat.ble j 289 then
      inCell j _ _ _ _ (by decide) m288
    else
      if Nat.ble j 290 then
        inCell j _ _ _ _ (by decide) m290
      else
        inCell j _ _ _ _ (by decide) m291
  else
    if Nat.ble j 295 then
      inCell j _ _ _ _ (by decide) m294
    else
      if Nat.ble j 298 then
        inCell j _ _ _ _ (by decide) m296
      else
        inCell j _ _ _ _ (by decide) m299

def sel300to311 (j : ℕ) : Cell j :=
  if Nat.ble j 305 then
    if Nat.ble j 301 then
      inCell j _ _ _ _ (by decide) m300
    else
      if Nat.ble j 302 then
        inCell j _ _ _ _ (by decide) m302
      else
        inCell j _ _ _ _ (by decide) m303
  else
    if Nat.ble j 307 then
      inCell j _ _ _ _ (by decide) m306
    else
      if Nat.ble j 310 then
        inCell j _ _ _ _ (by decide) m308
      else
        inCell j _ _ _ _ (by decide) m311

def sel312to323 (j : ℕ) : Cell j :=
  if Nat.ble j 317 then
    if Nat.ble j 313 then
      inCell j _ _ _ _ (by decide) m312
    else
      if Nat.ble j 314 then
        inCell j _ _ _ _ (by decide) m314
      else
        inCell j _ _ _ _ (by decide) m315
  else
    if Nat.ble j 319 then
      inCell j _ _ _ _ (by decide) m318
    else
      if Nat.ble j 322 then
        inCell j _ _ _ _ (by decide) m320
      else
        inCell j _ _ _ _ (by decide) m323

def sel324to335 (j : ℕ) : Cell j :=
  if Nat.ble j 329 then
    if Nat.ble j 325 then
      inCell j _ _ _ _ (by decide) m324
    else
      if Nat.ble j 326 then
        inCell j _ _ _ _ (by decide) m326
      else
        inCell j _ _ _ _ (by decide) m327
  else
    if Nat.ble j 331 then
      inCell j _ _ _ _ (by decide) m330
    else
      if Nat.ble j 334 then
        inCell j _ _ _ _ (by decide) m332
      else
        inCell j _ _ _ _ (by decide) m335

def sel0to98 (j : ℕ) : Cell j :=
  if Nat.ble j 61 then
    if Nat.ble j 19 then
      sel0to17 j
    else
      if Nat.ble j 40 then
        sel20to38 j
      else
        sel41to56 j
  else
    if Nat.ble j 85 then
      sel62to80 j
    else
      if Nat.ble j 97 then
        sel86to95 j
      else
        sel98to107 j

def sel110to169 (j : ℕ) : Cell j :=
  if Nat.ble j 145 then
    if Nat.ble j 121 then
      sel110to119 j
    else
      if Nat.ble j 133 then
        sel122to131 j
      else
        sel134to143 j
  else
    if Nat.ble j 157 then
      sel146to155 j
    else
      if Nat.ble j 168 then
        sel158to167 j
      else
        sel169to179 j

def sel181to241 (j : ℕ) : Cell j :=
  if Nat.ble j 216 then
    if Nat.ble j 192 then
      sel181to191 j
    else
      if Nat.ble j 204 then
        sel193to203 j
      else
        sel205to215 j
  else
    if Nat.ble j 228 then
      sel217to227 j
    else
      if Nat.ble j 240 then
        sel229to239 j
      else
        sel241to251 j

def sel252to312 (j : ℕ) : Cell j :=
  if Nat.ble j 287 then
    if Nat.ble j 263 then
      sel252to263 j
    else
      if Nat.ble j 275 then
        sel264to275 j
      else
        sel276to287 j
  else
    if Nat.ble j 299 then
      sel288to299 j
    else
      if Nat.ble j 311 then
        sel300to311 j
      else
        sel312to323 j

def sel324to324last (j : ℕ) : Cell j :=
  sel324to335 j

def selectCell (j : ℕ) : Cell j :=
  if Nat.ble j 180 then
    if Nat.ble j 109 then
      sel0to98 j
    else
      sel110to169 j
  else
    if Nat.ble j 251 then
      sel181to241 j
    else
      if Nat.ble j 323 then
        sel252to312 j
      else
        sel324to324last j

def fetch (d s : ℕ) : ℕ := (selectCell (Nat.add (Nat.mul 84 d) s)).val

lemma fetch_spec (d s : ℕ) (hs : s < 84) : Mask d s (fetch d s) :=
  (selectCell (84*d+s)).property d s hs rfl

end FourSquare43

/-! ## Shifting a cell across a finite arithmetic progression -/

namespace FourSquare43

def covered (lo hi a : ℕ) :=
  ∀ i, lo+84*i ≤ hi → a.testBit i → good (lo+84*i)

lemma union_ok {lo hi a b : ℕ} (ha : covered lo hi a) (hb : covered lo hi b) :
    covered lo hi (Nat.lor a b) := by
  intro i hi h
  rw [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha i hi) (hb i hi)

lemma empty_ok (lo hi : ℕ) : covered lo hi 0 := by
  intro i _ h; simp at h

def tile (lo hi T w : ℕ) : ℕ :=
  let k := Nat.sub T w
  let k2 := Nat.mul k k
  let w2 := Nat.mul 2 (Nat.mul w w)
  let b := Nat.add w2 (Nat.div k2 21)
  if Nat.ble w T && Nat.ble b lo &&
     Nat.ble (Nat.mul 20 (Nat.sub hi w2)) k2 && Nat.beq (Nat.mod k 3) 0 then
    let u := Nat.sub lo b
    let r := Nat.mod k 21
    let d := Nat.div (if Nat.ble r 10 then r else Nat.sub 21 r) 3
    Nat.shiftRight (fetch d (Nat.mod u 84)) (Nat.div u 84)
  else 0

lemma tile_ok (lo hi t w : ℕ) : covered lo hi (tile lo hi (Nat.mul t t) w) := by
  unfold tile
  dsimp only
  split
  next h =>
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    let k := t*t-w
    let b := 2*(w*w)+k*k/21
    have hw : w ≤ t*t := h.1.1.1
    have hb : b ≤ lo := h.1.1.2
    have hq : 20*(hi-2*(w*w)) ≤ k*k := h.1.2
    have hk : k%3=0 := h.2
    let u := lo-b
    let r := k%21
    let d := (if Nat.ble r 10 then r else 21-r)/3
    intro i hi' hiBit
    change (fetch d (u%84) >>> (u/84)).testBit i = true at hiBit
    rw [Nat.testBit_shiftRight] at hiBit
    have hm := fetch_spec d (u%84) (by omega) _ hiBit
    refine two_from_mark (lo+84*i) t w k d _ (by dsimp [k]; omega) ?_ ?_ ?_ hm
    · rw [mul_assoc 2]
      dsimp [u,b]
      dsimp [b] at hb
      omega
    · rw [mul_assoc 2]
      omega
    · dsimp [d,r]
      split <;> simp only [Nat.ble_eq] at * <;> omega
  exact empty_ok _ _

def full (t v : ℕ) : Bool := Nat.beq (Nat.land t v) t

def ones (len : ℕ) := Nat.sub (Nat.shiftLeft 1 len) 1

lemma full_ok {lo hi v n : ℕ} (hv : covered lo hi v) (hc : full (ones n) v)
    (i : ℕ) (hi₁ : i < n) (hi₂ : lo+84*i ≤ hi) : good (lo+84*i) := by
  have ht : (ones n).testBit i := by
    change ((1 <<< n)-1:ℕ).testBit i = true
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi₁
  unfold full at hc
  rw [Nat.beq_eq, Nat.land_eq] at hc
  have h := congrArg (fun q : ℕ => q.testBit i) hc
  simp only [Nat.testBit_and,ht,Bool.true_and] at h
  exact hv i hi₂ h

end FourSquare43

/-! ## Sweeping w near the roots of 43w² − 2t²w + t⁴ = 21n -/

namespace FourSquare43

-- Search choices only affect whether the finite certificate succeeds.
-- Every positive contribution to a bitmap is justified by tile_ok.
def near (hi T w : ℕ) : Bool :=
  let k := Nat.sub T w
  let k2 := Nat.mul k k
  let w2 := Nat.mul 2 (Nat.mul w w)
  Nat.ble hi (Nat.add 36000000 (Nat.add w2 (Nat.div k2 21))) &&
    Nat.ble (Nat.mul 20 (Nat.sub hi w2)) k2

def optional (lo hi T w : ℕ) (yes : Bool) : ℕ := if yes then tile lo hi T w else 0

lemma optional_ok (lo hi t w : ℕ) (yes : Bool) :
    covered lo hi (optional lo hi (Nat.mul t t) w yes) := by
  unfold optional
  split
  · exact tile_ok _ _ _ _
  exact empty_ok _ _

def sweep (lo hi T target mid : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,v => v
  | j+1,l,r,v =>
    if full target v then v else
    let left := Nat.ble l mid && near hi T l
    let right := Nat.blt mid r && near hi T r
    if left || right then
      let a := Nat.lor (optional lo hi T l left) (optional lo hi T r right)
      sweep lo hi T target mid j (Nat.add l 6) (Nat.sub r 6) (Nat.lor a v)
    else v

lemma sweep_ok (lo hi t target mid j l r v : ℕ) (h : covered lo hi v) :
    covered lo hi (sweep lo hi (Nat.mul t t) target mid j l r v) := by
  induction j generalizing l r v with
  | zero => exact h
  | succ j ih =>
    rw [sweep]
    split
    · exact h
    dsimp only
    split
    · exact ih _ _ _ (union_ok (union_ok (optional_ok _ _ _ _ _) (optional_ok _ _ _ _ _)) h)
    exact h

def guess (a : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let y := Nat.div (Nat.add x (Nat.div a x)) 2
    if Nat.ble x y then x else guess a k y

def upper (lo : ℕ) : ℕ :=
  guess (guess (Nat.div (Nat.mul 43 lo) 2) 32 50000000) 24 8192

def segment (lo hi T target v : ℕ) : ℕ :=
  let d := guess (Nat.sub (Nat.mul 903 lo) (Nat.mul 42 (Nat.mul T T))) 32 50000000
  let e := Nat.ble (Nat.mod (Nat.add lo 1) 4) 1
  let b := if Nat.beq (Nat.mod T 3) 0 then (if e then 3 else 0) else (if e then 1 else 4)
  let mid := Nat.div T 43
  let z := Nat.div (Nat.add T d) 43
  let a := Nat.sub (Nat.div (Nat.sub T d) 43) 1
  let r := Nat.sub z (Nat.mod (Nat.sub (Nat.add z 6) b) 6)
  let l := Nat.add a (Nat.mod (Nat.sub (Nat.add b 6) (Nat.mod a 6)) 6)
  sweep lo hi T target mid 201 l r v

lemma segment_ok (lo hi t target v : ℕ) (h : covered lo hi v) :
    covered lo hi (segment lo hi (Nat.mul t t) target v) :=
  sweep_ok _ _ t _ _ _ _ _ _ h

def scan (lo hi target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,v => v
  | j+1,t,v =>
    if full target v then v else
    let yes := (Nat.beq (Nat.mod t 3) 0) == !(Nat.beq (Nat.mod lo 3) 1)
    let a := if yes then segment lo hi (Nat.mul t t) target v else v
    scan lo hi target j (Nat.sub t 2) a

lemma scan_ok (lo hi target j t v : ℕ) (h : covered lo hi v) :
    covered lo hi (scan lo hi target j t v) := by
  induction j generalizing t v with
  | zero => exact h
  | succ j ih =>
    rw [scan]
    split
    · exact h
    apply ih
    split
    · exact segment_ok _ _ _ _ _ h
    exact h

def block (lo len : ℕ) : Bool :=
  let hi := Nat.add lo (Nat.mul 84 (Nat.sub len 1))
  let top := upper lo
  let t := if Nat.beq (Nat.mod top 2) (Nat.mod (Nat.div lo 2) 2) then top else Nat.sub top 1
  let target := ones len
  full target (scan lo hi target 46 t 0)

lemma block_ok {lo len : ℕ} (h : block lo len) {i : ℕ} (hi : i < len) :
    good (lo + 84*i) := by
  let u := lo + 84*(len-1)
  let top := upper lo
  let t := if Nat.beq (Nat.mod top 2) (Nat.mod (Nat.div lo 2) 2) then top else Nat.sub top 1
  exact full_ok (scan_ok lo u (ones len) 46 t 0 (empty_ok _ _)) h i hi (by dsimp [u]; omega)

end FourSquare43

/-! ## A second reflection, for k congruent to ±7 modulo 21 -/

namespace FourSquare43

def marked7 (i : ℕ) : Prop := ∃ u v : ℤ, 0 < v ∧
    2*(i:ℤ) = 1 + 7*v*v + 3*u*u - 2*u

lemma two_from_mark7 (n t w k i : ℕ)
    (hk : w + k = t*t) (hn : 2*w*w + k*k/21 + i = n)
    (hs : 20*(n-2*w*w) ≤ k*k)
    (hd : k%21 = 7 ∨ k%21 = 14)
    (h : marked7 i) : good n := by
  obtain ⟨u,v,hv,huv⟩ := h
  have hpar (z : ℤ) : z*z%2 = z%2 := by
    rw [Int.mul_emod]
    have : z%2=0 ∨ z%2=1 := by omega
    rcases this with h|h <;> simp [h]
  have h1 := hpar u
  have h2 := hpar v
  have hp0 : 3*(u*u) + 7*(v*v) = 2*((i:ℤ)+u)-1 := by linarith only [huv]
  have hp : 2 ∣ u-v-1 := by omega
  obtain ⟨j,hj⟩ := hp
  have hk' : (w:ℤ)+k = (t:ℤ)^2 := by rw [pow_two]; exact_mod_cast hk
  have hn' : 2*(w:ℤ)^2 + ((k*k/21:ℕ):ℤ) + i = n := by
    rw [pow_two, ← mul_assoc]; exact_mod_cast hn
  have hs' : 20*((n:ℤ)-2*(w:ℤ)^2) ≤ ((t:ℤ)^2-w)^2 := by
    rw [show (t:ℤ)^2-w = k by omega, pow_two,pow_two]
    zify [show 2*w*w ≤ n by omega] at hs
    linarith
  have hw : (w:ℤ) ≤ (t:ℤ)^2 := by omega
  rw [show (((k*k/21:ℕ):ℤ)) = (k:ℤ)*k/21 by norm_cast] at hn'
  rw [show u=v+1+2*j by omega] at huv
  rcases hd with hd|hd
  · obtain ⟨b,hb⟩ : (21:ℤ) ∣ (k:ℤ)-7 := by omega
    have hb' : (k:ℤ)=7+21*b := by omega
    have hmod : (k:ℤ)*k/21 = 2+14*b+21*b*b := by
      rw [hb',show (7+21*b)*(7+21*b)=49+21*(14*b+21*b*b) by ring]
      omega
    rw [hmod] at hn'
    apply reflect_four n t w
      (1+2*v+2*j+b) (1-v+j+2*b) (1-j+4*b)
      (1+2*j+b) (1+2*v+j+2*b) (1-v-j+4*b) hw hs'
    · omega
    · omega
    · linarith only [huv,hn']
    · linarith only [huv,hn']
    · omega
  obtain ⟨b,hb⟩ : (21:ℤ) ∣ (k:ℤ)+7 := by omega
  have hb' : (k:ℤ)= -7+21*b := by omega
  have hmod : (k:ℤ)*k/21 = 2-14*b+21*b*b := by
    rw [hb',show (-7+21*b)*(-7+21*b)=49+21*(-(14*b)+21*b*b) by ring]
    omega
  rw [hmod] at hn'
  apply reflect_four n t w
    (-1-2*v-2*j+b) (-1+v-j+2*b) (-1+j+4*b)
    (-1-2*j+b) (-1-2*v-j+2*b) (-1+v+j+4*b) hw hs'
  · omega
  · omega
  · linarith only [huv,hn']
  · linarith only [huv,hn']
  · omega

end FourSquare43

namespace FourSquare43.Q7

def SqCert (c mask : ℕ) : Prop :=
  ∀ j, mask.testBit j → ∃ v : ℕ, 0 < v ∧ v*v = 24*j+c

lemma sq_add {c a b : ℕ} (ha : SqCert c a) (hb : SqCert c b) : SqCert c (a ||| b) := by
  intro j h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha j) (hb j)

lemma sq_none (c : ℕ) : SqCert c 0 := by
  intro j h
  simp at h

def sqB (v b : ℕ) : ℕ → ℕ
  | 0 => (1:ℕ) <<< ((v+12*b)*(v+12*b)/24)
  | i+1 => sqB v b i ||| sqB v (b+(1 <<< i)) i

lemma sqB_spec {v c : ℕ} (hv : 0 < v) (hc : v*v%24=c) (b i : ℕ) : SqCert c (sqB v b i) := by
  induction i generalizing b with
  | zero =>
    intro j h
    rw [sqB,Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    refine ⟨v+12*b,by omega,?_⟩
    have he : (v+12*b)*(v+12*b)=v*v+24*(v*b+6*b*b) := by ring
    omega
  | succ i ih =>
    rw [sqB]
    exact sq_add (ih b) (ih _)

def sq0 := sqB 12 0 8 ||| sqB 12 256 4
def val0 : {n : ℕ // n = sq0} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val0_spec : SqCert 0 val0.val := by
  rw [val0.property]
  unfold sq0
  exact (sq_add (sqB_spec (v:=12) (c:=0) (by decide) (by decide) 0 8) (sqB_spec (v:=12) (c:=0) (by decide) (by decide) 256 4))

def sq1 := sqB 1 0 8 ||| sqB 1 256 4 ||| sqB 5 0 8 ||| sqB 5 256 4 ||| sqB 7 0 8 ||| sqB 7 256 4 ||| sqB 11 0 8 ||| sqB 11 256 4
def val1 : {n : ℕ // n = sq1} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val1_spec : SqCert 1 val1.val := by
  rw [val1.property]
  unfold sq1
  exact (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sq_add (sqB_spec (v:=1) (c:=1) (by decide) (by decide) 0 8) (sqB_spec (v:=1) (c:=1) (by decide) (by decide) 256 4)) (sqB_spec (v:=5) (c:=1) (by decide) (by decide) 0 8)) (sqB_spec (v:=5) (c:=1) (by decide) (by decide) 256 4)) (sqB_spec (v:=7) (c:=1) (by decide) (by decide) 0 8)) (sqB_spec (v:=7) (c:=1) (by decide) (by decide) 256 4)) (sqB_spec (v:=11) (c:=1) (by decide) (by decide) 0 8)) (sqB_spec (v:=11) (c:=1) (by decide) (by decide) 256 4))

def sq4 := sqB 2 0 8 ||| sqB 2 256 4 ||| sqB 10 0 8 ||| sqB 10 256 4
def val4 : {n : ℕ // n = sq4} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val4_spec : SqCert 4 val4.val := by
  rw [val4.property]
  unfold sq4
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=2) (c:=4) (by decide) (by decide) 0 8) (sqB_spec (v:=2) (c:=4) (by decide) (by decide) 256 4)) (sqB_spec (v:=10) (c:=4) (by decide) (by decide) 0 8)) (sqB_spec (v:=10) (c:=4) (by decide) (by decide) 256 4))

def sq9 := sqB 3 0 8 ||| sqB 3 256 4 ||| sqB 9 0 8 ||| sqB 9 256 4
def val9 : {n : ℕ // n = sq9} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val9_spec : SqCert 9 val9.val := by
  rw [val9.property]
  unfold sq9
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=3) (c:=9) (by decide) (by decide) 0 8) (sqB_spec (v:=3) (c:=9) (by decide) (by decide) 256 4)) (sqB_spec (v:=9) (c:=9) (by decide) (by decide) 0 8)) (sqB_spec (v:=9) (c:=9) (by decide) (by decide) 256 4))

def sq12 := sqB 6 0 8 ||| sqB 6 256 4
def val12 : {n : ℕ // n = sq12} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val12_spec : SqCert 12 val12.val := by
  rw [val12.property]
  unfold sq12
  exact (sq_add (sqB_spec (v:=6) (c:=12) (by decide) (by decide) 0 8) (sqB_spec (v:=6) (c:=12) (by decide) (by decide) 256 4))

def sq16 := sqB 4 0 8 ||| sqB 4 256 4 ||| sqB 8 0 8 ||| sqB 8 256 4
def val16 : {n : ℕ // n = sq16} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma val16_spec : SqCert 16 val16.val := by
  rw [val16.property]
  unfold sq16
  exact (sq_add (sq_add (sq_add (sqB_spec (v:=4) (c:=16) (by decide) (by decide) 0 8) (sqB_spec (v:=4) (c:=16) (by decide) (by decide) 256 4)) (sqB_spec (v:=8) (c:=16) (by decide) (by decide) 0 8)) (sqB_spec (v:=8) (c:=16) (by decide) (by decide) 256 4))

def bits (c : ℕ) : ℕ :=
  if c = 0 then val0.val else
  if c = 1 then val1.val else
  if c = 4 then val4.val else
  if c = 9 then val9.val else
  if c = 12 then val12.val else
  if c = 16 then val16.val else
  0
lemma ite_cert {c d a b : ℕ} (ha : SqCert d a) (hb : SqCert c b) :
    SqCert c (if c=d then a else b) := by
  split
  · subst c; exact ha
  exact hb

lemma bits_spec (c : ℕ) : SqCert c (bits c) :=
  (ite_cert val0_spec (ite_cert val1_spec (ite_cert val4_spec (ite_cert val9_spec (ite_cert val12_spec (ite_cert val16_spec (sq_none c)))))))
def Mask (s x : ℕ) : Prop := ∀ i, x.testBit i → marked7 (84*i+s)

lemma mask_add {s a b : ℕ} (ha : Mask s a) (hb : Mask s b) :
    Mask s (a ||| b) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

lemma mask_none (s : ℕ) : Mask s 0 := by
  intro i h
  simp at h

def shiftSq (n s c : ℕ) : ℕ :=
  if (n + 7*c)%168 = 2*s then (bits c) <<< ((n+7*c)/168) else 0


lemma shiftSq_spec {n : ℕ} {u : ℤ} (hn :
    (n:ℤ) = 1+3*u*u-2*u) (s c : ℕ) :
    Mask s (shiftSq n s c) := by
  unfold shiftSq
  split
  next h =>
    intro i hi
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨v,hv,he⟩ := bits_spec c _ hi.2
    refine ⟨u,v,by omega,?_⟩
    have hx : 2*(84*i+s) = n+7*(v*v) := by omega
    zify at hx
    push_cast
    linarith only [hx,hn]
  exact mask_none _

def band (s tag : ℕ) : ℕ :=
  let i := (tag+1)/2
  let z := 1+3*i*i
  let n := if tag%2 = 0 then z-2*i else z+2*i
  let c := ((2*s+168 - n%168)%168)/7
  shiftSq n s c

lemma band_spec (s tag : ℕ) : Mask s (band s tag) := by
  unfold band
  dsimp only
  split
  · apply shiftSq_spec (u:=((tag+1)/2:ℕ))
    have h (i : ℕ) : 2*i ≤ 1+3*i*i := by cases i <;> nlinarith
    zify [h ((tag+1)/2)]
  · apply shiftSq_spec (u:= -(((tag+1)/2:ℕ):ℤ))
    push_cast
    ring

def subMask (s u b : ℕ) : ℕ → ℕ
  | 0 => band s (if b%2=0 then 2*(u+42*b) else 2*(42*(b+1)-u)-1)
  | i+1 => subMask s u b i ||| subMask s u (b+(1 <<< i)) i

lemma subMask_spec (s u b i : ℕ) : Mask s (subMask s u b i) := by
  induction i generalizing b with
  | zero => rw [subMask]; exact band_spec _ _
  | succ i ih => rw [subMask]; exact mask_add (ih b) (ih _)

def baseMask (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => subMask s (k%128) 0 7 ||| baseMask s n (k >>> 7)

lemma baseMask_spec (s n k : ℕ) : Mask s (baseMask s n k) := by
  induction n generalizing k with
  | zero => rw [baseMask]; exact mask_none _
  | succ n ih =>
    rw [baseMask]
    exact mask_add (subMask_spec _ _ _ _) (ih _)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m4 : {v : ℕ // v = baseMask 4 8 0x8d09a2a3860500} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m4_spec : Mask 4 m4.val := by
  rw [m4.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m8 : {v : ℕ // v = baseMask 8 8 0x9d2192c4878402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m8_spec : Mask 8 m8.val := by
  rw [m8.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m24 : {v : ℕ // v = baseMask 24 8 0x9929f2e4480a04} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m24_spec : Mask 24 m24.val := by
  rw [m24.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m32 : {v : ℕ // v = baseMask 32 8 0xa109c2a4c60700} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m32_spec : Mask 32 m32.val := by
  rw [m32.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m36 : {v : ℕ // v = baseMask 36 8 0x80e992c2c40402} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m36_spec : Mask 36 m36.val := by
  rw [m36.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m52 : {v : ℕ // v = baseMask 52 8 0x98f182e4448304} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m52_spec : Mask 52 m52.val := by
  rw [m52.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m60 : {v : ℕ // v = baseMask 60 8 0xa119c344c7070a} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m60_spec : Mask 60 m60.val := by
  rw [m60.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m64 : {v : ℕ // v = baseMask 64 8 0x9d2203a4878b10} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m64_spec : Mask 64 m64.val := by
  rw [m64.property]
  exact baseMask_spec _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
def m80 : {v : ℕ // v = baseMask 80 8 0x94f9e304050906} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; whnf

lemma m80_spec : Mask 80 m80.val := by
  rw [m80.property]
  exact baseMask_spec _ _ _

def fetch (s : ℕ) : ℕ :=
  if s = 4 then m4.val else
  if s = 8 then m8.val else
  if s = 24 then m24.val else
  if s = 32 then m32.val else
  if s = 36 then m36.val else
  if s = 52 then m52.val else
  if s = 60 then m60.val else
  if s = 64 then m64.val else
  if s = 80 then m80.val else
  0

lemma ite_mask {s d a b : ℕ} (ha : Mask d a) (hb : Mask s b) :
    Mask s (if s=d then a else b) := by
  split
  · subst s; exact ha
  exact hb

lemma fetch_spec (s : ℕ) : Mask s (fetch s) :=
  (ite_mask m4_spec (ite_mask m8_spec (ite_mask m24_spec (ite_mask m32_spec (ite_mask m36_spec (ite_mask m52_spec (ite_mask m60_spec (ite_mask m64_spec (ite_mask m80_spec (mask_none s))))))))))

end FourSquare43.Q7

namespace FourSquare43.Q7

def tile (lo hi T w : ℕ) : ℕ :=
  let k := Nat.sub T w
  let k2 := Nat.mul k k
  let w2 := Nat.mul 2 (Nat.mul w w)
  let b := Nat.add w2 (Nat.div k2 21)
  if Nat.ble w T && Nat.ble b lo &&
     Nat.ble (Nat.mul 20 (Nat.sub hi w2)) k2 && (Nat.beq (Nat.mod k 21) 7 || Nat.beq (Nat.mod k 21) 14) then
    let u := Nat.sub lo b
    Nat.shiftRight (fetch (Nat.mod u 84)) (Nat.div u 84)
  else 0

lemma tile_ok (lo hi t w : ℕ) : covered lo hi (tile lo hi (Nat.mul t t) w) := by
  unfold tile
  dsimp only
  split
  next h =>
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Bool.or_eq_true] at h
    let k := t*t-w
    let b := 2*(w*w)+k*k/21
    have hw : w ≤ t*t := h.1.1.1
    have hb : b ≤ lo := h.1.1.2
    have hq : 20*(hi-2*(w*w)) ≤ k*k := h.1.2
    have hk : k%21=7 ∨ k%21=14 := h.2
    let u := lo-b
    intro i hi' hiBit
    change (fetch (u%84) >>> (u/84)).testBit i = true at hiBit
    rw [Nat.testBit_shiftRight] at hiBit
    have hm := fetch_spec (u%84) _ hiBit
    refine two_from_mark7 (lo+84*i) t w k _ (by dsimp [k]; omega) ?_ ?_ hk hm
    · rw [mul_assoc 2]
      dsimp [u,b]
      dsimp [b] at hb
      omega
    · rw [mul_assoc 2]
      omega
  exact empty_ok _ _

def optional (lo hi T w : ℕ) (yes : Bool) : ℕ := if yes then tile lo hi T w else 0

lemma optional_ok (lo hi t w : ℕ) (yes : Bool) :
    covered lo hi (optional lo hi (Nat.mul t t) w yes) := by
  unfold optional
  split
  · exact tile_ok _ _ _ _
  exact empty_ok _ _

def sweep (lo hi T target mid : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,v => v
  | j+1,l,r,v =>
    if full target v then v else
    let left := Nat.ble l mid && near hi T l
    let right := Nat.blt mid r && near hi T r
    if left || right then
      let a := Nat.lor (optional lo hi T l left) (optional lo hi T r right)
      sweep lo hi T target mid j (Nat.add l 42) (Nat.sub r 42) (Nat.lor a v)
    else v

lemma sweep_ok (lo hi t target mid j l r v : ℕ) (h : covered lo hi v) :
    covered lo hi (sweep lo hi (Nat.mul t t) target mid j l r v) := by
  induction j generalizing l r v with
  | zero => exact h
  | succ j ih =>
    rw [sweep]
    split
    · exact h
    dsimp only
    split
    · exact ih _ _ _ (union_ok (union_ok (optional_ok _ _ _ _ _) (optional_ok _ _ _ _ _)) h)
    exact h


def line (lo hi T target e z a mid v : ℕ) : ℕ :=
  let c := Nat.mod (Nat.sub (Nat.add T 21) e) 21
  let odd := Nat.ble (Nat.mod (Nat.add lo 1) 4) 1
  let b := if Nat.beq (Nat.mod c 2) 1 == odd then c else Nat.add c 21
  let r := Nat.sub z (Nat.mod (Nat.sub (Nat.add z 42) b) 42)
  let l := Nat.add a (Nat.mod (Nat.sub (Nat.add b 42) (Nat.mod a 42)) 42)
  sweep lo hi T target mid 58 l r v

lemma line_ok (lo hi t target e z a mid v : ℕ) (h : covered lo hi v) :
    covered lo hi (line lo hi (Nat.mul t t) target e z a mid v) :=
  sweep_ok _ _ t _ _ _ _ _ _ h

def segment (lo hi T target v : ℕ) : ℕ :=
  let d := guess (Nat.sub (Nat.mul 903 lo) (Nat.mul 42 (Nat.mul T T))) 32 50000000
  let mid := Nat.div T 43
  let z := Nat.div (Nat.add T d) 43
  let a := Nat.sub (Nat.div (Nat.sub T d) 43) 1
  let x := line lo hi T target 7 z a mid v
  line lo hi T target 14 z a mid x

lemma segment_ok (lo hi t target v : ℕ) (h : covered lo hi v) :
    covered lo hi (segment lo hi (Nat.mul t t) target v) :=
  line_ok _ _ t _ _ _ _ _ _ (line_ok _ _ t _ _ _ _ _ _ h)

def scan (lo hi target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,v => v
  | j+1,t,v =>
    if full target v then v else
    let m := Nat.mod (Nat.sub (Nat.add lo 14) (Nat.mul 2 (Nat.mod (Nat.pow t 4) 7))) 7
    let a := if Nat.beq m 3 || Nat.ble 5 m then segment lo hi (Nat.mul t t) target v else v
    scan lo hi target j (Nat.sub t 2) a
lemma scan_ok (lo hi target j t v : ℕ) (h : covered lo hi v) :
    covered lo hi (scan lo hi target j t v) := by
  induction j generalizing t v with
  | zero => exact h
  | succ j ih =>
    rw [scan]
    split
    · exact h
    apply ih
    split
    · exact segment_ok _ _ _ _ _ h
    exact h


def first (lo hi target t : ℕ) : ℕ :=
  if Nat.beq (Nat.mod lo 3) 0 then scan lo hi target 22 t 0 else 0

lemma first_ok (lo hi target t : ℕ) : covered lo hi (first lo hi target t) := by
  unfold first
  split
  · exact scan_ok _ _ _ _ _ _ (empty_ok _ _)
  exact empty_ok _ _

end FourSquare43.Q7

namespace FourSquare43
def fastBlock (lo len : ℕ) : Bool :=
  let hi := Nat.add lo (Nat.mul 84 (Nat.sub len 1))
  let top := upper lo
  let t := if Nat.beq (Nat.mod top 2) (Nat.mod (Nat.div lo 2) 2) then top else Nat.sub top 1
  let target := ones len
  full target (scan lo hi target 46 t (Q7.first lo hi target t))

lemma fastBlock_ok {lo len : ℕ} (h : fastBlock lo len) {i : ℕ} (hi : i < len) :
    good (lo + 84*i) := by
  let u := lo + 84*(len-1)
  let top := upper lo
  let t := if Nat.beq (Nat.mod top 2) (Nat.mod (Nat.div lo 2) 2) then top else Nat.sub top 1
  exact full_ok (scan_ok lo u (ones len) 46 t _ (Q7.first_ok lo u (ones len) t)) h i hi (by dsimp [u]; omega)

end FourSquare43

/-! ## Removing the ranges already covered by two choices of t -/

namespace FourSquare43

def advance (lo len : ℕ) : ℕ :=
  Nat.min len (Nat.min 214285 (Nat.div lo 5376))

def covers : ℕ → ℕ → ℕ → Bool
  | 0,_,cnt => Nat.beq cnt 0
  | j+1,lo,cnt =>
    if Nat.beq cnt 0 then true else
    let len := advance lo cnt
    fastBlock lo len && covers j (Nat.add lo (Nat.mul 84 len)) (Nat.sub cnt len)

lemma covers_ok {j lo cnt : ℕ} (h : covers j lo cnt) (i : ℕ) (hi : i < cnt) :
    good (lo+84*i) := by
  induction j generalizing lo cnt i with
  | zero => rw [covers,Nat.beq_eq] at h; omega
  | succ j ih =>
    rw [covers] at h
    split at h
    · rename_i he; rw [Nat.beq_eq] at he; omega
    dsimp only at h
    rw [Bool.and_eq_true] at h
    by_cases he : i < advance lo cnt
    · exact fastBlock_ok h.1 he
    have hh := ih h.2 (i-advance lo cnt) (by change _ < cnt-advance lo cnt; omega)
    rw [show lo+84*i = Nat.add lo (Nat.mul 84 (advance lo cnt)) + 84*(i-advance lo cnt)
      by change _ = lo+84*advance lo cnt+_; omega]
    exact hh

def simple43 (r t : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 43 r) 168) (Nat.mul 2 (Nat.mod (Nat.pow t 4) 84))

def legal (r t : ℕ) : Bool :=
  let m := simple43 r t
  let z := Nat.mod m 4
  let y := Nat.mod m 7
  (Nat.beq z 0 || Nat.beq z 3) && !(Nat.beq (Nat.mod t 43) 0) &&
    (!(Nat.beq (Nat.mod m 3) 1) || Nat.beq y 0 || Nat.beq y 3 || Nat.ble 5 y)

def nextGood (r : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,t => if legal r t then t else nextGood r j (Nat.add t 1)

lemma nextGood_ok {r j t : ℕ} (h : nextGood r j t ≠ 0) :
    t ≤ nextGood r j t ∧ legal r (nextGood r j t) := by
  induction j generalizing t with
  | zero => exact False.elim (h rfl)
  | succ j ih =>
    rw [nextGood] at h ⊢
    split at h
    · rename_i ht; rw [if_pos ht]; exact ⟨le_rfl,ht⟩
    rename_i ht
    rw [if_neg ht]
    obtain ⟨ha,hb⟩ := ih h
    exact ⟨(Nat.le_succ t).trans ha,hb⟩

def stopAt (r s : ℕ) : ℕ :=
  let a := nextGood r 18 (Nat.add s 1)
  let b := nextGood r 18 (Nat.add a 1)
  let h := Nat.div (Nat.pow (Nat.add s 1) 4) 21
  if Nat.beq a 0 || Nat.beq b 0 then h else Nat.min h (Nat.div (Nat.mul 2 (Nat.pow b 4)) 43)

def windows (r s : ℕ) : Bool :=
  let a := Nat.max 50000001 (Nat.div (Nat.pow s 4) 21)
  let hi := stopAt r s
  if Nat.blt hi a then true else
  let lo := Nat.add a (Nat.mod (Nat.sub (Nat.add r 84) (Nat.mod a 84)) 84)
  covers 256 lo (Nat.div (Nat.sub (Nat.add hi 84) lo) 84)

def alternative (n s : ℕ) : Prop :=
  ∃ a b, s < a ∧ a < b ∧ legal (n%84) a ∧ legal (n%84) b ∧ 2*b^4 ≤ 43*n

lemma window_ok {n s : ℕ} (hl : 50000000 < n)
    (hlo : s^4 ≤ 21*n) (hhi : 21*n < (s+1)^4)
    (h : windows (n%84) s) : good n ∨ alternative n s := by
  let a := max 50000001 (s^4/21)
  let hi := stopAt (n%84) s
  have ha : a ≤ n := by dsimp [a]; omega
  by_cases hn : n ≤ hi
  · left
    let l := a+((n%84+84-a%84)%84)
    have he : l+84*((n-l)/84)=n := by dsimp [l]; omega
    have he' : Nat.blt hi a = false := by
      change Nat.ble (hi+1) a = false
      apply Bool.eq_false_iff.mpr
      intro heq; rw [Nat.ble_eq] at heq; omega
    have hw : covers 256 l ((hi+84-l)/84) := by
      unfold windows at h
      dsimp only at h
      change (if Nat.blt hi a then true else covers 256 l ((hi+84-l)/84)) = true at h
      rwa [he', if_neg (by decide : ¬ false = true)] at h
    exact he ▸ covers_ok hw ((n-l)/84) (by omega)
  right
  let p := nextGood (n%84) 18 (s+1)
  let q := nextGood (n%84) 18 (p+1)
  have hm : n ≤ (s+1)^4/21 := by omega
  change ¬ n ≤ (if Nat.beq p 0 || Nat.beq q 0 then (s+1)^4/21 else
    min ((s+1)^4/21) (2*q^4/43)) at hn
  split at hn
  · exact False.elim (hn hm)
  rename_i hc
  simp only [Bool.or_eq_true, Nat.beq_eq,not_or] at hc
  obtain ⟨hs,hp⟩ := nextGood_ok hc.1
  obtain ⟨hpq,hq⟩ := nextGood_ok hc.2
  exact ⟨p,q,hs,hpq,hp,hq,by omega⟩

end FourSquare43

namespace FourSquare43

def every (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => windows (Nat.div (Nat.add a i) 3101) (Nat.mod (Nat.add a i) 3101) && every a i

def cert (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → windows (i/3101) (i%3101)

theorem cc {a b : ℕ} (h : every a (b-a)) : cert a b := by
  have aux (j : ℕ) (hj : every a j) (i : ℕ) (hi : a ≤ i) (hh : i < j+a) :
      windows (i/3101) (i%3101) := by
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
      rw [every,Bool.and_eq_true] at hj
      rcases lt_or_eq_of_le (show i ≤ a+j by omega) with h|h
      · exact ih hj.2 i hi (by omega)
      rw [h]
      exact hj.1
  intro i ha hb
  exact aux _ h i ha (by omega)

theorem join {a b c : ℕ} (h : cert a b) (g : cert b c) : cert a c := by
  intro i hi hj
  by_cases h' : i < b
  · exact h i hi h'
  exact g i (by omega) hj

end FourSquare43

/-! ## Two representations for large n, conditional on the interval checks -/

namespace FourSquare43

lemma legal_iff (r t : ℕ) : legal r t ↔
    ((simple43 r t%4=0 ∨ simple43 r t%4=3) ∧ t%43≠0) ∧
    (((simple43 r t%3≠1 ∨ simple43 r t%7=0) ∨ simple43 r t%7=3) ∨ 5 ≤ simple43 r t%7) := by
  unfold legal
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Nat.ble_eq,
    Bool.eq_false_iff, ne_eq, Nat.beq_eq]
  rfl

lemma fromLegal {n t : ℕ} (hl : 21*n ≤ t^4) (hu : 2*t^4 ≤ 43*n) (ok : legal (n%84) t) :
    reaches n t := by
  let m := 43*(n:ℤ)-2*(t:ℤ)^4
  have hg : simple43 (n%84) t = 43*(n%84)+168-2*(t^4%84) := rfl
  have hle : 2*(t^4%84) ≤ 43*(n%84)+168 := by omega
  rw [legal_iff] at ok
  have hx : (t:ℤ)^4 = (t^4:ℕ) := by norm_cast
  have hmrem : m%84 = (simple43 (n%84) t : ℤ)%84 := by
    dsimp [m]; rw [hx,hg]; omega
  have h4 : split4 m := by
    unfold split4
    clear * - ok hmrem
    omega
  have h37 : split3 m ∨ split7 m := by
    have he3 : m%3=(simple43 (n%84) t : ℤ)%3 := Int.ModEq.of_dvd (by norm_num : (3:ℤ) ∣84) hmrem
    have he7 : m%7=(simple43 (n%84) t : ℤ)%7 := Int.ModEq.of_dvd (by norm_num : (7:ℤ) ∣84) hmrem
    unfold split3 split7
    rw [he3,he7]
    norm_cast
    clear * - ok
    omega
  have ht : ¬ (43:ℤ) ∣ t := by omega
  have hp : Prime (43:ℤ) := by norm_num
  have hc : ¬ (43:ℤ) ∣ m := by
    intro h
    have hd : (43:ℤ) ∣ 2*(t:ℤ)^4 := by
      rw [show 2*(t:ℤ)^4 = 43*n-m by unfold m; ring]
      exact dvd_sub (dvd_mul_right _ _) h
    exact ht (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left (by norm_num)))
  have hm : 0 < m := by
    have hn : 0 ≤ m := by dsimp [m]; rw [hx]; omega
    exact lt_of_le_of_ne hn (fun he => hc (he ▸ dvd_zero _))
  have hs : IsSquare (m : ZMod 43) := by
    refine ⟨16*(t:ZMod 43)^2,?_⟩
    dsimp [m]
    push_cast
    rw [show (43:ZMod 43)=0 by decide,zero_mul,zero_sub]
    rw [mul_comm 2 ((t:ZMod 43)^4)]
    exact (show -(↑t ^ 4 * 2 : ZMod 43) = 16 * ↑t ^ 2 * (16 * ↑t ^ 2) by
      calc
        _ = (t:ZMod 43)^4 * (256:ZMod 43) := by
          rw [neg_mul_eq_mul_neg, show (-2:ZMod 43) = 256 by decide]
        _ = _ := by ring)
  apply project (by exact_mod_cast hl)
  exact transfer h4 h37 (five_of_prime hm hc hs)

lemma byTwo {n s : ℕ} (hb : 21*n < (s+1)^4) (h : alternative n s) : good n := by
  obtain ⟨a,b,ha,hab,h1,h2,hu⟩ := h
  have hp : a^4 ≤ b^4 := Nat.pow_le_pow_left (le_of_lt hab) 4
  have hpa : (s+1)^4 ≤ a^4 := Nat.pow_le_pow_left ha 4
  exact distinct (fromLegal (by omega) (by omega) h1) (fromLegal (by omega) hu h2) hab

lemma quickLegal {n t : ℕ} (hx : t%43 ≠ 0)
    (h2 : t%2 = n/2%2) (h3 : t%3 = if n%3=1 then 1 else 0) :
    legal (n%84) t := by
  have hp2 : t^4%2=t%2 := by
    rw [Nat.pow_mod]
    have hr := Nat.mod_lt t (by decide : 0 < 2)
    interval_cases t%2 <;> decide
  have hp3 : t^4%3=t%3 := by
    rw [Nat.pow_mod]
    rw [h3]; split <;> decide
  have hv : (n%4 ≤ 1 ∧ t^4%2=0) ∨ (2 ≤ n%4 ∧ t^4%2=1) := by
    rw [hp2,h2]
    clear * - n
    omega
  rw [legal_iff]
  have htag : simple43 (n%84) t = 43*(n%84)+168-2*(t^4%84) := rfl
  refine ⟨⟨?_,hx⟩,Or.inl (Or.inl (Or.inl ?_))⟩
  · have eq : simple43 (n%84) t%4=(3*(n%4)+2*(t^4%2))%4 := by
      apply Nat.ModEq.of_dvd (by decide : 4 ∣ 4)
      rw [Nat.modEq_iff_dvd]
      refine ⟨-(10*(n:ℤ) - 43*21*((n/84:ℕ):ℤ) + 42 - ((t^4/2:ℕ):ℤ) -
        ((t^4%2:ℕ):ℤ)+42*((t^4/84:ℕ):ℤ)+3*((n/4:ℕ):ℤ)),?_⟩
      omega
    rw [eq]; clear * - hv
    have hh := Nat.mod_lt n (by decide : 0 < 4)
    rcases hv with ⟨h,k⟩|⟨h,k⟩ <;> rw [k] <;> interval_cases n%4 <;> decide
  · clear * - htag hp3 h3
    split at h3 <;> omega

lemma manyLegal (n s : ℕ) :
    ∃ a b, s < a ∧ a < b ∧ b ≤ s+18 ∧ legal (n%84) a ∧ legal (n%84) b := by
  let j := if n%3=1 then 1 else 0
  let r := if n/2%2 = j%2 then j else j+3
  let x := s+1+((r+6-(s+1)%6)%6)
  have hw : s < x ∧ x ≤ s+6 ∧ x%2 = n/2%2 ∧ x%3 = j := by
    dsimp [x,r,j]
    split_ifs <;> omega
  have hs (t : ℕ) (he : t = x ∨ t = x+6 ∨ t = x+12) (ht : t%43 ≠ 0) :
      legal (n%84) t := by
    exact quickLegal ht (by omega) (show t%3 = j by omega)
  by_cases h : x%43 = 0
  · exact ⟨x+6,x+12,by omega,by omega,by omega,hs _ (by omega) (by omega),
      hs _ (by omega) (by omega)⟩
  by_cases h' : (x+6)%43 = 0
  · exact ⟨x,x+12,by omega,by omega,by omega,hs _ (by omega) h,hs _ (by omega) (by omega)⟩
  exact ⟨x,x+6,by omega,by omega,by omega,hs _ (by omega) h,hs _ (by omega) h'⟩

lemma beyond {n s : ℕ} (hlo : s^4 ≤ 21*n) (hs : 3100 ≤ s) : alternative n s := by
  obtain ⟨a,b,ha,hb,hc,hd,he⟩ := manyLegal n s
  have hmul : 3100*b ≤ 3118*s := by omega
  have h := Nat.pow_le_pow_left hmul 4
  rw [mul_pow,mul_pow] at h
  exact ⟨a,b,ha,hb,hd,he,by norm_num at h; omega⟩

lemma upperFinal (h : cert 0 260484) {n : ℕ} (hn : 50000000 < n) : good n := by
  let s := Nat.nthRoot 4 (21*n)
  have lo : s^4 ≤ 21*n := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hi : 21*n < (s+1)^4 := Nat.lt_pow_nthRoot_add_one (by decide) _
  by_cases hs : 3100 ≤ s
  · exact byTwo hi (beyond lo hs)
  let i := 3101*(n%84)+s
  have hw := h i (by omega) (by dsimp [i]; omega)
  rw [show i/3101=n%84 by dsimp [i]; omega,show i%3101=s by dsimp [i]; omega] at hw
  exact (window_ok hn lo hi hw).elim id (byTwo hi)

end FourSquare43

/-! ## General signed slices and their lifts to nonnegative triples -/

namespace FourSquare43.Low

def Seed (r j : ℕ) : Prop := ∃ v u : ℤ, 2*(j:ℤ) =
  (v-r)^2 + 2*v^2 + (u+2*(r:ℤ))^2 + 6*u^2

lemma seed_ok {r j : ℕ} (h : Seed r j) :
    ∃ x y z : ℤ, x+2*y+4*z = r ∧ x^2+y^2+z^2+2*(r:ℤ)^2 = j := by
  obtain ⟨v,u,h⟩ := h
  have hpar (z : ℤ) : z^2%2 = z%2 := by
    rw [pow_two, Int.mul_emod]
    have : z%2=0 ∨ z%2=1 := by omega
    rcases this with h|h <;> simp [h]
  have := hpar (v-r)
  have := hpar (u+2*(r:ℤ))
  obtain ⟨w,hw⟩ : 2 ∣ u-v+(r:ℤ) := by omega
  rw [show u=v-r+2*w by omega] at h
  exact ⟨2*v-r+2*w,-v+r-3*w,w,by omega,by linarith only [h]⟩

lemma lift_seed {k r j : ℕ} (h : Seed r j) (hr : k%21=r ∨ k%21+r=21) :
    ∃ x y z : ℤ, x+2*y+4*z = k ∧ x^2+y^2+z^2+2*(r:ℤ)^2+(r:ℤ)*r/21 = j+(k:ℤ)*k/21 := by
  obtain ⟨x,y,z,he,hq⟩ := seed_ok h
  rcases hr with hr|hr
  · obtain ⟨b,hb⟩ : (21:ℤ) ∣ (k:ℤ)-r := by omega
    have hk : (k:ℤ)=r+21*b := by omega
    have hdiv : (k:ℤ)*k/21 = (r:ℤ)*r/21+2*r*b+21*b*b := by
      rw [hk,show ((r:ℤ)+21*b)*(r+21*b)=r*r+21*(2*r*b+21*b*b) by ring]
      omega
    refine ⟨x+b,y+2*b,z+4*b,by omega,?_⟩
    rw [hdiv]; linarith only [hq,congrArg (fun a : ℤ => a*b) he]
  obtain ⟨b,hb⟩ : (21:ℤ) ∣ (k:ℤ)+r := by omega
  have hk : (k:ℤ)= -(r:ℤ)+21*b := by omega
  have hdiv : (k:ℤ)*k/21 = (r:ℤ)*r/21-2*r*b+21*b*b := by
    rw [hk,show (-(r:ℤ)+21*b)*(-r+21*b)=r*r+21*(-(2*r*b)+21*b*b) by ring]
    omega
  refine ⟨-x+b,-y+2*b,-z+4*b,by omega,?_⟩
  rw [hdiv]; linarith only [hq,congrArg (fun a : ℤ => a*b) he]

lemma keep_nonneg {x y z k : ℤ} (hk : 0 ≤ k) (he : x+2*y+4*z=k)
    (hn : 20*(x^2+y^2+z^2)<k*k+2*k+21) : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have aux (p q r d : ℤ) (hp : p<0) (hq : k+1 ≤ q) (hr : r=x^2+y^2+z^2-p^2)
      (hd : d≤40) (h : 2*q^2 ≤ d*r) (h' : 0 ≤ r) : False := by
    have hh : 2*(k+1)^2 ≤ 2*q^2 := by nlinarith
    have hsq : 1 ≤ p^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hd h']
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact aux _ _ _ _ h (by omega) (by ring) (by norm_num) (cs 0 0 2 4 0 0 y z) (by positivity)
  · by_contra! h
    exact aux _ _ _ _ h (by omega) (by ring) (by norm_num) (cs 0 1 0 4 0 x 0 z) (by positivity)
  · by_contra! h
    exact aux _ _ _ _ h (by omega) (by ring) (by norm_num) (cs 0 1 2 0 0 x y 0) (by positivity)

def Hit (n t w : ℕ) := ∃ a ∈ reps n, lin a = t*t ∧ a.1=w

lemma seed_hit {n t w k r j : ℕ} (hk : w+k=t*t)
    (hn : 2*(w*w)+k*k/21+j=n+2*(r*r)+r*r/21)
    (hs : 20*(n-2*(w*w)) < k*k+2*k+21) (hd : k%21=r ∨ k%21+r=21)
    (h : Seed r j) : Hit n t w := by
  obtain ⟨x,y,z,he,hq⟩ := lift_seed h hd
  have hm : 2*((w:ℤ)*w)+(k:ℤ)*k/21+j=n+2*((r:ℤ)*r)+(r:ℤ)*r/21 := by exact_mod_cast hn
  have heq : 2*(w:ℤ)^2+x^2+y^2+z^2=n := by linarith
  have hbound : 20*(x^2+y^2+z^2)<(k:ℤ)*k+2*k+21 := by
    have hle : 2*(w*w) ≤ n := by
      zify
      nlinarith
    zify [hle] at hs
    linarith
  obtain ⟨hx,hy,hz⟩ := keep_nonneg (by positivity) he hbound
  have htt : (w:ℤ)+k = (t:ℤ)^2 := by rw [pow_two]; exact_mod_cast hk
  obtain ⟨hp,hl⟩ := rep_int (t:=t) (Int.natCast_nonneg w) hx hy hz (by omega) heq
  exact ⟨_,hp,by rw [hl,pow_two],by simp⟩

end FourSquare43.Low

/-! ## Separation into two sums of squares and their parity classes -/

namespace FourSquare43.Low

def marks (P : ℕ → Prop) (x : ℕ) : Prop := ∀ i, x.testBit i → P i

lemma union {P : ℕ → Prop} {a b : ℕ} (ha : marks P a) (hb : marks P b) : marks P (a ||| b) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

lemma empty (P : ℕ → Prop) : marks P 0 := by
  intro i h; simp at h

lemma single (P : ℕ → Prop) (i : ℕ) (hi : P i) : marks P (1 <<< i) := by
  intro j h
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h ▸ hi

def stream (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => f b
  | j+1 => stream f b j ||| stream f (b+(1 <<< j)) j

lemma stream_ok {P : ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ b, marks P (f b)) (b j : ℕ) :
    marks P (stream f b j) := by
  induction j generalizing b with
  | zero => rw [stream]; exact hf b
  | succ j ih => rw [stream]; exact union (ih _) (ih _)

def First (r p i : ℕ) := ∃ v : ℤ, 2*(i:ℤ)+p = (v-r)^2 + 2*v^2

def unitBit (r p b : ℕ) : ℕ :=
  let v := (b:ℤ)-384
  let i := ((v-r)^2+2*v^2).toNat
  if i%2=p then 1 <<< (i/2) else 0

lemma unit_ok (r p b : ℕ) : marks (First r p) (unitBit r p b) := by
  unfold unitBit
  dsimp only
  split
  · apply single
    refine ⟨(b:ℤ)-384,?_⟩
    have := show 0 ≤ ((b:ℤ)-384-r)^2+2*((b:ℤ)-384)^2 by positivity
    omega
  exact empty _

def firstBits (r p : ℕ) := stream (unitBit r p) 0 9 ||| stream (unitBit r p) 512 8

lemma first_ok (r p : ℕ) : marks (First r p) (firstBits r p) :=
  union (stream_ok (unit_ok r p) _ _) (stream_ok (unit_ok r p) _ _)

def shift (r a b c : ℕ) :=
  let u := (c:ℤ)-256
  let i := ((u+2*(r:ℤ))^2+6*u^2).toNat
  (if i%2=0 then a else b) <<< ((i+1)/2)

lemma shift_ok {r a b : ℕ} (ha : marks (First r 0) a) (hb : marks (First r 1) b) (c : ℕ) :
    marks (Seed r) (shift r a b c) := by
  intro j h
  unfold shift at h
  dsimp only at h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn := show 0 ≤ ((c:ℤ)-256+2*(r:ℤ))^2+6*((c:ℤ)-256)^2 by positivity
  split at h
  · obtain ⟨v,hv⟩ := ha _ h.2
    exact ⟨v,(c:ℤ)-256,by omega⟩
  obtain ⟨v,hv⟩ := hb _ h.2
  exact ⟨v,(c:ℤ)-256,by omega⟩

def merge (r a b : ℕ) := stream (shift r a b) 0 9

lemma merge_ok {r a b : ℕ} (ha : marks (First r 0) a) (hb : marks (First r 1) b) :
    marks (Seed r) (merge r a b) := stream_ok (shift_ok ha hb) _ _

def put {r : ℕ} (a : {v : ℕ // v = firstBits r 0}) (b : {v : ℕ // v = firstBits r 1})
    (m : {v : ℕ // v = merge r a.val b.val}) : {v : ℕ // marks (Seed r) v} :=
  ⟨m.val, by rw [m.property,a.property,b.property]; exact merge_ok (first_ok _ _) (first_ok _ _)⟩

end FourSquare43.Low

namespace FourSquare43.Low

set_option maxHeartbeats 3000000 in
def a0 : {v : ℕ // v = firstBits 0 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b0 : {v : ℕ // v = firstBits 0 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m0 : {v : ℕ // v = merge 0 a0.val b0.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a1 : {v : ℕ // v = firstBits 1 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b1 : {v : ℕ // v = firstBits 1 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m1 : {v : ℕ // v = merge 1 a1.val b1.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a2 : {v : ℕ // v = firstBits 2 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b2 : {v : ℕ // v = firstBits 2 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m2 : {v : ℕ // v = merge 2 a2.val b2.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a3 : {v : ℕ // v = firstBits 3 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b3 : {v : ℕ // v = firstBits 3 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m3 : {v : ℕ // v = merge 3 a3.val b3.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a4 : {v : ℕ // v = firstBits 4 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b4 : {v : ℕ // v = firstBits 4 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m4 : {v : ℕ // v = merge 4 a4.val b4.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a5 : {v : ℕ // v = firstBits 5 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b5 : {v : ℕ // v = firstBits 5 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m5 : {v : ℕ // v = merge 5 a5.val b5.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a6 : {v : ℕ // v = firstBits 6 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b6 : {v : ℕ // v = firstBits 6 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m6 : {v : ℕ // v = merge 6 a6.val b6.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a7 : {v : ℕ // v = firstBits 7 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b7 : {v : ℕ // v = firstBits 7 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m7 : {v : ℕ // v = merge 7 a7.val b7.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a8 : {v : ℕ // v = firstBits 8 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b8 : {v : ℕ // v = firstBits 8 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m8 : {v : ℕ // v = merge 8 a8.val b8.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a9 : {v : ℕ // v = firstBits 9 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b9 : {v : ℕ // v = firstBits 9 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m9 : {v : ℕ // v = merge 9 a9.val b9.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def a10 : {v : ℕ // v = firstBits 10 0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def b10 : {v : ℕ // v = firstBits 10 1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 3000000 in
def m10 : {v : ℕ // v = merge 10 a10.val b10.val} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf


def choose (r k : ℕ) (m : {v : ℕ // marks (Seed k) v}) (n : {v : ℕ // marks (Seed r) v}) :
    {v : ℕ // marks (Seed r) v} :=
  if h : Nat.beq r k then ⟨m.val,by rw [Nat.beq_eq] at h; rw [h];exact m.property⟩ else n

def lookup (r : ℕ) : {v : ℕ // marks (Seed r) v} :=
  choose r 0 (put a0 b0 m0) <|
  choose r 1 (put a1 b1 m1) <|
  choose r 2 (put a2 b2 m2) <|
  choose r 3 (put a3 b3 m3) <|
  choose r 4 (put a4 b4 m4) <|
  choose r 5 (put a5 b5 m5) <|
  choose r 6 (put a6 b6 m6) <|
  choose r 7 (put a7 b7 m7) <|
  choose r 8 (put a8 b8 m8) <|
  choose r 9 (put a9 b9 m9) <|
  choose r 10 (put a10 b10 m10) <|
  ⟨0,empty _⟩

end FourSquare43.Low

/-! ## Keeping track of two distinct hits in the low range -/

namespace FourSquare43.Low

def update (lo k b : ℕ) : ℕ :=
  let s := Nat.mod k 21
  let r := Nat.min s (Nat.sub 21 s)
  let a := Nat.add (Nat.sub lo b) (Nat.add (Nat.mul 2 (Nat.mul r r)) (Nat.div (Nat.mul r r) 21))
  Nat.shiftRight (lookup r).val a

lemma update_ok {lo hi t w i : ℕ} (hi' : lo+i ≤ hi) (hw : w ≤ t*t)
    (hb : 2*(w*w)+(t*t-w)*(t*t-w)/21 ≤ lo)
    (hp : 20*(hi-2*(w*w))<(t*t-w)*(t*t-w)+2*(t*t-w)+21)
    (h : (update lo (t*t-w) (2*(w*w)+(t*t-w)*(t*t-w)/21)).testBit i) : Hit (lo+i) t w := by
  let k := t*t-w
  let b := 2*(w*w)+k*k/21
  let s := k%21
  let r := min s (21-s)
  let a := (lo-b)+(2*(r*r)+r*r/21)
  change ((lookup r).val >>> a).testBit i = true at h
  rw [Nat.testBit_shiftRight] at h
  have H := (lookup r).property _ h
  apply seed_hit (k:=k) (by dsimp [k];omega) _ _ _ H
  · dsimp [a,b,k];omega
  · dsimp [k];omega
  · dsimp [r,s];omega


def mergeHit (x : ℕ × ℕ) (a : ℕ) : ℕ × ℕ := (Nat.lor x.1 a, Nat.lor x.2 (Nat.land x.1 a))

def Accept (n : ℕ) := n<184 ∨ good n

def Seen (lo hi t w : ℕ) (x : ℕ × ℕ) := ∀ i, lo+i ≤ hi →
    (x.1.testBit i → ∃ a b, (t<a ∨ (t=a ∧ w≤b)) ∧ Hit (lo+i) a b) ∧
    (x.2.testBit i → Accept (lo+i))

lemma relax {lo hi t w t' w' : ℕ} {x : ℕ × ℕ} (h : Seen lo hi t w x)
    (he : t'<t ∨ (t'=t ∧ w'≤w)) : Seen lo hi t' w' x := by
  intro i hi'
  refine ⟨?_,(h i hi').2⟩
  intro hx
  obtain ⟨a,b,ha,hb⟩ := (h i hi').1 hx
  exact ⟨a,b,by omega,hb⟩

lemma more {n t w a b : ℕ} (h : t<a ∨ (t=a ∧ w<b)) (h1 : Hit n a b) (h2 : Hit n t w) : good n := by
  obtain ⟨u,hu,hlu,hwu⟩ := h1
  obtain ⟨v,hv,hlv,hwv⟩ := h2
  apply pair hu hv
  intro he
  subst u
  rcases h with h|h
  · nlinarith
  omega

lemma mergeHit_ok {lo hi t w a : ℕ} {x : ℕ × ℕ} (h : Seen lo hi t (w+1) x)
    (hp : ∀ i,lo+i≤hi → a.testBit i → Hit (lo+i) t w) : Seen lo hi t w (mergeHit x a) := by
  intro i hi'
  have hh := h i hi'
  simp only [mergeHit,Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro (hs|hs)
    · obtain ⟨b,c,hb,hc⟩ := hh.1 hs
      exact ⟨b,c,by omega,hc⟩
    exact ⟨t,w,by omega,hp i hi' hs⟩
  rintro (hs|⟨hs,ht⟩)
  · exact hh.2 hs
  obtain ⟨b,c,hb,hc⟩ := hh.1 hs
  exact Or.inr (more (by omega) hc (hp i hi' ht))

end FourSquare43.Low

namespace FourSquare43.Low

def downs (lo hi T target : ℕ) : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | 0,_,x => x
  | j+1,w,x =>
    if full target x.2 then x else
    let k := Nat.sub T w
    let K := Nat.mul k k
    let W := Nat.mul 2 (Nat.mul w w)
    let b := Nat.add W (Nat.div K 21)
    if Nat.blt (Nat.mul 20 (Nat.sub hi W)) (Nat.add (Nat.add K (Nat.mul 2 k)) 21)
       && Nat.ble hi (Nat.add b 159995) then
      let y := if Nat.ble w T && Nat.ble b lo then mergeHit x (update lo k b) else x
      if Nat.beq w 0 then y else downs lo hi T target j (Nat.sub w 1) y
    else x

lemma downs_ok (lo hi t target j w : ℕ) (x : ℕ × ℕ) (h : Seen lo hi t (w+1) x) :
    Seen lo hi t 0 (downs lo hi (Nat.mul t t) target j w x) := by
  induction j generalizing w x with
  | zero => exact relax h (by omega)
  | succ j ih =>
    rw [downs]
    split
    · exact relax h (by omega)
    dsimp only
    split
    next hp =>
      have hp' : 20*(hi-2*(w*w))<(t*t-w)*(t*t-w)+2*(t*t-w)+21 := by
        have he := (Bool.and_eq_true _ _).mp hp
        exact Nat.ble_eq.mp he.1
      let b := 2*(w*w)+(t*t-w)*(t*t-w)/21
      let y := if Nat.ble w (t*t) && Nat.ble b lo then mergeHit x (update lo (t*t-w) b) else x
      have hy : Seen lo hi t w y := by
        dsimp only [y]
        split
        next hc =>
          simp only [Bool.and_eq_true,Nat.ble_eq] at hc
          exact mergeHit_ok h fun i hi' hh => update_ok hi' hc.1 hc.2 hp' hh
        exact relax h (by omega)
      change Seen lo hi t 0 (if Nat.beq w 0 then y else
        downs lo hi (Nat.mul t t) target j (Nat.sub w 1) y)
      split
      · exact relax hy (by omega)
      rename_i hw
      rw [Nat.beq_eq] at hw
      exact ih _ _ (relax hy (by change t<t ∨ (t=t ∧ (w-1)+1≤w); omega))
    exact relax h (by omega)

def passW (lo hi T target : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let d := guess (Nat.sub (Nat.mul 903 lo) (Nat.mul 42 (Nat.mul T T))) 32 50000000
  let z := Nat.div (Nat.add T d) 43
  downs lo hi T target 150 z x

def passT (lo hi target : ℕ) : ℕ → ℕ → (ℕ × ℕ) → ℕ
  | 0,_,x => x.2
  | j+1,t,x =>
    if full target x.2 || Nat.beq t 0 then x.2 else
    passT lo hi target j (Nat.sub t 1) (passW lo hi (Nat.mul t t) target x)

lemma passT_ok {lo hi target j t : ℕ} {x : ℕ × ℕ} (h : Seen lo hi (t+1) 0 x)
    (i : ℕ) (hi' : lo+i≤hi) (hh : (passT lo hi target j t x).testBit i) : Accept (lo+i) := by
  induction j generalizing t x with
  | zero => exact (h i hi').2 hh
  | succ j ih =>
    rw [passT] at hh
    split at hh
    · exact (h i hi').2 hh
    rename_i he
    simp only [Bool.or_eq_true,Nat.beq_eq,not_or] at he
    apply ih _ hh
    apply relax (w:=0) (t:=t)
    · exact downs_ok _ _ _ _ _ _ _ (relax h (by omega))
    change t-1+1<t ∨ (t-1+1=t ∧ 0≤0)
    omega

def span (lo : ℕ) : ℕ := Nat.max 8 (Nat.min (Nat.div lo 140) 50000)

def test (lo rest : ℕ) : Bool :=
  let len := span lo
  let hi := Nat.add lo (Nat.sub len 1)
  let target := ones len
  full target (passT lo hi target 50 (upper lo) (0,Nat.shiftRight rest lo))

lemma test_ok {lo rest : ℕ} (hr : marks Accept rest) (hh : test lo rest)
    {i : ℕ} (hi : i<span lo) : Accept (lo+i) := by
  let len := span lo
  let u := lo + (len-1)
  let t := upper lo
  let x := (0, rest >>> lo)
  let y := passT lo u (ones len) 50 t x
  have ht : (ones len).testBit i := by
    change ((1 <<< len)-1:ℕ).testBit i = true
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  have hc : full (ones len) y := hh
  unfold full at hc
  rw [Nat.beq_eq, Nat.land_eq] at hc
  have h := congrArg (fun q : ℕ => q.testBit i) hc
  simp only [Nat.testBit_and,ht,Bool.true_and] at h
  have hs : Seen lo u (t+1) 0 x := by
    intro j hj
    constructor
    · intro hp; simp [x] at hp
    intro hp
    change (rest >>> lo).testBit j = true at hp
    rw [Nat.testBit_shiftRight] at hp
    exact hr _ hp
  exact passT_ok hs i (by dsimp [u,len]; omega) h

end FourSquare43.Low

/-! ## The low intervals and a mask for residual positions -/

namespace FourSquare43.Low

def rest := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000020000000000000000000000000000000000000000000000000002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000001000000000000000000000800200000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000040000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020004000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000100020180000000020000000000000000000000000000000000000000000000000000000000000400000000000000020000000000000000000000000100000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000040000000000000000000004000000000000000000000000000000000000000000000000000000000000000800080000000000000000004000004000c0000000000000000000000000000000400000000008080000000800000c00000408000000080800000000002000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000030080000000000001000000010000000000000000000000000000000000000000000000000000000002000000020000000402000100020000000000000000020000000000000000000080000000000000000000010000020000000000000012008000020002400002120000800010000002000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000010000000100000010000080010000001100000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400040480000004000000000600008400400400040002400040000002500200000002000000000002420440000000000000800000008000000000000080008000010000000080008090000000000080000080000080000082408440008000440200050000040000400082400000000000000000000000000000000000000000000000000080000000800000000000000000000000000000000000000000000000000000000000000400000000000000000000000002000000000000000000000000000000000000000080000000000000000000000080000000000000008000080080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102482002020002000223022002100442036020008000000000810100000000000080000000018002021000100100000000010090000480000000000080010001800080010080000000008000101000120000000000100000000001500400400000020040000200020002000200000001000000000000000000010000010200000000000002000080400002000010000002021000000002000600000002000002040000002002000202400200000000020000000000020000000000420200000202000200000000000000000000100000000000000000000002000000000000000000000000000000000100000000000200000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000010000000082400200d040000484c000408008060082000040040002000200040002000000000000000000000004000000008000000000c410080040800a00c800000005c200008000020002000600000000000440000000008000068002008040008002000000048000000040004000040000800000400000000040000002000010018000000000860800c080000000820000008000000000080000000080000000024000004000020000400000420000000000000000000000c0000000000000808000000000000000000000008000000000000000000000400000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000040000000002240021022549260028812221216120001100200000000000000001121019021009001b0908000910000100100900021088080100080825102810800820320c20000920200020002000200020002000200831092801300d30002800b0080001280000012000000010000000002000000000000000002000000001012000010000000000002000602032002028200031022010001000000000000000000010000000002010002002000000000000000000000000000000000000080010000001000000000201000010100010100000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000020000000081004092c0809000a000400c5004000400089080c08a0000010000068000000400024002008c00420002800002c480420002c2864080c0080102c18081c880028040c1008080008488850000c084930040820802c284001200c28702460602a442c006050804464040804440060040020100000000000804108000000000818080000000000000804000004000000800100000808800808004804000004040004000400000808080800000800000020000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000020002800200128042031200930042140200150aa09517a096203696f285318c3091470090038182020012020006831300121193a30b94800302000002000202002203800202d01042401302a13002807002000080000000820012001001000001000000800012133180010013002000002002041202000011026100012021000300000001000000000000020002800000001000010000020182100200020002000002000000020002000000010002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000030010001000120036cc968ecc8e9e8cd4809200920c8790fa305213d212469642024402400642068e8399848888bd800c00934180c009048a495e98c844c9888888c980890a81800080d080008000c083009380024404000282480040064402400814085002420002400200cc84d0c8048cc98482080408408485080400400600c001800080900080800000008004000000800000801000804000000100004000040800000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000005b391909091b09ff2d7badfb9ffe7276743a723ca03040300920096a5a30c924cf7931ab5b3011692b3b59a9190001000000004324a227206223240221202621201224162209221929147a08001005190818313972093b1221180910014a3030582012220632533351302020000840002000200022002000000000412500210000000000010000000000000000000000000000000000000000000000000000000000000000000000002000000c10800ccc157dbd5efd7f3e4730303c016c48f84966747860e06decece565e88989883809888d99c8982c5cad8c260809088808240864a4c00c641868747224f854e488c90ccc583d18098d82082c51002445504d08cee0448844100100008040280c800808080000080800000408042488402004000000000000400000080000000400000008000000008000000040010849088839b4397924f66c66306420622639327b3a37b93fd2881f2e9839b93f3bb9291939287811200b39103d18391e60593ffb7df3e26120666366230d291b29bd5b2924260924142b11211b3a993900a8002020242020206220612002002733612000000010001210000010002000000000002000000000001000010009ddbcbfbad03859f8c9c8fffffdfefbfafee870f4404a406cecfc7eff7fbecdfdfdfdec7d6d348f6424906f68f560e4e8e940e9488d18a81c3d4c249d0de4f4a868d4c0c840c06800408010092c80082808000008440000000000000000080000000400000400002000067efe646461ffffffb97b99bb1d5b5b2ffff92d1fbf7d24797eb87033ffbf7fffff3d24181f3b0919ff7b7f3faf633f29e97a052bd3e9193859390133d1212025202020292800200021000000001000000000200032003dfd6978ece0ffffffeff7ff6ffff7efeddccddd59b98d7d8c3cfe64ed70ec66f62866f2fdfced7d8c9cecbdfefd3f9b69e3e5e864e044eeccc0000060000000008004840008248029fd7dfdfffffffff7e7aff36f3f8ffffffffb7df7f84d3e7fbb7bfbdbb9592a3e2b23fb2834773038fb77300158253b1120000000002020230ffffd9bd9fffffdfefffffefff6bffffcecedef7ff94ffffbdff0cd6cad6fedfcfefd88ec6decc000248041048c4fffffffffff66fffffffffffffbffff3fffffff7dfffff7eb3d380fbb7f30120107137ffffffffffffffcfffdbffffffff767effffffffffd8cfce08044cfffffffffffffffffffffffffffffffffff73302fffffffffffffffffaffffffffcddfffffffffffffffffffffffffffffffffffffffffffffffff


def batch : ℕ → ℕ → ℕ → Bool
  | 0,lo,hi => Nat.ble hi lo
  | i+1,lo,hi => test lo rest && batch i (Nat.add lo (span lo)) hi

def Claim (a b : ℕ) : Prop :=
  marks Accept rest → ∀ n,a ≤ n → n < b → Accept n

lemma prove {a b : ℕ} (i : ℕ) (h : batch i a b) : Claim a b := by
  intro hr n ha hb
  induction i generalizing a with
  | zero => rw [batch,Nat.ble_eq] at h; omega
  | succ i ih =>
    rw [batch,Bool.and_eq_true] at h
    by_cases hc : n<a+span a
    · rw [show n=a+(n-a) by omega]
      exact test_ok hr h.1 (by omega)
    exact ih h.2 (le_of_not_gt hc)

lemma adj {a b c : ℕ} (h : Claim a b) (g : Claim b c) : Claim a c := by
  intro hr n ha hb
  by_cases h' : n < b
  · exact h hr n ha h'
  exact g hr n (by omega) hb

end FourSquare43.Low

namespace FourSquare43.Low

set_option maxHeartbeats 4000000 in
theorem lcert0 : Claim 0 50178 :=
  (adj (b:=6853) (adj (b:=1995) (adj (b:=976) (adj (b:=360) (prove 45 (by decide +kernel)) (adj (b:=680) (prove 40 (by decide +kernel)) (prove 37 (by decide +kernel)))) (adj (b:=1256) (prove 35 (by decide +kernel)) (adj (b:=1592) (prove 35 (by decide +kernel)) (prove 33 (by decide +kernel))))) (adj (b:=3828) (adj (b:=2505) (prove 33 (by decide +kernel)) (adj (b:=3106) (prove 31 (by decide +kernel)) (prove 30 (by decide +kernel)))) (adj (b:=4657) (prove 28 (by decide +kernel)) (adj (b:=5628) (prove 27 (by decide +kernel)) (prove 28 (by decide +kernel)))))) (adj (b:=19378) (adj (b:=11802) (adj (b:=8231) (prove 26 (by decide +kernel)) (adj (b:=9890) (prove 26 (by decide +kernel)) (prove 25 (by decide +kernel)))) (adj (b:=13988) (prove 24 (by decide +kernel)) (adj (b:=16463) (prove 23 (by decide +kernel)) (prove 23 (by decide +kernel))))) (adj (b:=31396) (adj (b:=22651) (prove 22 (by decide +kernel)) (adj (b:=26857) (prove 24 (by decide +kernel)) (prove 22 (by decide +kernel)))) (adj (b:=36447) (prove 21 (by decide +kernel)) (adj (b:=42612) (prove 22 (by decide +kernel)) (prove 23 (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem lcert24 : Claim 50178 1124008 :=
  (adj (b:=282606) (adj (b:=129207) (adj (b:=80799) (adj (b:=58257) (prove 21 (by decide +kernel)) (adj (b:=69098) (prove 24 (by decide +kernel)) (prove 22 (by decide +kernel)))) (adj (b:=94485) (prove 22 (by decide +kernel)) (adj (b:=111279) (prove 23 (by decide +kernel)) (prove 21 (by decide +kernel))))) (adj (b:=188384) (adj (b:=148962) (prove 20 (by decide +kernel)) (adj (b:=165738) (prove 15 (by decide +kernel)) (prove 18 (by decide +kernel)))) (adj (b:=215653) (prove 19 (by decide +kernel)) (adj (b:=248632) (prove 20 (by decide +kernel)) (prove 18 (by decide +kernel)))))) (adj (b:=588168) (adj (b:=412071) (adj (b:=321224) (prove 18 (by decide +kernel)) (adj (b:=365118) (prove 18 (by decide +kernel)) (prove 17 (by decide +kernel)))) (adj (b:=461764) (prove 16 (by decide +kernel)) (adj (b:=521147) (prove 17 (by decide +kernel)) (prove 17 (by decide +kernel))))) (adj (b:=810191) (adj (b:=654430) (prove 15 (by decide +kernel)) (adj (b:=728157) (prove 15 (by decide +kernel)) (prove 15 (by decide +kernel)))) (adj (b:=907907) (prove 16 (by decide +kernel)) (adj (b:=1010195) (prove 15 (by decide +kernel)) (prove 15 (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem lcert48 : Claim 1124008 9400901 :=
  (adj (b:=3460523) (adj (b:=2058255) (adj (b:=1526435) (adj (b:=1250639) (prove 15 (by decide +kernel)) (adj (b:=1371873) (prove 13 (by decide +kernel)) (prove 15 (by decide +kernel)))) (adj (b:=1698411) (prove 15 (by decide +kernel)) (adj (b:=1863054) (prove 13 (by decide +kernel)) (prove 14 (by decide +kernel))))) (adj (b:=2640486) (adj (b:=2273909) (prove 14 (by decide +kernel)) (adj (b:=2512157) (prove 14 (by decide +kernel)) (prove 7 (by decide +kernel)))) (adj (b:=2855518) (prove 11 (by decide +kernel)) (adj (b:=3132333) (prove 13 (by decide +kernel)) (prove 14 (by decide +kernel)))))) (adj (b:=5943743) (adj (b:=4600263) (adj (b:=3823103) (prove 14 (by decide +kernel)) (adj (b:=4193718) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel)))) (adj (b:=5046218) (prove 13 (by decide +kernel)) (adj (b:=5496149) (prove 12 (by decide +kernel)) (prove 11 (by decide +kernel))))) (adj (b:=7600901) (adj (b:=6473699) (prove 12 (by decide +kernel)) (adj (b:=7000901) (prove 11 (by decide +kernel)) (prove 12 (by decide +kernel)))) (adj (b:=8200901) (prove 12 (by decide +kernel)) (adj (b:=8800901) (prove 12 (by decide +kernel)) (prove 12 (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem lcert72 : Claim 9400901 23900901 :=
  (adj (b:=16450901) (adj (b:=12950901) (adj (b:=11200901) (adj (b:=10000901) (prove 12 (by decide +kernel)) (adj (b:=10600901) (prove 12 (by decide +kernel)) (prove 12 (by decide +kernel)))) (adj (b:=11800901) (prove 12 (by decide +kernel)) (adj (b:=12400901) (prove 12 (by decide +kernel)) (prove 11 (by decide +kernel))))) (adj (b:=14600901) (adj (b:=13300901) (prove 7 (by decide +kernel)) (adj (b:=13950901) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel)))) (adj (b:=15200901) (prove 12 (by decide +kernel)) (adj (b:=15800901) (prove 12 (by decide +kernel)) (prove 13 (by decide +kernel)))))) (adj (b:=20100901) (adj (b:=18250901) (adj (b:=17050901) (prove 12 (by decide +kernel)) (adj (b:=17650901) (prove 12 (by decide +kernel)) (prove 12 (by decide +kernel)))) (adj (b:=18900901) (prove 13 (by decide +kernel)) (adj (b:=19500901) (prove 12 (by decide +kernel)) (prove 12 (by decide +kernel))))) (adj (b:=21950901) (adj (b:=20750901) (prove 13 (by decide +kernel)) (adj (b:=21350901) (prove 12 (by decide +kernel)) (prove 12 (by decide +kernel)))) (adj (b:=22600901) (prove 13 (by decide +kernel)) (adj (b:=23250901) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem lcert96 : Claim 23900901 39750901 :=
  (adj (b:=31750901) (adj (b:=27800901) (adj (b:=25850901) (adj (b:=24550901) (prove 13 (by decide +kernel)) (adj (b:=25200901) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel)))) (adj (b:=26500901) (prove 13 (by decide +kernel)) (adj (b:=27150901) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel))))) (adj (b:=29750901) (adj (b:=28450901) (prove 13 (by decide +kernel)) (adj (b:=29100901) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel)))) (adj (b:=30400901) (prove 13 (by decide +kernel)) (adj (b:=31050901) (prove 13 (by decide +kernel)) (prove 14 (by decide +kernel)))))) (adj (b:=35750901) (adj (b:=33750901) (adj (b:=32400901) (prove 13 (by decide +kernel)) (adj (b:=33100901) (prove 14 (by decide +kernel)) (prove 13 (by decide +kernel)))) (adj (b:=34400901) (prove 13 (by decide +kernel)) (adj (b:=35050901) (prove 13 (by decide +kernel)) (prove 14 (by decide +kernel))))) (adj (b:=37650901) (adj (b:=36450901) (prove 14 (by decide +kernel)) (adj (b:=37050901) (prove 12 (by decide +kernel)) (prove 12 (by decide +kernel)))) (adj (b:=38350901) (prove 14 (by decide +kernel)) (adj (b:=39050901) (prove 14 (by decide +kernel)) (prove 14 (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem lcert120 : Claim 39750901 50000001 :=
  (adj (b:=44650901) (adj (b:=41950901) (adj (b:=40900901) (adj (b:=40400901) (prove 13 (by decide +kernel)) (prove 10 (by decide +kernel))) (adj (b:=41350901) (prove 9 (by decide +kernel)) (prove 12 (by decide +kernel)))) (adj (b:=43250901) (adj (b:=42600901) (prove 13 (by decide +kernel)) (prove 13 (by decide +kernel))) (adj (b:=43950901) (prove 14 (by decide +kernel)) (prove 14 (by decide +kernel))))) (adj (b:=47400901) (adj (b:=46000901) (adj (b:=45300901) (prove 13 (by decide +kernel)) (prove 14 (by decide +kernel))) (adj (b:=46750901) (prove 15 (by decide +kernel)) (prove 13 (by decide +kernel)))) (adj (b:=48750901) (adj (b:=48050901) (prove 13 (by decide +kernel)) (prove 14 (by decide +kernel))) (adj (b:=49400901) (prove 13 (by decide +kernel)) (prove 12 (by decide +kernel))))))

theorem low_range : Claim 0 50000001 := (adj (adj lcert0 (adj lcert24 lcert48)) (adj lcert72 (adj lcert96 lcert120)))

end FourSquare43.Low

/-! ## Unpacking two explicit witnesses, each with four bytes and a six-bit root -/

namespace FourSquare43.Low

def quad (p : ℕ) : Quad :=
  (p%256,(p>>>8)%256,(p>>>16)%256,(p>>>24)%256)

def num (u : Quad) := 2*u.1^2+u.2.1^2+u.2.2.1^2+u.2.2.2^2

def witness (n p : ℕ) : Prop :=
  lin (quad p) = (p>>>32)%64 * ((p>>>32)%64) ∧ num (quad p) = n

instance decWitness (n p : ℕ) : Decidable (witness n p) := by
  unfold witness; infer_instance

lemma witness_ok {n p : ℕ} (h : witness n p) : quad p ∈ reps n :=
  ⟨⟨_,h.1⟩,h.2⟩

def code (k i : ℕ) : ℕ :=
  let p := k >>> (76*i)
  let q := p >>> 38
  let n := num (quad p)
  if witness n p ∧ witness n q ∧ quad p ≠ quad q then 1 <<< n else 0

lemma code_ok (k i : ℕ) : marks good (code k i) := by
  unfold code
  dsimp only
  split
  next h =>
    exact single _ _ (pair (witness_ok h.1) (witness_ok h.2.1) h.2.2)
  exact empty _

def encoded (k : ℕ) := stream (code k) 0 6

lemma encoded_ok (k : ℕ) : marks good (encoded k) := stream_ok (code_ok _) _ _

def readCode (k : ℕ) (m : {v : ℕ // v = encoded k}) : {v : ℕ // marks good v} :=
  ⟨m.val,by rw [m.property]; exact encoded_ok _⟩

def combine (a b : {v : ℕ // marks good v}) : {v : ℕ // marks good v} :=
  ⟨a.val ||| b.val,union a.property b.property⟩

lemma finish {x : ℕ} (h : marks good x) (hh : full rest (x ||| ones 184)) : marks Accept rest := by
  intro i hi
  unfold full at hh
  rw [Nat.beq_eq, Nat.land_eq] at hh
  have hp := congrArg (fun a : ℕ => a.testBit i) hh
  simp only [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hp
  rcases hp with hp|hp
  · exact Or.inr (h i hp)
  change ((1 <<< 184)-1:ℕ).testBit i = true at hp
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hp
  exact Or.inl hp

end FourSquare43.Low

namespace FourSquare43.Low

def key0 := 0x202434040480c030a0020202c1c0c8080c06021c141c34088080c050320340c0018809090406203408081880a070a001c2404082480e010105203008240c80e0007011c1810301480b050a0020242424048090a0800202818280880a0c00001c1c101024705090308203c0010008090c04001c102c280480e00050320242c08108090b0600202430080880d02080020300c24048090c03012028181c1480a060903203c040008809090802202c10201080e01060020281c24048090a07011404082024604020709202424181080f01020020242c140480f02000020300c141480a0808001c24003004705090b001c103020048090b0402202428180880a0b020020282c040480c0408001c1034180480a0803051c181c0c207050e0100202c18200080b0a0000203014041480c030703203808040c80a0a01031c1818300480b050802203408180880a090600203808100080a0a04001c2004281480a080701202c14181080d030600202c141c0c80e030002202828080880e0400002030101c0480a0a03011c24002c0880b0900021c2010042080e030200202824140480c0800001c1420280c80a080503202c1c180080b0902001c14340c0080c04050320340c100880d0500021c1434080480b0605031c2400280c80c060103180c14182080d050200202c200c0480c0604001c1c142c007050b07001c1430140080b0704021c18181c1880c0504021c1424181480c0602021c1428200480c0603011c18240418706060a03180c1830007080207061c1c14101c7050908031c181c28047050c04011c2008280c7050c030218082428007060609041c240428047050b0601
set_option maxHeartbeats 1000000 in
def dst0 : {v : ℕ // v = encoded key0} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key1 := 0x243c1c081490d0b0601201c283010910060104243c24000c90d0b0403244020040090e0a05002020400000911050201203400300090e0a0302243824100c9100702012438241408910060401201c382000910060302202028300090f070403243c1c140890f080401201c34101890f08030218041838188080d00062020203010809060d031c0c28301480a040d0320340408208070b0a04201c3424048070f05011800243414808080a061c0c342c00808080b051c0c4004108070f040220202430088080f000220281434048070e0701203800041c80a04090720241c1820809090208201c3810108080f020020203c040480c020c001c14143418706030e051c0c4014008070d0802201c381808809080c002024182c148070e05032028102c148080a0b011c0c3824008070d0604201c341c0c8080b0a002030042c0c808090b031c1c0c3c007030f0700202c0c3008809070c02202024201880b040c00202428041c80a060c001c1c0820248080e01031c2000380c80b05020820281430088090e000020202424148080e04001c0c3c0c10705060e031c104000048090b00061c104004008080b040620203808088080c08002030082c048080e03011c1418242080d010a0020241c2c0c8080d06002024202c048080b09011c0c3c14088080c0305202c0c20188090708061c2000341080d0008041c0c34181480a050b032020281c148080a090320241c2810809090a00202c0c2414809070905202034140480e0008002028182c048080c070120340410188090d000220202c20088080d040220300828088100000001c1418301480e0003051c1c0834108090d0200
set_option maxHeartbeats 1000000 in
def dst1 : {v : ℕ // v = encoded key1} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key2 := 0x2014382818805120602244404280490b0d0a012018301c24806100107244800200490c0a0c012438200420910020b02202018401090d0b000724303c000c90f040c0124400c2c0090c0b0b0020182c381090e060508243c0c281490b0f0601242c30280c90b0e0801201444181090e070308244800141091200070224341c300c90b0f0403244c00100490d080c01243818300490c0f03002014402010808071002244404181490b0d0605243024281490c0f02012448041c00911020900243038041090c0a0b02244404200c90b0d0803243c142c0090d090b00202414400890f040b022430300c1890c0c090024341c2814913010201243438000490c0b0a0124381c2c0090d0e01002430281c1890c0e0500243c14101c90d09040724343000149120106012434202c0890c0d0700244808041090e060b02180418242c8070a0709243c10280c911020801244804140890c0e0401243028241090c0e0302201840200090d0d0003244410001490f04080524302c240890c0c08012448081400910040900243c14280490d090a01243420280c90c0d06012444081c0890d0a09002024143c0c80611040220202c042480c000e0224440c1c0090d0d030024303414089120204012448080c0890c0c070224342c081490d0d02012028103c0480610070124480c0c0090f060900243820240090e0c010020184010108060e0a0224480c080490d0b0700244010200490d0c050020183428108070c0c002434241814911030601243430080c90d0a0801202414381090e07090220340404248060f0802243c14200c90d09080324441014009100507002438280410910040702
set_option maxHeartbeats 1000000 in
def dst2 : {v : ℕ // v = encoded key2} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key3 := 0x244000341090a12010424243c2814909110605242440280c910010e01244000281c90b0a0f02244800042090a0c090820104c14149091108032434143c10909110704242440241090c090f002440002c1890a1205002014383c0490b090e0524380c301c90b120001242c48040090a0f0b00242830341090e040f02242c24301c90b0f0007243c08380c90d070f00242838300490a1204012430203c0890a120302243414381490b0b0e0124283c101c90c070e052434183c0890a1107002428400c1890a100900201850000090d050c07242c28380c911000c01244004340890b0c0d00202014302880a031200243c0c182490f030e01242834201c90a0d0c03243c08341090a1103042024104808910020d00202c00440c90b11000324283c280490a110601244800081c90e040e03201440300090a0e0b022028043c1c8060a1004242844100c90c090e01242844140890a10080120143c340490e0409082018400020807081103243814380490b110300242c301420911000b02243030042090a0e070624341c380490b1102011c0c20480c90b0a0c05242838280c90a0f09022428401c0890c0a0d00203400042c808050f072444042c0090b0d0b00242840180c90f040d00243020341090a0e09042014480c148050e0d03244400280c90a0f080324283c1c10910020c012438102c18912000900242c34101c90b0b0c03243418281c911000805243420340090b100500243818340090c100100203000400090b0f0205243418301490b100203243814340890b0e0900201444240490c0a0508243c0c201c90f030c03242c40100490b0f0700242c302c0890b100302
set_option maxHeartbeats 1000000 in
def dst3 : {v : ℕ // v = encoded key3} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key4 := 0x285c081000a1011020028402c3404a101101012858080c14a12060d03285c0c0008a0f0d0c022844400000a0f100800283c382c04a100c0c002420541804a100a0d0328442c0820a17030200283c441404a13060c00283c400c14a11080d032858081c04a14040b01284c143008a0f11040228481c1820a120902082858081010a12060c04285018041ca100a09072420483004a11090608283c3c2404a110a0c00283c401c04a12080c00285808140ca101001032844340018a0f0d0806283c382808a160306002840380818a1010040024204c2804a100a0b052424381c28a0f0d0a042850142800a100d0a002850102808a101002022840302c04a1010030128443c0008a0f0f080228501c0018a150408002858180000a120e000024301c4804a16040103283c3c1810a110f02002858101000a100e08002850101c14a140409032858100c04a12080b01284c1c2800a110b0a002424343c109081308032424501400a11090806284c300000a12090a0028481c2414a110e0103242450080ca100e07012844242810a150506002840301c14a100c090328442c1018a150700022848340800a110c08002424442c0090913070028442c2008a110d040228442c1810a130906002850200c04a120a0701243018381c90a1200052424481014909120801243810400490a13030028482c1008a13090501284c20140ca120a0602242c2c3c00a120a05032430204004a13090402244000242090a0e0d00201050101090b090a0924282c301c90d061001243c083c0890912070220183c002890e04070a2024104c04804130901242444240890f030f00242830380c911000d00
set_option maxHeartbeats 1000000 in
def dst4 : {v : ℕ // v = encoded key4} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key5 := 0x2850043414a0d140701283848041ca0e0e0f01241c503400a0d1304062834501010a0e0f0e002834482c04a120610002838303c14a0e14010324282050149071609002840284000a0e1404002424344c00907150b00283c400020a110810002850083808a0e1402022858002c04a0e140301241c483c08a1501060828344c1414a14030e00283440241ca13040f012840202c24a0e0e070928441c4008a0d1308022840244008a0d120a022844183c14a0f0a0f0524205c0804907160801284c0c3810a0d1306042834442c0ca0d130703283c303c04a0e100c002840203c14a180001032854043008a0f130002285c002000a0e13060028383c3404a1800040024204c0824a14020d03283c343800a0f130200283c4c0404a15020c00285c000c14a180002022860000c04a12060f01284c0c3018a0f1100062858042800a0e110a0028384c1404a0e120800285800240ca100a0f01283c3c0820a13050e0028384c1008a180102002860080000a101200002838480c14a0e0e0d032420443c00a15010806285c001010a12050e042424344804a14020a062854042810a0f0b0e0428383c3008a100b0e00241c54200ca17000503241c501c18908160203284c102020a12070e00285c041800a11090e00283c383000a0f1204002848183808a0e1206022838382c14a0e120503241c502410a0f0b0c0628500c3008a0f1202022420540814a120803092438044418a0f0d0608285c041404a13050d012840243414a0f0c0d03242824481490d05130028441c3018a170104022854082808a101100022838441c0ca160208002838401c14a0e100903283c3c2800a0f110600
set_option maxHeartbeats 1000000 in
def dst5 : {v : ℕ // v = encoded key5} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key6 := 0x2c5c281c08b160d05022c58301410b160c070228401c4c0cb170b04032c5c28180cb170b05022834540018b160c0603284c101030a0d1010002838284020a0e160000284018441ca0c1607012418602004a1305020c28480c3028a0d0d11052830443c0ca0c130d012850003c14a0c100f05241c404c08a0d11040a28382c4810a120512002830483808a0c160602285008142ca0c1605032844144810a0f0b120028304c1820a0d1604002854003c04a0c150901283050141ca0c140b012424305400a0d0d10062850044008a0d1602022834480c24a0d160301284810242ca0e0c090b283c244810a11071200284c0c4404a100912002830541414a14021000285010042ca0e0e050b28343c2028a0d0f100228304c3008a0c15080228382c4414a0e0d11012858000c24a0c120d0324185c2408a0d110e002834384010a0c1506042830502808a0d100f01242034500c9090b1502283c243028a0f0f000a28401c3028a0c110c062838480020a0e0e1000284810440ca0e0c11032834540810a0d1506002854003808a0e1500022850043c0ca0c130b032830501c14a0c1409032420600004a1105100628304c2018a0e1502002848144404a0e150101241854300ca0c120b052844143820a15010e002834541404a0d120c002834401c24a0c130905241c444408907130f00284c0c4008a0d150402284c104000a0d140800284418440ca0f0a1103284820042ca14020f01283c243820a0d130a00284818142ca10081103243410540090b081500283c304000a0f1400002424341834a1207030b2838302c24a0e1003092834441820a0d0f0e042430185400a1109030b
set_option maxHeartbeats 1000000 in
def dst6 : {v : ℕ // v = encoded key6} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key7 := 0x2c5c183c08b121505022c50283420b140a0f062c640c300cb150910032c483c3814b140b10032c48483004b140d0f002c68082410b18040d042c4c342824b1b0302052c503c0824b120f0c072c48502004b16090f0028401c5800b121009082838285808a0a160e022c6c0c1c00b150b0f002c4c403400b131405002c50400420b18040b062c640c2814b130f0e012c680c1418b121305062c48501c08b18060d002000603808a0c0d0f0b2c504c000cb131404012c60143408b131403022c50303c08b12120b022c4844201cb12110c032c48402c18b1a0409002c6c0c100cb1b0500032c60200420b1212070628285c2c0cb15090e052c50343804b141302012c54480400b131209002c543c001cb13110407282c602000b121209042c542c3804b131306012c5c183014b19040a032c4c481014b131208012c4c382c18b1a0507002c68101c08b141205002c5444000cb130f0c032c4c441418b151000052c68180410b140c0d0424144c3824a0e090f0b2c50440814b1a0700032c68200400b161001002c5c1c201cb17070c032c50303014b141107002c68181400b141009002c4c441814b151102012c6814100cb13100a032c681c0408b1a070300282c5c2404b180607062c6414200cb131108032838244820b1a0603022c641c0814b17070a052840205000b150f0205282c5c1c0cb140e0706282c50340cb190704032c5838080cb160d070028304c3800b180a050028305c1404b150f04032c5c241814b150d06052844144c0cb180a03022c5c24200cb150d08032c60241408b170c030228480c4810a0e0d12002830503000b170b06012c582c200cb160d0403
set_option maxHeartbeats 1000000 in
def dst7 : {v : ℕ // v = encoded key7} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key8 := 0x2c405c200cb111707002c405c1c10b1d0005002c70000c18b1c0009002830480838b150712052c404c3814b1d0002032c58201430b101607062c5c14202cb1d0100032c485c0804b19030f002c6c002c08b11140d002c48480c28b10140d042c4c344804b111706012c64082024b140912052c5c184400b111609002c48500420b101609042c4444400cb111704032c6c042c00b11150b002c70002004b180410012c40502c18b1a020d002c54244804b11130e012c502c4804b131600012c4c384400b131601002824642c0ca0b1214002c541c401cb111504072c48580410b1c0007022c4c2c3824b11110a092c6804300cb111608012c48404004b12110f0028342c5c0cb160811002c6c0c001cb130b10072c44443c10b11140c012c50243c20b1c0107002c50304400b121605002c640c3804b11150a012c5430082cb18030e052c44581c08b150a1100282c680010b1210070a2c5424202cb170510032c4c344408b11130d022c48581004b18050f002c60103c08b121603022838245c0cb11110e052c70041804b170610012c44482420b19020b062c70080410b140a11042c4444301cb131500032c54244408b111509022c502c4408b11140b022c48383c18b12120d002c6c041814b111506052830480c34b130e10012c6c082400b121507002c48403c08b1c0205002c444c300cb111508032c7008080cb19040d00282c680808b1a020b022828642404b131502012c581c400cb11140a032c680c2c00b12130b002830345414b130d10032c48541804b17070f002c50500004b1c0303002c70100400b141401002c5c143814b11130a052c60143804b150a1001
set_option maxHeartbeats 1000000 in
def dst8 : {v : ℕ // v = encoded key8} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key9 := 0x2c44385014b101902052c4c285410b1a00100128244c5414b160413062c4464000cb0f1908032c4c2c5408b0f170d022c3c602c08b101907002824702000b101011082c4c244824b0f150a092c54185014b160514032c44481430b1a02020b2c68001c28b16040f0a28206c2414b17030c0b2c48385004b10150f0028205c4018b14080d0c2c48305014b1902110028342c6404b160411082c4064100cb170513002c40641408b101410012c40600c18b101809002c5c0c4814b0f150e052c4834500cb180312012c3c583410b120f13002c68003c08b10160d002c3c54301cb150714032c54205004b130c14012c40444418b10170b002c60101430b1014070a2c3c5c2814b111112012c40443824b0f160c052c68043c00b111211002c78000400b121801002c6404400cb130b14032c5c0c4418b140914032c40602004b1b000d002824584808b140813062c5c0c3824b111502092c40541824b10150e012c4c284c18b160713002c48303c28b101605082c4c44002cb170310072c404c400cb130d13002c6800380cb111805002c40503c08b101807022c64042824b110f12052c64084004b10170a012c4060180cb10160c012c68002420b120c11082824603c04b1111080b2c44601004b150913002c44600c08b140b13002c50204420b180411002824682c04b170512012c4c284024b10130a092c58143428b130a11082c40483c18b1a000d042830303838b15070c0b2c483c4804b11130f002c40543408b10170902282c385818b160a010c2c64043814b111702052c485c000cb111210012c68003014b10140e032c40582c08b121011002c6404301cb110f1007
set_option maxHeartbeats 1000000 in
def dst9 : {v : ℕ // v = encoded key9} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key10 := 0x307820041cc161409072c386c0c20b140618053060384010c16140c043078182c04c18100f013060382c24c16140b052c385c4804c1a0a0f052c48286014c1f09000230781c2800c1d080c003060383c14c1a0c0f01306c2c3800c190f0e00305c4c3008c1715080230684c0800c191404002c4c286004c180e0d07306c243810c171506043064500c04c18110d01307818240cc1c080d03305c443018c1f07040230683c0820c1b0a0e023068301c24c1a1001072c38604004c1b0d0208307030041cc18140701305c4c2018c1b1100023068341820c181308022c482c5c10b0e1b07042c3c6c1c00c18100b052c406c0c00c1d0908022c3c6c100cc1c0b090130643c2810c191106042c3c5c3c00c1c0c07012c6c00082cc1a1005032c38642418b0e190b042c3c603400c1b0d08022c3c584004b0f1a08012c44680400c1b0d06042c68004400c1b0d07032c5414501cb0f1904072c443c5408b0f1511022c501c5418b101014052c58185400b120e1500282c38640cb0f1312052c600c1834b15060c0d2c58145408b0f1a07022c58103430b101a05002c4434501cb170314032c4c245418b0f1a06032c40640418b101a02032838246800a0b1018002c3c5c3804b0f190a012c405c0824b180112052c54185410b101a04012c40484c08b101a0302282c30542ca0c0a18082c44405004b0f180c012c54205400b130c15002c40404c18b101411002c44344824b0f130e092c482c501cb101312012c48345408b0f160f022c48305410b140a15002c3c4c401cb0f1510032c3c642408b111113002c60044418b101113042c40403c28b140815042828445c0cb0f190605
set_option maxHeartbeats 1000000 in
def dst10 : {v : ℕ // v = encoded key10} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key11 := 0x2c34782400c170d120830840c0414c15190901305450440cc171013012c34605004c14180b053054542028c151510023058640810c16190600307c08241cc21020701306048042cc1e040f01307c0c3404c15170d013054602c04c16141000308010041cc1a0a13012c30742c10c1519080230584c4404c161905012c34782004c180e130130840c1800c1b09120030800c2800c1d0610003074103c14c190c1301305848242cc180c130530544c4018c1d0510023054504010c15160e0230780c2c1cc1e030d052c38545804b0d1b0f00307c0c3008c15170c022c4c20680cc161803053084140800c190d120030800c2404c171803012c38781004c1911000a30605c0008c16170a003058503c04c16180701305c3c4810c15150e043060303c24c180c110730702c0028c20030802307810340cc1618050330642c4810c15170a04306c20440cc1f040b01305c3c3028c15150c063054582818c1c071002307810241cc1c060f05305c5c0810c17170600307c140c1cc170f1105305c40440cc180f11013080101c04c16160b012c40406004c190b0c0a3060540018c17160206307018341cc1e040b0530741c3800c17130e003060344414c20040602308010140cc1a0a1103305c444008c1717040230801c0008c1d060e02305c483c04c1e060c00306038440cc181601032c58106004c170f0e08305848341cc1c080f01306c244008c191500023080141008c17140c003080180808c181602023080180c04c181603013064540800c17150a00307c142404c191501013058581c14c16160903306c2c1028c190f040a306c203020c180f10023058542c0cc17160701
set_option maxHeartbeats 1000000 in
def dst11 : {v : ℕ // v = encoded key11} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key12 := 0x308c040800c190b16003060345800c141b0a00307808242cc141c050330583c5810c13181004305448540cc131a0d032c44287014b17001a033064245810c131b0a04307c084000c14190e003070185000c141a0c002c44307004c160e1507306c241038c13171006305c385808c161b02003058445404c161b0101306028541cc22000305305c345810c13190e0430602c5810c131a0c043084002c04c141b0901308000340cc1e021103306c144028c15131402304c603020c131a0a06304c682c14c16121400305058242cc220007013054544800c151b0600308000241cc14180f013054445018c13190c06305c305020c141b0802305840540cc141a0b012c4c186c18c151902083058481c34c20000b0530740c3028c151b04023088041800c1b0814002c307c1814c141611033084042800c1d0512003070144c0cc180d1501307010441cc1414110730545c1028c1b0714023084002010c17101400307810142cc1c061301305c4c0830c151112083054584000c151a08003050544414c14180e0230740c4018c190914063080043008c14190c023068285000c161a04003050681c14c141a09032c3c486400c1d030e083084042404c151511013078104000c180e14003058484c04c161a030130840c0018c170d14063064305000c1613120030880c0404c151a07013068300c34c14160b09307410440cc14190b03305c3c5008c17190002305860041cc14160f0530544c4810c171902003084082000c1c0712003050642414c1b0813012c34644c00c141809073054641018c190b140230602c4028c180d14023054583c04c181800003058404c14c20020b01
set_option maxHeartbeats 1000000 in
def dst12 : {v : ℕ // v = encoded key12} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key13 := 0x305c2c6018c131714023064206010c121d0a043090000000c180c1800306028343cc121c0d0330642c1840c1d0112083070145800c131a10003070105808c14141602308000142cc1a0617053064246008c151d0002304c701020c131c0c003058386010c121a1004304860441cc121c09073054740800c131b0e003054740404c131d09013050545404c141614003048682c24c141c0107305c4c0038c170d180230486c3810c180b18023078044c0cc200010002c2c784004c121c0b05304c5c2830c150f16083050640c2cc151017053068183c34c121a0f05304c545018c131d0802306c105020c12190e0830486c3414c1a0717033068205c04c16101701306c145810c131d0604304c741c0cc13181202304868341cc1e02130130543c5028c1519000a30700c5018c141d04023078042c2cc131a0f013078100c34c14121507305c2c5820c1b071600304c544c1cc131b0d013060245424c141c0206307010540cc14141503304c544028c1d0314023074105000c161116003064285c04c170e1701308800041cc180a1705304c544820c131b0608307c044404c1417120030504c5414c1c0515013080003c04c180c1701304c642028c13191002307c004010c14151402304c681c24c141c08003050680c24c141613013054445810c13171204305c345c0cc15131501305060142cc141c030530546c0018c131b0c023054505000c151c04003068185020c1e0111052c383c602cc180a0f0d306c143830c170f1600308c000808c151c0202308c000c04c151c03013068184c24c141c0701304c5c3028c230100023084003000c1e0312003058405808c14181000
set_option maxHeartbeats 1000000 in
def dst13 : {v : ℕ // v = encoded key13} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key14 := 0x3474404c08d24070b003468682410d1e0e13023058387000d1b1312053470640814d1a190c033468602420d24060b023060287000d1d13040b348c203400d1c1907003468583c18d200c1100346c5c3804d1b190a013468642c10d1d1211003468603410d22080f0234743c302cd250704033060247008c122106003474540824d1b130e09348c1c300cd1b190803346c602c08d1c170b003484242824d1b150a0934901c1814d240902053488283400d2014010034783c4408d230e0100347c54000cd1b170c033470503c08d1c1807023484243814d1b150e05347c384004d1c170a013490280c08d22100100346c54301cd230d0003347c540804d1d170601347444400cd1d1704033480303c08d1e1603023480400c18d2010090030487c1810d1e120b0230504c6008d1e1207063054780000d200e0706305440640cd210d080334803c1814d1f100a033480382014d20100603304c5c5404d200e09043048782808d1f110803347c441c10d200f080334803c1c10d1f10090430506c0028c121d06083058346414c121913033058304c34c1c021507306c240840c1d010e0c3050545800c131e0800307c004c04c180b1901305838640cc121e0903304c4c5028c190718063054580838c150e160a3068186010c121e0804306028640cc141e01033064242840c131516043058406000c141e04002c4c18780cb17001c013048703808c131e07013048604c14c141e03013078045008c1a071802306c103c34c141317032c2c7c3c00c121a110330740c2038c131b040a3048742c0cc1e0214002c287c301cc14121705304c50541cc13181301307020043cc160e0d0f
set_option maxHeartbeats 1000000 in
def dst14 : {v : ℕ // v = encoded key14} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key15 := 0x348c10282cd230412033470385c18d1e0c170234743c203cd191d0407346c740c00d191b0f00346850580cd191c0d003498082c08d1c101702346c740804d191912013484185014d181912053460682c28d181a11043070087000d19171403349c0c0c10d1d0d17043470700004d1b141500347c2c5804d191d0a013494083014d181d0a053468601430d200a1500349c0c100cd27050003347c28580cd270305023460703410d22061302303c88241cd250502093470445804d191a1001346c6c001cd210714033480245408d25040d0034743c5804d191b0e0134606c3814d1a1d0403348c24002cd191d08033480203430d24040f0234703c5814d191812033468604400d1a1c09003478381c38d1e0e15003058307808c10201000346c70080cd1a151403348818480cd191a0f023488201430d1a140d0c3468582430d1a1613023464682024d191c0a03303c7c4414c1d001a02348c14400cd191910033480204c18d1a1a0d003498101c08d1a1c070234646c201cd191b0c0334743c5408d25050b00346870180cd25040b023488184410d1c10150434841c4814d1b1b0205347c285014d260700033498200400d2208110034645c401cd1b1314033490102c18d26060500349814100cd25040a033470501430d26060302346c544804d1b1b0601348c183c08d1a1b09023480340c30d1c1014053470600420d22060f06304488140cc101e120234783c4c00d1b1a09003468603c08d1c1a050034743c500cd1d1900033468584410d1a1a0b0230485c6404d250506053468681c18d1c141100348c1c3804d1d190201346c584004d1b1a0801346c544408d25070700
set_option maxHeartbeats 1000000 in
def dst15 : {v : ℕ // v = encoded key15} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key16 := 0x3460602c38d1c10190030388c3c0cc18082000349400381cd220314073494084400d1d0e19003480185c18d1816170634644c601cd1915180334742c6418d191f0106349800380cd181f0b0034a0001c08d18200702303c785c04d1f07160934687c000cd171c12033468506004d181a14013468600c38d26000908348c0c500cd171f0c03345c6c4c10d1b1119023460645408d28010700303c805000d181c110034644c4834d2105160534686c002cd230210093488105410d181e0d00349404400cd171d10033464605400d181d0f00306c087808d1a1a010c345c7c2814d19171601347c286004d181f0a01345c684c18d26000c0534742c601cd1f09180334a004100cd191f070034a0041408d200917003488181c38d22061500345c742824d171b12053488145408d1b1e01003460781420d28020500349c0c001cd1b0f180734a00c000cd2106160334a008080cd181f09023460605410d2008170234841c5804d191f060134607c1814d171e0c053460704004d280303003474386004d181d0e013468444c30d191a050c345c74301cd1b1118033460701c28d1a1e0104349c041814d2303120534801c5814d26010c03349c082400d191e09003488104c18d181e0b0234606c4408d1c1117003468585400d1a1e0500346c3c5824d191516053470345824d22051403347c285c08d1e0d17003490083c18d181e0706346c3c502cd1b19000b3498042814d1d0f17003468780c08d181c0f0234645c2834d23030e093480245804d191e08013468700420d181e0904348c0c401cd1b1d00033474305c18d1b1017063470500c38d18181306303c78540cd27030205
set_option maxHeartbeats 1000000 in
def dst16 : {v : ℕ // v = encoded key16} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key17 := 0x3460546814d161d1403345c881c08d161f11023458803c08d2402150034840c502cd1d09180b3474346c00d17210b0034605c6408d1c0f1b003478286c08d1a121b02346c346824d1f071a05345884201cd16210c033458802024d191619003468406c18d26001100345c84101cd192100033494044c00d171d13003460606004d181917003490004c18d1c0c1b063038845404d1b0f0e113458842c10d161e1203304c3c8414d161c0d0c348c04402cd230114073464840408d19210300346c406c08d17200d003488084c28d161a130a3458744c10d171e11003460586410d1c0e1b02346464103cd1b0d180b345c705004d171f0f003490004420d2008190034586c501cd250012033034844820d220517003458803410d22041702346474002cd21051803345c6c5408d1721090234801c6408d290005003458782c28d161e1104345c5c5824d172106053468506400d1a20010034a404000cd1721080334a4000c08d182105023470500440d1a16051034980c002cd20051609347828680cd1a121a033458703c28d181a15003070007808d1913100f30405c4048d181817023474346804d171f0e013460645804d171e100134a4080400d1f0a19003468406420d161c1108347c1c601cd191f0007348c0c5408d19171700347430680cd1b101a03345c685410d1b1219003460583c38d26000f02345c74202cd171b14033484145c10d1f091902347038680cd192005003040647008d181c050c348c0c2834d1f07120d346480080cd17200a0334684c6408d26010f003490084c08d1e0c190034742c403cd1917080f3464801004d2107170034900c4c00d181b1300
set_option maxHeartbeats 1000000 in
def dst17 : {v : ℕ // v = encoded key17} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key18 := 0x387c643028e2709100638903c5008e2419000238a0283c04e201a0f0138a4241820e27090e0838a4283000e24190200388060242ce2a0a030538844c5018e2311140238a8300c04e2214130138943c4800e211b0a0038a8281c04e2410130138a4243008e290f0002389c4c0008e211b080238a4302000e261502003898381c24e2216070934585c6428e23110e0834644c7408e24100b09388c541820e25130a00346440583cd1619100f38904c3008e2415080234588c1418d161f1300346c3c7408d172307003458881420e2413080634588c200ce24120b05345c8c100ce24130905345c8c1408d171b17003458785004d16220c013480201c48d1a0e190c345c840824d17171a0534605c6804d171a18013460880014d19220100346c34701cd151d14073480106024d18151b043460506c18d1818190034547c4814d15210e053480146814d1d0a1c0534586c5c10d161d150234840c601cd15210c073458843804d1f091b0034604c5438d161c16033490005410d16220b0234645c1844d151d120934781c602cd1a111c0334684c6c00d17220900349c04002cd1d0b1c0334547c4418d23031700347c206c08d19141b023458685c18d1622070634547c3824d23011605346c387014d220318033454784420d16220a033458801c28d1822050034547c401cd1b0f1c03345c5c6418d1c0d1c03346088080cd171c15003458882410d161e1302346c540844d19111a0934801c6804d172208013484186400d1e0b1b003470382c48d18220302345c7c102cd171918033484146408d1b111b003490005014d2401150230388c4800d181809103464546804d171b1601
set_option maxHeartbeats 1000000 in
def dst18 : {v : ℕ // v = encoded key18} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key19 := 0x38ac141820e1d1d1204388838542ce1e1a1503388c3c6008e21131802387c801010e2c0508023898204c24e2c06030538747c2820e1d1f0e0438a0204c04e1e1e0f013894285818e2c090002387c585c14e2906110338b0181c04e240e17013894345800e1f1f0a0038b0240404e211417013890305c14e2c080103387c741028e1d1f0c0638a8143810e270814043878704808e2c080400387860541ce2c0605033884545800e1f1b120038ac142c0ce1e1f0c0238b0200c04e221217013874744018e2709140238a81c3800e231c000038ac182c04e260b1501387860442ce1e1c090b38942c5810e1f17160438a8183808e1e1e0e023888740800e1f1c1000387c684c04e2018140038a8200c24e1e181309388c445800e1f1d0e00388c3c5c0ce2113170338a0204808e20171501346c348408d1527050238787c2414e221117033888405c14e1e1c110338ac200818e1f1f07033898305000e201e08003884542038e2b07040638a4183818e1e1b120434800c7814e201e030538a01c3424e20141606389030541ce1e1e09073884445028e2b0b0002388c385818e2b0808003884585000e2019120038a8203000e241a00003878782c14e28081103388c442038e2b070802387c684808e1f1e0a02389c2c4800e211d060038ac201c04e240f1501387868441ce20181301387c5c5018e231b000238ac280808e201714023878703c14e221c0103387c6c4008e1f1d0c023880741018e270a12023894440830e211b020838a0202c24e2014130938a41c3018e250d140238a8242800e25180000387c742018e2115140238a42c0820e1f1d0a04388070141ce201c0b01
set_option maxHeartbeats 1000000 in
def dst19 : {v : ℕ // v = encoded key19} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key20 := 0x38708c2018e2e05020038a8104c04e22101b01386c7c4820e1b210e0838708c2414e1c2012023874742038e1d23080238b4082808e1c211002389c185c14e1f220103387080242ce220e1b053450a41c00d13280d00387c586808e1f22020238b008340ce1c220d0338747c4800e1d210e00387c840018e2b0310023888446800e1d201000388c2c5830e210f1a0838a4185000e202102003878880c14e1c2011033874646018e29051402387c606000e1e1b1600389428640ce2a041202387c543840e1f151a043898246008e1e1918023874882808e2d040800345c50880ce2a04090b387c4c6028e2509180638b00c3008e21121a02387c740830e1d2106083874882010e1d1f11013870704c24e1c200b0938843c6028e1d1d14023894306000e1e210a003878586020e1f16190338a4144c0ce2d0406023870803c14e240c190338b41c0008e1d210c0238a4104020e2c03080638a8144404e29061301344ca0280ce240a150b3874645820e2d0702003870803818e2c03090538b0102c04e260a1701387c5c6008e1f21040238b4180808e1d1e120238786c5404e1e210901388048641ce1c1e110738ac143800e1f191600388050640ce202001033874842018e1d1f10023884506000e1e1d1200389830143ce2a040b0938a4144810e1d210a0438b0102808e20200202388c540038e211f0002388c406000e1e1f0e003888780000e1e1e10003878605c14e2210190338a41c4800e211f020038ac10340ce1d200d0338b0101c14e2c0409033878704c04e1e200b01346838880cd1e072102388050343ce220e170938a418242ce1d1a13093880485c24e20161701
set_option maxHeartbeats 1000000 in
def dst20 : {v : ℕ // v = encoded key20} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key21 := 0x3444a83014e1a240f0538746c6800e1d250600387c547404e1b2311013868804030e1a240c0838b000440ce1e161d033884347028e25091c023870941018e27061a0238b8002c04e26081b0134585c8c00e2b010a0c386c70641ce1c250901344498580ce28040d0f38bc041008e1d2504023878547414e2f0201033444a0480ce1a20110b386c6c5830e1b250a04387060642ce2a02150338bc0c0008e1b2114023474189014e1a20130938bc0c0800e2d010e00387c50740ce1c250703388040741ce1a221107386c746018e1b23100238ac084c04e2a031501387890040ce1c1e17013450a80014e1f111a0c38a0186000e1e24040038941c5038e1d1f040e3880507000e1c2014003878606c04e1e2403013880447414e21101d03387090141ce1c240b013874706000e1d24080038b8042404e250a1b013890283c44e1c1a110f3888407000e1c22100038b010042ce280417053888306c24e1e141b0938a4145800e1f2302003874901c04e1c1f1501388c343048e230d1c02386c805010e2b02120238b8041c0ce2e0208003444985014e1c1a1907386c8c3810e2b03120038a8105000e202200003870901c14e1c2409033878602c44e240a1b053874646810e1b21120438b4100020e20111c0638b8081010e220e1c0438a0185c04e1c220f013874745800e1d230a003878586c14e2e02050338a40c5018e1b1f1406389c206000e1e230600387468640ce1e181a02387870143ce1c1a130d38b4042810e25091a0438b4042414e1b211105389c1c6008e1d1b18023894286808e1c1f140238843c4840e230b1a08388040642ce1c1c1705386c7c4028e1b211006
set_option maxHeartbeats 1000000 in
def dst21 : {v : ℕ // v = encoded key21} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key22 := 0x38902c7800e1b260c00389c106c14e3000020238c0000c04e220e1f013864845028e1b1b1c0638c0040008e1b1e1a0238a8045c0ce1a2117033878507c14e20121f0138843c3850e1d151e083874647404e300102003884407c04e30020000387848742ce1a260d03389c0c6028e1923100a3864904020e1c1b1c023890287808e1a241202388038742ce2a001507387c547800e1b2116003874981000e1c1d1a003870647414e28041a0238a8085c04e1c1c1b01345c509400e1f1114123874587818e1d260202386890242ce28021709388c347800e1b250e0038ac045404e25091d013898207000e1c2608003868982c14e1a221503389c2c0048e23091c0a38688c2830e1e131e083868943c0ce27061b0138844c1850e210d1e0838804c7800e1b22140038a00c6414e1b2017013898183c44e1c20050f38bc040018e1d25000638883c7800e1b2410003868786020e1a231303386890440ce1c2607013884447800e1b231200388c307808e1e2500023870981010e1d181d0338a40c6008e1b1f180238a4106000e1e2502003878700c44e1c2605033444985c08e23091a0c387c507808e1b250d013890247414e2c0012023870702c44e1a1e17093874547028e1d23000a3874900020e1c191c063868943414e1a2214043870683c44e1a200f0d386c6c6820e1b250608386c845404e2c0112003878607000e1c1e18003898186c14e2804190338ac045008e1d191c0238a80c5800e1f2400003868845414e20121e02389c146810e1f131e043894287000e1c250a003870746404e1b240f013870606c24e1c240309386c6c5038e1b250c0238687c5820e25081c04
set_option maxHeartbeats 1000000 in
def dst22 : {v : ℕ // v = encoded key22} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key23 := 0x3c98586410f2e0a13023cc4242804f251b16013ca0486410f24220b023ca43c601cf271f00073c9c5c5c00f25210b003ca0506004f242010013cc42c0814f310d02013c945c601cf252104073c90801c28f30080d043cb42c500cf291118033cc0400400f261a15003c90705410f24200f023cc0283004f2a1c00013ca43c502cf2919000b387c409010f26160f0e3cb8284410f281417023cc0302400f2a1215003ca8384c28f24200d043ca440581cf261f04073c9c7c100cf251b14033cb0600400f261e0d003cc0341804f2d1600013c98781420f241c11083cb8383400f2c1011003cac5c001cf271d04073cb4343814f2d1302053cb0402420f2a1605083cb0402c18f2a120f063ca4542824f2b110e053cb0481c18f28160f063ca8581c18f28180b0638689c3404f29150e053cac50280cf2a150c033ca4583410f2a160a033874507c24f29150c073cac4c2c10f29170b043ca8582014f2b14090438689c1820f2a1609043cac4c2814f29170a053890287c04f29160c053ca8503014f2a150b043890247c0ce1c1b1d013884348018e1f132002389c107010e192414043898106c24e1a1c1b093864804c34e24071d09387c448018e210f200238687c6810e2011200238a8086000e1e26000038a8005c14e1a201903388828742ce26061d03386c9c1018e27051c023864885818e19260e063870586c34e1a241301388c247820e2b011600388828643ce1a26070938a4044038e2901180638785c7800e1b201800387090042ce300001033864944018e1b2708023884306040e1a1d1a083878547c0ce30000400386880343ce1c1a1d033864943820e1b270604
set_option maxHeartbeats 1000000 in
def dst23 : {v : ℕ // v = encoded key23} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key24 := 0x3ca4387014f221f18033ca0487004f222410013cc0184c08f241a1b023ccc14200cf290f1c033c9c507004f222312013cb0306400f241c19003c90941804f231e18013ccc280400f26171b003c90585c38f2224070a3cb424600cf25171c033c94900410f242505023c98486c28f2a0e1b023c88706420f2c0a19043c9454701cf252300073c98485c38f320605083ccc1c1804f330902013c9490080cf22250c033cc4181c28f320703083884309808f22240f023ccc1c100cf27131c033c88882430f222213023cc01c4804f272200013cbc1c500cf232508033c8c844c00f23230f003c8c901420f29101b023c90900c18f242409003cb420581cf221d18073cc414301cf212310073c8890380cf241d17003cc8182c08f26161b023cbc241834f212112093cb81c501cf222114033cc0184410f28121b023ca838680cf222212033860707838e172c0d033c90901410f242407023c987c002cf24191a053ca8406400f261819003cbc1c302cf2b0b18073c9c4c6c10f252307003cbc204c08f24230b003c9c546804f232112013cb0285c18f241e1500385c80742ce172c0b053c948c0c10f231f15023cc4203400f2c0d17003c98880410f222211043cc81c200cf29101a033c9c84000cf252304033c94840824f25171a053c90745804f24230a013c8c84202cf310b00073c98880c08f241c17023cbc244804f272102013cb824500cf27141a033cb4305400f24210f003868748404f27131a053ca834601cf242306053cb424501cf231f14033c90605c28f30080f023c8c745814f23230a053cc01c3814f310e00013c8c6c502cf310904073c9464600cf23211003
set_option maxHeartbeats 1000000 in
def dst24 : {v : ℕ // v = encoded key24} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key25 := 0x3cac24701cf211d1c073c8094500cf212119023c88a0180cf202612033c88980c28f2e0619043ca43c7804f21270e013c8480680cf21280a033ccc083410f320311023cb8206400f222019003858b83808f2b0d08133c94547c10f231b1d023c809c3c10f340309023cd0102400f2a0e1d003c945c7804f212316013ccc083014f221d1c033cb81c6408f22270b0038589c7008f20220f0e386470940cf31030c0b3c80905410f221e1b023ccc140824f25131e093ca0447804f212610013c90980014f24181e033c9c5c104cf251510133c88685440f2a0a170e3ca8347408f212217023cb4340844f211f1a053ca03c7814f24171e053c84746824f2f0516053c80944814f340506013c889c2408f21260f023ca0487400f242605003c8494202cf310310073854a85818f221a1b0a3c94547814f21270a053c889c200cf340702013cd0180c08f242603023c9494000cf231b1c033ccc10181cf32030c073ccc1c001cf2d0718073c94940804f231d1a013ca430682cf2c091a05387c409c04f330504073c84845c10f2d0919023cc4104410f28111d023c98487420f202411083860b81808f2d07120d3cb02c6804f232608013c84983410f26151d023c90585440f241e05103c848c500cf212510033cb028680cf2b0c1b023ca0407410f22260b023c8c6c3844f33050a013c84983014f212412033ca0386c28f320409083cc424002cf211f18073c908c0428f300513043c90900420f222607063cb41c5824f21250a093c8c60682cf242502053ccc182400f2a0f1b003cb8205c08f2220170238901c9404f2d07140b3c88786410f222609043ccc141814f21211605
set_option maxHeartbeats 1000000 in
def dst25 : {v : ℕ // v = encoded key25} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key26 := 0x3c8474404cf3301080b3c8c547834f1f290a093ca4388004f20290e013cb8146c10f261321023c90588410f202a09043cc404501cf1f2714033c88747804f21201c013c90a00400f221e1d003cd4041814f310316013ccc00381cf2d061c053cb81c6c00f2a0d1f003c88607c28f201e1d083ca434800cf231920033cc008581cf251421043c98488410f2e061b023c7c846824f1f290e053c7c983034f32010c0b3c98408024f222907003c84a4101cf1f290c073cc0200440f280c19103c88a40c10f1f2615043c80846c10f20221a033cb0207410f320213023cac2c7804f21290a013c9c488004f202712013c7c9c302cf270f20073ca0307034f2c091d023ca0306c38f221a1f063ca42c7824f1f2516053ccc10082cf330210013cb4186c18f211e1d043c98407c28f340205083c84a42408f25171f003c80905c08f20280f023c8c6c7804f21211a013c80a42814f1f2614053c8c707400f232805003cd0100420f20201b063c7c8c4834f33010e053c88684c48f24181f023c7c9c3824f350502013c80984c08f222809003c8c94002cf1f2710073cb4246c00f21270f003cd00c2c00f2b0c1d003ca8287420f202809083c84941834f1f2316093ca0347824f232600093c7c983c28f221a1e073cd0081c18f280e1f063cc40c500cf2f0518033cc408481cf1f2612073c80a03410f28101f023858a86000f211f0e113c909c0804f212218013c88a02004f212611003c98406c38f340209043858b05000f231b0c133c905c7c10f21280b023c90506c38f20280b063c8c5c7824f1f2512093cc0145804f252600013c9c487c08f252601003c88a01c08f241a1d00
set_option maxHeartbeats 1000000 in
def dst26 : {v : ℕ // v = encoded key26} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key27 := 0x3c94508c08f1f2815003c78986410f261223023cb4147814f1f211e053ca430880cf1e2914033ca030881cf201e20053cd8002400f2a0c21003c7c9c203cf310118033c78946814f1e2b0e053cd0004400f2e061d003cbc0c3844f212b02053cc00c6804f232a00013c9c34604cf1f231c033c806c7438f221822073ca8288410f1e2a11043c8c548824f1f1f1e093c7c986004f1f2a1001385c889000f2c0613123860c40404f2119200b3c84ac0c10f2d061e033cb41c7804f212b06013cac288004f202b0a013c84ac100cf1f2b0c033cd8040814f212b05023c80707c28f2c081f023c7c9c5804f1f2912013ca4288024f2a0920073c88900440f300219043c8c54604cf212108133c8c5c8814f1f2b0a053cb410682cf202b06053c7ca83c08f221d1f003c9444604cf270d200b3c9058880cf21201d003c9c3c8814f211f1e013c9c40880cf1f241a033c88608420f1e2419083c7c7c702cf1f29080b3ca4308410f300319023c9c346844f2f031a053cb814700cf251422033cb0187420f202a05083c846c504cf211b20073cd0003c08f222a03023cb01c7814f201f1e053c9c488400f212a09003cd8100400f261421003cb414701cf1f211c073cd4042c00f2b0b1f003cb4207400f20290f003864c00000f201c1b0e3c9c347834f330112013c8c688004f20231a013c7898581cf1f2a0d043c78905c28f1e280f0a3c8ca4000cf1f2518033c84747c10f2d071d023c905c8408f202517003c78984430f20201d043c8c546844f1f270a0d3cb0247804f212a08013cd40c001cf1f2910033c78985420f202811003c7894502cf2b081e073c84a81410f212a0702
set_option maxHeartbeats 1000000 in
def dst27 : {v : ℕ // v = encoded key27} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key28 := 0x409c94402902d171c0240c438681902e23020040e0380c0502c1a1b0140bc6c003902b191c0640e030140d0360a110340a498340d030121a023c885ca00cf1e21240340c440640d0340e140040a094401903710040040a088541d02e141b0540dc34280102b1f160040b0900c1502e2201033c74c0181d02822130940c844580102b20140040a870641d03012190340b0880c250340e130140b880041d02a24090740bc54600902d19180240d43c380103319020040c048442d02c1e090b40c45c3801031190a0040bc6c182102d19120840b4703021030190c0240c45c281102f190e0440c064281102f1a0c043ca4308c09031150c0640c458281902f1a0a0640bc682c15030180c043c74a85015030160d073c7888781cf1e27190240bc60381902f190d053c9054900d030180b053c84b0140102f190c063cb8086c29030170c063c74946824f1d2b0e093c8470880cf212c02033c98409014f1e2b11023c80788410f30021b023ccc005400f30031b003c80b00c18f202c09003c7898680cf2b0a21003cac208410f231823023cc0005c28f1e2a13023c984c8c00f1f2619003cb0208004f202c08013c80708420f1e221d083c74a4501cf2f031c033c749c5c20f211a22073c7c807c18f1f2c07063c80807c08f202c07023ca4246844f1f29060d3c84788004f20211e013c88ac0c00f1f2a11003c78a02c38f241623023c8464604cf2129000b3c847c7c00f1f2717003c7cb02410f271023023858948800f1e2215103c7c946804f1f2b0e013cb80c701cf1e231c073c8868880cf1e2a12033cb0187c18f2e041d043c9c4c205cf1d27140b3ccc005004f1f291300
set_option maxHeartbeats 1000000 in
def dst28 : {v : ℕ // v = encoded key28} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key29 := 0x409898343d0281c1f09409cac201902b19200240c438780902a1d1e0040c830740d02628150340a0747c1d038051105409c9c203902d15200240e018242d02e101f0940d818541d03408190740a0886c050282a0b0140c42c6831033091a08409c80741d02728130140e82810010320e1c0040e8201c0502e141f0140e8280c0502c181f0140988c682102c1520063c70cc181503a080503409ca8241d02629110540a0a81c150282a090340bc3c7821029290a0040e420300102e151e0040e020400102828100040e0182c25026281305409c8c681102d171e0040a08c6405028290d0140e41c300902727140240e0183c150340a190340cc346801029211a0040bc487809031101c0040dc2c08310291b1e083cbc048c00f1d25230040b448742d026270f0b4098a0441d02c161f0540e4242801037091200409ca0440d02a28080040c8306c1502a2803053c74c824010390d020040a0a42c0d02c181e02409898442d030101d03409ca430190310f1c0240b458780902b1c1c00409c8468210350b160040a0a01c250262613093cb4109400f1c310f0040a08c60090390c040040e4280c1502a28060240e42c180102b27060040b0506c35028201b0540c83c680102a1f1a0040b098040d02822190340e42c100902b27040240e428180902f141c0040d8204c1502c26030140e020340d028280d03409c846029027270c0a40ac68740d02e161c0040a484284102721160c40d8284c050340c170140a46c60390291d1c0640a0a02c1502c181d0340dc24400902b1b1c0240d820441d0320c1907409c94501902f131c0240d838042d02824150340a4846009029270c02
set_option maxHeartbeats 1000000 in
def dst29 : {v : ℕ // v = encoded key29} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key30 := 0x40ec140821035051a0840e81040010262c100040c030841d0282c010740dc14600902529180240b84c88010292c040040d0186c25024261b0940cc3c085102b19220040ec0c20190252b14024090a460190252a160240d4186c1502d1223054090a83c3503604170940cc2c780102d15220040c03c840502628180040c42c80190272d080240a8ac08010262b120040d810542d02a18230540cc2478110272d06044094a0640d0252c110340cc2878090262916004098b42c0d0262a14004094ac283103b050a0040d8280c4502e0e1d0f4090a8541d026241d0340949c68110390512004094ac4c0d03904120240ec101c1503b04090340ec141019025251c064094b040110281f200240e41c0831029192208409c88780903a050e003c6ca88401039030e084090a0542d0282c050340e81c042503b06030540a48c104903b09000240e01450090320d1e0040e810340d0262c0d03409c9468010272b0e0040cc2c740502b19210140b050881903b08010340a4a400290252b0c0a40c03c800903b08040040b840841d0262c090740c0305c4502a161b1140a47480090292b0402409cb020110370616024098b028190320c1e02409c7478310310b1e084094a05c15027241b013c6cd024110252b100640c824683103a070208409888741d02a2a030140aca40009027231c0240a07480190282b0406409cac182102b29020040d8185c1502626190340bc3c801902f1120024094a848190330c1c0040a860841d02c16210340e8182c05030101f014094a450190272b0c0240a0ac200902728140040a098143d026241b0540d420640d0282b070340949460290330b1c02
set_option maxHeartbeats 1000000 in
def dst30 : {v : ℕ // v = encoded key30} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key31 := 0x40e0085c150242e11034094b418310252d120040f010041d02a16250740a46c90090292d0002409cb80819026251e0040c0286c45036041b054094bc28110292d020040c828840d02622210340a45c90290232d100a40b44090210252c140040d418740d0262e0c004090a8640d026241f01408cb448210252b1600408ca4503903b010c0640a0b4001903a031200409c788c150272e030540c028743d0242e0b0940b43c88310271b220c40e804401902a19240240e808242d0242c150340948c801902d13240240ec0838090252e0e0240d8146c0d0272e070140c8207c250242e0f05408cac582103b030e0040d02478010300f220040dc10640d0281d230340ac5c9009025271c0240b05490090272e0602409cb8140d03c040800409098741d0242e0d07409cb408210291d220040dc14640502529190140f00c1c0d034081e024090a06c1503a02110340ac509021024271c064094b8340d026261c0040d810443d03802110b409c7c8811025251e0440a064883103b05010940b8488c0502a1a2301409c6c803903903140240e0084c250281a2309409cac083102f0d22084090b4441503c04060240f010140d0262e090340ac5490190252d100240f01c0009035081c004098b82011026251d01409880841d03c06010340ec0c182102f11220040a0b4140503c06040040a0a0043d03a020b0940d41c3049035071c0240a0b4100902a1b2200409890780902820200040f0180c0502c162301409c8c78010272d0a0040d01c741503804160240e8083c150242c130540ec0c300902721200240d81c6801026271a00409c887c050262d0d0140c820643d0242a1705
set_option maxHeartbeats 1000000 in
def dst31 : {v : ℕ // v = encoded key31} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key32 := 0x40f404280102b17260040b05498010242b1a0040f400240d024291d0140e000542d02a16270540dc04503902325200a40a0bc0009025300c004088bc4425036031d0540c0285c550222c1907409c648841033051e0c40ec0048090282f02004098c020010242e1400409878941d0222e150740a454903903d0104064088ac68210291a260240d4187c050242c180040c8204c5502630030540ec04183103b0112004090a07809024300e024098b8042d0222e110b40f40c00190272f000640f408081902d1226024094888c150232e15034090b81c350263007013c60c0780d03701160c40f00438010292e000040d010643d0222e13094094bc102903d0108024088b458210300b24064098c018090340820004098c0140d0242a1b0140f4041c0d03d02080040ec00440d02c14260240f000340d024300d03408cb430390271f240240d01c800902b16260240e4085c05036051d014088b05c250380219034094c028090291b2501409090841d024300907409c8c20590232f0c0a40c03490090320b220040b8449405025261f0140e8004c150242e1301408c9c78210252f0e0040ec0444050330921014090c02c150281c2503408c9470390252520024090a470090242f10024098707c450261c210f408ca470190232f100640bc4090010291c240040a864940502623210140b0408c35024281d0340f41400090272f04024098bc2801025281c0040d80c6c1d0232e130540bc44286103d05020040bc34901903b01100240d414404902f0f24024090b8242d0282e010340d8147009025271d01409c7490190252f0c02408cac60190232d140640b450900102b182400
set_option maxHeartbeats 1000000 in
def dst32 : {v : ℕ // v = encoded key32} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key33 := 0x44c868742113c10110044d484002d135171c0344c0905c09130280f0244cc6c384512f27120544d48c08151311f1a0544c8706c1913224110044bc8c582513b0f120544cc6c68151332506054088c4580113420050c40ac40a031138140d0c40987c9c0d0271e270144dc64400d1351d100344e06428151341f0e0540f800200113717100744dc6c2c111351d0f0444d07c3419138180c0540a0c000011371b0a0544d07438251351e0c0544dc6834111361b0f0440a450943d0300c260244d46c44191351c1005408cc828190232a1e0244dc6438151351d0e0544d864401d1371a0c0544dc682c191361c0c0544d47434191361b0e0544d86834211361a0f0640c428940d03e00060244d86c301d1351c0e0744d868381d1361b0d0640c82490090281d260040e0006819038011b034090808c3502e0e270540ec00500102631060040b83c9c0d0291a2701409890245d022281f09408cbc5405024291e0040e000443d02c102709409c9410590251f18164098c414050232e170140cc18881903d000c0040e8041c3d03e0204004088a05c4502a1827013c708cac0102531040640f00040010243010003c60cc680502620250340c4208c2502d1027053c9c2cbc010222e170540cc14802903109240640e804580102e11260040a4589c250232a1d0340d018840d02426210340e808143d034041f094094c420090232f14024090888c2503208230540a07098090273003014088b83c350300c250340e40460090232d18024088b0443d02c1227054098888c05024300f0140dc0c70090310b240240dc10700102623220040e008680902e1026024088a06c3503a001503
set_option maxHeartbeats 1000000 in
def dst33 : {v : ℕ // v = encoded key33} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key34 := 0x44b484802d1410b0403408ce0100113a0a190c44d84c840912d2e0f0244f030640113418210044b89c6c0112e2d0f0044e0387c191400a0d0044c470880d1312c020344b4b4202d13711200344b8b81c1914010010044c868880d12e2e0a0344acac582512d251e05450028300513614200144c8587c3912c281b0644b0b4481513a0d1c0344f8203c29136101f0a40907cb415135111c0f44f42c580513b0d1a0144fc24400d12d2d100344c0b0240112e2a150044bcac102d12f2d080344b48c782512d2d0a0944e430682d1380f1e0544d05884111400e030244ec2c403d13315200b44b0b04c1913428010044fc3408251312b020545003418051331a200144e0487401130221d0044d45c7c011312b070044fc24381512d2d0e0544fc480005130211e0144d454800d12d2b140344b0b044211322a050044cca408051312b060144c094184512e251c0344c474800d1312b040344fc400015134172003407cd06011136121f0644f42850151321b200344f0302c3913c10030e44d0607c0912e2a130244d85874011321e1d0044bc88741113e0d0f0044d050743113226010c44d0506c3913024190044e838641112e26190444cc607c19130290f0044c8687c1913e0e0d00408cd82001132181d0c44c080741112e2a110444b4a0542113c0c140544f848140113028110044b49c502d137131c0344b888643113e12030244c078742113426050044e050640113820010044f83c240913b1a010044e8405c0913228070244c46c702d13327040344f8382411134181d0444dc44682512f290a0944e870040113220190044e43c601d12f27140344f440340113d140500
set_option maxHeartbeats 1000000 in
def dst34 : {v : ℕ // v = encoded key34} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key35 := 0x44e034881512c25220544c8507c4912e1c1f1244b484901d12d31080345001c4c0112c2f130044b8888c0912c281f0244fc1c580513b0b1e0144e428604512c211e1144c078900513613230044cc4c902d12b2b1c0344b88c8805141070f0044b0c0400512d300d0044e8287c1912c2c190044f41c681512b310e0544a8c03c2912c2e150044ac9c801d12b310c07450824081512d25210244c07c8c0112c2d170045082804111301c2504450028043112a301108450014441912b281f06450828140113810210044bcb4002d12b2f140344d8488c0912c300f0244ec30740112d281d0044d8387c3913c081b0644d8448c1112e21230440bc20b819021282a02450420340113417230044a8b8443112a2a1b0a44e03884111302e010444ac94703d12f2f040344b0b0600513c0b1b0044a8b8542114008110044b8947c0112e2f0b0044f8205c091302e050044a8b84c2912c300d0444b0a86c091322c010044fc1c500d12d25200344a8b4502d13316240544d4488c1912d2e110044cc64305d1370d1c0f4080e4300913024051445043800051301f2201450424101d13119240744d444882512b2f0e0944ec28701512b2e140544b8a01c4912c261f0644acbc401d1410d000344c8688c0912c2c170244bc80880d12e2f080344fc1c302d13b0b1c034504340c0112d2b170044b898740112e2e0d0045043408051311d220144f02c680512d2e100144e82c741912b2e130644f424600d12d2f0c0344b0b8480d1410c0500450424181513f07120544bc88800512f2e080144f8300c3913610210844b4ac203d14109080344c0708c1913e0a150044d450880d12e232003
set_option maxHeartbeats 1000000 in
def dst35 : {v : ℕ // v = encoded key35} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key36 := 0x44cc54a00d12d33040344b4cc140912b2b1f0044a0c06421142020f0644a4b4781512933120544b08c981512a2b200344a4ac801d14103140344a8a8841114004170244a0c4582513217280340d008b00113119280344d43c9825129330e0944b0cc280512b2a200144bc6ca01d12933100744b8c80c0912a32130244fc24084512d2d021144a4b8701512932140544c45ca01d12f3100034500102c3912c282100450c10280d12b28220344b0cc1c1112a2c1e0344c0709c0912a2e1b0244bc7c980512f31020144a4b0781d12c27220145040c481512d2126054070e0582913b0920034508180c2913018270a44c074980512d32080144b088942112c320508450c24000d13f05180344e828841112a32110444e424684513d051a0944fc18600513c091e0144a4c4402d12931140744c46c980512b31120144b0b01c49140040d0c44cc4c982512931120944e430880d12a2f180344b88c8c0112e31070044dc3c900d12d2324034080b0a0011370d161544b478903513413260544e828445112c30050c44b494880512b2d1a0144a4c0482d12e31040344ac8c803d14109000b44bc74981512b2f1601450814300d12b2e180144acc82c1913f06170244f028740112c2a1d0044d848900512f30050044f020741112a2e190444f024740912f30030244fc14581512d310a0144b488901513a0b2003450414400d12b31100344b8b80431142060b0244cc4c685513119260544c0bc080512c291e0144a8c050151312e010044b8708c3912c22230a44b4b4103d12f2f000744e434840912d31090244b0c4340912c2b1b0044b878942114206070644ec24781512d310605
set_option maxHeartbeats 1000000 in
def dst36 : {v : ℕ // v = encoded key36} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key37 := 0x4508100c3914200110844f4107c1912835110644b0d004211301c2900449ccc582512933160144a0ac8825128350e0944a8c01c4912a282504450c04400d12935100344b0909c0912a2a230244acd42805129311a0144a8a4900d12932180144c860a40112a34110044a0b0842113c08210044a4d4282512f1b2a0544a8d4340912a2d1f0044a0b87c1912c26250045040c203d1292d200344b4d0100512b28240144f828045113c041d0c44c45ca81512b3506054500045825130192a05449cc4602d12b35080344a0d04c1914004190044a4ac8815129350e0545100c280513512280144cc48a42112d1e290844e028942113e041d0444a4d4301d12d21280344a4cc540913d071f0044e0248c3114403050644f42c085512929161544b0c8043113a082306450c0c3c0113f051b0045100c181513b082203450404482512b25260544bc78a00512f32000144e82c8c0112f32010044c850a42112e1c290844b474a02d12b33040b44a0c06c1912a32150044b0cc082514405020544aca8840112a2f1b0044a8d03c091380e250045000c600d12b340c0144dc3c980512d23260144e428901512e1f280344c060a42114408010044dc34981512b292201451014180513316280144e42c900d12b27240344a4c8580d14103150245080844111380c250444a4a4882512d33020545101c08051311a280144bc64a02d12931180344b86894411282c191044fc14680513d071e0144f814700d12b340a0344a4b8741113b0a210044b8809c0912a2c1f0244a4cc302d12f1d280344b8688c491282c1d0c44a4bc384512d33060144a4c8303512831120d44a8d02c19142041100
set_option maxHeartbeats 1000000 in
def dst37 : {v : ℕ // v = encoded key37} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key38 := 0x48e0886c152382a0b054498cc7c1124113120844ace0080d23a200d0f48e090541d23e1e0f0148fc64302923921140a48f480241d23f1c0b05449cd0680d23a20110b48fc6c301923b1f140648e8804c2523c1e130548f0842c1d23c210d0544a0c4780523e1c0f0544bc74ac0123c200f0544a0d4580523e1c0d0748f478381923c1f100644ac8ca81523d1e0d0748f0783c2523c1e110748f078402123c1f0f0744a4dc3409145010b0044d040ac1912c202b0644fc0c780512d212a0144a8dc2409132172b0044b878ac09128301f0244fc044845127311e0544a0dc381512a37080344a4dc201d129370c0344a0dc3419130182c0544a0b04c5912632170e44d444a8051292d22014498cc602d13b06240544dc4c106d12b1f280f4498c86431144000f0244e81c941914102190044a4bc7c0112935130044a0c47409144010f00450000642112a360d0044d43ca815127331a0544f418840112b360900409458d03101f3d010944acd0043112c1e2a0b44c858ac0912834170244c844a03d12c212a05451000380d12a2b230044b090a005140031b0044a0b08c1913a0a250044a4d83c0913e051f0044e820941113e041f0245100034111360e290445140c0815139092605451000301512b28250044f8087421144000b0644ec188c1913512290044e0309c0912a360b02451004340914504050044a8d81c19142021500406ce86021144020d0044c848a43112a36090444a0b8801512f1e29004508004c1912a2c210044b8687461134142900449cb4783512733120d44b488a00512c35060144ac84a02d13f031c0344a0c0741112834150444b46c9845133132a05
set_option maxHeartbeats 1000000 in
def dst38 : {v : ℕ // v = encoded key38} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key39 := 0x48d0c0143d23226210f490038841d232340f05491c24481123533060448d0a48405234330d0148d8c80c152322e1d0349103468012430e1c0048d8c0042d2480a090748fc488809234330c02490038544d2480a0b0548c4cc48212391b2604490c34700923731040248c8c45c0d2332e1b01490048800123a1c240048ccc8480923528200048cccc2821233330e0448d4c410292470b100248c4b458412410d1e0848e470940d2440d190148dc8490092332d1c0248c8b474152430e1b0148ec64900923331140248d880941d2460c130148dc8c8801235310e0048c4b06c3523130130d48c8a07c3524610010b48d0c01c352322e1b0548e47490092332f180248d8c00c25234320d03490c3c6801235291e00490440780923631080248c8c8441d238202301490c2c60292312f180a48ec60901123631060448ec5c9019233292006491c34182123531060848d0b06c05234301301491830242d2420c190b48d49c8009235310c024904346831233311204491838400123e16200048d0c04809235300f014918383c05236261f0148e474405923521200e49003c702923530080848c8b0642d2382e07014910480c352382e050349145c0801237251e00490040741d23e161f0148d0b8540d246100b0148d0987c2523c1621074494f0381d12a3b000348d8b01c3523c1a1f014910384c152342e130548e47c3851235251e0848e078544d240121b0549047c080123729160048e470802123f141c0448dc8c78112372d0a0448d0b0541d23a2a070148d8b0242d244120f0149044c60092392b080248d0a460292421116044904545801239231a00449ce05401237211c0a
set_option maxHeartbeats 1000000 in
def dst39 : {v : ℕ // v = encoded key39} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key40 := 0x48bcb480392490b000a48f84c980123720280048bccc48412371b2a08490828841d232360f01491420701124807140248d4b4085122f311e0848e060a42d24a0a0305491424700923733000248e8509c352361c290b48c49c785123525260048ec5ca00923135140248c4d8282922f34180848bccc68212312d220448d87ca415246091901490830840d23c16270148d4c4003922f33140e48d08ca01923435040648c8a0545d23224231148dc7ca009231311c0248d084a0292322726084914286c052332a230144a88ccc0123127221048cca4900923133180248d88c98012323316004900384859231360d074924243405233350d0148d4d02001232311a00492424182123335060848f0509c15234242705492434001923521280648c0d44029249080c0448f04898292363301054900388c1523234130148fc449009233350c0248c8c424452371a270d490c347801237212600492020440d23e12250348dc6ca029231350c0a48e4c0000123633060049242c280123b19260048c0c0741d2303415074918205c152322c210348c0d0442d2322a230548dc74a01923135100648d098940d232301b014924300c15233340f0148c8d0242d23032190748ccb478012333312004908286c35248080f0549242c20092490d0402491830143d2361c250f49242c181123133160448c4bc404923323240e48cc98941d23623250148c8d0440d2480a0f0149182c580124110200048c8b47c0d2470a1301491820541d2440a1b0548d47c983123531020c48f05c94052332c1f0148dc789c1523e12240448e0689c2523032170948c8a08c25232340b094920243415231301b05
set_option maxHeartbeats 1000000 in
def dst40 : {v : ℕ // v = encoded key40} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key41 := 0x49280c481122f302404490434980123537020048e064b41524805190148e060b41d23030230148c4dc1039233232c0648c884985124b04080848b8d07c1522e38170548c0e01c3523028290b48d870b41d23c122b05492c10241d24803170748e848a43d23e0e2907492810242d2400e2701492c102c1524407210548c0b09c1522e361b0548b8c08c252302e250348cca0a00123338080048b8d8404123e0f290548f840a40d23228290348e860ac05236202b014914207c0523338070148c888a43d2322a270148b8e0442d244061f0948f040a42d24804170548e850ac2522e381309492c1c280123b172a0048c0e0480923037150148b8d8443d2381c2b01492818400123e1228004928103c15230321f0148d870b021231380f0148c0a09c3523038090b48dc6cb01924905140248d088ac15232380b0148c8889c4522e36190748c89ca415246061c044920185c0523036170148f834983122e331e0848e8506c65244061d0b49142478012391b2a004494b0c411241091c12492c280c0523536030148c8e01c1523238090348bcc4485123b132a08492010442d2420a230548d8d408012313020004910186c352420c230148cca49801233370a0048f054a40523328270148b8d85c2523226290748c890a42d23436010748cc8ca82123b152a0448d0d40029231380c0448fc349821249051204490c24841523337090148d0789c4523c12290748c0b88c15246081b0148c0d068092400f250148b8d0642d2440a1f0148c8d8142d24a060b05490038940d23036150348d0989c0523436070149082c88112312c240448d47ca8212371d2a0448d0c8043d23224270d
set_option maxHeartbeats 1000000 in
def dst41 : {v : ℕ // v = encoded key41} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key42 := 0x48dc74b8012313b0a0048cce810012303b0e0048b0dc544522f3c0b0549101c90092333a02024934180c052333a030149280c58012410c280048d478bc1522d3a1705491418880923439000248b8cc8c0d246062000493008241d2361c2f05492c0c480123f0f2a0049002ca4152400d290148bcdc2049245031c0e48d4e00001232292a0048c0c8245d2302e2701492404582122f39160048cc7c8069239132c0e48b0d8742d24406230548b0d0743d248041b0148c49cb01922d352006492804482124504200849280c54052323a08004918107c1522e34210348b4e4601924903180248b0d86c35232242d07491c10740d24407230348cc94b00922f31240248b4d8781924209260448b4cc882122f371a0048c4e8300122f361c0048bcec301922d371c0648f04cb00922f3a120248d87cb40523030240048b4bc88412371b2e04492c0c202924b031002492c10400123e112a0048f448ac05233262b0148b8e0640d2303a0f0148cc7cb03923f0b280a49002ca0192371a2e06448cd4ac01230281b1948bca4a039245052006490c20901122e391604490c24900923339040248c4e8280922f32220248d078b42d24c06030548b4c488312312d260048c0b49c0d24b040f01492808441d22e3a110748ec54b00922f39140248cc90b01124c09000248b8b0844d24c06070148b4d4782124b030e0448d878b40d234380103491c1470092312b2802491814781122e351e0448c0e8340d24a04130148b4dc682124903160448d090ac05234380301492c0c301923b132c064914208001232390a0048f44ca801231390e00491818780923039110148d4dc000922f332002
set_option maxHeartbeats 1000000 in
def dst42 : {v : ℕ // v = encoded key42} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key43 := 0x4d307004013442c01004ce8c8344134c100b0e4d38481c1933c3019004cf880943133a340d0c4ce8b87c1933e320d004d2054740933c2d1d024ce4c4602d3412f04034ce8c85c1934c1411004cf89c840933d2e19004d0474901d3452900034ce8b8742133e2a1d004cf4bc203d33d2920034cecbc403d33d31100348b4d88809344200d0c4d088c501d3422510074d08943c2134322130648acd86c45343230e094d1084401d3432212074928005c15232242f0549140c882122f312600492000642d24c000f0548dc54b04922b371c0e491018940d22e342301491c0c385122d370e1448f438b41d22e3b150149340c280123b152e0048c8a0b00122e381c0048b4bca02924b01140248b8b4a821231262e0648e854bc0d22d3a190348b8b06c6522e30131948c48cb83122f2d2a044924004c35238152f0b48d878bc052303c0b0148b0c490392351c300848bcb8a40d24506230148b8f0440d2381a2f0148b4d4881122d3b160448dc70bc052302e28004924141049235192c1248c4a8ac0522e35210148c098b42d24a00150748c4aca80122f3b120048f83cb00922f3c0e024928085c0522e3a1701490c14902924d030802493410200123a172e0048c8ec0c0d2323b0501492800442d24c020f0149041c983124d030604492008701122e3c100448c48c806923519281648c0ec102922f3c080849280048292303c080448f830ac2522e3c0b0948d464a85122d31260848d47cbc0d233252d0148bcf0340d24d04070149342000012361f2e00492c084c0522e39190148b8c09c1522e3c0f054934141801239192e0048c4ec0c1d24d04060248b4bc705924d070002
set_option maxHeartbeats 1000000 in
def dst43 : {v : ℕ // v = encoded key43} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key44 := 0x4cfc6ca83533d3702054ce4aca01d33f3500034cf0e0141133c3807024cdcc458553392726114d3c2850153411c2a034ce49c904d33937080f4cecb0940133b380d004d38285c1933e3605004cfcd4080533d3706014cd8d07c2933638170a4ce8e4300d3393220014ce4bc900d3393910034cd8c87441336321f0e4d046ca8153392d26054d0c68a00533d2628014d38305c093500e0d004d2434802d33b37040b4cf48ca8153393716014ce0c8841133a3021004d382854213461625004d3c2c302d3373320074cfc7ca815339390e054d283c800d3393618014d0c58a02533b380a034cf47ca03d3431928034cdcbc88353451326094cdcd4701d3471324034d403c240933c3709024cf0dc18153392e24054ce0d8641134c0e1b024ce0e04c1933a321d004ce4ac982533b370e014d38480431338380f0a4cdcdc58253451526054ce4d06c0933d2825004d3c54080533d2726014cf88ca00d33e3504034ce0b07c4934414250c4d3c342825337351a094cf8909c093441a250048a9046801344141d144d386004013423001004cfc889c093461723004d08609c293383617064d00809c0933a3613024d1c4488253393712054d3830442133c360b024d204c84093431c25004d1c54880533f2326014cf0d81c1933a301f024ce4ac902d34f1304034ce8c82c4933e32010c4d04c4080533d350a014d3840440133e3409004ce4dc401d34f0f0c034cecc0740133b3415004d0c5c982533f33020548d470dc0533b2914174cf0909c293461623024cf4d4181533b35120148a4f0901133e260d184ce8d8441133a321b024d383c400d3422f00034ceca094213441b2300
set_option maxHeartbeats 1000000 in
def dst44 : {v : ℕ // v = encoded key44} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key45 := 0x4d282c94193363721024cec9cb4093373b17004cf080bc293343c170a4cd8f02c393363029084cf888b4013383c11004cd4d88c1934a0d25024cd8e07c093401e2d004cdcec203d3373d10034ce8e804313363a1b024ce0f42c113500917004cd8c89c1934c0c21004d401854213383225004cd0e07c293500817024d3028841133c3a01044d441c302d33b3b04034ce0b0ac193520a0d004d381c6c213363d0f084cf8e0040133a2c29004ce0a0ac393520a05084cece4002d343172c034ce0c09c093383c0f024cd0e06c3933a262d084d483c04093520f030048a4e4b405338320d184cd8d884113520a0b024cd4cc902d3471128034d1050ac193520e05004cd4ec5825345132a054ce0d824513363c11084ce0f02c193383421004ceca8a40133b3a09004cfc6498553373126054d0860b01533e232b004d28308c193363423064d0060ac393363225084cf088b42134c0a1f064cf0e408153373422034d0c4ca03d33d232c034ce8e834013383819004ce8d01451338361d004cd4cc7845351090e054cf09ca80533c3906014cec94b01d33f1f2c034d1060a40133c2829004d184ca00d33d3802034cd4e4602d3373520034ce4e418353470f26094d442824213363323084d0470ac093383420014cf0e00421336361f064d243458553373b0e094ce0ec381533b282a034cd8d0545134412270e4cfc78b015337381a034cdcbc98253510f02054cd8d8781d34d0a1b064d1c6c005d34d09180b4cfc84a8053393912014d443820053401f2a014d443c100d3451528034cd8cc604d33b2228114cdce458153393122014cdce840253393a0c054d0080a401340340100
set_option maxHeartbeats 1000000 in
def dst45 : {v : ℕ // v = encoded key45} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key46 := 0x4cf474c825335332a054cf484c4093373f0f004cccd09c393344010094cc8ec703d34a0b28034ce4f4002d3333f140b4cf868c43133a22310c4d2438a4013373229004d441060153392830054cf090c00533c3c00014cccf0781d3353a20014cd8c8a80d3520515024d4810343134a08250c4cd4bcb02d3353f14034ce0fc24093382f2b004d10407c69344102d0c4cdcfc38053353b1e014d502408153383f06054d4c14400d3372f2c034cd0d064613362e2d084d1c2c984534d0722054ce4ec003d3510518034cec8cc419347112b004cd0f074113540807024d203ca80533f1e30014d50280c09350061b024d0464c00d33b2530034cd0dc94193540905024ccce4882534d0922014d4814500d34d0822034d48103c29342142f0a4cd4fc302d33337240b4cd8e824513500807124cccf46825353050e054cdcacb8253353f12054d242ca01d3353724034d3c2074013401d2f004d1838ac29338282f0a4d301c8825346112c034cfc64c02d3333d180b4d30208c193343823064cd0ec78153363328034ce0f81421344162d004cfc74c00d33d2130034d48184c093363e13024ce49c6875343132e094cdcc8a0053373e10014ce8a04c793343e110c4cd4f4303d3353d18034d4c20340134c0b23004d4414581533b272e014ce8f4100d3353822034ccce4802d3490d28034d4c1c34093373129024d4828043133c242f024cdcc0a80d3382f2a014cec8cc01d3353328074ccce4684534f051a094cecf0080d3353c1a034d4c1c300d3353920034ce4f4101d3372d2c074d3028880d3530c03024ce8f00c1933a3c09004d4c2c100d3373128034d38185c3934a0e2500
set_option maxHeartbeats 1000000 in
def dst46 : {v : ℕ // v = encoded key46} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key47 := 0x4d30209c093343827024ce4c418753372932094ce4a0c80d3394002034d4810640133a2831004cd4ccb00d3333d20034d282ca8053394004014ccd0458153354112014cd5083015355040a034cdcb8bc0934e0723004d50083c19334420f064cc4ec803d3313d1c0f4d341c94093353727004cd8c8b005337302d004d38188c0933e1e33024cdcbcb805337410a014ce8fc000d3343f1a014d2428ac19336312d024d2820a4213324019084d4c1054013354015004d48083c393401833064cccfc38453333926054cd8f014513323c15144d5018082d3470c2d084cd8a884713344017024d541418153374106054d4010780d3343e1c014cd0d8a4113421831004d1050c0053343c20014d48085c19334342b064d0454c8253550702054cec98c40133b3e01004cf868cc2933a22330a4cec74b8553392732054d0460c80d3392a30014d381084213323c21084d542014013353825004cd8b8bc193384009004cfc74c80533d2132014cd0b89c5934c0625084d48084431354040f024ccccca8353411732054d3c18800534c0926014d1448bc093411a31004cec84cc213470f2d024cf080cc1933c2431004ce0b0bc093384007024cd4b4b8353333b22054cd0dc9c113343b21024cd8c8ac093343c1f024ce4fc08153333d1e054ccd00482d33d2032034cd4e4305d3333718174cd10034313323e190c4d4c10480d3354012034ccce4901d3333f18074cd0e8880d3343e1a034cd0e09411344142f024cf084c815337400a034d2038ac0934e0821004d006cc40933c2331024cccdc982533d1f32054cec98c0053353e18014cc8f07431344122f064cd1003c2933a3e0302
set_option maxHeartbeats 1000000 in
def dst47 : {v : ℕ // v = encoded key47} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key48 := 0x5148507c05446380701511098ac25446380503511c80ac2544d1827055100c8941d45610130550f8e0643d45012210b5108d07c0544238170150fce450394432b2806515850340d452141d035150485c154442a270551208c9c0d4541416025138608c15442302305513ca4080144d1d2200515458340d4522204005104bc8831447292200512cbc10094492324025108d85c15452161903513c7438314492b0a0c4ce4a0cc09334411700512c98441d44a271307512890542d44c221309512c98402144b25130751308c4425449281309512c90502144a27120851289c442544a2614084cdcb8c005337420801512898482944b2413094cc4f48825333372a054ccd083035334430e054cfc54c04d3333f0c134d5004481534f0422034d241ca03d33b2334034d3814900d3354210014cfc6cd00d3334118034d541408253374102094ce10408153344116014cf860cc3933640030e4d340c803d3352b300f4d0c50c80d33e1d34034d242cb00d33d1f34034ce49ccc113333927044cd108480d3343f1b004d30107c49336420b024d440468253431332054ce10418053343926014cd5083c09346112f004cc8f08c19332401b064d540c300d3333b24034cd9081c193343c21004d500c48053451230014ccd084c19336420a034d4c04501d3450f30074d40147c013343d1f004cd9082411350041f024d1c3cb805335352a014cc8e4605d334312e094cd10844113401a33024cd4b4c02d333332c0b4cccdca419335420e034d1838bc193323e1f064cf478d0153333c22034ccd0844213431631004cdcb4c00d3333f1c034d54142c01337410b004ce50014013382d2f00
set_option maxHeartbeats 1000000 in
def dst48 : {v : ℕ // v = encoded key48} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key49 := 0x516834182144a1d2e0051642c283143d410e0c50f8c8646d440282b1551643448014570d1a0050f504402944d172c02511c80c01143f38240050f4fc6811445272e00512c54b03943f3f080e511894b8014463b020050fcaca851447232e005108f80c254404009075150348415440312b03510c94c0294452330065108d8145d43e322b0951543c780143f3b1e00510ca0bc15444282e0250fcd89809459140400511c6ca8514531122005100fc40094422f2a0050f4f868194540f200251644428014433d0a0051583c6801445282c00512068ac454402a2b1151147ca8514471d2e0c5110f00c154463a0103510cacb0094433d0802515830443d43e30290f513c4ca01943f3d180250f0e86c4544c162b095104cc98014413d1200513064ac0d4443c0602513850a41d4540e1f0550fcc4a82143f3f0e084d0c44ec0143e361517515434701943f392002516058040d4403e1103516050041d4422a2d0751543c700943f3b1c025110a8ac05440362301514c3c485143f2d2614512070b42d4560e190350f8f8403143e3921055158305c2543e34270951444c9009445272c025100f82c2543e3c1b05512084b0094483700025160401c2543e3e1309515c3c5009457190002511898ac05440381f015104d488014413b16005108c09c054423c0f01512474b019443292c064cc12c38153460b380350fcc4a02945717000651583c5c0d4453a050350f8c8943d44a1a2b0951346c30694412928125124d408014432f260051345ca01944133240251404c90194561b02005120d8040d44036210350fcdc48514570f0e0851189ca405441361f0150f8e07c254403a1903
set_option maxHeartbeats 1000000 in
def dst49 : {v : ℕ // v = encoded key49} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key50 := 0x510890d42d44a1833055170202c15450102d03517024300945c0f000250ed14482143d431600510888cc4543c302f11515820881943a402206516c24480143f332e005170242c0d43b4021035100b0cc1543c441503513454c00943f313002512c58c81943b3a2a06517038040d44c163103517024241545c0e0400513050c41d43a3e2507511098cc0543c3e2301512474c801443293200513848bc15458081d0350e4fc8831439411e0c516c1c40194471d340650f1082c4543e440d03516c1c382143f430e0050e8e8a42d45c0c05035164185c2543a411f0750f910241d43a402107514828943d44040010f50f0d8b41d43e440b0550f0e0ac1543c44130550e8e0a43d4402e310350e8e8745d4520a2311515028941d45a08150350ece4a82143d411a00512070cc154520e2903515824841543b421b05512850a45d4441e2f15514038ac2544228330550f8c8bc154560a2103516828500143e421400510888b45d43a3e230950f8ccb81143f322e02510890cc3543e342d0350fcb8c41d4432633055158207c2543a401f0950f9001c4543a4017115108908c7543e301b1d50ecdca8314530f2600514044ac0d43d382903510108240d43c3e210350f0e89c1543c42170550f8c0bc2544c162f0550fcc4b81143f411200516830142d44240030550ecf09021443263206513858b00143e3a240050f108541d442400503513c50ac05440410d0150f4e0a01143e3f1a0050f90840114520f2703511098c40d4443e0103510104300943d3e1e02512c54b83144b1b2e00513444a0494471b300e514444a00943f411002514c40900144d182c00510890bc4543c36290b
set_option maxHeartbeats 1000000 in
def dst50 : {v : ℕ // v = encoded key50} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key51 := 0x512850d42d438461b0950e50c8811443273600513040c83945c03110950e91c5811456092600513848c8094402e34005104a8d80943f46060251541c586143b470a0c50fcfc005943b3b2c02512c60d00144621360050e0f8a42d43846190b50f0e8b00143c46140050f4c4d01943d47080650e518681945c05140251741c380143b3f2600517418380943b441c00514438b80944045040250ece4b81143b47120450e4e4806943d4304125104b0d00144144040050f4dcb80143b41220050ed1c401945d070c025164107021442430200513444c82143b470e08514c20a03144522360251741c201943943200650e91468114402d340250f9000c5543e2c350b513848c40d43a422103517434000943b45180250f518380945a071a0050f118242d43842210b51701440194491c3400516418740d4412a35035100b8cc0543c3a2b01517420240d45d0c0103514030b42d44818350b5174280c1543d460d03517018440d43c461103517424200943f450802516810542d43e30330550e918442d4481c350350e1087c35458061f0550f9080c4543a46130950f1182c25442283503515824900943f30320250ecf0a40d450102e02516818640d43c382d0350ed14303945b051406513c48bc0543e450d0150f0d8bc1543c460f05510110140d43e32310351641c700943b431c02512058b45d446203503513450c40d43b441903516c20500143d441400511488d40d43e450b0350fcfc085143939261450f914241543c3a2a025158208c1543a40230550e910443d4540a27054cad28941143b450e0c5168185c1545c080d03515428940d43b3e250351541c704943943180e
set_option maxHeartbeats 1000000 in
def dst51 : {v : ℕ // v = encoded key51} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key52 := 0x5544ac601d5512d1407555098581d5522c12075550905c29554280f0a5548a4601d5512c16075544a8642155428120755509c501d5532a12075550a040255502c1809554ca0581d5522b1407554ca4402d55329140755509c4c215512c15085540b054315502c170a55509c48255512a18095544b050255532913085544b04c2955328150851781438015522a1508514820b42d55328120b5548a8482d5512a170a554ca05025552291609554ca04c295522a1409511088e40d55229140b5100a0e41d43848190750e50c9009439452002514430c011439481804516008743d45e040d0350e114841543b38310350f8b8dc1543844230550fd1c100943d333402513450d00143a412600517810241d4461c39075140501c8544034072150ed2430194471d3802515810942d45e040b0550dcf4a84145703220c514034c41545c03170351146ce03943f27380e514038c40d440460103515028ac05440460301515024ac0d43d48090350f8bcd81143d48080450e0f8ac2544e1033055100acdc0d43c480e0251781c280143e470a00512848cc4545c08010f50e4f4b019459052002516810740d43e303503514424b03943937300e50ece8b8094530c2c0050f91c240543a451d01513830a45d43e2c3709517820200144c1634005178200c1543a48130551640c782143d470e0050f91c200943b46180051206cdc0d4402c360250f1202c1545e0a010351782418014422936005104a4dc0d458072200517828080943a461a0250fcb4d811439451e0450ed203c1545b04190351403cc00943c37300250f11c440543b3c2b01512468d80945708240050e5186c154540a2a02
set_option maxHeartbeats 1000000 in
def dst52 : {v : ℕ // v = encoded key52} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key53 := 0x5510d0bc49542461b0a552514200d54735300355151c382554d410201556444a8255433d2a095511146815548352e01552c9cd02d54b41000b55090884315600c170a50d138900155d0d200b5508f89441562120508550ce4a84555d0f22055510d8b44155a10270a557c34701d54745100355447cc8155551b2e015538fc000d549440a035515145815547392a015514e4b01d5453f24035588482411548440f02550d0c78255611902015568509c095463c270250dd4840015581e031a5520b09c69546421b025584404411547441104553cf4000d549430c035518e8a4115463e230250d10cd019546362d08554474c02d5474314035584443815547411a015570408421544402108551ce89c095474217025528a0bc49544421510552cf4084554941060d55744c78055473f1e015580680c095484213025518f0941154e282f0255645c980554d2b2e015570407c29544401f0a553c9cb805549411201557c44581555b1322055558589c39548400b0e554878b4215463e1f0655704c78155531e2c05557c54400d551232c035514f4783554d2d2a015520d0a421548401108555c64981554f292a0155409ca8055503906015540a0a40154a3a1d005524b4a04d5493b0c135548d8140154c3c11005570700c395541c29085578681c1954c2c2b065530c09c0954c3c0f025538e82c0954a3a1b025538e8241155a260302554ccc18055512726015528d8841155a1a1b025530c0941155c1c0f025538c84c295522a190455449c78255512f1205555484602d555270c0b553cb4503d54f2b1c0b50e5108c0555527100750e8fca801552261b0a5548b03c295502e1508
set_option maxHeartbeats 1000000 in
def dst53 : {v : ℕ // v = encoded key53} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key54 := 0x55012c58355434a18015510c0d45156408150455152c28155531b3601550cf4c00d5434b14035578289c1955c0c2b065594243815541432a0554fd04a04d53f471c135500f0ac595424a0d105524b4e00d54537340354fd1c8835541491e055580248815548313601550d2c302d55f0924075518c8dc195464a07065594440805543491a0155802c88055454a10015520c8d4015443e2d00555858cc0954246230254fd1c78455434b12055584247c115521d360155902044215423e2f065505149815543412a015528ace00d5630a1801558c24600d5551734035594302c09565100302557c289015541462405552898e431550203702551d2418155492f3601556848b4015484809005521201c09546363302552918041154c283702552918140154440290055785004615462c3118550100a44156410010855091884115640c0f02556444b8155433d2e0555289ce02d54c2936015588286411558142f0255903024215423e2d0855782c901d5630a1405553878d83d545363306555c74107d541431817558c2c500d5531b340355585cc4095463731025520c0d4115600c1f0255091090155620c1801554c64d01d543491407555858c411564100702555c44b83555d0d2605555060cc19542422706550cf0b81d558152e015518c0d43154a28370a553c84d8155630d12015509206421548323302550d0c900d543452003551120541155a122b02550904a01d542471c07553894d40954a4505025509205c295443a2f06550cdcc03d55f0b2007555848b4415423a2d10550914801d545461801555468c0055453e2801556050b41154a2e3302556c44a00d54f233403
set_option maxHeartbeats 1000000 in
def dst54 : {v : ℕ // v = encoded key54} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key55 := 0x55011ca00d556153601553868dc5955e062510557034b8055444d0e0155801894215404e15085524a8f015560092601555c3cd02d53f41300b550114ac115414c1b0254fd34682556507160155347cf02d5472b3c0b551930180d5444d0d02553888ec0954a2a3b0255152c083554139360d550518a0055414a2001553078e4515424c0910557420a82d54b263c05553484f01d53f4b2007553490ec0954b283b0254f918a4315660a030a550118a41154c263b02555048d441566080f02558414802d5474b040355603ccc215433c330254f92884315462e3b0a556440c80d5414c1a03550cecd00d5434d100355011c9c11544393502555858d4015444c1100552894f02d56506140554f9248c3154e213b04557038b4015484a050054fcf4b05d55b0928135518c8e411540482504551d28002554732380154fd306c2956009250255545cd80554b293a01550900bc095424c1702554c64e00d541432c03553494e80554949020154fd30682d54c273a01554474e4095424b1a0155053064115444c10015590183c3955a0c2f0a555c4cd00d5414b1c035524b0e80d5423f3003558c14602d5454b040b552494e8455414d1209552ca8e4015424527005594204c095434c13025598282c095444c0f02555c3cc83555515360555112c18355482d3a0554fd2c603d53f4b1c0b55881874215444c09085504f4c82556509120155604cc8055443b3201557c2498155434b1601555064d8055511e38015508d8d4415444c0b06554060d4515464a030a557424a02d53f45280b550908ac095424a1b025588185c395501c390855212414095444b1102556050c4015464a0d00
set_option maxHeartbeats 1000000 in
def dst55 : {v : ℕ // v = encoded key55} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key56 := 0x595ca4d8016552d3600592524902965d1b3406594924280164d442800592d1c981164b492204592914a82164a4b1e085958a4dc0d6524907035931304c2564a4a1f09597c6cc00965743000259a4406c1564c472303595118041d6504a09075951180c1565826350359984c8c0d64e4620005990589c05654460701596890cc0564e481b015938f0bc1566a14110359944488316552f3200596c74c83164f412600597868bc2564c402b09599c50740d6543032025939205c156523431035940c8cc3565826330559a050343d65246070959a048542d6542e3305596890c40d64e442103594cccc009653450c02593920442d64c461f095944ccc82164d3f2a08596c94b80165b3b020059747cb81164f3d2a0459351c5831655312e005944f49801651431a00597870646d6681a07095998506c2564e3c2b09594118441d652342f05595108142d6681a0d03596890bc15652441103594ce0a001652411a005998782c156523a250355505ce80565c2a1907556838cc0965b2c140c554868ec09546323b02550508c0055414e18015520b0f4115620623025514c4f01d53f4330075501203c6953e4e1b0a54fcf8d03553f462c0554fd2894115414e1702556040d4115404c1f02555050e42154e1e3d0855050cb8055414d1a01559c2c001d561052407553090f41155c0c2f0255212c0805545363801553c6cf02d5452f3c0b5509384c09540482702559c1c2815547313a01557824ac11541422f02557828ac0954438370250c560640d54727301f5501346c1155910330254f9088c69540442d04559c2c100d54b273c03554860e81d5404e16075594143835565051605
set_option maxHeartbeats 1000000 in
def dst56 : {v : ℕ // v = encoded key56} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key57 := 0x5958a0ec0564a4c23015940a8e45d6660c290b5929405c1566e100903599c34a01964b4f180259b028542d64c3e35035928e8dc4564c500d075929403c356484a2907599444b00964d4f1002599840a80964a482a02597850cc4564a501507591d34883166d170200598840bc3564a50110b592ce4e03964b4f0c0e5929404c256680e25035941341c0d64c4f1303592d38680966d101000598858c00165a223800592d04c81164b4f16045921385c4565a1c390b59b034303964843300e592100b45d64a4e0f115940d4e009659243800598058cc156542a3b05599c34982166b0f1a00593538480966d1408005940d8dc0564c422f01591d2c804964b4f1406597870d001658263800599c3898196494a26065980489c65648422719598c4cb8116532d3a04595ca0e00164e3d32005990388c556522c3b095944a4d06964947181a592d18a8096552c38005958a8e00165646000059313460096611830005944d4d8016514b0a0059a43c800964b4b200259ac40600164d4c180059551c000964b4728025930f4d01964f4c10005934f0d01164b4a22025929307c1565628390359311c980164c49220059452c200964b492402597c6cc8016534906005939241851662172e005940c8e41d64c4e1107595494e83164d4d0a0c593d241049657273802592d38482966b1c0000598454c01964b413006599448a40d64b462903595090d45d65c18331159ac3c303964d3f3002596494d801653313600597474d00964f39340259a8446801665142800597c841881649471a18596c7cd81164f4b1200595890e42d64e4c090b592ce4c851661132e0c5944c4e019665132802
set_option maxHeartbeats 1000000 in
def dst57 : {v : ℕ // v = encoded key57} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key58 := 0x59c01c3425648541a0259844ce0096474d2c025925543029657234002598050e40d648541903597068f40d64c3a3d03591d506c15648483202592128bc05648521f01596068f44d66e080b11591d4c781166d091e00592950242d6700a07095928f8ec1564e52050359784ce83164a53160059a428a40d6474e2903592514d00964953180259706cf00966a0b2600591930b41d6700e03055530653c215355c250859212cb009649502000591d147881655293e00597c60e00164a453200598058dc0564c520f015940c0fc1566a0a2503597c4ce0296670d2c025934d4f821647473208593d4020016494c2800593d4010116494434045921486c1564c520d03594d30000164d3c38005930c8bc8564644291b5934ccf83166313320059bc2c301964f353c025939400c256484e250359bc3c280166f1106005930f4e00966f1008005948b4f81166f0e0a02598840cc2566c0a1d03593544281164945320459ac30800164a4f1e00592138445d646442f1559b424403966d0918065925485819650333c02599444b80165b1f3a0059a0289c25648521709592108d42d64852150b597c4cd83164745320c595898f40d6522e3d03599838b01164a42340459a834880164a4d2200592128ac156542a3d035944b4f8216474b2a0859b838400164a4a2800597058dc4566e0c11035941380c156484e23055919349435656253d05599048bc056504e0701598c34a85166d0d16005938d8ec156484c2705598058d40d6504e05035950acf00964f3838005949300c0564a482b0159253c781164b452e00592940343d6464c250f59353c183164d4f1200592924a40566e120800
set_option maxHeartbeats 1000000 in
def dst58 : {v : ℕ // v = encoded key58} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key59 := 0x5ddc4c300d7771508035dd0407c097525223025ddc483015777140a035d4d44305d7534734035d3938a4517545417025d453ca8157515126055d9080ec19776160d005db8486c6975a363b025dd44c500d7534b2c0358fd808c15769152c175db060bc09754482f025d550cd00d7534d28035da060cc39760243b0e5d512ca4097554c25005d80a0ec197662235005d5908cc097544c27025d5110cc1975a4e0d005d4d444845773111a095d5108d4217545215085d58f8dc1975e4a05005d9090dc0975e4a03025d9c68d0357691c32035d5918b4017564e1d005d4938942175a4e07065d8494e8257691b3205590580740d75351140f5da068cc297722401005dc84874217741413065db44c88557514f1e115d64c4e8457554332055d4d3458557574f12055d78c8d4017584c19005d8c94d8157593936055d4918ac4976420350c5d59209c0975c4a0d005d78c4d00d75e4708035dc45c58257712106055d6d24202d7711b14035d61188c0975a4029005dacc4000d75f4508035d9c7cb825757491e055d949cb8057594522015d8cfc08157574526055db46c88157574722055d80c0bc0975a461b025da0b44815762351c035d90c04c397643019085d8cc0682d76233180b591d585c15646551d05598c44d80164945360059a820a40d6465029035960890001650324000591d58581964855180259c0184c15648561305592d4408516710b0a00596860fc3566e04190b5948a10c2566c06230559210ce415670071303591148942d6680a2d03599c2cbc0d6710c06025924ecf831649550a0c5931501c1564c54090359254c20496591d4006591d4c38516650f3200
set_option maxHeartbeats 1000000 in
def dst59 : {v : ℕ // v = encoded key59} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key60 := 0x5db440d81d7730c2a035d946900257750a24055d355c605d75b2f44035d4cf50825767193e055dd44c005d75535440f5d354cb82576f0f32055dd82c800d755580a035d3d4cb00d74f5528035de02854217505a15085de43c380575f2942015d68cd08057770d1b005d8c890005750532a015d416468157565708035d355c902d7791304035dcc38a00576c1536015d3d28e025779100a035d60d10c197524a35005d6cc9040175b5201005dd424703d7632140035d3d6468257573742055d51602c1975c3041005d412cd8157563b40035d3d1ce83574f59160d5dc834a815751571d025d411ce8257505916095d59583401752561d005dd8286c297641c3f0a5dcc2c982575f2742055dc830a42174e5429085de03448157622340035dd8347409762253f005d515014517760a190c5da85ce00d7524738035d5554103d7533b400f5db040cc397565607065d5100f4117524639045d49582c49778100f025d4160543175058170a5d61501c09752561b025dd030545175a5203025d58d904317543c3f0a5d4120dc297524a33025db450c80d75e2b40035d9878ec09760283f025d64dcf805753551a015d5cdd001d75d2d40035db84cc00d756550c035dc434a02d7651f3c035d9080f4117525619045d9c70e80d7524934035dcc3c900d7515324035d9868ec29752423b0a5d3d3cb8257770f12055d9478f015752551c035d6cb9042176e152f0058fd906c157691330175db040b45175c303f025ddc3c38257771702055d68b904317563e3b025d7c99002574f5228095d614c200d76f132d025d50e0f4517544437025d55542825757393e055d6d40080d755403a03
set_option maxHeartbeats 1000000 in
def dst60 : {v : ℕ // v = encoded key60} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key61 := 0x616d14e84185f570e0861ec7c0851865510208616144a05985b4a360a618d4c182185f49320061755c582186551060461a0c4f00985d52260261e8608c158623c3b05616d44a82185f4536046189301c658741a2f0d6179506c15860521b016171488c2586c46030161ec8c28118615116046198ecc8018624b220061b4b488418673f16105d3978482d769163f0261b4cc643586b371b0b61b0cc703986c35180e5d4518fc0986b371a0c5de82854017504c39005d7485105d777051c0f5dd028ac097661c41005da848f42174e4a3d085dec3824017555a09005d353ce01d7631f44035dec302c0977b1003025d3d30e80d74f5c1a035d3574602d74b55300b5d78991c197760a25005da84cf4197565901065d4970341176e1037025dc828bc197544041005d8c79101574d5a24055d4524ec017515b17005de41c601d7631d44075d78a9140175a3245005d3950bc0974e5827025de828243177a0a13025d9c65000d7553b44035d90710c19752463d005dcc24b01d76d0f38075dac50ec097575805005d4170541174e562b025d356c801d7535b0c035d3160a42175a2e47065d5564082574d572a055d3564505d74d493c0f5db040e4217505c13065d5564200d7534140035dac4ce815753433e015d58f104017565809005d4514f8157515b12055d5cc518357790912095de024681577a1104035d3d3cd00d74f5920035de8401c097565807025ddc2478157575702055d50f508157535a0c055d2d44b05d7790b14035d356488257631f42055d416c48257553e40015d615814017505625005d64cd100d7595500035d3d40c80d74f5822035d64a5006d7651d4003
set_option maxHeartbeats 1000000 in
def dst61 : {v : ℕ // v = encoded key61} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key62 := 0x61598c68218840d14026180cd303988413000a61d444f03985763140a61e438d8298820b1e0462042c801986f1d44066208306c1585a4843056200287c35862384701615d8468218575f2204615544f03986925480a61e040d82985b600f056171011c25856523b0961ac95181185b4b3e006208304c358585633016181701c058585c2701615d48e819877143804615930fc45856601711620c4c38018672f4600620030841d8625a030161557c70498574b400e615d788c1586a29450161b089141d85c42450761f444a801875193a00620844580186b28440061a089046d87e1027016184f1100185f5c0c00615974982185e5d0a0461ac9d10098595d200261692cf811859582c0061ac851039873173c0a615564b8318771536046179701c25856582f09616d1d00198811d0002616540e01185a533200617970340d87816330161a0b510098595a2602615950847d8701e3f05615564886186d2142086200486c058605a0b01616530f02185a4d3a0461e454c009863570402615950cc35862580503617d0cf80185b592200617524e80185b51320061fc3c6039881170c0261e058c40d8603e41035d1974f4098613b42046174f508418574f3610616144d02985a59220461f054940585b542b01617964243587f12190761a0b9040d8623c3f0161f850740d86e243d0361d46cd009861570c02616d58980985d4c3400618958141d862560b01616148c42d85e581701616544c821861570a04616920ec3585c5a1507616128cc65876142d1361a13c000985c572002617960540d85c522b01616140c43d85c48390761f8800c158741e330161f85c581185e571604
set_option maxHeartbeats 1000000 in
def dst62 : {v : ℕ // v = encoded key62} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key63 := 0x6589984c299644c45046571809c699604c451465e8890c0996464170265c4bd2815963631e01662444585595d5b3611657584a845987132a05660050d451960641712658160e4219644c4306659509204596643480b65e49904019674a41006628485c39970580100659cece09d98b1714036589887c1996a5e0d0065a1111411968600d0466144cb02d95f5f2c0b65a8f91c1996a5e0706657d70c431975284508658948f421962621d08659160c4019645c2900659978245196262190c65a1111015968493f0065d8b1040196a444100660858c43198a1e0b0265f878e41196c3c450465e091042197a263d006618549c219851a29006618589c199625e270665c8c90c099645c270266206074119762a410465993ce4099665d1d02659978641196454350465e888f4219841c290065917094119861a230265d140040196a463d0065f888d4019684c3900658d64b01d9871b1c0365b8f8f40196e560d0065952ce83596353320d660070b4319862213026599589c199703c390065bd08804597934160f61595ce4059713f1e1165d0e47845976371c0f61596cc8019743c1b0e620c2478119753a1b0e61dc50f0018565d2e00616911241d8545e2f0561457ca8518731542086198b130118701d450161ac85282187317420461558c80198850d1002615941041d85664190761e42cd0498770d38126178f12c1585e60030562143c38018672d4a0061bc75181185559360461b8711c2585664170961a0912c35854543d0b6175052009857533c0261e440e01185e3d4a04621028442d8800a27056210342039869224a0e615d15185185361260c615d2d1029857631806
set_option maxHeartbeats 1000000 in
def dst63 : {v : ℕ // v = encoded key63} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key64 := 0x69c148f40da70621d036a3c9c6801a755b1a006a08d89031a823921096a04f08021a7e431e0869fd0c5831a813d1e086a08e87c25a7c44230969f5049425a803f1e086a08dc8831a7a47220c69f10c9029a7c45200a69e5188849a823b1a0c6a00f48029a7f3e220a69fd007829a7e41200a69ed187839a7d441c0c69ed18743da7a45230f6a04f07031a7f3c240c6a00ec8831a7c43220c6a04e87839a7f401c0c69fd006c35a7c43210d69f5047049a7d3f240e65e879280da7f3b221069f1048049a7d421e0e69f8f48841a7f3e1e0e69fcf8743da7e401e0e69f4fc8841a7d411e1069f5047c3da7e3f200e65a0f94411968660104663c30383d95c672e0566404c280596d36500165d495381595d5d3e0565e46d2835967434e0165a8ed400d965680a0365ec54f875965454e05657da87015966670803657151145195e6a13126599093c19984143900658da4301d95d692407659d94002d9614b4c0b65cca5381595f5d3a01657da4781595d633205657561082d95e652c0365856c409d96f2d500b6591351c01964671300661844d00d95e61340365a0fd3815961681a03658524b8b598d15021165dc85282595f691a0965c0bd381598a0f2803663844500d95f5c3a0366344c184596f314e05656d90b83d96055420565899c600d95f642a0366045cf00d9693f4c0365cca5301d95f632c03658d9c401d98d111803663858241196c384d04656d84c04d96f334c03662434884598d190209659cf934319732e490065dc8d201d9712d4c0765bcd12c09960612d0265d8a51c019615e3100657968ec2996064250465c8b9280d986152f006599092c29962524104
set_option maxHeartbeats 1000000 in
def dst64 : {v : ℕ // v = encoded key64} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key65 := 0x6dd190d431b962633026e2500a431b8748230a6e1d10a431b8944230a6e112c9439b8a441e0b6e2904902db8748220b6e211c6c41b8940270e6e21049449b8845210e6e19189441b8844230e6a4830d43db8843221169bd255009a6f6f080269fcad4801a6b711600699dcc7019a891b48026a6c641009a716d040269a1752009a971028006a6c5c2801a67653e00699dcc6821a656146086a1c792809a695a4a026a5444b801a676d2e00699d81140da685f45016a484cd801a697020006a4450e001a676838006a5c389819a706d040669fc954831a891d46006a089d3801a756800006a3c54f009a695b4802699d6d2821a6b574a006a20791c05a686e27016a3059041da6c4e510769b9b00c45a66584b116999c08c25a6c524d0369999ce415a763b530369f8a1442da6670210b69c1293c05a686a2f016a10892c15a78365305699da0d40da686c2a026a3850ec25a98121b056999511c75a6c46511769a1b84c55a68623d0369a9313c55a9214310369d9940801a6a6b2600698d9cd851a636932146a60585c05a7c324f016a2c650019a8d193c0269c50d4821a7d314e006a00a9340da686a2d036a4c3c9851a675b460c69f4ad4029a7937500269a9552821a686d24066995a48079a773b50026a286d0415a981e060269c59c0049a656d241269b5551801a6d6b1a006a60681c25a706a07096a606c3009a8425480269dcd54831a891b42086a58602c45a941625036a4860ac05a8624430169dced3019a8f1b30026a14a10001a6e593a006a4860842da704a47096a1088fc45a8c1a310f69b149043da6a5c370d69e9680c15a8c2031036a4088245da6c4e4117
set_option maxHeartbeats 1000000 in
def dst65 : {v : ℕ // v = encoded key65} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key66 := 0x7201f8440dc7876410372c4842009c7d63540272c46c5009c8975000271f2005c25c767a3b09720de40049ca913380e7234fd7009c874b5c02726089446dc824c5f1171e1994c45cb01a0d0f7231096c05c7c6a4b017209615c05c7e7c1f01720d357831c797f220c720d1d7861c777d2e0c7250b9642dcb01e110371d9f0c43dcb01e0f05722119741dc78763d077201755009c807b180271f1a9240dc7c7a290371e5b51831cad290a0071edc4f019c913b540271ed9d2039ca123400672a084b009ca8370002723cf15021c847318027278b0f40dc82643d037231983c15c845e3f05724d189c45c924b21116e58692411b727a19046e7c44d815b6d7536056db5e8a025b6d723c056e3c7d4835b77770a056da5bcf865b85335a056da9b8f461b6c6c430e6e10d16421b6e762d086dc1dc9419b6f7039046e10e15c09b7c4857026dadcca875b79475a0d6dc1e07c29b92224b026de9c81421b6e7235086e4c892005b787312016dbda50825b73751e056dd1314481b7276170e6e645cf02db873154076e08d95c39b70604b0e6de5494005b746146016dd9395441b7a46570e6e7858bc19b90244b066e48951c01b736e31006de1513c09b726e33026de5bc104db774f540b6db9c8bc39ba2161d086db9cc905db73741e076e8454604db9f1324136db9c8b441b76564f066dc9a8e411ba21e13026de9294c29b88344f026e4c8d0815b7f6906056dcd4d0895b776f1a056dcdbc605db6f653c176de5b84025b961f3c076dddbc4835b9f1f1e016e1584000db796d18036dcd751835b795746016e7ca41815b9f211a016e34a5202db95213c076e0d84200db7d671403
set_option maxHeartbeats 1000000 in
def dst66 : {v : ℕ // v = encoded key66} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def key67 := 0x8b5dc8c44e2d673331386b2616c1a1aca4430686b2a0d4321b0a43702873d90b83e1ca69380f83988484160e6261c0082b278440e0a0925903827e9498520a77d6a00827e7508220a38f560082c195c01a0a9766a0682863160320c83b64068292196c260a6885503835cb508220a5914208829e54b03a0ab795c067f5c74a00dfa16570037ed8fd8c21fcd263b067e6a48a431f9880550c7eb1419c29f9c90270a7f28990431f9e6e610c7a761c0801e978d0e007a2240e829e948f15017a31d97c25ea83a69077b2c884809e958e12027a45c57801e918f22007a39e15c15e8e8c31037b20b8140de985e65037ab8d17c15e926c5f057a7d359821e9d5166087ae0993c25e8c8247097a9dcc0801e978322007a660c5811e917b46047afd0c0801e976b520076f8981401daa265500760610ec09d858825007649398c09d927e030276a47d4855da12f5e0976c0611451db8142f1276bc752825d8d576205760e18b015d8384320376b8892c09d84842f0276f0805015da0345c057619697481da6224f1e76ec746825daf1f4609761a0c9419d8f7e0f027645e42825d89694e0576d090bc09d8a6a4b027631e09c09d8a723b0276b0d0bc09daa4a0b0272c04ca009d9c4c29187679349c41d9d4e29107214f57891c7d7b062071d9d11c25c844e5f05
set_option maxHeartbeats 1000000 in
def dst67 : {v : ℕ // v = encoded key67} := by
  refine ⟨?_,?_⟩
  swap
  conv => rhs; whnf

def explicitPairs := (combine (combine (combine (combine (combine (combine (readCode key0 dst0) (readCode key1 dst1)) (combine (readCode key2 dst2) (readCode key3 dst3))) (combine (combine (readCode key4 dst4) (readCode key5 dst5)) (combine (readCode key6 dst6) (readCode key7 dst7)))) (combine (combine (combine (readCode key8 dst8) (readCode key9 dst9)) (combine (readCode key10 dst10) (readCode key11 dst11))) (combine (combine (readCode key12 dst12) (readCode key13 dst13)) (combine (readCode key14 dst14) (combine (readCode key15 dst15) (readCode key16 dst16)))))) (combine (combine (combine (combine (readCode key17 dst17) (readCode key18 dst18)) (combine (readCode key19 dst19) (readCode key20 dst20))) (combine (combine (readCode key21 dst21) (readCode key22 dst22)) (combine (readCode key23 dst23) (readCode key24 dst24)))) (combine (combine (combine (readCode key25 dst25) (readCode key26 dst26)) (combine (readCode key27 dst27) (readCode key28 dst28))) (combine (combine (readCode key29 dst29) (readCode key30 dst30)) (combine (readCode key31 dst31) (combine (readCode key32 dst32) (readCode key33 dst33))))))) (combine (combine (combine (combine (combine (readCode key34 dst34) (readCode key35 dst35)) (combine (readCode key36 dst36) (readCode key37 dst37))) (combine (combine (readCode key38 dst38) (readCode key39 dst39)) (combine (readCode key40 dst40) (readCode key41 dst41)))) (combine (combine (combine (readCode key42 dst42) (readCode key43 dst43)) (combine (readCode key44 dst44) (readCode key45 dst45))) (combine (combine (readCode key46 dst46) (readCode key47 dst47)) (combine (readCode key48 dst48) (combine (readCode key49 dst49) (readCode key50 dst50)))))) (combine (combine (combine (combine (readCode key51 dst51) (readCode key52 dst52)) (combine (readCode key53 dst53) (readCode key54 dst54))) (combine (combine (readCode key55 dst55) (readCode key56 dst56)) (combine (readCode key57 dst57) (readCode key58 dst58)))) (combine (combine (combine (readCode key59 dst59) (readCode key60 dst60)) (combine (readCode key61 dst61) (readCode key62 dst62))) (combine (combine (readCode key63 dst63) (readCode key64 dst64)) (combine (readCode key65 dst65) (combine (readCode key66 dst66) (readCode key67 dst67))))))))

theorem rest_ok : marks Accept rest := by
  apply finish explicitPairs.property
  decide +kernel

end FourSquare43.Low

/-! ## Small exceptions, including zero -/

namespace FourSquare43.Low

open OMA.S_oeis_a275409

def singles : Finset ℕ := {0, 2, 7, 8, 9, 12, 14, 15, 22, 23, 24, 25, 36, 39, 44, 45, 60,
  87, 98, 106, 110, 111, 183}

def goal (n : ℕ) := (n ≠ 10 → n ≠ 3 → 0 < a n) ∧ (a n = 1 → n ∈ singles)

lemma good_goal {n : ℕ} (h : good n) : goal n := by
  unfold good at h; unfold goal
  exact ⟨by omega,fun hh => False.elim (by omega)⟩

lemma none_small {n : ℕ} (he : n=3 ∨ n=10) : a n = 0 := by
  have tiny : ∀ w x y z : Fin 4, ∀ t : Fin 5,
      (2*w.val^2 + x.val^2 + y.val^2 + z.val^2=3 ∨
       2*w.val^2 + x.val^2 + y.val^2 + z.val^2=10) →
      w.val+x.val+2*y.val+4*z.val≠t.val*t.val := by decide +kernel
  have hp : reps n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨w,x,y,z⟩ ⟨⟨t,ht⟩,hq⟩
    change w+x+2*y+4*z=t*t at ht
    change 2*w^2+x^2+y^2+z^2 = n at hq
    have hw : w<4 := by nlinarith [show n≤10 by omega]
    have hx : x<4 := by nlinarith [show n≤10 by omega]
    have hy : y<4 := by nlinarith [show n≤10 by omega]
    have hz : z<4 := by nlinarith [show n≤10 by omega]
    have hh : t<5 := by nlinarith
    exact tiny ⟨w,hw⟩ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨t,hh⟩ (hq ▸ he) ht
  change (reps n).ncard = 0
  rw [hp,Set.ncard_empty]

def smallKey : ℕ := 0x1c1c10280c707040a031c14281c087060c00011c182024007060c010018180030007050b04031c1428180c7050b0502181404300870704090418100c30086020d02001810103000707050a011c182c000c708030a011c28040418706070902180c142c0c605020c0018100c1c1c6030801071c18240814709010902180c14201870803050618141000207060a01041808282000709010605180830040c7060708031c18241c007060b0300180c142414605010b0318083010007090108031c1c1424087060b02011c201404187080309021c201024007060a050018083008087070506051808300c047080306051c18240c107060a02031c28001c0870608070218100c24147070508031c200c200c7060906011c1820180c7060a0401180c3000007060a030218082c14047070702051c1c1820047070a00011c28041c007070a0100180c2008186020b040218082818087070900031c241000147070707001c2010200470b000500140030040070c00010018180028087090302051c2014081470b0002031c24081c08707060702180c1c2404604050a00181010280870b0100031c240c1c007070903001c20141c007070805001c201014107080407021c1c1c18047070902011c2804100c7070802031c2010180c70a010502180c2c040470806010418180020107070704031c1c20100470b0103001c1c200c087080800011c280814007080801001c2c0408047090306011c2c0800047080506011c2808080c70b020100180c2810007080605001c240c100c7090500031c2014100c7090305021c24101400708070300180c28080870a02030218180424046030a03011c241800047080702011c280c0c007090601001c20180c0870a04010018101820006040a00001c24101004709050300180c241008709040302181014200860700080018102000107090502011810180c1460406030514080c14185020305061810141810606010802181c000c14604050703140c04141850105070418140c200860503080218102400086050408001818041c0c6060208001404280004604060701140428040060503060418101c1800604090200181c001c046040901011818080c1460408010314042004105010801041410002400607000404181018180860408040014080c200c6040605031404181c0850302090018141800106070006021814101c046040705011818081c04604080301140818001450108050018101c10086050800001404240804606020404140420080c501080203181c041800605050600181c080010605040602181410140c606020602182000040c60602050314100020046050700021824000000606030600181418040c608000400140c0810145030208011408141c0060507020018141c040460506040010000c1c0c608000202140c100014608000301181c04100860505040218200400086050602021814180c0460606000014081c000c606040103140c081c085020800011820040800607020400182008000060604040014081418045030307001410041c00607030002181c100000606050200181c080c04606050101140814100c60604030114081c0c0060703020010001418006070301011000101808400040602140c0c0c10502070201140c10041050206040110001c00085020603021004081c045030306011008001c045040106010c0008001430000060310001c0800504020104140c0c100c503050003141004100c503030502141400140050304050010040818084000504021008001808400060202140c10080c50306000110040c18005030601001410081400504020500141404000c505010003140c1010045030503001414000c08503040302100804081040201060010080800105030502010c0004180430001060114180000045040204011410080c08506000100100410040c4010401031414040408505010300141010000450403030010041010005040401001008041404505010201141408000450403020110041408005050201001004100808401050101100c00040c4010403010c000c000c4020201030c0008080c301000500100c00100040300040010080810004020204000c0400080c3010002030c00081004300020401100c000808402030002100c000c044020400000c040010044020203010c000c0c004030100020c0010040040203020010080c04044040000000c000c0804300030201100c040800403010200100c04040440302000008000008082000002020c04040408301010300000000000000000000008000400082000100020c040408043010102010c040800043010200010c08000004301020100080004080030200010008000404042000200000000000000000000000040000000410000000104000004002010000000000000000000000000

def little (n : ℕ) : Prop :=
  let p := smallKey >>> (76*n)
  let q := p >>> 38
  n=3 ∨ n=10 ∨ (witness n p ∧ (n ∈ singles ∨ (witness n q ∧ quad p ≠ quad q)))

instance decLittle (n : ℕ) : Decidable (little n) := by
  unfold little; dsimp only;infer_instance

lemma little_all : ∀ n : Fin 184, little n.val := by decide +kernel

lemma tiny_goal {n : ℕ} (hn : n < 184) : goal n := by
  have h := little_all ⟨n,hn⟩
  by_cases he : n=3 ∨ n=10
  · have : a n=0 := none_small he
    unfold goal
    exact ⟨by omega,fun hh => False.elim (by omega)⟩
  rcases h with h|h|⟨hp,hs|⟨hq,hne⟩⟩
  · exact False.elim (he (Or.inl h))
  · exact False.elim (he (Or.inr h))
  · exact ⟨fun _ _ => (Set.ncard_pos (fin_reps n)).mpr ⟨_,witness_ok hp⟩,fun _ => hs⟩
  exact good_goal (pair (witness_ok hp) (witness_ok hq) hne)

end FourSquare43.Low

/-! ## Checks for all 84 × 3101 pairs of residue and fourth-root index -/

namespace FourSquare43

set_option maxHeartbeats 4000000 in
theorem gcert0 : cert 0 4095 :=
  (join (b:=3354) (join (b:=856) (join (b:=476) (join (b:=257) (cc (by decide +kernel)) (join (b:=369) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=542) (cc (by decide +kernel)) (join (b:=684) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=2176) (join (b:=1296) (cc (by decide +kernel)) (join (b:=1736) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=2616) (cc (by decide +kernel)) (join (b:=3056) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=3771) (join (b:=3599) (join (b:=3458) (cc (by decide +kernel)) (join (b:=3531) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=3688) (cc (by decide +kernel)) (join (b:=3701) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=3857) (join (b:=3786) (cc (by decide +kernel)) (join (b:=3788) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=3951) (cc (by decide +kernel)) (join (b:=3993) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert24 : cert 4095 9984 :=
  (join (b:=6944) (join (b:=6450) (join (b:=5183) (join (b:=4303) (cc (by decide +kernel)) (join (b:=4743) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=5623) (cc (by decide +kernel)) (join (b:=6063) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=6703) (join (b:=6578) (cc (by decide +kernel)) (join (b:=6593) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=6830) (cc (by decide +kernel)) (join (b:=6845) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=9303) (join (b:=7983) (join (b:=7103) (cc (by decide +kernel)) (join (b:=7543) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=8423) (cc (by decide +kernel)) (join (b:=8863) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=9759) (join (b:=9558) (cc (by decide +kernel)) (join (b:=9683) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=9846) (cc (by decide +kernel)) (join (b:=9918) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert48 : cert 9984 10716 :=
  (join (b:=10365) (join (b:=10204) (join (b:=10116) (join (b:=10039) (cc (by decide +kernel)) (join (b:=10085) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=10152) (cc (by decide +kernel)) (join (b:=10193) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=10290) (join (b:=10236) (cc (by decide +kernel)) (join (b:=10267) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=10307) (cc (by decide +kernel)) (join (b:=10337) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=10546) (join (b:=10459) (join (b:=10403) (cc (by decide +kernel)) (join (b:=10432) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=10486) (cc (by decide +kernel)) (join (b:=10507) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=10670) (join (b:=10587) (cc (by decide +kernel)) (join (b:=10628) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=10713) (cc (by decide +kernel)) (join (b:=10714) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert72 : cert 10716 14789 :=
  (join (b:=12953) (join (b:=11788) (join (b:=10838) (join (b:=10755) (cc (by decide +kernel)) (join (b:=10800) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=10908) (cc (by decide +kernel)) (join (b:=11348) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=12747) (join (b:=12228) (cc (by decide +kernel)) (join (b:=12647) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=12832) (cc (by decide +kernel)) (join (b:=12868) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=13163) (join (b:=13088) (join (b:=13003) (cc (by decide +kernel)) (join (b:=13030) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=13089) (cc (by decide +kernel)) (join (b:=13091) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=13469) (join (b:=13256) (cc (by decide +kernel)) (join (b:=13318) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=13909) (cc (by decide +kernel)) (join (b:=14349) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert96 : cert 14789 19363 :=
  (join (b:=17243) (join (b:=16019) (join (b:=15762) (join (b:=15229) (cc (by decide +kernel)) (join (b:=15669) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=15820) (cc (by decide +kernel)) (join (b:=15948) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=16276) (join (b:=16023) (cc (by decide +kernel)) (join (b:=16145) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=16363) (cc (by decide +kernel)) (join (b:=16803) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=19077) (join (b:=18563) (join (b:=17683) (cc (by decide +kernel)) (join (b:=18123) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=18870) (cc (by decide +kernel)) (join (b:=18979) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=19255) (join (b:=19117) (cc (by decide +kernel)) (join (b:=19195) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=19305) (cc (by decide +kernel)) (join (b:=19334) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert120 : cert 19363 20281 :=
  (join (b:=19763) (join (b:=19572) (join (b:=19487) (join (b:=19405) (cc (by decide +kernel)) (join (b:=19446) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=19506) (cc (by decide +kernel)) (join (b:=19531) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=19677) (join (b:=19614) (cc (by decide +kernel)) (join (b:=19673) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=19693) (cc (by decide +kernel)) (join (b:=19735) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=20028) (join (b:=19865) (join (b:=19781) (cc (by decide +kernel)) (join (b:=19823) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=19925) (cc (by decide +kernel)) (join (b:=19985) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=20157) (join (b:=20073) (cc (by decide +kernel)) (join (b:=20111) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=20277) (cc (by decide +kernel)) (join (b:=20279) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert144 : cert 20281 25248 :=
  (join (b:=22265) (join (b:=21672) (join (b:=20533) (join (b:=20471) (cc (by decide +kernel)) (join (b:=20532) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=20792) (cc (by decide +kernel)) (join (b:=21232) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=22083) (join (b:=21927) (cc (by decide +kernel)) (join (b:=22008) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=22178) (cc (by decide +kernel)) (join (b:=22226) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=23572) (join (b:=22521) (join (b:=22351) (cc (by decide +kernel)) (join (b:=22435) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=22692) (cc (by decide +kernel)) (join (b:=23132) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=24892) (join (b:=24012) (cc (by decide +kernel)) (join (b:=24452) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=25065) (cc (by decide +kernel)) (join (b:=25120) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert168 : cert 25248 29069 :=
  (join (b:=28317) (join (b:=26106) (join (b:=25447) (join (b:=25322) (cc (by decide +kernel)) (join (b:=25326) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=25579) (cc (by decide +kernel)) (join (b:=25666) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=27426) (join (b:=26546) (cc (by decide +kernel)) (join (b:=26986) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=27866) (cc (by decide +kernel)) (join (b:=28173) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=28677) (join (b:=28545) (join (b:=28420) (cc (by decide +kernel)) (join (b:=28471) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=28593) (cc (by decide +kernel)) (join (b:=28623) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=28843) (join (b:=28733) (cc (by decide +kernel)) (join (b:=28783) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=28925) (cc (by decide +kernel)) (join (b:=29010) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert192 : cert 29069 31971 :=
  (join (b:=31518) (join (b:=30657) (join (b:=29367) (join (b:=29193) (cc (by decide +kernel)) (join (b:=29196) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=29777) (cc (by decide +kernel)) (join (b:=30217) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=31312) (join (b:=31097) (cc (by decide +kernel)) (join (b:=31237) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=31403) (cc (by decide +kernel)) (join (b:=31481) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=31738) (join (b:=31676) (join (b:=31567) (cc (by decide +kernel)) (join (b:=31594) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=31736) (cc (by decide +kernel)) (join (b:=31737) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=31823) (join (b:=31791) (cc (by decide +kernel)) (join (b:=31822) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=31825) (cc (by decide +kernel)) (join (b:=31873) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert216 : cert 31971 37752 :=
  (join (b:=34750) (join (b:=33573) (join (b:=32253) (join (b:=32081) (cc (by decide +kernel)) (join (b:=32083) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=32693) (cc (by decide +kernel)) (join (b:=33133) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=34491) (join (b:=34013) (cc (by decide +kernel)) (join (b:=34360) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=34507) (cc (by decide +kernel)) (join (b:=34614) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=36332) (join (b:=35012) (join (b:=34754) (cc (by decide +kernel)) (join (b:=34846) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=35452) (cc (by decide +kernel)) (join (b:=35892) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=37469) (join (b:=36772) (cc (by decide +kernel)) (join (b:=37212) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=37557) (cc (by decide +kernel)) (join (b:=37669) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert240 : cert 37752 38676 :=
  (join (b:=38242) (join (b:=38045) (join (b:=37898) (join (b:=37811) (cc (by decide +kernel)) (join (b:=37843) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=37956) (cc (by decide +kernel)) (join (b:=38002) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=38131) (join (b:=38067) (cc (by decide +kernel)) (join (b:=38089) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=38158) (cc (by decide +kernel)) (join (b:=38207) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=38465) (join (b:=38380) (join (b:=38263) (cc (by decide +kernel)) (join (b:=38332) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=38410) (cc (by decide +kernel)) (join (b:=38422) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=38553) (join (b:=38497) (cc (by decide +kernel)) (join (b:=38511) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=38601) (cc (by decide +kernel)) (join (b:=38670) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert264 : cert 38676 40743 :=
  (join (b:=39012) (join (b:=38844) (join (b:=38756) (join (b:=38718) (cc (by decide +kernel)) (join (b:=38754) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=38760) (cc (by decide +kernel)) (join (b:=38802) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=38970) (join (b:=38886) (cc (by decide +kernel)) (join (b:=38928) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=39010) (cc (by decide +kernel)) (join (b:=39011) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=39265) (join (b:=39096) (join (b:=39013) (cc (by decide +kernel)) (join (b:=39015) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=39180) (cc (by decide +kernel)) (join (b:=39264) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=40328) (join (b:=39448) (cc (by decide +kernel)) (join (b:=39888) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=40572) (cc (by decide +kernel)) (join (b:=40677) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert288 : cert 40743 44056 :=
  (join (b:=41430) (join (b:=40998) (join (b:=40913) (join (b:=40809) (cc (by decide +kernel)) (join (b:=40896) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=40977) (cc (by decide +kernel)) (join (b:=40997) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=41139) (join (b:=41000) (cc (by decide +kernel)) (join (b:=41061) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=41171) (cc (by decide +kernel)) (join (b:=41255) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=43090) (join (b:=41770) (join (b:=41685) (cc (by decide +kernel)) (join (b:=41769) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=42210) (cc (by decide +kernel)) (join (b:=42650) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=43800) (join (b:=43530) (cc (by decide +kernel)) (join (b:=43696) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=43841) (cc (by decide +kernel)) (join (b:=43957) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert312 : cert 44056 47764 :=
  (join (b:=47156) (join (b:=45889) (join (b:=44569) (join (b:=44058) (cc (by decide +kernel)) (join (b:=44313) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=45009) (cc (by decide +kernel)) (join (b:=45449) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=46910) (join (b:=46329) (cc (by decide +kernel)) (join (b:=46766) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=47018) (cc (by decide +kernel)) (join (b:=47086) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=47471) (join (b:=47314) (join (b:=47181) (cc (by decide +kernel)) (join (b:=47248) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=47370) (cc (by decide +kernel)) (join (b:=47416) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=47599) (join (b:=47515) (cc (by decide +kernel)) (join (b:=47567) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=47652) (cc (by decide +kernel)) (join (b:=47692) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert336 : cert 47764 50728 :=
  (join (b:=50218) (join (b:=49693) (join (b:=48373) (join (b:=47847) (cc (by decide +kernel)) (join (b:=47933) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=48813) (cc (by decide +kernel)) (join (b:=49253) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=50047) (join (b:=49883) (cc (by decide +kernel)) (join (b:=49986) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=50128) (cc (by decide +kernel)) (join (b:=50214) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=50472) (join (b:=50303) (join (b:=50300) (cc (by decide +kernel)) (join (b:=50301) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=50386) (cc (by decide +kernel)) (join (b:=50471) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=50557) (join (b:=50514) (cc (by decide +kernel)) (join (b:=50556) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=50558) (cc (by decide +kernel)) (join (b:=50560) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert360 : cert 50728 56319 :=
  (join (b:=53233) (join (b:=52355) (join (b:=51035) (join (b:=50729) (cc (by decide +kernel)) (join (b:=50814) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=51475) (cc (by decide +kernel)) (join (b:=51915) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=53013) (join (b:=52795) (cc (by decide +kernel)) (join (b:=52973) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=53141) (cc (by decide +kernel)) (join (b:=53230) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=54707) (join (b:=53489) (join (b:=53316) (cc (by decide +kernel)) (join (b:=53487) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=53827) (cc (by decide +kernel)) (join (b:=54267) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=56027) (join (b:=55147) (cc (by decide +kernel)) (join (b:=55587) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=56155) (cc (by decide +kernel)) (join (b:=56285) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert384 : cert 56319 59390 :=
  (join (b:=57231) (join (b:=56684) (join (b:=56542) (join (b:=56405) (cc (by decide +kernel)) (join (b:=56480) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=56565) (cc (by decide +kernel)) (join (b:=56621) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=56892) (join (b:=56739) (cc (by decide +kernel)) (join (b:=56821) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=56977) (cc (by decide +kernel)) (join (b:=57117) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=58235) (join (b:=57490) (join (b:=57406) (cc (by decide +kernel)) (join (b:=57489) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=57603) (cc (by decide +kernel)) (join (b:=57795) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=59169) (join (b:=58675) (cc (by decide +kernel)) (join (b:=59115) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=59222) (cc (by decide +kernel)) (join (b:=59334) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert408 : cert 59390 62878 :=
  (join (b:=60504) (join (b:=59647) (join (b:=59500) (join (b:=59428) (cc (by decide +kernel)) (join (b:=59476) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=59579) (cc (by decide +kernel)) (join (b:=59646) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=59759) (join (b:=59707) (cc (by decide +kernel)) (join (b:=59733) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=59850) (cc (by decide +kernel)) (join (b:=60248) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=62355) (join (b:=61799) (join (b:=60919) (cc (by decide +kernel)) (join (b:=61359) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=62239) (cc (by decide +kernel)) (join (b:=62278) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=62538) (join (b:=62480) (cc (by decide +kernel)) (join (b:=62534) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=62658) (cc (by decide +kernel)) (join (b:=62791) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert432 : cert 62878 68857 :=
  (join (b:=66417) (join (b:=65378) (join (b:=64198) (join (b:=63318) (cc (by decide +kernel)) (join (b:=63758) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=64638) (cc (by decide +kernel)) (join (b:=65078) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=65661) (join (b:=65488) (cc (by decide +kernel)) (join (b:=65595) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=65805) (cc (by decide +kernel)) (join (b:=65977) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=68523) (join (b:=67737) (join (b:=66857) (cc (by decide +kernel)) (join (b:=67297) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=68177) (cc (by decide +kernel)) (join (b:=68439) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=68716) (join (b:=68591) (cc (by decide +kernel)) (join (b:=68692) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=68778) (cc (by decide +kernel)) (join (b:=68781) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert456 : cert 68857 72224 :=
  (join (b:=69590) (join (b:=69176) (join (b:=69009) (join (b:=68943) (cc (by decide +kernel)) (join (b:=68950) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=69036) (cc (by decide +kernel)) (join (b:=69049) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=69208) (join (b:=69205) (cc (by decide +kernel)) (join (b:=69206) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=69291) (cc (by decide +kernel)) (join (b:=69292) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=71708) (join (b:=70910) (join (b:=70030) (cc (by decide +kernel)) (join (b:=70470) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=71350) (cc (by decide +kernel)) (join (b:=71584) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=71964) (join (b:=71724) (cc (by decide +kernel)) (join (b:=71830) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=71966) (cc (by decide +kernel)) (join (b:=72062) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert480 : cert 72224 75536 :=
  (join (b:=75116) (join (b:=74695) (join (b:=73544) (join (b:=72664) (cc (by decide +kernel)) (join (b:=73104) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=73984) (cc (by decide +kernel)) (join (b:=74424) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=75001) (join (b:=74838) (cc (by decide +kernel)) (join (b:=74937) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=75042) (cc (by decide +kernel)) (join (b:=75102) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=75376) (join (b:=75256) (join (b:=75171) (cc (by decide +kernel)) (join (b:=75214) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=75297) (cc (by decide +kernel)) (join (b:=75337) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=75463) (join (b:=75407) (cc (by decide +kernel)) (join (b:=75437) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=75493) (cc (by decide +kernel)) (join (b:=75522) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert504 : cert 75536 78033 :=
  (join (b:=75964) (join (b:=75702) (join (b:=75616) (join (b:=75560) (cc (by decide +kernel)) (join (b:=75588) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=75632) (cc (by decide +kernel)) (join (b:=75672) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=75798) (join (b:=75713) (cc (by decide +kernel)) (join (b:=75730) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=75841) (cc (by decide +kernel)) (join (b:=75896) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=76754) (join (b:=76134) (join (b:=75967) (cc (by decide +kernel)) (join (b:=76022) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=76135) (cc (by decide +kernel)) (join (b:=76314) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=77795) (join (b:=77194) (cc (by decide +kernel)) (join (b:=77634) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=77897) (cc (by decide +kernel)) (join (b:=77956) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert528 : cert 78033 82431 :=
  (join (b:=79851) (join (b:=78283) (join (b:=78196) (join (b:=78118) (cc (by decide +kernel)) (join (b:=78125) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=78210) (cc (by decide +kernel)) (join (b:=78212) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=78531) (join (b:=78369) (cc (by decide +kernel)) (join (b:=78411) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=78971) (cc (by decide +kernel)) (join (b:=79411) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=81133) (join (b:=80900) (join (b:=80291) (cc (by decide +kernel)) (join (b:=80731) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=81011) (cc (by decide +kernel)) (join (b:=81028) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=81383) (join (b:=81267) (cc (by decide +kernel)) (join (b:=81269) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=81551) (cc (by decide +kernel)) (join (b:=81991) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert552 : cert 82431 84878 :=
  (join (b:=84476) (join (b:=84198) (join (b:=83751) (join (b:=82871) (cc (by decide +kernel)) (join (b:=83311) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=84001) (cc (by decide +kernel)) (join (b:=84112) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=84373) (join (b:=84236) (cc (by decide +kernel)) (join (b:=84313) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=84421) (cc (by decide +kernel)) (join (b:=84454) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=84686) (join (b:=84603) (join (b:=84520) (cc (by decide +kernel)) (join (b:=84562) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=84625) (cc (by decide +kernel)) (join (b:=84644) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=84796) (join (b:=84729) (cc (by decide +kernel)) (join (b:=84772) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=84800) (cc (by decide +kernel)) (join (b:=84820) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert576 : cert 84878 87427 :=
  (join (b:=85401) (join (b:=85111) (join (b:=84982) (join (b:=84898) (cc (by decide +kernel)) (join (b:=84940) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=85026) (cc (by decide +kernel)) (join (b:=85068) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=85274) (join (b:=85190) (cc (by decide +kernel)) (join (b:=85231) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=85358) (cc (by decide +kernel)) (join (b:=85399) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=86303) (join (b:=85653) (join (b:=85403) (cc (by decide +kernel)) (join (b:=85652) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=85654) (cc (by decide +kernel)) (join (b:=85863) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=87194) (join (b:=86743) (cc (by decide +kernel)) (join (b:=87084) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=87258) (cc (by decide +kernel)) (join (b:=87331) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert600 : cert 87427 93252 :=
  (join (b:=90202) (join (b:=88212) (join (b:=87515) (join (b:=87474) (cc (by decide +kernel)) (join (b:=87513) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=87684) (cc (by decide +kernel)) (join (b:=87772) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=89532) (join (b:=88652) (cc (by decide +kernel)) (join (b:=89092) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=89972) (cc (by decide +kernel)) (join (b:=90185) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=90701) (join (b:=90445) (join (b:=90332) (cc (by decide +kernel)) (join (b:=90437) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=90528) (cc (by decide +kernel)) (join (b:=90699) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=91932) (join (b:=91052) (cc (by decide +kernel)) (join (b:=91492) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=92372) (cc (by decide +kernel)) (join (b:=92812) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert624 : cert 93252 96499 :=
  (join (b:=94043) (join (b:=93765) (join (b:=93556) (join (b:=93383) (cc (by decide +kernel)) (join (b:=93460) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=93635) (cc (by decide +kernel)) (join (b:=93706) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=93897) (join (b:=93818) (cc (by decide +kernel)) (join (b:=93845) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=93942) (cc (by decide +kernel)) (join (b:=94015) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=94901) (join (b:=94276) (join (b:=94151) (cc (by decide +kernel)) (join (b:=94211) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=94443) (cc (by decide +kernel)) (join (b:=94461) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=96221) (join (b:=95341) (cc (by decide +kernel)) (join (b:=95781) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=96357) (cc (by decide +kernel)) (join (b:=96432) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert648 : cert 96499 99628 :=
  (join (b:=96946) (join (b:=96840) (join (b:=96687) (join (b:=96601) (cc (by decide +kernel)) (join (b:=96624) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=96690) (cc (by decide +kernel)) (join (b:=96760) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=96912) (join (b:=96858) (cc (by decide +kernel)) (join (b:=96859) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=96943) (cc (by decide +kernel)) (join (b:=96944) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=97814) (join (b:=97202) (join (b:=96986) (cc (by decide +kernel)) (join (b:=97092) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=97204) (cc (by decide +kernel)) (join (b:=97374) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=99134) (join (b:=98254) (cc (by decide +kernel)) (join (b:=98694) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=99482) (cc (by decide +kernel)) (join (b:=99496) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert672 : cert 99628 103279 :=
  (join (b:=102676) (join (b:=100371) (join (b:=99792) (join (b:=99736) (cc (by decide +kernel)) (join (b:=99747) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=100002) (cc (by decide +kernel)) (join (b:=100004) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=101691) (join (b:=100811) (cc (by decide +kernel)) (join (b:=101251) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=102131) (cc (by decide +kernel)) (join (b:=102571) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=103070) (join (b:=102930) (join (b:=102765) (cc (by decide +kernel)) (join (b:=102857) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=102957) (cc (by decide +kernel)) (join (b:=103012) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=103188) (join (b:=103114) (cc (by decide +kernel)) (join (b:=103161) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=103210) (cc (by decide +kernel)) (join (b:=103252) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert696 : cert 103279 104131 :=
  (join (b:=103732) (join (b:=103531) (join (b:=103384) (join (b:=103329) (cc (by decide +kernel)) (join (b:=103363) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=103459) (cc (by decide +kernel)) (join (b:=103501) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=103618) (join (b:=103543) (cc (by decide +kernel)) (join (b:=103587) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=103632) (cc (by decide +kernel)) (join (b:=103674) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=103881) (join (b:=103839) (join (b:=103791) (cc (by decide +kernel)) (join (b:=103797) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=103875) (cc (by decide +kernel)) (join (b:=103877) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=104007) (join (b:=103923) (cc (by decide +kernel)) (join (b:=103965) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=104049) (cc (by decide +kernel)) (join (b:=104091) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert720 : cert 104131 106246 :=
  (join (b:=105655) (join (b:=104301) (join (b:=104134) (join (b:=104132) (cc (by decide +kernel)) (join (b:=104133) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=104136) (cc (by decide +kernel)) (join (b:=104217) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=104560) (join (b:=104385) (cc (by decide +kernel)) (join (b:=104386) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=105000) (cc (by decide +kernel)) (join (b:=105440) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=105993) (join (b:=105904) (join (b:=105735) (cc (by decide +kernel)) (join (b:=105805) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=105928) (cc (by decide +kernel)) (join (b:=105990) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=106161) (join (b:=106069) (cc (by decide +kernel)) (join (b:=106153) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=106162) (cc (by decide +kernel)) (join (b:=106219) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert744 : cert 106246 110339 :=
  (join (b:=107763) (join (b:=106507) (join (b:=106299) (join (b:=106247) (cc (by decide +kernel)) (join (b:=106249) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=106411) (cc (by decide +kernel)) (join (b:=106505) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=106762) (join (b:=106677) (cc (by decide +kernel)) (join (b:=106761) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=106883) (cc (by decide +kernel)) (join (b:=107323) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=109076) (join (b:=108821) (join (b:=108203) (cc (by decide +kernel)) (join (b:=108643) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=108921) (cc (by decide +kernel)) (join (b:=108962) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=109292) (join (b:=109176) (cc (by decide +kernel)) (join (b:=109178) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=109459) (cc (by decide +kernel)) (join (b:=109899) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert768 : cert 110339 114148 :=
  (join (b:=112492) (join (b:=112098) (join (b:=111659) (join (b:=110779) (cc (by decide +kernel)) (join (b:=111219) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=111894) (cc (by decide +kernel)) (join (b:=111983) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=112346) (join (b:=112186) (cc (by decide +kernel)) (join (b:=112267) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=112408) (cc (by decide +kernel)) (join (b:=112470) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=112752) (join (b:=112614) (join (b:=112532) (cc (by decide +kernel)) (join (b:=112580) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=112664) (cc (by decide +kernel)) (join (b:=112708) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=112922) (join (b:=112809) (cc (by decide +kernel)) (join (b:=112878) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=113268) (cc (by decide +kernel)) (join (b:=113708) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert792 : cert 114148 116599 :=
  (join (b:=115497) (join (b:=115305) (join (b:=115083) (join (b:=114588) (cc (by decide +kernel)) (join (b:=114983) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=115166) (cc (by decide +kernel)) (join (b:=115217) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=115421) (join (b:=115336) (cc (by decide +kernel)) (join (b:=115353) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=115422) (cc (by decide +kernel)) (join (b:=115424) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=115679) (join (b:=115635) (join (b:=115592) (cc (by decide +kernel)) (join (b:=115593) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=115677) (cc (by decide +kernel)) (join (b:=115678) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=115850) (join (b:=115681) (cc (by decide +kernel)) (join (b:=115849) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=115935) (cc (by decide +kernel)) (join (b:=116159) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert816 : cert 116599 121722 :=
  (join (b:=119179) (join (b:=118238) (join (b:=117919) (join (b:=117039) (cc (by decide +kernel)) (join (b:=117479) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=118109) (cc (by decide +kernel)) (join (b:=118223) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=118481) (join (b:=118344) (cc (by decide +kernel)) (join (b:=118479) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=118576) (cc (by decide +kernel)) (join (b:=118739) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=121351) (join (b:=120499) (join (b:=119619) (cc (by decide +kernel)) (join (b:=120059) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=120939) (cc (by decide +kernel)) (join (b:=121207) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=121566) (join (b:=121412) (cc (by decide +kernel)) (join (b:=121486) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=121637) (cc (by decide +kernel)) (join (b:=121667) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert840 : cert 121722 124727 :=
  (join (b:=122941) (join (b:=122194) (join (b:=121902) (join (b:=121775) (cc (by decide +kernel)) (join (b:=121832) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=121987) (cc (by decide +kernel)) (join (b:=122071) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=122610) (join (b:=122278) (cc (by decide +kernel)) (join (b:=122527) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=122611) (cc (by decide +kernel)) (join (b:=122739) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=124510) (join (b:=124261) (join (b:=123381) (cc (by decide +kernel)) (join (b:=123821) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=124379) (cc (by decide +kernel)) (join (b:=124468) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=124651) (join (b:=124595) (cc (by decide +kernel)) (join (b:=124639) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=124724) (cc (by decide +kernel)) (join (b:=124725) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert864 : cert 124727 127659 :=
  (join (b:=125238) (join (b:=124980) (join (b:=124895) (join (b:=124780) (cc (by decide +kernel)) (join (b:=124861) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=124896) (cc (by decide +kernel)) (join (b:=124932) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=124984) (join (b:=124981) (cc (by decide +kernel)) (join (b:=124982) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=125152) (cc (by decide +kernel)) (join (b:=125153) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=126882) (join (b:=125562) (join (b:=125239) (cc (by decide +kernel)) (join (b:=125240) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=126002) (cc (by decide +kernel)) (join (b:=126442) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=127456) (join (b:=127322) (cc (by decide +kernel)) (join (b:=127398) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=127585) (cc (by decide +kernel)) (join (b:=127655) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert888 : cert 127659 133834 :=
  (join (b:=130798) (join (b:=129319) (join (b:=127999) (join (b:=127784) (cc (by decide +kernel)) (join (b:=127912) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=128439) (cc (by decide +kernel)) (join (b:=128879) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=130483) (join (b:=129759) (cc (by decide +kernel)) (join (b:=130199) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=130624) (cc (by decide +kernel)) (join (b:=130713) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=132815) (join (b:=131495) (join (b:=130884) (cc (by decide +kernel)) (join (b:=131055) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=131935) (cc (by decide +kernel)) (join (b:=132375) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=133643) (join (b:=133255) (cc (by decide +kernel)) (join (b:=133558) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=133691) (cc (by decide +kernel)) (join (b:=133810) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert912 : cert 133834 136960 :=
  (join (b:=134329) (join (b:=134129) (join (b:=133976) (join (b:=133899) (cc (by decide +kernel)) (join (b:=133902) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=134064) (cc (by decide +kernel)) (join (b:=134071) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=134298) (join (b:=134157) (cc (by decide +kernel)) (join (b:=134170) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=134326) (cc (by decide +kernel)) (join (b:=134327) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=136025) (join (b:=134705) (join (b:=134412) (cc (by decide +kernel)) (join (b:=134413) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=135145) (cc (by decide +kernel)) (join (b:=135585) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=136718) (join (b:=136465) (cc (by decide +kernel)) (join (b:=136700) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=136847) (cc (by decide +kernel)) (join (b:=136954) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert936 : cert 136960 140558 :=
  (join (b:=140071) (join (b:=138427) (join (b:=137216) (join (b:=137043) (cc (by decide +kernel)) (join (b:=137214) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=137547) (cc (by decide +kernel)) (join (b:=137987) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=139747) (join (b:=138867) (cc (by decide +kernel)) (join (b:=139307) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=139873) (cc (by decide +kernel)) (join (b:=140009) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=140343) (join (b:=140229) (join (b:=140143) (cc (by decide +kernel)) (join (b:=140184) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=140246) (cc (by decide +kernel)) (join (b:=140295) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=140459) (join (b:=140385) (cc (by decide +kernel)) (join (b:=140421) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=140498) (cc (by decide +kernel)) (join (b:=140528) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert960 : cert 140558 142755 :=
  (join (b:=140877) (join (b:=140709) (join (b:=140643) (join (b:=140584) (cc (by decide +kernel)) (join (b:=140614) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=140657) (cc (by decide +kernel)) (join (b:=140681) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=140794) (join (b:=140739) (cc (by decide +kernel)) (join (b:=140765) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=140831) (cc (by decide +kernel)) (join (b:=140835) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=141171) (join (b:=141045) (join (b:=140920) (cc (by decide +kernel)) (join (b:=140975) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=141086) (cc (by decide +kernel)) (join (b:=141089) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=141435) (join (b:=141255) (cc (by decide +kernel)) (join (b:=141256) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=141875) (cc (by decide +kernel)) (join (b:=142315) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert984 : cert 142755 144769 :=
  (join (b:=143459) (join (b:=143203) (join (b:=143040) (join (b:=142875) (cc (by decide +kernel)) (join (b:=142948) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=143117) (cc (by decide +kernel)) (join (b:=143157) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=143373) (join (b:=143231) (cc (by decide +kernel)) (join (b:=143331) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=143374) (cc (by decide +kernel)) (join (b:=143428) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=143715) (join (b:=143629) (join (b:=143461) (cc (by decide +kernel)) (join (b:=143517) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=143630) (cc (by decide +kernel)) (join (b:=143632) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=143719) (join (b:=143716) (cc (by decide +kernel)) (join (b:=143717) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=143889) (cc (by decide +kernel)) (join (b:=144329) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1008 : cert 144769 149623 :=
  (join (b:=147547) (join (b:=146254) (join (b:=145999) (join (b:=145209) (cc (by decide +kernel)) (join (b:=145649) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=146130) (cc (by decide +kernel)) (join (b:=146147) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=146497) (join (b:=146388) (cc (by decide +kernel)) (join (b:=146390) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=146667) (cc (by decide +kernel)) (join (b:=147107) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=149338) (join (b:=148867) (join (b:=147987) (cc (by decide +kernel)) (join (b:=148427) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=149122) (cc (by decide +kernel)) (join (b:=149266) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=149508) (join (b:=149416) (cc (by decide +kernel)) (join (b:=149450) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=149558) (cc (by decide +kernel)) (join (b:=149604) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1032 : cert 149623 152198 :=
  (join (b:=150046) (join (b:=149874) (join (b:=149748) (join (b:=149665) (cc (by decide +kernel)) (join (b:=149706) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=149790) (cc (by decide +kernel)) (join (b:=149832) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=149959) (join (b:=149877) (cc (by decide +kernel)) (join (b:=149917) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=150001) (cc (by decide +kernel)) (join (b:=150043) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=150333) (join (b:=150168) (join (b:=150082) (cc (by decide +kernel)) (join (b:=150126) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=150211) (cc (by decide +kernel)) (join (b:=150290) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=150898) (join (b:=150392) (cc (by decide +kernel)) (join (b:=150462) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=151338) (cc (by decide +kernel)) (join (b:=151778) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1056 : cert 152198 156835 :=
  (join (b:=154213) (join (b:=152634) (join (b:=152453) (join (b:=152309) (cc (by decide +kernel)) (join (b:=152379) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=152548) (cc (by decide +kernel)) (join (b:=152595) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=152893) (join (b:=152636) (cc (by decide +kernel)) (join (b:=152805) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=153333) (cc (by decide +kernel)) (join (b:=153773) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=155557) (join (b:=155314) (join (b:=154653) (cc (by decide +kernel)) (join (b:=155093) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=155435) (cc (by decide +kernel)) (join (b:=155452) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=155794) (join (b:=155691) (cc (by decide +kernel)) (join (b:=155693) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=155955) (cc (by decide +kernel)) (join (b:=156395) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1080 : cert 156835 161054 :=
  (join (b:=158971) (join (b:=158610) (join (b:=158155) (join (b:=157275) (cc (by decide +kernel)) (join (b:=157715) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=158396) (cc (by decide +kernel)) (join (b:=158536) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=158836) (join (b:=158696) (cc (by decide +kernel)) (join (b:=158770) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=158895) (cc (by decide +kernel)) (join (b:=158955) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=159332) (join (b:=159136) (join (b:=159024) (cc (by decide +kernel)) (join (b:=159080) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=159164) (cc (by decide +kernel)) (join (b:=159273) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=159734) (join (b:=159397) (cc (by decide +kernel)) (join (b:=159565) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=160174) (cc (by decide +kernel)) (join (b:=160614) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1104 : cert 161054 163111 :=
  (join (b:=162070) (join (b:=161851) (join (b:=161680) (join (b:=161494) (cc (by decide +kernel)) (join (b:=161595) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=161717) (cc (by decide +kernel)) (join (b:=161800) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=161937) (join (b:=161863) (cc (by decide +kernel)) (join (b:=161936) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=161939) (cc (by decide +kernel)) (join (b:=161989) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=162194) (join (b:=162136) (join (b:=162107) (cc (by decide +kernel)) (join (b:=162108) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=162192) (cc (by decide +kernel)) (join (b:=162193) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=162365) (join (b:=162196) (cc (by decide +kernel)) (join (b:=162364) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=162450) (cc (by decide +kernel)) (join (b:=162671) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1128 : cert 163111 168195 :=
  (join (b:=165492) (join (b:=164757) (join (b:=164431) (join (b:=163551) (cc (by decide +kernel)) (join (b:=163991) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=164609) (cc (by decide +kernel)) (join (b:=164627) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=164952) (join (b:=164863) (cc (by decide +kernel)) (join (b:=164869) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=165123) (cc (by decide +kernel)) (join (b:=165125) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=167791) (join (b:=166812) (join (b:=165932) (cc (by decide +kernel)) (join (b:=166372) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=167252) (cc (by decide +kernel)) (join (b:=167692) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=168057) (join (b:=167921) (cc (by decide +kernel)) (join (b:=168004) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=168098) (cc (by decide +kernel)) (join (b:=168145) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1152 : cert 168195 169065 :=
  (join (b:=168647) (join (b:=168436) (join (b:=168337) (join (b:=168243) (cc (by decide +kernel)) (join (b:=168287) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=168354) (cc (by decide +kernel)) (join (b:=168393) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=168565) (join (b:=168479) (cc (by decide +kernel)) (join (b:=168522) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=168607) (cc (by decide +kernel)) (join (b:=168610) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=168815) (join (b:=168696) (join (b:=168689) (cc (by decide +kernel)) (join (b:=168694) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=168730) (cc (by decide +kernel)) (join (b:=168772) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=168940) (join (b:=168857) (cc (by decide +kernel)) (join (b:=168898) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=168970) (cc (by decide +kernel)) (join (b:=169023) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1176 : cert 169065 171368 :=
  (join (b:=170857) (join (b:=169317) (join (b:=169191) (join (b:=169107) (cc (by decide +kernel)) (join (b:=169149) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=169233) (cc (by decide +kernel)) (join (b:=169275) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=170281) (join (b:=169401) (cc (by decide +kernel)) (join (b:=169841) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=170721) (cc (by decide +kernel)) (join (b:=170788) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=171217) (join (b:=171064) (join (b:=170948) (cc (by decide +kernel)) (join (b:=171026) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=171112) (cc (by decide +kernel)) (join (b:=171138) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=171283) (join (b:=171281) (cc (by decide +kernel)) (join (b:=171282) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=171340) (cc (by decide +kernel)) (join (b:=171367) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1200 : cert 171368 175838 :=
  (join (b:=173326) (join (b:=171798) (join (b:=171532) (join (b:=171370) (cc (by decide +kernel)) (join (b:=171420) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=171626) (cc (by decide +kernel)) (join (b:=171628) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=172006) (join (b:=171882) (cc (by decide +kernel)) (join (b:=171883) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=172446) (cc (by decide +kernel)) (join (b:=172886) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=174174) (join (b:=173951) (join (b:=173766) (cc (by decide +kernel)) (join (b:=173913) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=174089) (cc (by decide +kernel)) (join (b:=174170) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=174518) (join (b:=174308) (cc (by decide +kernel)) (join (b:=174427) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=174958) (cc (by decide +kernel)) (join (b:=175398) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1224 : cert 175838 179709 :=
  (join (b:=177653) (join (b:=177295) (join (b:=177014) (join (b:=176278) (cc (by decide +kernel)) (join (b:=176718) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=177102) (cc (by decide +kernel)) (join (b:=177200) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=177525) (join (b:=177382) (cc (by decide +kernel)) (join (b:=177455) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=177579) (cc (by decide +kernel)) (join (b:=177613) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=177936) (join (b:=177785) (join (b:=177701) (cc (by decide +kernel)) (join (b:=177735) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=177829) (cc (by decide +kernel)) (join (b:=177873) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=178389) (join (b:=177999) (cc (by decide +kernel)) (join (b:=178043) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=178829) (cc (by decide +kernel)) (join (b:=179269) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1248 : cert 179709 183128 :=
  (join (b:=180672) (join (b:=180414) (join (b:=180205) (join (b:=180073) (cc (by decide +kernel)) (join (b:=180158) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=180323) (cc (by decide +kernel)) (join (b:=180348) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=180585) (join (b:=180417) (cc (by decide +kernel)) (join (b:=180490) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=180586) (cc (by decide +kernel)) (join (b:=180655) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=180927) (join (b:=180841) (join (b:=180691) (cc (by decide +kernel)) (join (b:=180825) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=180842) (cc (by decide +kernel)) (join (b:=180844) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=181808) (join (b:=180928) (cc (by decide +kernel)) (join (b:=181368) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=182248) (cc (by decide +kernel)) (join (b:=182688) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1272 : cert 183128 187084 :=
  (join (b:=185620) (join (b:=183602) (join (b:=183381) (join (b:=183239) (cc (by decide +kernel)) (join (b:=183345) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=183488) (cc (by decide +kernel)) (join (b:=183600) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=184300) (join (b:=183690) (cc (by decide +kernel)) (join (b:=183860) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=184740) (cc (by decide +kernel)) (join (b:=185180) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=186710) (join (b:=186471) (join (b:=186060) (cc (by decide +kernel)) (join (b:=186328) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=186546) (cc (by decide +kernel)) (join (b:=186633) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=186864) (join (b:=186780) (cc (by decide +kernel)) (join (b:=186830) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=186919) (cc (by decide +kernel)) (join (b:=186994) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1296 : cert 187084 190101 :=
  (join (b:=189591) (join (b:=187871) (join (b:=187210) (join (b:=187088) (cc (by decide +kernel)) (join (b:=187129) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=187340) (cc (by decide +kernel)) (join (b:=187431) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=189191) (join (b:=188311) (cc (by decide +kernel)) (join (b:=188751) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=189422) (cc (by decide +kernel)) (join (b:=189525) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=189848) (join (b:=189761) (join (b:=189657) (cc (by decide +kernel)) (join (b:=189743) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=189818) (cc (by decide +kernel)) (join (b:=189846) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=190016) (join (b:=189901) (cc (by decide +kernel)) (join (b:=189981) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=190017) (cc (by decide +kernel)) (join (b:=190053) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1320 : cert 190101 194735 :=
  (join (b:=192036) (join (b:=190359) (join (b:=190105) (join (b:=190102) (cc (by decide +kernel)) (join (b:=190103) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=190273) (cc (by decide +kernel)) (join (b:=190274) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=190716) (join (b:=190360) (cc (by decide +kernel)) (join (b:=190361) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=191156) (cc (by decide +kernel)) (join (b:=191596) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=192904) (join (b:=192650) (join (b:=192476) (cc (by decide +kernel)) (join (b:=192591) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=192729) (cc (by decide +kernel)) (join (b:=192833) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=193415) (join (b:=192906) (cc (by decide +kernel)) (join (b:=193161) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=193855) (cc (by decide +kernel)) (join (b:=194295) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1344 : cert 194735 199312 :=
  (join (b:=198297) (join (b:=196004) (join (b:=195723) (join (b:=195175) (cc (by decide +kernel)) (join (b:=195591) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=195833) (cc (by decide +kernel)) (join (b:=195906) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=196977) (join (b:=196097) (cc (by decide +kernel)) (join (b:=196537) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=197417) (cc (by decide +kernel)) (join (b:=197857) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=199063) (join (b:=198893) (join (b:=198708) (cc (by decide +kernel)) (join (b:=198809) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=198948) (cc (by decide +kernel)) (join (b:=199038) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=199149) (join (b:=199088) (cc (by decide +kernel)) (join (b:=199148) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=199151) (cc (by decide +kernel)) (join (b:=199219) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1368 : cert 199312 205118 :=
  (join (b:=202079) (join (b:=200893) (join (b:=199664) (join (b:=199354) (cc (by decide +kernel)) (join (b:=199440) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=200013) (cc (by decide +kernel)) (join (b:=200453) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=201823) (join (b:=201333) (cc (by decide +kernel)) (join (b:=201773) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=201900) (cc (by decide +kernel)) (join (b:=202025) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=203303) (join (b:=202336) (join (b:=202083) (cc (by decide +kernel)) (join (b:=202203) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=202423) (cc (by decide +kernel)) (join (b:=202863) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=204623) (join (b:=203743) (cc (by decide +kernel)) (join (b:=204183) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=204917) (cc (by decide +kernel)) (join (b:=205040) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1392 : cert 205118 206019 :=
  (join (b:=205652) (join (b:=205479) (join (b:=205347) (join (b:=205205) (cc (by decide +kernel)) (join (b:=205279) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=205401) (cc (by decide +kernel)) (join (b:=205448) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=205565) (join (b:=205515) (cc (by decide +kernel)) (join (b:=205555) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=205597) (cc (by decide +kernel)) (join (b:=205628) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=205821) (join (b:=205726) (join (b:=205660) (cc (by decide +kernel)) (join (b:=205698) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=205755) (cc (by decide +kernel)) (join (b:=205784) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=205907) (join (b:=205839) (cc (by decide +kernel)) (join (b:=205867) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=205936) (cc (by decide +kernel)) (join (b:=205977) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1416 : cert 206019 208582 :=
  (join (b:=208067) (join (b:=206201) (join (b:=206079) (join (b:=206062) (cc (by decide +kernel)) (join (b:=206077) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=206118) (cc (by decide +kernel)) (join (b:=206163) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=207151) (join (b:=206271) (cc (by decide +kernel)) (join (b:=206711) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=207591) (cc (by decide +kernel)) (join (b:=207982) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=208410) (join (b:=208255) (join (b:=208114) (cc (by decide +kernel)) (join (b:=208232) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=208323) (cc (by decide +kernel)) (join (b:=208326) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=208495) (join (b:=208493) (cc (by decide +kernel)) (join (b:=208494) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=208548) (cc (by decide +kernel)) (join (b:=208580) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1440 : cert 208582 212848 :=
  (join (b:=210330) (join (b:=208837) (join (b:=208751) (join (b:=208647) (cc (by decide +kernel)) (join (b:=208750) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=208753) (cc (by decide +kernel)) (join (b:=208836) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=209010) (join (b:=208838) (cc (by decide +kernel)) (join (b:=208840) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=209450) (cc (by decide +kernel)) (join (b:=209890) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=211383) (join (b:=211132) (join (b:=210770) (cc (by decide +kernel)) (join (b:=211117) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=211264) (cc (by decide +kernel)) (join (b:=211372) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=211640) (join (b:=211430) (cc (by decide +kernel)) (join (b:=211638) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=211968) (cc (by decide +kernel)) (join (b:=212408) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1464 : cert 212848 215167 :=
  (join (b:=214750) (join (b:=214480) (join (b:=214168) (join (b:=213288) (cc (by decide +kernel)) (join (b:=213728) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=214287) (cc (by decide +kernel)) (join (b:=214399) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=214641) (join (b:=214556) (cc (by decide +kernel)) (join (b:=214582) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=214695) (cc (by decide +kernel)) (join (b:=214738) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=214995) (join (b:=214873) (join (b:=214797) (cc (by decide +kernel)) (join (b:=214833) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=214914) (cc (by decide +kernel)) (join (b:=214956) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=215080) (join (b:=214998) (cc (by decide +kernel)) (join (b:=215038) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=215122) (cc (by decide +kernel)) (join (b:=215164) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1488 : cert 215167 218935 :=
  (join (b:=217127) (join (b:=215453) (join (b:=215287) (join (b:=215203) (cc (by decide +kernel)) (join (b:=215247) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=215331) (cc (by decide +kernel)) (join (b:=215374) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=215807) (join (b:=215499) (cc (by decide +kernel)) (join (b:=215579) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=216247) (cc (by decide +kernel)) (join (b:=216687) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=217628) (join (b:=217470) (join (b:=217299) (cc (by decide +kernel)) (join (b:=217372) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=217541) (cc (by decide +kernel)) (join (b:=217589) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=217884) (join (b:=217715) (cc (by decide +kernel)) (join (b:=217798) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=218055) (cc (by decide +kernel)) (join (b:=218495) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1512 : cert 218935 224040 :=
  (join (b:=221533) (join (b:=220573) (join (b:=220255) (join (b:=219375) (cc (by decide +kernel)) (join (b:=219815) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=220439) (cc (by decide +kernel)) (join (b:=220556) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=220814) (join (b:=220678) (cc (by decide +kernel)) (join (b:=220812) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=220927) (cc (by decide +kernel)) (join (b:=221093) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=223685) (join (b:=222853) (join (b:=221973) (cc (by decide +kernel)) (join (b:=222413) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=223293) (cc (by decide +kernel)) (join (b:=223542) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=223910) (join (b:=223785) (cc (by decide +kernel)) (join (b:=223840) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=223956) (cc (by decide +kernel)) (join (b:=223986) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1536 : cert 224040 227191 :=
  (join (b:=226134) (join (b:=224449) (join (b:=224208) (join (b:=224096) (cc (by decide +kernel)) (join (b:=224146) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=224289) (cc (by decide +kernel)) (join (b:=224386) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=224814) (join (b:=224557) (cc (by decide +kernel)) (join (b:=224600) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=225254) (cc (by decide +kernel)) (join (b:=225694) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=226972) (join (b:=226784) (join (b:=226574) (cc (by decide +kernel)) (join (b:=226685) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=226825) (cc (by decide +kernel)) (join (b:=226909) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=227058) (join (b:=226985) (cc (by decide +kernel)) (join (b:=227057) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=227060) (cc (by decide +kernel)) (join (b:=227110) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1560 : cert 227191 230815 :=
  (join (b:=228232) (join (b:=227315) (join (b:=227257) (join (b:=227228) (cc (by decide +kernel)) (join (b:=227229) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=227313) (cc (by decide +kernel)) (join (b:=227314) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=227486) (join (b:=227317) (cc (by decide +kernel)) (join (b:=227485) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=227571) (cc (by decide +kernel)) (join (b:=227792) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=229875) (join (b:=229552) (join (b:=228672) (cc (by decide +kernel)) (join (b:=229112) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=229743) (cc (by decide +kernel)) (join (b:=229859) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=230117) (join (b:=229981) (cc (by decide +kernel)) (join (b:=230115) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=230215) (cc (by decide +kernel)) (join (b:=230375) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1584 : cert 230815 233769 :=
  (join (b:=233332) (join (b:=232950) (join (b:=232135) (join (b:=231255) (cc (by decide +kernel)) (join (b:=231695) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=232575) (cc (by decide +kernel)) (join (b:=232844) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=233192) (join (b:=233066) (cc (by decide +kernel)) (join (b:=233132) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=233225) (cc (by decide +kernel)) (join (b:=233277) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=233559) (join (b:=233471) (join (b:=233381) (cc (by decide +kernel)) (join (b:=233428) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=233476) (cc (by decide +kernel)) (join (b:=233516) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=233688) (join (b:=233602) (cc (by decide +kernel)) (join (b:=233645) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=233729) (cc (by decide +kernel)) (join (b:=233732) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1608 : cert 233769 236055 :=
  (join (b:=234186) (join (b:=233936) (join (b:=233817) (join (b:=233811) (cc (by decide +kernel)) (join (b:=233815) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=233851) (cc (by decide +kernel)) (join (b:=233893) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=234061) (join (b:=233978) (cc (by decide +kernel)) (join (b:=234019) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=234093) (cc (by decide +kernel)) (join (b:=234144) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=234438) (join (b:=234312) (join (b:=234228) (cc (by decide +kernel)) (join (b:=234270) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=234354) (cc (by decide +kernel)) (join (b:=234396) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=235402) (join (b:=234522) (cc (by decide +kernel)) (join (b:=234962) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=235842) (cc (by decide +kernel)) (join (b:=235952) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1632 : cert 236055 239295 :=
  (join (b:=236793) (join (b:=236361) (join (b:=236273) (join (b:=236107) (cc (by decide +kernel)) (join (b:=236188) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=236277) (cc (by decide +kernel)) (join (b:=236357) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=236502) (join (b:=236363) (cc (by decide +kernel)) (join (b:=236424) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=236534) (cc (by decide +kernel)) (join (b:=236618) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=238453) (join (b:=237133) (join (b:=237048) (cc (by decide +kernel)) (join (b:=237132) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=237573) (cc (by decide +kernel)) (join (b:=238013) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=239072) (join (b:=238893) (cc (by decide +kernel)) (join (b:=239034) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=239209) (cc (by decide +kernel)) (join (b:=239291) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1656 : cert 239295 243057 :=
  (join (b:=242457) (join (b:=240955) (join (b:=239635) (join (b:=239431) (cc (by decide +kernel)) (join (b:=239548) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=240075) (cc (by decide +kernel)) (join (b:=240515) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=242140) (join (b:=241395) (cc (by decide +kernel)) (join (b:=241835) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=242286) (cc (by decide +kernel)) (join (b:=242388) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=242792) (join (b:=242626) (join (b:=242520) (cc (by decide +kernel)) (join (b:=242565) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=242691) (cc (by decide +kernel)) (join (b:=242749) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=242945) (join (b:=242837) (cc (by decide +kernel)) (join (b:=242889) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=242973) (cc (by decide +kernel)) (join (b:=243029) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1680 : cert 243057 245965 :=
  (join (b:=245474) (join (b:=244616) (join (b:=243296) (join (b:=243129) (cc (by decide +kernel)) (join (b:=243210) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=243736) (cc (by decide +kernel)) (join (b:=244176) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=245280) (join (b:=245056) (cc (by decide +kernel)) (join (b:=245205) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=245349) (cc (by decide +kernel)) (join (b:=245449) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=245776) (join (b:=245609) (join (b:=245535) (cc (by decide +kernel)) (join (b:=245538) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=245706) (cc (by decide +kernel)) (join (b:=245707) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=245946) (join (b:=245793) (cc (by decide +kernel)) (join (b:=245812) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=245962) (cc (by decide +kernel)) (join (b:=245963) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1704 : cert 245965 251702 :=
  (join (b:=248596) (join (b:=247809) (join (b:=246489) (join (b:=246048) (cc (by decide +kernel)) (join (b:=246049) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=246929) (cc (by decide +kernel)) (join (b:=247369) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=248373) (join (b:=248249) (cc (by decide +kernel)) (join (b:=248337) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=248501) (cc (by decide +kernel)) (join (b:=248593) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=250066) (join (b:=248852) (join (b:=248679) (cc (by decide +kernel)) (join (b:=248850) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=249186) (cc (by decide +kernel)) (join (b:=249626) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=251386) (join (b:=250506) (cc (by decide +kernel)) (join (b:=250946) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=251510) (cc (by decide +kernel)) (join (b:=251613) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1728 : cert 251702 254841 :=
  (join (b:=252467) (join (b:=252070) (join (b:=251921) (join (b:=251787) (cc (by decide +kernel)) (join (b:=251864) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=251953) (cc (by decide +kernel)) (join (b:=251999) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=252210) (join (b:=252135) (cc (by decide +kernel)) (join (b:=252207) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=252290) (cc (by decide +kernel)) (join (b:=252333) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=254505) (join (b:=253432) (join (b:=252552) (cc (by decide +kernel)) (join (b:=252992) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=253872) (cc (by decide +kernel)) (join (b:=254312) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=254752) (join (b:=254583) (cc (by decide +kernel)) (join (b:=254653) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=254777) (cc (by decide +kernel)) (join (b:=254838) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1752 : cert 254841 258971 :=
  (join (b:=256274) (join (b:=255095) (join (b:=255009) (join (b:=254907) (cc (by decide +kernel)) (join (b:=254984) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=255010) (cc (by decide +kernel)) (join (b:=255069) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=255249) (join (b:=255097) (cc (by decide +kernel)) (join (b:=255151) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=255689) (cc (by decide +kernel)) (join (b:=255867) (cc (by decide +kernel)) (cc (by decide +kernel)))))) (join (b:=257850) (join (b:=257594) (join (b:=256714) (cc (by decide +kernel)) (join (b:=257154) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=257710) (cc (by decide +kernel)) (join (b:=257771) (cc (by decide +kernel)) (cc (by decide +kernel))))) (join (b:=258027) (join (b:=257954) (cc (by decide +kernel)) (join (b:=258025) (cc (by decide +kernel)) (cc (by decide +kernel)))) (join (b:=258282) (cc (by decide +kernel)) (join (b:=258531) (cc (by decide +kernel)) (cc (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
theorem gcert1776 : cert 258971 260484 :=
  (join (b:=259851) (join (b:=259411) (cc (by decide +kernel)) (cc (by decide +kernel))) (join (b:=260291) (cc (by decide +kernel)) (cc (by decide +kernel))))

theorem all_high : cert 0 260484 := (join (join (join (join (join (join gcert0 gcert24) (join gcert48 gcert72)) (join (join gcert96 gcert120) (join gcert144 (join gcert168 gcert192)))) (join (join (join gcert216 gcert240) (join gcert264 gcert288)) (join (join gcert312 gcert336) (join gcert360 (join gcert384 gcert408))))) (join (join (join (join gcert432 gcert456) (join gcert480 gcert504)) (join (join gcert528 gcert552) (join gcert576 (join gcert600 gcert624)))) (join (join (join gcert648 gcert672) (join gcert696 (join gcert720 gcert744))) (join (join gcert768 gcert792) (join gcert816 (join gcert840 gcert864)))))) (join (join (join (join (join gcert888 gcert912) (join gcert936 gcert960)) (join (join gcert984 gcert1008) (join gcert1032 (join gcert1056 gcert1080)))) (join (join (join gcert1104 gcert1128) (join gcert1152 (join gcert1176 gcert1200))) (join (join gcert1224 gcert1248) (join gcert1272 (join gcert1296 gcert1320))))) (join (join (join (join gcert1344 gcert1368) (join gcert1392 gcert1416)) (join (join gcert1440 gcert1464) (join gcert1488 (join gcert1512 gcert1536)))) (join (join (join gcert1560 gcert1584) (join gcert1608 (join gcert1632 gcert1656))) (join (join gcert1680 gcert1704) (join gcert1728 (join gcert1752 gcert1776)))))))

end FourSquare43

/-! ## Assembly -/

open FourSquare43

theorem OMA.solution : type_of% @OMA.S_oeis_a275409.main := by
  intro n
  by_cases hn : 50000000 < n
  · exact Low.good_goal (upperFinal all_high hn)
  rcases Low.low_range Low.rest_ok n (Nat.zero_le n) (by omega) with h|h
  · exact Low.tiny_goal h
  exact Low.good_goal h

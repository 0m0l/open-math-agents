import OMAStatements.S_mo_308577
import Mathlib
open OMA.S_mo_308577
namespace Rig
variable {k : Type}

def pack (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (v : k → k) (hv : ∀ a, a ≠ 0 → v a = a⁻¹) : OrderedField k where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := v
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun a h => by rw [hv a h, mul_inv_cancel₀ h]
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  le_antisymm := fun _ _ => le_antisymm
  le_total := le_total
  lt_iff_le_not_le := fun _ _ => lt_iff_le_not_ge
  add_le_add_left := fun _ _ c h => add_le_add_right h c
  mul_pos := fun _ _ => mul_pos
  zero_lt_one := zero_lt_one

set_option maxHeartbeats 2000000 in
lemma unpack (F : OrderedField k) :
    ∃ (_f : Field k) (_l : LinearOrder k) (_o : IsStrictOrderedRing k)
      (v : k → k) (hv : ∀ a, a ≠ 0 → v a = a⁻¹), F = pack k v hv := by
  classical
  letI : Add k := ⟨F.add⟩
  letI : Mul k := ⟨F.mul⟩
  letI : Zero k := ⟨F.zero⟩
  letI : One k := ⟨F.one⟩
  letI : Neg k := ⟨F.neg⟩
  letI : Inv k := ⟨fun a => if a = 0 then 0 else F.inv a⟩
  have hi (a : k) (h : a ≠ 0) : F.inv a = a⁻¹ := (if_neg h).symm
  letI : Field k := Field.ofMinimalAxioms k F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul (fun a h => by rw [← hi a h]; exact F.mul_inv_cancel a h)
    (if_pos rfl) F.left_distrib ⟨_, _, F.zero_ne_one⟩
  letI : LinearOrder k := {
    le := F.le
    lt := F.lt
    le_refl := F.le_refl
    le_trans := F.le_trans
    le_antisymm := F.le_antisymm
    le_total := F.le_total
    lt_iff_le_not_ge := F.lt_iff_le_not_le
    toDecidableLE := Classical.decRel _ }
  letI : IsOrderedAddMonoid k := ⟨fun a b h c => by
    rw [add_comm a, add_comm b]; exact F.add_le_add_left a b c h,
    fun a b h c => F.add_le_add_left a b c h⟩
  letI : ZeroLEOneClass k := ⟨(F.lt_iff_le_not_le _ _ |>.mp F.zero_lt_one).1⟩
  letI := IsStrictOrderedRing.of_mul_pos F.mul_pos
  exact ⟨_, _, this, F.inv, hi, rfl⟩
variable [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {v : k → k} {hv : ∀ a, a ≠ 0 → v a = a⁻¹} {p q n : ℕ}

def s (p q : ℕ) (i : Fin (p+q)) : k := if i.val < p then 1 else -1

def g (p q : ℕ) (x y : Fin (p+q) → k) : k := ∑ i, s p q i * (x i * y i)

lemma gs (x y : Fin (p+q) → k) : g p q x y = g p q y x := by
  simp only [g, mul_comm (x _) (y _)]

lemma ga (x y z : Fin (p+q) → k) : g p q (x+y) z = g p q x z + g p q y z := by
  simp [g, add_mul, mul_add, Finset.sum_add_distrib]

lemma gm (a : k) (x z : Fin (p+q) → k) : g p q (a • x) z = a * g p q x z := by
  simp [g, Finset.mul_sum, mul_assoc, mul_left_comm]

lemma fs (f : Fin n → k) : finSum (pack k v hv) f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum, pack]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

lemma inner (x y : Fin (p+q) → k) : semiInner (pack k v hv) p q x y = g p q x y := by
  rw [semiInner, fs]
  rfl

def Q (p q : ℕ) (x y : Fin (p+q) → k) := g p q x x * g p q y y - g p q x y ^ 2

lemma gram (x y : Fin (p+q) → k) : gramDet (pack k v hv) p q x y = Q p q x y := by
  simp only [gramDet, inner, Q, sq, sub_eq_add_neg]
  rfl

variable (T : AlgCurvTensor (pack k v hv) n)

lemma ra (x y z w u : Fin n → k) : T.R (x+y) z w u = T.R x z w u + T.R y z w u :=
  T.add_left _ _ _ _ _
lemma rm (a : k) (x z w u : Fin n → k) : T.R (a • x) z w u = a * T.R x z w u :=
  T.smul_left _ _ _ _ _
lemma sk (x y z w : Fin n → k) : T.R x y z w = -T.R y x z w := T.skew_left _ _ _ _
lemma ps (x y z w : Fin n → k) : T.R x y z w = T.R z w x y := T.pair_symm _ _ _ _
lemma bi (x y z w : Fin n → k) : T.R x y z w + T.R y z x w + T.R z x y w = 0 :=
  T.bianchi _ _ _ _
lemma r3 (x y z w u : Fin n → k) : T.R z w (x+y) u = T.R z w x u + T.R z w y u := by
  rw [ps, ra, ps T x, ps T y]
lemma m3 (a : k) (x z w u : Fin n → k) : T.R z w (a • x) u = a * T.R z w x u := by
  rw [ps, rm, ps T x]

def H (x y : Fin n → k) := T.R x y x y
lemma hs (x y : Fin n → k) : H T x y = H T y x := by
  unfold H
  rw [sk, ps T y, sk T x, neg_neg]

lemma expand (a b : k) (x y z : Fin n → k) :
    H T (a • x + b • y) z =
    a^2 * H T x z + b^2 * H T y z + 2*a*b*T.R x z y z := by
  simp only [H, ra, rm, r3, m3, ps T y z x z]
  ring

open Filter Topology
lemma boundPoly (f : k → k) (a b c : k) (hf : ∀ t, f t = a + t^2*b + t*c)
    (h : ∀ t, 0 ≤ f t * (1 - t^2)) : f 1 = 0 := by
  letI := Preorder.topology k
  letI : OrderTopology k := ⟨rfl⟩
  have hc : Continuous f := by rw [funext hf]; fun_prop
  have hl : 0 ≤ f 1 := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio 1))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (-1:k) < 1 by norm_num))] with t ht ht'
    change t < 1 at ht
    change -1 < t at ht'
    exact nonneg_of_mul_nonneg_left (h t) (by nlinarith)
  apply le_antisymm _ hl
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 1))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 1 < t at ht
  by_contra! hh
  exact (h t).not_gt (mul_neg_of_pos_of_neg hh (by nlinarith))

lemma gr (a : k) (x y : Fin (p+q) → k) : g p q x (a • y) = a * g p q x y := by
  rw [gs, gm, gs y] 
lemma gar (x y z : Fin (p+q) → k) : g p q x (y+z) = g p q x y + g p q x z := by
  rw [gs, ga, gs y, gs z]

variable (U : AlgCurvTensor (pack k v hv) (p+q))

def Bounded : Prop := ∃ d C : k, d ≠ 0 ∧ ∀ x y,
    0 ≤ d * (H U x y - C * Q p q x y) * Q p q x y

set_option maxHeartbeats 1000000 in
lemma opp (h : Bounded U) (x y z : Fin (p+q) → k)
    (xy : g p q x y = 0) (xz : g p q x z = 0) (yz : g p q y z = 0)
    (hx : g p q x x ≠ 0) (hz : g p q z z ≠ 0) (hy : g p q y y = -g p q x x) :
    H U x z + H U y z = 0 := by
  obtain ⟨d,C,hd,h⟩ := h
  let A := g p q x x * g p q z z
  have aux (b : k) (hb : b^2 = 1) :
      H U x z + H U y z + 2*b*U.R x z y z = 0 := by
    let f := fun t : k => d * (H U x z + t^2 * H U y z + 2*t*b*U.R x z y z -
      C * (A * (1-t^2))) * A
    have e : f 1 = 0 := by
      apply boundPoly f (d*(H U x z-C*A)*A) (d*(H U y z+C*A)*A)
        (d*(2*b*U.R x z y z)*A) (by intro; unfold f; ring)
      intro t
      have eq : Q p q ((1:k) • x + (t*b) • y) z = A*(1-t^2) := by
        simp only [Q, ga, gm, gar, gr, gs y x, xy, xz, yz, hy, A]
        linear_combination t^2 * g p q x x * g p q z z * -1 * hb
      have w := h ((1:k) • x + (t*b) • y) z
      rw [eq, expand, mul_pow, hb] at w
      unfold f
      convert w using 1
      ring
    simp only [f, one_pow, sub_self, mul_zero, sub_zero, one_mul, mul_one] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero hx hz))).resolve_left hd
  linarith only [aux 1 (by norm_num), aux (-1) (by norm_num)]

abbrev Frame (p q : ℕ) (k : Type) := Fin (p+q) → Fin (p+q) → k
structure Ortho (E : Frame p q k) : Prop where
  diag : ∀ i, g p q (E i) (E i) = s p q i
  off : ∀ {i j}, i ≠ j → g p q (E i) (E j) = 0

def K (E : Frame p q k) (i j : Fin (p+q)) := s p q i * s p q j * H U (E i) (E j)

lemma sn (i : Fin (p+q)) : (s p q i : k) ≠ 0 := by unfold s; split <;> simp
lemma ks (E : Frame p q k) (i j : Fin (p+q)) : K U E i j = K U E j i := by
  rw [K, K, hs, mul_comm (s p q i)]

variable {E : Frame p q k}
lemma link (h : Bounded U) (o : Ortho E) {i j l : Fin (p+q)}
    (il : i ≠ l) (jl : j ≠ l) (diff : ¬ (i.val < p ↔ j.val < p)) :
    K U E i l = K U E j l := by
  have a : (s p q j : k) = -s p q i := by unfold s; split_ifs <;> grind
  have w := opp U h (E i) (E j) (E l) (o.off (by grind)) (o.off il) (o.off jl)
    (by rw [o.diag]; exact sn i) (by rw [o.diag]; exact sn l) (by rw [o.diag,o.diag,a])
  rw [K, K, a, show H U (E i) (E l) = -H U (E j) (E l) by exact eq_neg_of_add_eq_zero_left w]
  ring

lemma row (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Bounded U) (o : Ortho E)
    {i j l : Fin (p+q)} (il : i ≠ l) (jl : j ≠ l) : K U E i l = K U E j l := by
  by_cases ij : i = j
  · rw [ij]
  by_cases d : i.val < p ↔ j.val < p
  · by_cases e : i.val < p ↔ l.val < p
    · obtain ⟨m,hm⟩ : ∃ m : Fin (p+q), ¬ (i.val < p ↔ m.val < p) := by
        by_cases hi : i.val < p
        · exact ⟨⟨p,by omega⟩,by simp [hi]⟩
        · exact ⟨⟨0,by omega⟩,by simp [hi]; omega⟩
      exact (link U h o il (show m ≠ l by grind) hm).trans
        (link U h o (by grind) jl (by grind))
    rw [ks U E i l, ks U E j l, link U h o il.symm (Ne.symm ij) (j := j) (by grind),
      link U h o jl.symm ij (j := i) (by grind), ks U E j i]
  exact link U h o il jl d

set_option maxHeartbeats 1000000 in
lemma rotate (o : Ortho E) {i j : Fin (p+q)} (ij : i ≠ j) :
    ∃ (D : Frame p q k) (a b r : k), Ortho D ∧ a ≠ 0 ∧ b ≠ 0 ∧
      s p q j = r * s p q i ∧ r^2 = 1 ∧
      D i = a • E i + b • E j ∧ D j = a • E j + (-r*b) • E i ∧
      ∀ l, l ≠ i → l ≠ j → D l = E l := by
  obtain ⟨r,a,b,hr,hr2,ha,hb,hab⟩ :
      ∃ r a b : k, s p q j = r * s p q i ∧ r^2 = 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a^2+r*b^2 = 1 := by
    by_cases h : i.val < p ↔ j.val < p
    · exact ⟨1,3/5,4/5,by simp [s,h],by norm_num,by norm_num,by norm_num,by norm_num⟩
    exact ⟨-1,5/3,4/3,by unfold s; split_ifs <;> grind,by norm_num,by norm_num,by norm_num,by norm_num⟩
  let D : Frame p q k := fun l => if l = i then a • E i + b • E j else
    if l = j then a • E j + (-r*b) • E i else E l
  have di : D i = a • E i + b • E j := by simp [D]
  have dj : D j = a • E j + (-r*b) • E i := by simp [D,ij.symm]
  have dl (l) (li : l ≠ i) (lj : l ≠ j) : D l = E l := by simp [D,li,lj]
  refine ⟨D,a,b,r,?_,ha,hb,hr,hr2,di,dj,dl⟩
  have h : g p q (D i) (D j) = 0 := by
    simp only [di,dj,ga,gm,gar,gr,o.diag,o.off ij,o.off ij.symm,hr]
    ring
  constructor
  · intro l
    by_cases li : l = i
    · subst l
      simp only [di,ga,gm,gar,gr,o.diag,o.off ij,o.off ij.symm,hr]
      linear_combination s p q i * hab
    by_cases lj : l = j
    · subst l
      simp only [dj,ga,gm,gar,gr,o.diag,o.off ij,o.off ij.symm,hr]
      linear_combination r * s p q i * hab
    rw [dl l li lj,o.diag]
  · intro l m lm
    have aux (u w) (uw : u ≠ w) (wi : w ≠ i) (wj : w ≠ j) : g p q (D u) (D w) = 0 := by
      rw [dl w wi wj]
      by_cases ui : u = i
      · rw [ui,di,ga,gm,gm,o.off wi.symm,o.off wj.symm]; ring
      by_cases uj : u = j
      · rw [uj,dj,ga,gm,gm,o.off wi.symm,o.off wj.symm]; ring
      rw [dl u ui uj,o.off uw]
    by_cases ml : m = i ∨ m = j
    · by_cases ll : l = i ∨ l = j
      · rcases ml with rfl|rfl <;> rcases ll with rfl|rfl <;> first | contradiction | exact h | exact (gs _ _).trans h
      rw [gs]; exact aux m l lm.symm (by grind) (by grind)
    exact aux l m lm (by grind) (by grind)

set_option maxHeartbeats 800000 in
lemma cross (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Bounded U) (o : Ortho E)
    {i j l : Fin (p+q)} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    U.R (E i) (E l) (E j) (E l) = 0 := by
  obtain ⟨D,a,b,r,od,ha,hb,hr,hr2,di,dj,dl⟩ := rotate o ij
  have f := row U hp hq h o il jl
  have e := row U hp hq h od il jl
  simp only [K,hr] at f e
  rw [di,dj,dl l il.symm jl.symm,expand,expand,ps U (E j) (E l) (E i) (E l)] at e
  apply (mul_eq_zero.mp (show 4*a*b*s p q i*s p q l * U.R (E i) (E l) (E j) (E l) = 0 from ?_)).resolve_left
    (by simp [ha,hb,sn])
  linear_combination e - (a^2-r*b^2)*f +
    (r*b^2*s p q i*s p q l*H U (E i) (E l) - 2*a*b*s p q i*s p q l*U.R (E i) (E l) (E j) (E l) +
    b^2*s p q i*s p q l*H U (E j) (E l)) * hr2

lemma quad (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Bounded U) (o : Ortho E)
    {i j l m : Fin (p+q)} (ij : i ≠ j) (il : i ≠ l) (im : i ≠ m)
    (jl : j ≠ l) (jm : j ≠ m) (lm : l ≠ m) :
    U.R (E i) (E j) (E l) (E m) = U.R (E j) (E l) (E i) (E m) := by
  obtain ⟨D,a,b,r,od,ha,hb,_,_,dj,_,dl⟩ := rotate o jm
  have e := cross U hp hq h od il ij jl.symm
  rw [dl i ij im, dl l jl.symm lm, dj] at e
  have swap (x y z w : Fin (p+q) → k) : U.R x y z w = U.R y x w z := by
    rw [sk,ps U y,sk U z,neg_neg,ps]
  rw [swap] at e
  simp only [ra,rm,r3,m3,← swap (E i) (E j) (E l) (E j),
    ← swap (E i) (E m) (E l) (E m),cross U hp hq h o il ij jl.symm,
    cross U hp hq h o il im lm] at e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show a*b * (U.R (E i) (E j) (E l) (E m) -
    U.R (E j) (E l) (E i) (E m)) = 0 from ?_)).resolve_left (mul_ne_zero ha hb)
  rw [swap (E i) (E j) (E l) (E m), sk U (E j) (E l), ps U (E l) (E j),
    swap (E i) (E m)]
  linear_combination e

def std (p q : ℕ) (k : Type) [Field k] : Frame p q k := fun i => Pi.single i 1

lemma standard : Ortho (std p q k) := by
  constructor
  · intro i
    simp [g,std,Pi.single_apply]
  · intro i j ij
    simp [g,std,Pi.single_apply,ij.symm]

def model (p q : ℕ) (c : k) : AlgCurvTensor (pack k v hv) (p+q) where
  R x y z w := c * (g p q x z * g p q y w - g p q x w * g p q y z)
  add_left x y z w u := by
    change c * (g p q (x+y) w * _ - g p q (x+y) u * _) = _ + _
    rw [ga,ga]; ring
  smul_left a x z w u := by
    change c * (g p q (a • x) w * _ - g p q (a • x) u * _) = a * _
    rw [gm,gm]; ring
  skew_left x y z w := by simp only [pack]; ring
  pair_symm x y z w := by rw [gs z x,gs w y,gs z y,gs w x]; ring
  bianchi x y z w := by simp only [pack,gs z x,gs z y,gs y x]; ring


lemma ext1 (V : AlgCurvTensor (pack k v hv) n) (x y z w : Fin n → k)
    (h : ∀ i, T.R (Pi.single i 1) y z w = V.R (Pi.single i 1) y z w) :
    T.R x y z w = V.R x y z w := by
  have ex : x = ∑ i, x i • (Pi.single i (1:k) : Fin n → k) := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [ex]
  generalize (Finset.univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have f := rm T 0 x y z w
    have g' := rm V 0 x y z w
    simp at f g'
    rw [f,g']
  | @insert i S hi ih => rw [Finset.sum_insert hi,ra,ra,rm,rm,h,ih]

lemma ext4 (V : AlgCurvTensor (pack k v hv) (p+q))
    (h : ∀ i j l m, U.R (std p q k i) (std p q k j) (std p q k l) (std p q k m) =
      V.R (std p q k i) (std p q k j) (std p q k l) (std p q k m)) :
    ∀ x y z w, U.R x y z w = V.R x y z w := by
  intro x y z w
  apply ext1
  intro i
  rw [sk,sk V]
  congr 1
  apply ext1
  intro j
  rw [ps,ps V]
  apply ext1
  intro l
  rw [sk,sk V]
  congr 1
  apply ext1
  intro m
  exact h m l j i

lemma lastSk (x y z w : Fin n → k) : T.R x y z w = -T.R x y w z := by
  rw [ps,sk,ps T w]

lemma equalK (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Bounded U) (o : Ortho E)
    {i j l m : Fin (p+q)} (ij : i ≠ j) (lm : l ≠ m) : K U E i j = K U E l m := by
  by_cases a : l = j
  · subst l; rw [ks U E j m]; exact row U hp hq h o ij lm.symm
  rw [row U hp hq h o ij a, ks U E l j,ks U E l m]
  exact row U hp hq h o (Ne.symm a) lm.symm

set_option maxHeartbeats 1500000 in
lemma rigid (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Bounded U) :
    ∃ c, HasConstSecCurv (pack k v hv) p q U c := by
  let e := std p q k
  have o : Ortho e := standard
  let a : Fin (p+q) := ⟨0,by omega⟩
  let b : Fin (p+q) := ⟨p,by omega⟩
  have ab : a ≠ b := by simp [a,b]; omega
  let c := K U e a b
  let V := model (v:=v) (hv:=hv) p q c
  have ve (i j l m) : V.R (e i) (e j) (e l) (e m) =
      c * (g p q (e i) (e l) * g p q (e j) (e m) -
      g p q (e i) (e m) * g p q (e j) (e l)) := rfl
  have rep (i j l : Fin (p+q)) :
      U.R (e i) (e j) (e l) (e j) = V.R (e i) (e j) (e l) (e j) := by
    by_cases ij : i = j
    · subst i; linarith only [sk U (e j) (e j) (e l) (e j), sk V (e j) (e j) (e l) (e j)]
    by_cases lj : l = j
    · subst l; linarith only [lastSk U (e i) (e j) (e j) (e j), lastSk V (e i) (e j) (e j) (e j)]
    rw [ve,o.off ij,o.diag]
    by_cases il : i = l
    · subst l
      rw [o.diag,show c = K U e i j from equalK U hp hq h o ab ij,K,H]
      unfold s
      split_ifs <;> ring
    rw [cross U hp hq h o il ij lj,o.off il]; ring
  refine ⟨c,?_⟩
  suffices hh : ∀ x y z w, U.R x y z w = V.R x y z w by
    intro x y z w
    rw [hh]
    simp only [constCurvTensor,inner,V,model,sub_eq_add_neg]
    rfl
  apply ext4
  intro i j l m
  change U.R (e i) (e j) (e l) (e m) = V.R (e i) (e j) (e l) (e m)
  by_cases ij : i = j
  · subst i; linarith only [sk U (e j) (e j) (e l) (e m),sk V (e j) (e j) (e l) (e m)]
  by_cases lm : l = m
  · subst l; linarith only [lastSk U (e i) (e j) (e m) (e m),lastSk V (e i) (e j) (e m) (e m)]
  by_cases jm : j = m
  · subst m; exact rep i j l
  by_cases im : i = m
  · subst m; rw [sk,sk V,rep]
  by_cases jl : j = l
  · subst l; rw [lastSk,lastSk V,rep]
  by_cases il : i = l
  · subst l; rw [sk,sk V,lastSk,lastSk V,rep]
  rw [ve,o.off il,o.off im]
  have z := bi U (e i) (e j) (e l) (e m)
  rw [← quad U hp hq h o jl (Ne.symm ij) jm (Ne.symm il) lm im,
      ← quad U hp hq h o ij il im jl jm lm] at z
  linarith only [z]

lemma sec (x y : Fin (p+q) → k) (h : Q p q x y ≠ 0) :
    secCurv (pack k v hv) U x y = H U x y / Q p q x y := by
  rw [secCurv,gram,div_eq_mul_inv,← hv _ h]
  rfl

lemma constH {c : k} (h : HasConstSecCurv (pack k v hv) p q U c)
    (x y : Fin (p+q) → k) : H U x y = c * Q p q x y := by
  rw [H,h]
  simp only [constCurvTensor,inner,gs y x,Q,sq,sub_eq_add_neg]
  rfl

lemma force (hp : 1 ≤ p) (hq : 1 ≤ q) (P : k → Prop) (d C : k) (hd : d ≠ 0)
    (imp : ∀ t, P t → 0 ≤ d * (t-C))
    (h : ∀ x y, gramDet (pack k v hv) p q x y ≠ (pack k v hv).zero →
      P (secCurv (pack k v hv) U x y)) :
    ∃ c, P c ∧ HasConstSecCurv (pack k v hv) p q U c := by
  have hh (x y) (hn : Q p q x y ≠ 0) : P (H U x y / Q p q x y) := by
    rw [← sec U x y hn]
    exact h x y (by rw [gram]; exact hn)
  have bd : Bounded U := by
    refine ⟨d,C,hd,?_⟩
    intro x y
    by_cases hn : Q p q x y = 0
    · simp [hn]
    have w := mul_nonneg (imp _ (hh x y hn)) (sq_nonneg (Q p q x y))
    convert w using 1
    field_simp
    <;> ring
  obtain ⟨c,hc⟩ := rigid U hp hq bd
  refine ⟨c,?_,hc⟩
  let i : Fin (p+q) := ⟨0,by omega⟩
  let j : Fin (p+q) := ⟨p,by omega⟩
  have ij : i ≠ j := by simp [i,j]; omega
  have o : Ortho (std p q k) := standard
  have hn : Q p q (std p q k i) (std p q k j) ≠ 0 := by
    simp [Q,o.diag,o.off ij,sn]
  have w := hh _ _ hn
  rwa [constH U hc, mul_div_cancel_right₀ _ hn] at w

abbrev Vec (k : Type) := Fin 3 → k
def det (x y : Vec k) := x 0 * y 1 - x 1 * y 0

def exampleT : AlgCurvTensor (pack k v hv) 3 where
  R x y z w := det x y * det z w
  add_left x y z w u := by simp only [vecAdd,pack,det]; ring
  smul_left a x y z w := by simp only [vecSmul,pack,det]; ring
  skew_left x y z w := by simp only [pack,det]; ring
  pair_symm x y z w := mul_comm _ _
  bianchi x y z w := by simp only [pack,det]; ring

lemma lorQ (x y : Vec k) :
    Q 2 1 x y = det x y ^ 2 - (x 0*y 2-x 2*y 0)^2 - (x 1*y 2-x 2*y 1)^2 := by
  norm_num [Q,g,s,Fin.sum_univ_succ,det,Fin.val_succ]
  <;> ring

lemma euQ (x y : Vec k) :
    Q 3 0 x y = det x y ^ 2 + (x 0*y 2-x 2*y 0)^2 + (x 1*y 2-x 2*y 1)^2 := by
  norm_num [Q,g,s,Fin.sum_univ_succ,det,Fin.val_succ]
  <;> ring
lemma coord (a b c : k) : ![a,b,c] (2 : Fin 3) = c := rfl

lemma exH (x y : Vec k) : H (exampleT (hv:=hv)) x y = det x y ^ 2 := (sq _).symm

lemma lor (v : k → k) (hv : ∀ a, a ≠ 0 → v a = a⁻¹) :
    ∃ T : AlgCurvTensor (pack k v hv) (2+1),
      (∀ x y, 0 < gramDet (pack k v hv) 2 1 x y → 0 ≤ secCurv (pack k v hv) T x y) ∧
      (∀ x y, gramDet (pack k v hv) 2 1 x y < 0 → secCurv (pack k v hv) T x y ≤ 0) ∧
      (∀ c, ¬ HasConstSecCurv (pack k v hv) 2 1 T c) ∧
      (∀ M : k,
        (∃ x y, gramDet (pack k v hv) 2 1 x y ≠ 0 ∧ M < secCurv (pack k v hv) T x y) ∧
        (∃ x y, gramDet (pack k v hv) 2 1 x y ≠ 0 ∧ secCurv (pack k v hv) T x y < M)) := by
  refine ⟨exampleT,?_,?_,?_,?_⟩
  · intro x y h
    rw [gram] at h
    rw [sec _ _ _ h.ne',exH]
    exact div_nonneg (sq_nonneg _) h.le
  · intro x y h
    rw [gram] at h
    rw [sec _ _ _ h.ne,exH]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
  · intro c h
    have a := constH _ h ![1,0,0] ![0,1,0]
    have b := constH _ h ![1,0,0] ![0,0,1]
    norm_num [exH,lorQ,det,coord] at a b
    grind
  · intro M
    let t := 4*|M|+4
    have ht : 0 < t := by unfold t; positivity
    have hu : 4*M < t := by unfold t; linarith [le_abs_self M]
    have hl : -4*M+2 < t := by unfold t; linarith [neg_le_abs M]
    constructor
    · refine ⟨![1,0,0], ![0,t+1,t-1], ?_⟩
      have e : Q 2 1 ![1,0,0] ![0,t+1,t-1] = 4*t := by norm_num [lorQ,det,coord]; ring
      have hn := ne_of_gt (show 0 < 4*t by positivity)
      rw [gram, sec _ _ _ (show Q 2 1 ![1,0,0] ![0,t+1,t-1] ≠ 0 by rw [e]; exact hn), e, exH]
      refine ⟨hn,(lt_div_iff₀ (by positivity)).2 ?_⟩
      norm_num [det]
      nlinarith
    · refine ⟨![1,0,0], ![0,t-1,t+1], ?_⟩
      have e : Q 2 1 ![1,0,0] ![0,t-1,t+1] = -(4*t) := by norm_num [lorQ,det,coord]; ring
      have hn : -(4*t) < 0 := by simp [ht]
      rw [gram, sec _ _ _ (show Q 2 1 ![1,0,0] ![0,t-1,t+1] ≠ 0 by rw [e]; exact hn.ne),e,exH]
      refine ⟨hn.ne,(div_lt_iff_of_neg hn).2 ?_⟩
      norm_num [det]
      nlinarith

lemma eu (v : k → k) (hv : ∀ a, a ≠ 0 → v a = a⁻¹) :
    ∃ T : AlgCurvTensor (pack k v hv) (3+0),
      (∀ x y, gramDet (pack k v hv) 3 0 x y ≠ 0 →
        0 ≤ secCurv (pack k v hv) T x y ∧ secCurv (pack k v hv) T x y ≤ 1) ∧
      (∀ c, ¬ HasConstSecCurv (pack k v hv) 3 0 T c) := by
  refine ⟨exampleT,?_,?_⟩
  · intro x y h
    rw [gram] at h
    have he : det x y ^ 2 ≤ Q 3 0 x y := by
      rw [euQ]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    have hp := lt_of_le_of_ne ((sq_nonneg _).trans he) h.symm
    rw [sec _ _ _ h,exH]
    exact ⟨div_nonneg (sq_nonneg _) hp.le,(div_le_one hp).2 he⟩
  · intro c h
    have a := constH _ h ![1,0,0] ![0,1,0]
    have b := constH _ h ![1,0,0] ![0,0,1]
    norm_num [exH,euQ,det,coord] at a b
    grind

end Rig
open Rig

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_308577.main := by
  refine ⟨?_,?_,?_,?_,?_,⟨pack ℚ Inv.inv (fun _ _ => rfl)⟩⟩
  · intro k F p q hp hq _ T C h
    obtain ⟨f,l,o,v,hv,rfl⟩ := unpack F
    exact force T hp hq (C ≤ ·) 1 C one_ne_zero (by intro t ht; simpa using sub_nonneg.mpr ht) h
  · intro k F p q hp hq _ T C h
    obtain ⟨f,l,o,v,hv,rfl⟩ := unpack F
    exact force T hp hq (· ≤ C) (-1) C (by simp) (by intro t ht; rw [neg_one_mul]; exact neg_nonneg.mpr (sub_nonpos.mpr ht)) h
  · intro k F p q hp hq _ T
    obtain ⟨f,l,o,v,hv,rfl⟩ := unpack F
    constructor
    · exact force T hp hq (0 ≤ ·) 1 0 one_ne_zero (by simp)
    · exact force T hp hq (0 < ·) 1 0 one_ne_zero (by intro t ht; simpa using ht.le)
  · intro k F
    obtain ⟨f,l,o,v,hv,rfl⟩ := unpack F
    exact lor v hv
  · intro k F
    obtain ⟨f,l,o,v,hv,rfl⟩ := unpack F
    exact eu v hv

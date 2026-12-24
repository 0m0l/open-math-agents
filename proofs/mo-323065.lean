import OMAStatements.S_mo_323065
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_323065

instance abAddI (A : Ab) : Add A.carrier := ⟨A.add⟩
instance abZeroI (A : Ab) : Zero A.carrier := ⟨A.zero⟩
instance abNegI (A : Ab) : Neg A.carrier := ⟨A.neg⟩

instance abACG (A : Ab) : AddCommGroup A.carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem ab_add_eq (A : Ab) (x y : A.carrier) : A.add x y = x + y := rfl
theorem ab_zero_eq (A : Ab) : A.zero = (0 : A.carrier) := rfl
theorem ab_neg_eq (A : Ab) (x : A.carrier) : A.neg x = -x := rfl

def toAH {A B : Ab} (f : AbHom A B) : A.carrier →+ B.carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

@[simp] theorem toAH_apply {A B : Ab} (f : AbHom A B) (x : A.carrier) : toAH f x = f.toFun x := rfl

theorem hom_ext {A B : Ab} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

@[simp] theorem hm_add {A B : Ab} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := (toAH f).map_add x y
@[simp] theorem hm_zero {A B : Ab} (f : AbHom A B) : f.toFun 0 = 0 := (toAH f).map_zero
@[simp] theorem hm_neg {A B : Ab} (f : AbHom A B) (x : A.carrier) :
    f.toFun (-x) = - f.toFun x := (toAH f).map_neg x
@[simp] theorem hm_sub {A B : Ab} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAH f).map_sub x y
@[simp] theorem hm_zsmul {A B : Ab} (f : AbHom A B) (m : ℤ) (x : A.carrier) :
    f.toFun (m • x) = m • f.toFun x := (toAH f).map_zsmul m x
@[simp] theorem hm_sum {A B : Ab} (f : AbHom A B) {ι : Type} (s : Finset ι) (g : ι → A.carrier) :
    f.toFun (∑ i ∈ s, g i) = ∑ i ∈ s, f.toFun (g i) := map_sum (toAH f) g s

@[simp] theorem abComp_ap {A B C : Ab} (g : AbHom B C) (f : AbHom A B) (x : A.carrier) :
    (abComp g f).toFun x = g.toFun (f.toFun x) := rfl
@[simp] theorem abAdd_ap {A B : Ab} (f g : AbHom A B) (x : A.carrier) :
    (abAdd f g).toFun x = f.toFun x + g.toFun x := rfl
@[simp] theorem abNeg_ap {A B : Ab} (f : AbHom A B) (x : A.carrier) :
    (abNeg f).toFun x = - f.toFun x := rfl
@[simp] theorem abSub_ap {A B : Ab} (f g : AbHom A B) (x : A.carrier) :
    (abSub f g).toFun x = f.toFun x - g.toFun x := (sub_eq_add_neg _ _).symm
@[simp] theorem abZero_ap {A B : Ab} (x : A.carrier) : (abZero A B).toFun x = 0 := rfl
@[simp] theorem abId_ap {A : Ab} (x : A.carrier) : (abId A).toFun x = x := rfl
@[simp] theorem abSign_ap {A B : Ab} (n : Nat) (f : AbHom A B) (x : A.carrier) :
    (abSign n f).toFun x = ((-1 : ℤ) ^ n) • f.toFun x := by
  unfold abSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h), one_smul]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_smul]; rfl
@[simp] theorem abFinSum_ap {A B : Ab} (m : Nat) (g : Fin m → AbHom A B) (x : A.carrier) :
    (abFinSum m g).toFun x = ∑ i, (g i).toFun x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl
@[simp] theorem abElemFinSum_eq {A : Ab} (m : Nat) (g : Fin m → A.carrier) :
    abElemFinSum m g = ∑ i, g i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl
theorem abIter_ap {A : Ab} (f : AbHom A A) (k : Nat) (x : A.carrier) :
    (abIter f k).toFun x = (fun y => f.toFun y)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
@[simp] theorem abCast_rfl {F : Nat → Ab} {m : Nat} (h : m = m) : abCast (F := F) h = abId (F m) := rfl
theorem abCast_ap_trans {F : Nat → Ab} {a b c : Nat} (h1 : a = b) (h2 : b = c) (x : (F a).carrier) :
    (abCast (F := F) h2).toFun ((abCast (F := F) h1).toFun x) = (abCast (F := F) (h1.trans h2)).toFun x := by
  subst h1; subst h2; rfl
theorem hom_eq_iff {A B : Ab} {f g : AbHom A B} : f = g ↔ ∀ x, f.toFun x = g.toFun x :=
  ⟨fun h x => h ▸ rfl, hom_ext⟩

theorem End_mul_ap {M : Type} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) : (f * g) x = f (g x) := rfl
theorem End_zero_ap {M : Type} [AddCommGroup M] (x : M) : (0 : AddMonoid.End M) x = 0 := rfl
theorem End_one_ap {M : Type} [AddCommGroup M] (x : M) : (1 : AddMonoid.End M) x = x := rfl
theorem End_sub_ap {M : Type} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) : (f - g) x = f x - g x := rfl
theorem End_zsmul_ap {M : Type} [AddCommGroup M] (m : ℤ) (f : AddMonoid.End M) (x : M) : (m • f) x = m • f x := rfl
theorem End_sum_ap {M : Type} [AddCommGroup M] {ι : Type} (s : Finset ι) (f : ι → AddMonoid.End M) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := AddMonoidHom.finsetSum_apply _ _ _
def toE {A : Ab} (f : AbHom A A) : AddMonoid.End A.carrier := toAH f
@[simp] theorem toE_apply {A : Ab} (f : AbHom A A) (x : A.carrier) : toE f x = f.toFun x := rfl
theorem abIter_toAH {A : Ab} (f : AbHom A A) (k : Nat) (x : A.carrier) :
    (abIter f k).toFun x = ((toE f) ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', End_mul_ap, ← ih]; rfl
theorem toAH_sign {A B : Ab} (n : Nat) (f : AbHom A B) :
    toAH (abSign n f) = ((-1 : ℤ) ^ n) • toAH f := by
  ext x; simp

end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P1a
variable (X : CyclicAb)

def Dh (n i : Nat) : (X.obj (n+1)).carrier →+ (X.obj n).carrier :=
  if h : i < n + 2 then toAH (X.d n ⟨i, h⟩) else 0
def Eh (n i : Nat) : (X.obj (n+1)).carrier →+ (X.obj n).carrier := ((-1:ℤ)^i) • Dh X n i
def Th (n : Nat) : AddMonoid.End (X.obj n).carrier := ((-1:ℤ)^n) • toE (X.t n)
def Sx (n : Nat) : (X.obj n).carrier →+ (X.obj (n+1)).carrier := toAH (cyclicExtraS X n)
def bp (n : Nat) : (X.obj (n+1)).carrier →+ (X.obj n).carrier :=
  ∑ i ∈ Finset.range (n+1), Eh X n i
def bb (n : Nat) : (X.obj (n+1)).carrier →+ (X.obj n).carrier :=
  ∑ i ∈ Finset.range (n+2), Eh X n i
def Nh (n : Nat) : AddMonoid.End (X.obj n).carrier := ∑ j ∈ Finset.range (n+1), Th X n ^ j

theorem Dh_of (n i : Nat) (h : i < n+2) (x : (X.obj (n+1)).carrier) :
    Dh X n i x = (X.d n ⟨i,h⟩).toFun x := by simp [Dh, h]

theorem Eh_ap (n i : Nat) (x : (X.obj (n+1)).carrier) : Eh X n i x = ((-1:ℤ)^i) • Dh X n i x := rfl
theorem Th_ap (n : Nat) (x : (X.obj n).carrier) : Th X n x = ((-1:ℤ)^n) • (X.t n).toFun x := rfl

theorem bdry_eq (n : Nat) (x : (X.obj (n+1)).carrier) : (cyclicBdry X n).toFun x = bb X n x := by
  unfold cyclicBdry bb
  rw [abFinSum_ap, AddMonoidHom.finsetSum_apply,
    ← Fin.sum_univ_eq_sum_range (fun i => Eh X n i x)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abSign_ap, Eh_ap, Dh_of X n i.val i.isLt]

theorem signedT_eq (n : Nat) : toE (cyclicSignedT X n) = Th X n := by
  unfold cyclicSignedT Th; ext x; exact abSign_ap n (X.t n) x

theorem norm_eq (n : Nat) (x : (X.obj n).carrier) : (cyclicNorm X n).toFun x = Nh X n x := by
  unfold cyclicNorm Nh
  rw [abFinSum_ap, End_sum_ap, ← Fin.sum_univ_eq_sum_range (fun i => (Th X n ^ i) x)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abIter_toAH, signedT_eq]

theorem connes_eq (n : Nat) (x : (X.obj n).carrier) :
    (cyclicConnes X n).toFun x = (1 - Th X (n+1)) (Sx X n (Nh X n x)) := by
  unfold cyclicConnes
  rw [abComp_ap, abSub_ap, abComp_ap, norm_eq, ← signedT_eq]; rfl

theorem tpow_one (n : Nat) : (toE (X.t n)) ^ (n+1) = 1 := by
  ext x; rw [← abIter_toAH, X.t_pow]; rfl

theorem Th_pow (n : Nat) : (Th X n) ^ (n+1) = 1 := by
  unfold Th
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_smul, tpow_one]
  · rw [h.neg_one_pow, neg_one_smul, (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)).neg_pow,
      tpow_one]

theorem T_N (n : Nat) : (1 - Th X n) * Nh X n = 0 := by
  unfold Nh; rw [mul_neg_geom_sum, Th_pow, sub_self]
theorem N_T (n : Nat) : Nh X n * (1 - Th X n) = 0 := by
  unfold Nh; rw [geom_sum_mul_neg, Th_pow, sub_self]

theorem E0T (n : Nat) (x : (X.obj (n+1)).carrier) :
    Eh X n 0 (Th X (n+1) x) = Eh X n (n+1) x := by
  rw [Eh_ap, Eh_ap, Th_ap, map_zsmul, Dh_of X n 0 (by omega), Dh_of X n (n+1) (by omega),
    ← abComp_ap, X.d_zero_t, pow_zero, one_smul]

theorem EiT (n i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ n+1) (x : (X.obj (n+1)).carrier) :
    Eh X n i (Th X (n+1) x) = Th X n (Eh X n (i-1) x) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
  rw [Eh_ap, Eh_ap, Th_ap, Th_ap]
  simp only [map_zsmul, hm_zsmul]
  rw [Dh_of X n (j+1) (by omega), Dh_of X n (j+1-1) (by omega)]
  have := congrArg (fun f => AbHom.toFun f x) (X.d_succ_t n ⟨j, by omega⟩)
  simp only [abComp_ap] at this
  simp only [Nat.add_sub_cancel] at this ⊢
  rw [this, smul_smul, smul_smul]
  congr 1
  rw [← pow_add, ← pow_add, show j + 1 + (n + 1) = (n + j) + 2 by omega, pow_add _ (n+j) 2]
  simp

theorem EiT_pow (n : Nat) : ∀ (j i : Nat), j ≤ i → i ≤ n+1 → ∀ (x : (X.obj (n+1)).carrier),
    Eh X n i ((Th X (n+1) ^ j) x) = (Th X n ^ j) (Eh X n (i-j) x)
  | 0, i, _, _, x => by simp
  | j+1, i, h1, h2, x => by
    rw [pow_succ, End_mul_ap, EiT_pow n j i (by omega) h2, EiT X n (i-j) (by omega) (by omega),
      pow_succ, End_mul_ap, show i - j - 1 = i - (j+1) by omega]

theorem EiT_pow' (n i j : Nat) (h1 : i < j) (h2 : j ≤ n+2) (x : (X.obj (n+1)).carrier) :
    Eh X n i ((Th X (n+1) ^ j) x) = (Th X n ^ (j-1)) (Eh X n (n+2+i-j) x) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = i + (r + 1) := ⟨j - i - 1, by omega⟩
  rw [pow_add, End_mul_ap, EiT_pow X n i i le_rfl (by omega), Nat.sub_self,
    pow_succ', End_mul_ap, E0T, EiT_pow X n r (n+1) (by omega) le_rfl,
    ← End_mul_ap, ← pow_add, show i + r = i + (r + 1) - 1 by omega,
    show n + 1 - r = n + 2 + i - (i + (r + 1)) by omega]

theorem bb_split (n : Nat) : bb X n = bp X n + Eh X n (n+1) := Finset.sum_range_succ _ _

theorem bb_T (n : Nat) (x : (X.obj (n+1)).carrier) :
    bb X n (Th X (n+1) x) = Eh X n (n+1) x + Th X n (bp X n x) := by
  unfold bb bp
  rw [Finset.sum_range_succ', AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.finsetSum_apply, map_sum, E0T, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [EiT X n (i+1) (by omega) (by omega)]; rfl

theorem bT (n : Nat) (x : (X.obj (n+1)).carrier) :
    bb X n (x - Th X (n+1) x) = bp X n x - Th X n (bp X n x) := by
  rw [map_sub, bb_T, bb_split, AddMonoidHom.add_apply]; abel

theorem bpN (n : Nat) (x : (X.obj (n+1)).carrier) :
    bp X n (Nh X (n+1) x) = Nh X n (bb X n x) := by
  unfold bp Nh bb
  simp only [End_sum_ap, map_sum, AddMonoidHom.finsetSum_apply]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun (p : ℕ × ℕ) => if p.1 ≤ p.2 then (p.2 - p.1, p.1) else (n + 2 + p.2 - p.1, p.1 - 1))
    (fun (q : ℕ × ℕ) => if q.1 ≤ n - q.2 then (q.2, q.2 + q.1) else (q.2 + 1, q.1 + q.2 - (n+1)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : j ≤ i
    · simp only [h, if_true, Finset.mem_product, Finset.mem_range]; omega
    · simp only [h, if_false, Finset.mem_product, Finset.mem_range]; omega
  · rintro ⟨l, k⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : l ≤ n - k
    · simp only [h, if_true, Finset.mem_product, Finset.mem_range]; omega
    · simp only [h, if_false, Finset.mem_product, Finset.mem_range]; omega
  · rintro ⟨j, i⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : j ≤ i
    · have h2 : i - j ≤ n - j := by omega
      simp only [h, h2, if_true, Prod.mk.injEq]
      exact ⟨by first | trivial | omega, by first | trivial | omega⟩
    · have h2 : ¬ (n + 2 + i - j ≤ n - (j - 1)) := by omega
      simp only [h, h2, if_false, Prod.mk.injEq]
      exact ⟨by first | trivial | omega, by first | trivial | omega⟩
  · rintro ⟨l, k⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : l ≤ n - k
    · have h2 : k ≤ k + l := by omega
      simp only [h, h2, if_true, Prod.mk.injEq]
      exact ⟨by first | trivial | omega, by first | trivial | omega⟩
    · have h2 : ¬ (k + 1 ≤ l + k - (n + 1)) := by omega
      simp only [h, h2, if_false, Prod.mk.injEq]
      exact ⟨by first | trivial | omega, by first | trivial | omega⟩
  · rintro ⟨j, i⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : j ≤ i
    · simp only [h, if_true]
      exact EiT_pow X n j i h (by omega) x
    · simp only [h, if_false]
      exact EiT_pow' X n i j (by omega) (by omega) x

theorem d_eq_of (n : Nat) (a b : Fin (n+2)) (h : a.val = b.val) (x : (X.obj (n+1)).carrier) :
    (X.d n a).toFun x = (X.d n b).toFun x := by
  rw [Fin.ext h]
theorem s_eq_of (n : Nat) (a b : Fin (n+1)) (h : a.val = b.val) (x : (X.obj n).carrier) :
    (X.s n a).toFun x = (X.s n b).toFun x := by
  rw [Fin.ext h]

theorem Sx_ap (n : Nat) (y : (X.obj n).carrier) :
    Sx X n y = (X.t (n+1)).toFun ((X.s n ⟨n, Nat.lt_succ_self n⟩).toFun y) := rfl

theorem S_d0 (m : Nat) (y : (X.obj m).carrier) : Dh X m 0 (Sx X m y) = y := by
  rw [Dh_of X m 0 (by omega), Sx_ap, ← abComp_ap, X.d_zero_t, ← abComp_ap, X.d_s_succ m ⟨m, _⟩]
  rfl

theorem S_di (n i : Nat) (hi : i ≤ n) (y : (X.obj (n+1)).carrier) :
    Dh X (n+1) (i+1) (Sx X (n+1) y) = Sx X n (Dh X n i y) := by
  rw [Dh_of X (n+1) (i+1) (by omega), Sx_ap, Sx_ap, Dh_of X n i (by omega), ← abComp_ap,
    X.d_succ_t (n+1) ⟨i, by omega⟩, abComp_ap]
  have := congrArg (fun f => AbHom.toFun f y) (X.d_s_lt (n+1) ⟨i, by omega⟩ ⟨n+1, by omega⟩ (by simp; omega))
  simp only [abComp_ap] at this
  rw [this, s_eq_of X n _ ⟨n, by omega⟩ (by simp)]

theorem bps (n : Nat) (y : (X.obj (n+1)).carrier) :
    bp X (n+1) (Sx X (n+1) y) = y - Sx X n (bp X n y) := by
  unfold bp
  rw [Finset.sum_range_succ', AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.finsetSum_apply, map_sum, Eh_ap, pow_zero, one_smul, S_d0, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Eh_ap, Eh_ap, S_di X n i (by omega), map_zsmul, pow_succ]
  simp

theorem bps0 (y : (X.obj 0).carrier) : bp X 0 (Sx X 0 y) = y := by
  unfold bp
  rw [Finset.sum_range_one, Eh_ap, pow_zero, one_smul, S_d0]

theorem dd (n a b : Nat) (hab : a < b) (hb : b < n + 3) (x : (X.obj (n+1+1)).carrier) :
    Dh X n a (Dh X (n+1) b x) = Dh X n (b-1) (Dh X (n+1) a x) := by
  rw [Dh_of X (n+1) b hb, Dh_of X n a (by omega), Dh_of X (n+1) a (by omega),
    Dh_of X n (b-1) (by omega)]
  have := congrArg (fun f => AbHom.toFun f x) (X.d_d n ⟨a, by omega⟩ ⟨b, hb⟩ hab)
  simp only [abComp_ap] at this
  exact this

theorem EE (n a b : Nat) (x : (X.obj (n+1+1)).carrier) :
    Eh X n a (Eh X (n+1) b x) = ((-1:ℤ)^(a+b)) • Dh X n a (Dh X (n+1) b x) := by
  rw [Eh_ap, Eh_ap, map_zsmul, smul_smul, pow_add, mul_comm]

theorem sign_cancel {M : Type} [AddCommGroup M] (k : Nat) (y : M) :
    ((-1:ℤ)^k) • y + ((-1:ℤ)^(k+1)) • y = 0 := by
  rw [pow_succ]; simp

theorem bb_sq (n : Nat) (x : (X.obj (n+1+1)).carrier) : bb X n (bb X (n+1) x) = 0 := by
  have key : ∑ p ∈ Finset.range (n+2) ×ˢ Finset.range (n+3),
      Eh X n p.1 (Eh X (n+1) p.2 x) = 0 := by
    refine Finset.sum_involution
      (fun p _ => if p.1 < p.2 then (p.2 - 1, p.1) else (p.2, p.1 + 1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
      by_cases h : a < b
      · simp only [h, if_true]
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        rw [EE, EE, dd X n a (c+1) h (by omega), show c + 1 - 1 = c by omega,
          show a + (c+1) = (c + a) + 1 by omega]
        rw [add_comm]; exact sign_cancel _ _
      · simp only [h, if_false]
        rw [EE, EE, dd X n b (a+1) (by omega) (by omega), show a + 1 - 1 = a by omega,
          show b + (a+1) = (a + b) + 1 by omega]
        exact sign_cancel _ _
    · rintro ⟨a, b⟩ hp _ hc
      by_cases h : a < b
      · simp only [h, if_true, Prod.mk.injEq] at hc; omega
      · simp only [h, if_false, Prod.mk.injEq] at hc; omega
    · rintro ⟨a, b⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
      by_cases h : a < b
      · simp only [h, if_true, Finset.mem_product, Finset.mem_range]; omega
      · simp only [h, if_false, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨a, b⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
      by_cases h : a < b
      · have h2 : ¬ (b - 1 < a) := by omega
        simp only [h, h2, if_true, if_false, Prod.mk.injEq]
        exact ⟨by first | trivial | omega, by first | trivial | omega⟩
      · have h2 : b < a + 1 := by omega
        simp only [h, h2, if_true, if_false, Prod.mk.injEq]
        exact ⟨by first | trivial | omega, by first | trivial | omega⟩
  rw [Finset.sum_product, Finset.sum_comm] at key
  unfold bb
  simp only [AddMonoidHom.finsetSum_apply, map_sum]
  exact key

theorem Th0 : Th X 0 = 1 := by
  have := Th_pow X 0; rwa [zero_add, pow_one] at this

theorem cyc_mixed : IsMixedOps X.obj (cyclicBdry X) (cyclicConnes X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; apply hom_ext; intro x
    rw [abComp_ap, bdry_eq, bdry_eq, bb_sq]; rfl
  · intro n; apply hom_ext; intro x
    rw [abComp_ap, connes_eq, connes_eq, ← End_mul_ap (Nh X (n+1)), N_T]
    show _ = (0 : (X.obj (n+2)).carrier)
    rw [End_zero_ap, map_zero, map_zero]
  · apply hom_ext; intro x
    rw [abComp_ap, connes_eq, bdry_eq, End_sub_ap, End_one_ap, bT, Th0, End_one_ap, sub_self]; rfl
  · intro n; apply hom_ext; intro x
    rw [abAdd_ap, abComp_ap, abComp_ap, connes_eq, connes_eq, bdry_eq, bdry_eq, End_sub_ap,
      End_one_ap, bT, bps, ← bpN, End_sub_ap, End_one_ap]
    have h0 := congrArg (fun f : AddMonoid.End (X.obj (n+1)).carrier => f (Nh X (n+1) x)) (T_N X (n+1))
    have h1 := congrArg (fun f : AddMonoid.End (X.obj (n+1)).carrier => f x) (T_N X (n+1))
    simp only [End_mul_ap, End_sub_ap, End_one_ap, AddMonoid.End.zero_apply] at h1
    show _ = (0 : (X.obj (n+1)).carrier)
    rw [map_sub, ← h1]; abel

end P1a
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P1b

theorem tensor_hom_ext {A B C : Ab} {f g : AbHom (AbTensor A B) C}
    (h : ∀ a b, f.toFun (abTmul a b) = g.toFun (abTmul a b)) : f = g := by
  apply hom_ext
  intro x
  induction x using Quot.ind with
  | mk e =>
    induction e with
    | zero => exact f.map_zero.trans g.map_zero.symm
    | tmul a b => exact h a b
    | add e1 e2 ih1 ih2 =>
      have h1 := f.map_add (Quot.mk _ e1) (Quot.mk _ e2)
      have h2 := g.map_add (Quot.mk _ e1) (Quot.mk _ e2)
      exact h1.trans ((congrArg₂ C.add ih1 ih2).trans h2.symm)
    | neg e ih =>
      have h1 := hm_neg f (Quot.mk _ e)
      have h2 := hm_neg g (Quot.mk _ e)
      exact h1.trans ((congrArg Neg.neg ih).trans h2.symm)

@[simp] theorem tmap_tmul {A A' B B' : Ab} (f : AbHom A A') (g : AbHom B B') (a : A.carrier)
    (b : B.carrier) : (abTensorMap f g).toFun (abTmul a b) = abTmul (f.toFun a) (g.toFun b) := rfl

theorem tmap_comp {A A' A'' B B' B'' : Ab} (f : AbHom A' A'') (g : AbHom B' B'')
    (f' : AbHom A A') (g' : AbHom B B') :
    abComp (abTensorMap f g) (abTensorMap f' g') = abTensorMap (abComp f f') (abComp g g') :=
  tensor_hom_ext (fun _ _ => rfl)

theorem tmap_id (A B : Ab) : abTensorMap (abId A) (abId B) = abId (AbTensor A B) :=
  tensor_hom_ext (fun _ _ => rfl)

theorem tmap_iter {A B : Ab} (f : AbHom A A) (g : AbHom B B) (k : Nat) :
    abIter (abTensorMap f g) k = abTensorMap (abIter f k) (abIter g k) := by
  induction k with
  | zero => exact (tmap_id A B).symm
  | succ k ih => show abComp _ (abIter _ k) = _; rw [ih, tmap_comp]; rfl

def diagCyc (X Y : CyclicAb) : CyclicAb where
  obj := diagObj X Y
  d := diagD X Y
  s := diagS X Y
  t := diagT X Y
  d_d n i j hij := by
    unfold diagD; erw [tmap_comp, tmap_comp, X.d_d n i j hij, Y.d_d n i j hij]
  s_s n i j hij := by
    unfold diagS; erw [tmap_comp, tmap_comp, X.s_s n i j hij, Y.s_s n i j hij]
  d_s_lt n i j hij := by
    cases n with
    | zero => exact absurd hij (by have := j.isLt; omega)
    | succ m =>
      have hx := X.d_s_lt (m+1) i j hij
      have hy := Y.d_s_lt (m+1) i j hij
      simp only at hx hy ⊢
      unfold diagD diagS; erw [tmap_comp, tmap_comp, hx, hy]
  d_s_eq n j := by
    unfold diagD diagS; erw [tmap_comp, X.d_s_eq, Y.d_s_eq, tmap_id]; rfl
  d_s_succ n j := by
    unfold diagD diagS; erw [tmap_comp, X.d_s_succ, Y.d_s_succ, tmap_id]; rfl
  d_s_gt n i j hij := by
    cases n with
    | zero => exact absurd hij (by have := i.isLt; have := j.isLt; omega)
    | succ m =>
      have hx := X.d_s_gt (m+1) i j hij
      have hy := Y.d_s_gt (m+1) i j hij
      simp only at hx hy ⊢
      unfold diagD diagS; erw [tmap_comp, tmap_comp, hx, hy]
  t_pow n := by
    unfold diagT; erw [tmap_iter, X.t_pow, Y.t_pow, tmap_id]; rfl
  d_zero_t n := by
    unfold diagD diagT; erw [tmap_comp, X.d_zero_t, Y.d_zero_t]
  d_succ_t n i := by
    unfold diagD diagT; erw [tmap_comp, tmap_comp, X.d_succ_t, Y.d_succ_t]
  s_zero_t n := by
    unfold diagS diagT; erw [tmap_comp, tmap_comp, tmap_comp, X.s_zero_t, Y.s_zero_t]
  s_succ_t n i := by
    unfold diagS diagT; erw [tmap_comp, tmap_comp, X.s_succ_t, Y.s_succ_t]

theorem diag_mixed (X Y : CyclicAb) : IsMixedOps (diagObj X Y) (diagBdry X Y) (diagConnes X Y) :=
  cyc_mixed (diagCyc X Y)

end P1b
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P1c

theorem tmap_tmap_ap {A A' A'' B B' B'' : Ab} (f : AbHom A' A'') (g : AbHom B' B'')
    (f' : AbHom A A') (g' : AbHom B B') (u : (AbTensor A B).carrier) :
    (abTensorMap f g).toFun ((abTensorMap f' g').toFun u) =
      (abTensorMap (abComp f f') (abComp g g')).toFun u := by
  rw [← abComp_ap, tmap_comp]

theorem tmap_zero_left {A A' B B' : Ab} (g : AbHom B B') (u : (AbTensor A B).carrier) :
    (abTensorMap (abZero A A') g).toFun u = 0 := by
  have : abTensorMap (abZero A A') g = abZero _ _ :=
    tensor_hom_ext (fun _ b => Quot.sound (TensorRel.zero_left (g.toFun b)))
  rw [this]; rfl

theorem tmap_zero_right {A A' B B' : Ab} (f : AbHom A A') (u : (AbTensor A B).carrier) :
    (abTensorMap f (abZero B B')).toFun u = 0 := by
  have : abTensorMap f (abZero B B') = abZero _ _ :=
    tensor_hom_ext (fun a _ => Quot.sound (TensorRel.zero_right (f.toFun a)))
  rw [this]; rfl

theorem cast_irrel {F : Nat → Ab} {a b : Nat} (h h' : a = b) : abCast (F := F) h = abCast (F := F) h' := rfl

theorem cast_push {F G : Nat → Ab} (f : (m : Nat) → AbHom (F m) (G m)) {a b : Nat} (h : a = b)
    (x : (F a).carrier) :
    (abCast (F := G) h).toFun ((f a).toFun x) = (f b).toFun ((abCast (F := F) h).toFun x) := by
  subst h; rfl

theorem cast_push_succ {F G : Nat → Ab} (f : (m : Nat) → AbHom (F (m+1)) (G m)) {a b : Nat}
    (h : a = b) (h' : a + 1 = b + 1) (x : (F (a+1)).carrier) :
    (abCast (F := G) h).toFun ((f a).toFun x) = (f b).toFun ((abCast (F := F) h').toFun x) := by
  subst h; rfl

theorem cast_pull_succ {F G : Nat → Ab} (f : (m : Nat) → AbHom (F m) (G (m+1))) {a b : Nat}
    (h : a = b) (h' : a + 1 = b + 1) (x : (F a).carrier) :
    (abCast (F := G) h').toFun ((f a).toFun x) = (f b).toFun ((abCast (F := F) h).toFun x) := by
  subst h; rfl

theorem cyc_bsq (X : CyclicAb) (n : Nat) : abComp (cyclicBdry X n) (cyclicBdry X (n+1)) = abZero _ _ :=
  (cyc_mixed X).1 n

theorem cyc_bsq_ap (X : CyclicAb) (n : Nat) (x : (X.obj (n+2)).carrier) :
    (cyclicBdry X n).toFun ((cyclicBdry X (n+1)).toFun x) = 0 := by
  rw [← abComp_ap, cyc_bsq]; rfl

theorem tot_ext {X Y : CyclicAb} {n : Nat} {u v : (totObj X Y n).carrier}
    (h : ∀ p : Fin (n+1), u p = v p) : u = v := funext h

theorem tot_zero_ap {X Y : CyclicAb} {n : Nat} (p : Fin (n+1)) :
    (0 : (totObj X Y n).carrier) p = 0 := rfl
theorem totBdry_ap (X Y : CyclicAb) (n : Nat) (v : (totObj X Y (n+1)).carrier) (p : Fin (n+1)) :
    (totBdry X Y n).toFun v p =
      (abTensorMap (cyclicBdry X p.val) (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub n p.val))).toFun
        (v ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩) +
      ((-1:ℤ)^p.val) • (abTensorMap (abId (X.obj p.val))
          (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))).toFun
        (v ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_self _)⟩) := by
  unfold totBdry totMk
  simp only [abAdd_ap, abComp_ap, abSign_ap]
  rfl

theorem totBdry_apV (X Y : CyclicAb) (n : Nat) (v : (totObj X Y (n+1)).carrier) (pv : Nat) (hp : pv < n + 1) :
    (totBdry X Y n).toFun v ⟨pv, hp⟩ =
      (abTensorMap (cyclicBdry X pv) (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub n pv))).toFun
        (v ⟨pv + 1, Nat.succ_lt_succ hp⟩) +
      ((-1:ℤ)^pv) • (abTensorMap (abId (X.obj pv))
          (abComp (cyclicBdry Y (n - pv)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp))))).toFun
        (v ⟨pv, Nat.lt_trans hp (Nat.lt_succ_self _)⟩) :=
  totBdry_ap X Y n v ⟨pv, hp⟩

theorem tot_bsq (X Y : CyclicAb) (n : Nat) :
    abComp (totBdry X Y n) (totBdry X Y (n+1)) = abZero _ _ := by
  apply hom_ext; intro w; apply tot_ext; intro p
  rw [abComp_ap, abZero_ap, tot_zero_ap, totBdry_ap, totBdry_ap, totBdry_ap]
  simp only [hm_add, hm_zsmul, tmap_tmap_ap]
  rw [cyc_bsq, tmap_zero_left, zero_add]
  have e1 : abComp (abId (X.obj p.val)) (abId (X.obj p.val)) = abId _ := rfl
  have e4 : abComp (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))
      (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ (Nat.lt_trans p.isLt (Nat.lt_succ_self _)))))) = abZero _ _ := by
    apply hom_ext; intro y
    simp only [abComp_ap, abZero_ap]
    rw [cast_push_succ (fun m => cyclicBdry Y m) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt)) (by omega)]
    exact cyc_bsq_ap Y _ _
  rw [e4, tmap_zero_right, smul_zero, add_zero]
  have e : abTensorMap (abComp (cyclicBdry X p.val) (abId (X.obj (p.val + 1))))
      (abComp (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub n p.val))
        (abComp (cyclicBdry Y (n + 1 - (p.val + 1)))
          (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ (Nat.succ_lt_succ p.isLt)))))) =
      abTensorMap (abComp (abId (X.obj p.val)) (cyclicBdry X p.val))
        (abComp (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))
          (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub (n+1) p.val))) := by
    congr 1
    apply hom_ext; intro y
    simp only [abComp_ap]
    rw [cast_push_succ (fun m => cyclicBdry Y m) (Nat.succ_sub_succ_eq_sub n p.val) (by omega),
      abCast_ap_trans, abCast_ap_trans]
  rw [e]
  exact (add_comm _ _).trans (sign_cancel _ _)

theorem totConnes_ap (X Y : CyclicAb) (n : Nat) (v : (totObj X Y n).carrier) (p : Fin (n+2)) :
    (totConnes X Y n).toFun v p =
      (if hp : p.val = 0 then 0 else
        (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)))
            (cyclicConnes X (p.val - 1)))
          (abCast (F := Y.obj) (show n - (p.val - 1) = n + 1 - p.val by omega))).toFun
          (v ⟨p.val - 1, by omega⟩)) +
      (if hp : p.val < n + 1 then
        ((-1:ℤ)^p.val) • (abTensorMap (abId (X.obj p.val))
          (abComp (abCast (F := Y.obj) (show (n - p.val) + 1 = n + 1 - p.val by omega))
            (cyclicConnes Y (n - p.val)))).toFun (v ⟨p.val, hp⟩)
       else 0) := by
  unfold totConnes totMk
  simp only [abAdd_ap]
  congr 1
  · split_ifs with h
    · rfl
    · rfl
  · split_ifs with h
    · rw [abComp_ap, abSign_ap]; rfl
    · rfl

theorem cyc_Bsq_ap (X : CyclicAb) (n : Nat) (x : (X.obj n).carrier) :
    (cyclicConnes X (n+1)).toFun ((cyclicConnes X n).toFun x) = 0 := by
  rw [← abComp_ap, (cyc_mixed X).2.1 n]; rfl

theorem cast_pull {F G : Nat → Ab} (f : (m : Nat) → AbHom (F m) (G (m+1))) {a b : Nat}
    (h : a = b) (h' : a + 1 = b + 1) (x : (F a).carrier) :
    (f b).toFun ((abCast (F := F) h).toFun x) = (abCast (F := G) h').toFun ((f a).toFun x) := by
  subst h; rfl

theorem abCast_zero {F : Nat → Ab} {a b : Nat} (h : a = b) : (abCast (F := F) h).toFun 0 = 0 :=
  hm_zero _

theorem BB0 (X : CyclicAb) {a b c : Nat} (h2 : a + 1 = b) (h1 : b + 1 = c) :
    abComp (abComp (abCast (F := X.obj) h1) (cyclicConnes X b))
      (abComp (abCast (F := X.obj) h2) (cyclicConnes X a)) = abZero _ _ := by
  subst h2; subst h1; apply hom_ext; intro y
  simp only [abComp_ap, abCast_rfl, abId_ap, cyc_Bsq_ap]; rfl

theorem totConnes_ap0 (X Y : CyclicAb) (n : Nat) (v : (totObj X Y n).carrier) (h0 : 0 < n + 2) :
    (totConnes X Y n).toFun v ⟨0, h0⟩ =
      (abTensorMap (abId (X.obj 0))
          (abComp (abCast (F := Y.obj) (show (n - 0) + 1 = n + 1 - 0 by omega))
            (cyclicConnes Y (n - 0)))).toFun (v ⟨0, by omega⟩) := by
  rw [totConnes_ap, dif_pos rfl, dif_pos (Nat.zero_lt_succ n), zero_add, pow_zero, one_smul]

theorem totConnes_apS (X Y : CyclicAb) (n k : Nat) (v : (totObj X Y n).carrier) (hk : k + 1 < n + 2) :
    (totConnes X Y n).toFun v ⟨k+1, hk⟩ =
      (abTensorMap (abComp (abCast (F := X.obj) (rfl : k + 1 = k + 1)) (cyclicConnes X k))
          (abCast (F := Y.obj) (show n - k = n + 1 - (k+1) by omega))).toFun (v ⟨k, by omega⟩) +
      (if hp : k + 1 < n + 1 then
        ((-1:ℤ)^(k+1)) • (abTensorMap (abId (X.obj (k+1)))
          (abComp (abCast (F := Y.obj) (show (n - (k+1)) + 1 = n + 1 - (k+1) by omega))
            (cyclicConnes Y (n - (k+1))))).toFun (v ⟨k+1, hp⟩)
       else 0) := by
  rw [totConnes_ap, dif_neg (Nat.succ_ne_zero k)]; rfl

theorem sign_cancel0 {M : Type} [AddCommGroup M] (y : M) : y + ((-1:ℤ)^(0+1)) • y = 0 := by
  simp

theorem sc {A B : Ab} (k : Nat) (f g : AbHom A B) (h : f = g) (z : A.carrier) :
    ((-1:ℤ)^k) • f.toFun z + ((-1:ℤ)^(k+1)) • g.toFun z = 0 := by
  subst h; exact sign_cancel k _

theorem tot_Bsq (X Y : CyclicAb) (n : Nat) :
    abComp (totConnes X Y (n+1)) (totConnes X Y n) = abZero _ _ := by
  apply hom_ext; intro w; apply tot_ext; intro p
  rw [abComp_ap, abZero_ap, tot_zero_ap]
  obtain ⟨pv, hpv⟩ := p
  cases pv with
  | zero =>
    rw [totConnes_ap0, totConnes_ap0, tmap_tmap_ap, BB0 Y (by omega) (by omega), tmap_zero_right]
  | succ k =>
    rw [totConnes_apS]
    cases k with
    | zero =>
      rw [totConnes_ap0, dif_pos (by omega), totConnes_apS]
      have e : abTensorMap (abComp (abComp (abCast (F := X.obj) (rfl : 0 + 1 = 0 + 1)) (cyclicConnes X 0)) (abId (X.obj 0)))
          (abComp (abCast (F := Y.obj) (show n + 1 - 0 - 0 = n + 1 + 1 - (0 + 1) by omega))
            (abComp (abCast (F := Y.obj) (show n - 0 + 1 = n + 1 - 0 by omega)) (cyclicConnes Y (n - 0)))) =
          abTensorMap (abComp (abId (X.obj (0 + 1))) (abComp (abCast (F := X.obj) (rfl : 0 + 1 = 0 + 1)) (cyclicConnes X 0)))
            (abComp (abComp (abCast (F := Y.obj) (show n + 1 - (0 + 1) + 1 = n + 1 + 1 - (0 + 1) by omega))
              (cyclicConnes Y (n + 1 - (0 + 1)))) (abCast (F := Y.obj) (show n - 0 = n + 1 - (0 + 1) by omega))) := by
        congr 1
      by_cases hB : 0 + 1 < n + 1
      · rw [dif_pos hB]
        simp only [hm_add, hm_zsmul, tmap_tmap_ap]
        rw [BB0 Y (by omega) (by omega), tmap_zero_right]
        simp only [smul_zero, add_zero]
        rw [e]; exact sign_cancel0 _
      · rw [dif_neg hB]
        simp only [hm_add, hm_zsmul, hm_zero, smul_zero, add_zero, tmap_tmap_ap]
        rw [e]; exact sign_cancel0 _
    | succ j =>
      rw [totConnes_apS]
      by_cases hA : j + 1 < n + 1
      · rw [dif_pos hA, dif_pos (show j+1+1 < n+1+1 by omega), totConnes_apS]
        simp only [hm_add, hm_zsmul, tmap_tmap_ap]
        rw [BB0 X (by omega) (by omega), tmap_zero_left, zero_add]
        by_cases hB : j + 1 + 1 < n + 1
        · rw [dif_pos hB]; simp only [hm_zsmul, tmap_tmap_ap]
          rw [BB0 Y (by omega) (by omega), tmap_zero_right]; simp only [smul_zero, add_zero]
          refine sc (j+1) _ _ ?_ _
          congr 1
          apply hom_ext; intro y
          simp only [abComp_ap]
          rw [cast_pull (fun m => cyclicConnes Y m) _ (by omega)]
          simp only [abCast_ap_trans]
        · rw [dif_neg hB]; simp only [hm_zero, smul_zero, add_zero]
          refine sc (j+1) _ _ ?_ _
          congr 1
          apply hom_ext; intro y
          simp only [abComp_ap]
          rw [cast_pull (fun m => cyclicConnes Y m) _ (by omega)]
          simp only [abCast_ap_trans]
      · rw [dif_neg hA, dif_neg (show ¬ (j+1+1 < n+1+1) by omega)]
        simp only [add_zero, tmap_tmap_ap]
        rw [BB0 X (by omega) (by omega), tmap_zero_left]

theorem tmap_add_left {A A' B B' : Ab} (f f' : AbHom A A') (g : AbHom B B') (u : (AbTensor A B).carrier) :
    (abTensorMap (abAdd f f') g).toFun u = (abTensorMap f g).toFun u + (abTensorMap f' g).toFun u := by
  have : abTensorMap (abAdd f f') g = abAdd (abTensorMap f g) (abTensorMap f' g) :=
    tensor_hom_ext (fun a b => Quot.sound (TensorRel.add_left (f.toFun a) (f'.toFun a) (g.toFun b)))
  rw [this]; rfl

theorem tmap_add_right {A A' B B' : Ab} (f : AbHom A A') (g g' : AbHom B B') (u : (AbTensor A B).carrier) :
    (abTensorMap f (abAdd g g')).toFun u = (abTensorMap f g).toFun u + (abTensorMap f g').toFun u := by
  have : abTensorMap f (abAdd g g') = abAdd (abTensorMap f g) (abTensorMap f g') :=
    tensor_hom_ext (fun a b => Quot.sound (TensorRel.add_right (f.toFun a) (g.toFun b) (g'.toFun b)))
  rw [this]; rfl

theorem tmap_congr {A A' B B' : Ab} {f f' : AbHom A A'} {g g' : AbHom B B'} (hf : f = f') (hg : g = g')
    (u : (AbTensor A B).carrier) : (abTensorMap f g).toFun u = (abTensorMap f' g').toFun u := by
  subst hf; subst hg; rfl

theorem tot_bB0 (X Y : CyclicAb) :
    abComp (totBdry X Y 0) (totConnes X Y 0) = abZero _ _ := by
  apply hom_ext; intro w; apply tot_ext; intro p
  rw [abComp_ap, abZero_ap, tot_zero_ap, totBdry_ap]
  obtain ⟨pv, hpv⟩ := p
  obtain rfl : pv = 0 := by omega
  have h1 := totConnes_apS X Y 0 0 w (by omega)
  have h0 := totConnes_ap0 X Y 0 w (by omega)
  simp only [show ¬ (0 + 1 < 0 + 1) by omega, dif_neg, not_false_eq_true, add_zero] at h1
  erw [h1, h0]
  simp only [tmap_tmap_ap, pow_zero, one_smul]
  have eX : abComp (cyclicBdry X 0) (abComp (abCast (F := X.obj) (rfl : 0 + 1 = 0 + 1)) (cyclicConnes X 0)) = abZero _ _ :=
    (cyc_mixed X).2.2.1
  have eY : abComp (abComp (cyclicBdry Y (0 - 0)) (abCast (F := Y.obj) (show 0 + 1 - 0 = 0 - 0 + 1 by omega)))
      (abComp (abCast (F := Y.obj) (show 0 - 0 + 1 = 0 + 1 - 0 by omega)) (cyclicConnes Y (0 - 0))) = abZero _ _ :=
    (cyc_mixed Y).2.2.1
  erw [eX, eY, tmap_zero_left, tmap_zero_right, add_zero]

theorem cyc_bBBb_ap (X : CyclicAb) (n : Nat) (x : (X.obj (n+1)).carrier) :
    (cyclicBdry X (n+1)).toFun ((cyclicConnes X (n+1)).toFun x) +
      (cyclicConnes X n).toFun ((cyclicBdry X n).toFun x) = 0 := by
  have := congrArg (fun f => AbHom.toFun f x) ((cyc_mixed X).2.2.2 n)
  simpa using this

theorem cyc_bB0_ap (X : CyclicAb) (x : (X.obj 0).carrier) :
    (cyclicBdry X 0).toFun ((cyclicConnes X 0).toFun x) = 0 := by
  have := congrArg (fun f => AbHom.toFun f x) (cyc_mixed X).2.2.1
  simpa using this

/-- normalized form of `b B + B b` with casts (degree `q+1` source). -/
theorem bBBb_cast (X : CyclicAb) {q a b s s' t t' : Nat} (y : (X.obj s).carrier)
    (ha : a = q + 1) (hb : b = q)
    (h1 : s = a) (h2 : a + 1 = a + 1) (h3 : a = t) (h1' : s = b + 1) (h3' : b + 1 = t)
    (hs' : s' = s) :
    (abCast (F := X.obj) h3).toFun ((cyclicBdry X a).toFun ((cyclicConnes X a).toFun ((abCast (F := X.obj) h1).toFun y))) +
      (abCast (F := X.obj) h3').toFun ((cyclicConnes X b).toFun ((cyclicBdry X b).toFun ((abCast (F := X.obj) h1').toFun y))) = 0 := by
  subst hb; subst ha; subst h1; subst h3; exact cyc_bBBb_ap X _ y

theorem add_zero_of {M : Type} [AddCommGroup M] {a b : M} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  rw [ha, hb, add_zero]

theorem pairX0 {A A' B B' : Ab} (f1 f2 : AbHom A A') (g1 g2 : AbHom B B')
    (h : abTensorMap f1 g1 = abTensorMap f2 g2) (z : (AbTensor A B).carrier) :
    ((-1:ℤ)^(0+1)) • (abTensorMap f1 g1).toFun z + (abTensorMap f2 g2).toFun z = 0 := by
  rw [h]; simp

theorem pairY {A A' B B' : Ab} (f : AbHom A A') (g1 g2 : AbHom B B')
    (h : abAdd g1 g2 = abZero _ _) (z : (AbTensor A B).carrier) :
    (abTensorMap f g1).toFun z + (abTensorMap f g2).toFun z = 0 := by
  rw [← tmap_add_right, h, tmap_zero_right]

theorem comb_pos {M : Type} [AddCommGroup M] {b1 b2 b3 b4 c1 c2 c3 c4 : M}
    (h1 : b1 + c1 = 0) (h2 : b2 + c3 = 0) (h3 : b3 + c2 = 0) (h4 : b4 + c4 = 0) :
    (b1 + b2) + (b3 + b4) + ((c1 + c2) + (c3 + c4)) = 0 := by
  rw [show (b1 + b2) + (b3 + b4) + ((c1 + c2) + (c3 + c4)) = (b1 + c1) + (b2 + c3) + (b3 + c2) + (b4 + c4)
    by abel, h1, h2, h3, h4]; simp

theorem comb_neg {M : Type} [AddCommGroup M] {b1 b3 b4 c1 c2 : M}
    (h1 : b1 + c1 = 0) (h3 : b3 + c2 = 0) (h4 : b4 = 0) :
    (b1 + (b3 + b4)) + (c1 + c2) = 0 := by
  rw [show (b1 + (b3 + b4)) + (c1 + c2) = (b1 + c1) + (b3 + c2) + b4 by abel, h1, h3, h4]; simp

theorem pairXadd {A A' B B' : Ab} (f1 f2 : AbHom A A') (g1 g2 : AbHom B B')
    (hg : g1 = g2) (hf : abAdd f1 f2 = abZero _ _) (z : (AbTensor A B).carrier) :
    (abTensorMap f1 g1).toFun z + (abTensorMap f2 g2).toFun z = 0 := by
  rw [hg, ← tmap_add_left, hf, tmap_zero_left]

theorem pairSwap {A B : Ab} (k : Nat) (f g : AbHom A B) (h : f = g) (z : A.carrier) :
    ((-1:ℤ)^(k+1)) • f.toFun z + ((-1:ℤ)^k) • g.toFun z = 0 := by
  subst h; rw [add_comm]; exact sign_cancel k _

theorem bBBb_cast' (X : CyclicAb) {a b : Nat} (h : a = b + 1) (h1 : b + 1 = a) (y : (X.obj a).carrier) :
    (cyclicBdry X a).toFun ((cyclicConnes X a).toFun y) +
      (abCast (F := X.obj) h1).toFun ((cyclicConnes X b).toFun ((cyclicBdry X b).toFun
        ((abCast (F := X.obj) h).toFun y))) = 0 := by
  subst h; exact cyc_bBBb_ap X b y

theorem bB0_cast (X : CyclicAb) {a : Nat} (h : a = 0) (y : (X.obj a).carrier) :
    (cyclicBdry X a).toFun ((cyclicConnes X a).toFun y) = 0 := by
  subst h; exact cyc_bB0_ap X y

theorem tot_bBBb (X Y : CyclicAb) (n : Nat) :
    abAdd (abComp (totBdry X Y (n+1)) (totConnes X Y (n+1))) (abComp (totConnes X Y n) (totBdry X Y n)) =
      abZero _ _ := by
  apply hom_ext; intro w; apply tot_ext; intro p
  rw [abZero_ap, tot_zero_ap]
  show (totBdry X Y (n+1)).toFun ((totConnes X Y (n+1)).toFun w) p +
    (totConnes X Y n).toFun ((totBdry X Y n).toFun w) p = 0
  obtain ⟨pv, hpv⟩ := p
  cases pv with
  | zero =>
    rw [totBdry_ap, totConnes_ap0]
    erw [totConnes_apS X Y (n+1) 0 w (by omega), totConnes_ap0, totBdry_ap]
    rw [dif_pos (show 0 + 1 < n + 1 + 1 by omega)]
    simp only [hm_add, hm_zsmul, tmap_tmap_ap, pow_zero, one_smul]
    erw [show abComp (cyclicBdry X 0) (abComp (abCast (F := X.obj) (rfl : 0 + 1 = 0 + 1)) (cyclicConnes X 0))
      = abZero _ _ from (cyc_mixed X).2.2.1, tmap_zero_left, zero_add]
    rw [add_add_add_comm]
    refine add_zero_of (pairX0 _ _ _ _ ?_ _) (pairY _ _ _ ?_ _)
    · congr 1
    · apply hom_ext; intro y
      simp only [abComp_ap, abAdd_ap, abZero_ap, abCast_ap_trans, abCast_rfl, abId_ap]
      exact cyc_bBBb_ap Y n y
  | succ k =>
    rw [totBdry_apV, totConnes_apS, totConnes_apS, totConnes_apS, totBdry_apV,
      dif_pos (show k + 1 < n + 1 + 1 by omega)]
    by_cases hC : k + 1 < n + 1
    · rw [dif_pos (show k + 1 + 1 < n + 1 + 1 by omega), dif_pos hC, totBdry_apV]
      simp only [hm_add, hm_zsmul, tmap_tmap_ap, smul_add]
      refine comb_pos ?_ ?_ ?_ ?_
      · refine pairXadd _ _ _ _ ?_ ?_ _
        · apply hom_ext; intro y; simp only [abComp_ap, abCast_ap_trans, abCast_rfl, abId_ap]
        · exact (cyc_mixed X).2.2.2 k
      · refine pairSwap (k+1) _ _ ?_ _
        congr 1
        apply hom_ext; intro y
        simp only [abComp_ap]
        rw [cast_pull (fun m => cyclicConnes Y m) _ (by omega)]
        simp only [abCast_ap_trans]
      · refine pairSwap k _ _ ?_ _
        congr 1
        apply hom_ext; intro y
        simp only [abComp_ap]
        rw [cast_push_succ (fun m => cyclicBdry Y m) _ (by omega)]
        simp only [abCast_ap_trans]
      · rw [← smul_add, ← smul_add]
        refine (congrArg _ (congrArg _ (pairY _ _ _ ?_ _))).trans (by simp)
        apply hom_ext; intro y
        simp only [abComp_ap, abAdd_ap, abZero_ap, abCast_ap_trans, abCast_rfl, abId_ap]
        exact bBBb_cast' Y _ _ y
    · rw [dif_neg (show ¬ (k + 1 + 1 < n + 1 + 1) by omega), dif_neg hC]
      simp only [hm_add, hm_zsmul, hm_zero, tmap_tmap_ap, smul_add, add_zero]
      refine comb_neg ?_ ?_ ?_
      · refine pairXadd _ _ _ _ ?_ ?_ _
        · apply hom_ext; intro y; simp only [abComp_ap, abCast_ap_trans, abCast_rfl, abId_ap]
        · exact (cyc_mixed X).2.2.2 k
      · refine pairSwap k _ _ ?_ _
        congr 1
        apply hom_ext; intro y
        simp only [abComp_ap]
        rw [cast_push_succ (fun m => cyclicBdry Y m) _ (by omega)]
        simp only [abCast_ap_trans]
      · have e : abComp (abComp (cyclicBdry Y (n + 1 - (k + 1)))
            (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hpv))))
            (abComp (abCast (F := Y.obj) (show (n + 1 - (k + 1)) + 1 = n + 1 + 1 - (k + 1) by omega))
              (cyclicConnes Y (n + 1 - (k + 1)))) = abZero _ _ := by
          apply hom_ext; intro y
          simp only [abComp_ap, abZero_ap, abCast_ap_trans, abCast_rfl, abId_ap]
          exact bB0_cast Y (by omega) y
        rw [e, tmap_zero_right, smul_zero, smul_zero]

theorem tot_mixed (X Y : CyclicAb) : IsMixedOps (totObj X Y) (totBdry X Y) (totConnes X Y) :=
  ⟨tot_bsq X Y, tot_Bsq X Y, tot_bB0 X Y, tot_bBBb X Y⟩

theorem part1 :
    (∀ X : CyclicAb, IsMixedOps X.obj (cyclicBdry X) (cyclicConnes X)) ∧
    (∀ X Y : CyclicAb,
      IsMixedOps (diagObj X Y) (diagBdry X Y) (diagConnes X Y) ∧
      IsMixedOps (totObj X Y) (totBdry X Y) (totConnes X Y)) :=
  ⟨cyc_mixed, fun X Y => ⟨diag_mixed X Y, tot_mixed X Y⟩⟩

end P1c
end OMA.S_mo_323065

section AlgP3
theorem alg_p3 {R : Type} [Ring R] (e f b δ p i h s A G : R)
    (hsum : e + f = 1) (hf2 : f*f = f) (hef : e*f = 0) (hfe : f*e = 0)
    (hbe : b*e = e*b) (hde : δ*e = e*δ)
    (hdd : δ*δ = 0) (hbd : b*δ + δ*b = 0)
    (hpb : p*b = b*p) (hhom : b*h + h*b = e - i*p) (hph : p*h = 0) (hhh : h*h = 0)
    (hfp : f*p = p) (hpe : p*e = p) (hie : i*f = i) (hhe : h*e = h) (heh : e*h = h)
    (hes : e*s = s) (hsf : s*f = s) (hDs : (b+δ)*s = s*(b+δ))
    (hA1 : A*(1+δ*h) = 1) (hA2 : (1+δ*h)*A = 1)
    (hG1 : (e + p*A*s)*G = 1) (hG2 : G*(e+p*A*s) = 1) :
    (f*G*f*p*A)*s = f ∧ (b+δ)*(f*G*f*p*A) = (f*G*f*p*A)*(b+δ) ∧
    e - s*(f*G*f*p*A) = (b+δ)*((e - s*(f*G*f*p*A))*(h*A)*(e - s*(f*G*f*p*A))) +
      ((e - s*(f*G*f*p*A))*(h*A)*(e - s*(f*G*f*p*A)))*(b+δ) ∧
    (f*G*f*p*A)*((e - s*(f*G*f*p*A))*(h*A)*(e - s*(f*G*f*p*A))) = 0 ∧
    ((e - s*(f*G*f*p*A))*(h*A)*(e - s*(f*G*f*p*A)))*s = 0 ∧
    ((e - s*(f*G*f*p*A))*(h*A)*(e - s*(f*G*f*p*A)))*((e - s*(f*G*f*p*A))*(h*A)*(e - s*(f*G*f*p*A))) = 0 := by
  have hfE : f = 1 - e := by rw [← hsum]; abel
  have hbf : b*f = f*b := by rw [hfE, mul_sub, sub_mul, hbe, mul_one, one_mul]
  have hdf : δ*f = f*δ := by rw [hfE, mul_sub, sub_mul, hde, mul_one, one_mul]
  have hDf : (b+δ)*f = f*(b+δ) := by rw [add_mul, mul_add, hbf, hdf]
  have hDe : (b+δ)*e = e*(b+δ) := by rw [add_mul, mul_add, hbe, hde]
  have hAe : A*e = e*A := by
    have k : (1+δ*h)*e = e*(1+δ*h) := by
      rw [add_mul, mul_add, one_mul, mul_one, mul_assoc, hhe, ← mul_assoc, ← hde, mul_assoc, heh]
    calc A*e = A*e*((1+δ*h)*A) := by rw [hA2, mul_one]
      _ = A*(e*(1+δ*h))*A := by simp only [mul_assoc]
      _ = A*((1+δ*h)*e)*A := by rw [k]
      _ = (A*(1+δ*h))*e*A := by simp only [mul_assoc]
      _ = e*A := by rw [hA1, one_mul]
  have hAx : A = 1 - A*(δ*h) := by
    calc A = A*(1+δ*h) - A*(δ*h) := by noncomm_ring
      _ = 1 - A*(δ*h) := by rw [hA1]
  have hAh : A*h = h := by
    conv_lhs => rw [hAx]
    rw [sub_mul, one_mul, mul_assoc, mul_assoc, hhh, mul_zero, mul_zero, sub_zero]
  have hpAh : p*A*h = 0 := by rw [mul_assoc, hAh, hph]
  have hpAe : p*A*e = p*A := by rw [mul_assoc, hAe, ← mul_assoc, hpe]
  have hpA1 : p*A*(1+δ*h) = p := by rw [mul_assoc, hA1, mul_one]
  have e1 : b*δ = -(δ*b) := eq_neg_of_add_eq_zero_left hbd
  have e2 : b*h = e - i*p - h*b := by rw [← hhom]; abel
  have e3 : p*A*δ*e = p*A*δ := by rw [mul_assoc, hde, ← mul_assoc, hpAe]
  have key : p*A*(b+δ)*(1+δ*h) = (f*b + p*A*δ*i)*p := by
    calc p*A*(b+δ)*(1+δ*h) = p*A*b + p*A*δ + p*A*(b*δ)*h + p*A*(δ*δ)*h := by noncomm_ring
      _ = p*A*b + p*A*δ - p*A*δ*(b*h) := by rw [e1, hdd]; noncomm_ring
      _ = p*A*b + p*A*δ - p*A*δ*e + p*A*δ*i*p + p*A*δ*h*b := by rw [e2]; noncomm_ring
      _ = p*A*(1+δ*h)*b + p*A*δ*i*p := by rw [e3]; noncomm_ring
      _ = p*b + p*A*δ*i*p := by rw [hpA1]
      _ = (f*b + p*A*δ*i)*p := by rw [add_mul, mul_assoc f b p, ← hpb, ← mul_assoc, hfp]
  have hpAD : p*A*(b+δ) = (f*b + p*A*δ*i)*(p*A) := by
    calc p*A*(b+δ) = p*A*(b+δ)*((1+δ*h)*A) := by rw [hA2, mul_one]
      _ = (p*A*(b+δ)*(1+δ*h))*A := by simp only [mul_assoc]
      _ = (f*b + p*A*δ*i)*(p*A) := by rw [key]; simp only [mul_assoc]
  have hQD : p*A*s*(b+δ) = (f*b + p*A*δ*i)*(p*A*s) := by
    rw [mul_assoc (p*A) s, ← hDs, ← mul_assoc, hpAD]; simp only [mul_assoc]
  have hfQ : f*(p*A*s) = p*A*s := by simp only [← mul_assoc, hfp]
  have hQf : p*A*s*f = p*A*s := by rw [mul_assoc, hsf]
  have hQQi : p*A*s*(f*G*f) = f := by
    calc p*A*s*(f*G*f) = (p*A*s*f)*G*f := by simp only [mul_assoc]
      _ = (p*A*s)*G*f := by rw [hQf]
      _ = (f*e + f*(p*A*s))*G*f := by rw [hfe, hfQ, zero_add]
      _ = f*((e + p*A*s)*G)*f := by noncomm_ring
      _ = f := by rw [hG1, mul_one, hf2]
  have hQiQ : f*G*f*(p*A*s) = f := by
    calc f*G*f*(p*A*s) = f*G*(f*(p*A*s)) := by simp only [mul_assoc]
      _ = f*G*(p*A*s) := by rw [hfQ]
      _ = f*G*(e*f + p*A*s*f) := by rw [hef, hQf, zero_add]
      _ = f*(G*(e + p*A*s))*f := by noncomm_ring
      _ = f := by rw [hG2, mul_one, hf2]
  have T1 : (f*G*f*p*A)*s = f := by
    calc (f*G*f*p*A)*s = f*G*f*(p*A*s) := by simp only [mul_assoc]
      _ = f := hQiQ
  have hDif : (f*b + p*A*δ*i)*f = f*b + p*A*δ*i := by
    rw [add_mul, mul_assoc f b f, hbf, ← mul_assoc, hf2, mul_assoc (p*A*δ) i f, hie]
  have hQiDi : f*G*f*(f*b + p*A*δ*i) = (b+δ)*(f*G*f) := by
    calc f*G*f*(f*b + p*A*δ*i) = f*G*f*((f*b + p*A*δ*i)*(p*A*s*(f*G*f))) := by rw [hQQi, hDif]
      _ = f*G*f*(((f*b + p*A*δ*i)*(p*A*s))*(f*G*f)) := by simp only [mul_assoc]
      _ = f*G*f*((p*A*s*(b+δ))*(f*G*f)) := by rw [hQD]
      _ = (f*G*f*(p*A*s))*((b+δ)*(f*G*f)) := by simp only [mul_assoc]
      _ = (f*(b+δ))*(f*G*f) := by rw [hQiQ]; simp only [mul_assoc]
      _ = (b+δ)*(f*f*G*f) := by rw [← hDf]; simp only [mul_assoc]
      _ = (b+δ)*(f*G*f) := by rw [hf2]
  have T2 : (b+δ)*(f*G*f*p*A) = (f*G*f*p*A)*(b+δ) := by
    calc (b+δ)*(f*G*f*p*A) = ((b+δ)*(f*G*f))*(p*A) := by simp only [mul_assoc]
      _ = f*G*f*(f*b + p*A*δ*i)*(p*A) := by rw [hQiDi]
      _ = f*G*f*(p*A*(b+δ)) := by rw [hpAD]; simp only [mul_assoc]
      _ = (f*G*f*p*A)*(b+δ) := by simp only [mul_assoc]
  set aw := f*G*f*p*A with haw
  set g := s*aw with hg
  have hawe : aw*e = aw := by rw [haw, mul_assoc, hAe, ← mul_assoc, mul_assoc _ p e, hpe]
  have hfaw : f*aw = aw := by rw [haw]; simp only [← mul_assoc, hf2]
  have heg : e*g = g := by rw [hg, ← mul_assoc, hes]
  have hge : g*e = g := by rw [hg, mul_assoc, hawe]
  have hgg : g*g = g := by rw [hg, mul_assoc, ← mul_assoc aw, T1, ← mul_assoc, hsf]
  have he2 : e*e = e := by
    have : e*(e+f) = e := by rw [hsum, mul_one]
    rw [mul_add, hef, add_zero] at this; exact this
  have heg2 : (e-g)*(e-g) = e - g := by
    rw [sub_mul, mul_sub, mul_sub, heg, hge, hgg, he2]; abel
  have heeg : (e-g)*e*(e-g) = e - g := by rw [sub_mul, he2, hge, heg2]
  have hDg : (b+δ)*g = g*(b+δ) := by
    calc (b+δ)*(s*aw) = ((b+δ)*s)*aw := (mul_assoc _ _ _).symm
      _ = s*((b+δ)*aw) := by rw [hDs, mul_assoc]
      _ = s*aw*(b+δ) := by rw [T2]; exact (mul_assoc _ _ _).symm
  have hDeg : (b+δ)*(e-g) = (e-g)*(b+δ) := by rw [mul_sub, sub_mul, hDe, hDg]
  have hpAeg : p*A*(e-g) = 0 := by
    rw [mul_sub, hpAe, hg, haw]
    have : p*A*(s*(f*G*f*p*A)) = (p*A*s*(f*G*f))*(p*A) := by simp only [mul_assoc]
    rw [this, hQQi, ← mul_assoc, hfp, sub_self]
  have inv1 : (1 - h*A*δ)*(1 + h*δ) = 1 := by
    calc (1 - h*A*δ)*(1 + h*δ) = 1 + h*δ - h*(A*(1+δ*h))*δ := by noncomm_ring
      _ = 1 := by rw [hA1]; noncomm_ring
  have core : (1+h*δ)*(b+δ)*h + h*(b+δ)*(1+δ*h) = (1+h*δ)*e*(1+δ*h) - i*p := by
    have x1 : h*δ*e = h*δ := by rw [mul_assoc, hde, ← mul_assoc, hhe]
    have x2 : e*δ*h = δ*h := by rw [← hde, mul_assoc, heh]
    calc (1+h*δ)*(b+δ)*h + h*(b+δ)*(1+δ*h)
        = (b*h + h*b) + δ*h + h*δ + h*(b*δ + δ*b)*h + h*(δ*δ)*h + h*(δ*δ)*h := by noncomm_ring
      _ = e - i*p + δ*h + h*δ := by rw [hhom, hbd, hdd]; noncomm_ring
      _ = e + e*δ*h + h*δ*e + h*δ*(e*δ)*h - i*p := by
          have x3 : h*δ*(e*δ)*h = 0 := by
            rw [← hde, show h*δ*(δ*e)*h = h*(δ*δ)*e*h by noncomm_ring, hdd]; noncomm_ring
          rw [x1, x2, x3]; noncomm_ring
      _ = (1+h*δ)*e*(1+δ*h) - i*p := by noncomm_ring
  have hW : (b+δ)*(h*A) + (h*A)*(b+δ) = e - (1 - h*A*δ)*i*(p*A) := by
    have hh1 : (1+h*δ)*(h*A) = h := by
      calc (1+h*δ)*(h*A) = h*((1+δ*h)*A) := by noncomm_ring
        _ = h := by rw [hA2, mul_one]
    calc (b+δ)*(h*A) + (h*A)*(b+δ)
        = (1 - h*A*δ)*(1 + h*δ)*((b+δ)*(h*A) + (h*A)*(b+δ))*((1+δ*h)*A) := by
          rw [inv1, hA2, one_mul, mul_one]
      _ = (1 - h*A*δ)*((1+h*δ)*(b+δ)*h*(A*(1+δ*h)) + ((1+h*δ)*(h*A))*(b+δ)*(1+δ*h))*A := by
          noncomm_ring
      _ = (1 - h*A*δ)*((1+h*δ)*(b+δ)*h + h*(b+δ)*(1+δ*h))*A := by rw [hA1, hh1, mul_one]
      _ = (1 - h*A*δ)*((1+h*δ)*e*(1+δ*h) - i*p)*A := by rw [core]
      _ = ((1 - h*A*δ)*(1+h*δ))*e*((1+δ*h)*A) - (1 - h*A*δ)*i*(p*A) := by noncomm_ring
      _ = e - (1 - h*A*δ)*i*(p*A) := by rw [inv1, hA2, one_mul, mul_one]
  refine ⟨T1, T2, ?_, ?_, ?_, ?_⟩
  · calc e - g = (e-g)*e*(e-g) - (e-g)*(1 - h*A*δ)*i*(p*A*(e-g)) := by
          rw [hpAeg, mul_zero, sub_zero, heeg]
      _ = (e-g)*((b+δ)*(h*A) + (h*A)*(b+δ))*(e-g) := by rw [hW]; noncomm_ring
      _ = ((e-g)*(b+δ))*(h*A)*(e-g) + (e-g)*(h*A)*((b+δ)*(e-g)) := by noncomm_ring
      _ = ((b+δ)*(e-g))*(h*A)*(e-g) + (e-g)*(h*A)*((e-g)*(b+δ)) := by rw [hDeg]
      _ = _ := by noncomm_ring
  · have : aw*(e-g) = 0 := by
      rw [mul_sub, hawe, hg, ← mul_assoc, T1, hfaw, sub_self]
    rw [← mul_assoc, ← mul_assoc, this, zero_mul, zero_mul]
  · have : (e-g)*s = 0 := by
      rw [sub_mul, hes, hg, mul_assoc, T1, hsf, sub_self]
    rw [mul_assoc, this, mul_zero]
  · have hawh : aw*(h*A) = 0 := by
      rw [haw]
      have : f*G*f*p*A*(h*A) = f*G*f*(p*A*h)*A := by simp only [mul_assoc]
      rw [this, hpAh, mul_zero, zero_mul]
    have hhAe : h*A*e = h*A := by rw [mul_assoc, hAe, ← mul_assoc, hhe]
    have hmid : (h*A)*(e-g)*(h*A) = 0 := by
      calc (h*A)*(e-g)*(h*A) = (h*A*e)*(h*A) - (h*A)*s*(aw*(h*A)) := by rw [hg]; noncomm_ring
        _ = 0 := by
          rw [hhAe, hawh, mul_zero, sub_zero, mul_assoc h A, ← mul_assoc A h, hAh, ← mul_assoc,
            hhh, zero_mul]
    calc (e-g)*(h*A)*(e-g)*((e-g)*(h*A)*(e-g)) = (e-g)*((h*A)*((e-g)*(e-g))*(h*A))*(e-g) := by
          noncomm_ring
      _ = 0 := by rw [heg2, hmid, mul_zero, zero_mul]
end AlgP3

namespace OMA.S_mo_323065
section P3b

abbrev GO (M : MixedComplex) : Type := (m : Nat) → (M.obj m).carrier
abbrev VV (M N : MixedComplex) : Type := GO M × GO N
abbrev EndV (M N : MixedComplex) : Type := AddMonoid.End (VV M N)

theorem ap_of {A B : Ab} {f g : AbHom A B} (h : f = g) (x : A.carrier) : f.toFun x = g.toFun x :=
  h ▸ rfl

theorem cast_pi {F : Nat → Ab} (g : (m : Nat) → (F m).carrier) {a b : Nat} (h : a = b) :
    (abCast (F := F) h).toFun (g a) = g b := by subst h; rfl

def evAt (M : MixedComplex) (m : Nat) : GO M →+ (M.obj m).carrier :=
  Pi.evalAddMonoidHom (fun m => (M.obj m).carrier) m

def gb (M : MixedComplex) : GO M →+ GO M :=
  Pi.addMonoidHom (fun m => (toAH (M.b m)).comp (evAt M (m+1)))

def gBf (M : MixedComplex) : (m : Nat) → (GO M →+ (M.obj m).carrier)
  | 0 => 0
  | m+1 => (toAH (M.B m)).comp (evAt M m)

def gB (M : MixedComplex) : GO M →+ GO M := Pi.addMonoidHom (gBf M)

theorem gb_ap (M : MixedComplex) (x : GO M) (m : Nat) : gb M x m = (M.b m).toFun (x (m+1)) := rfl
theorem gB_ap0 (M : MixedComplex) (x : GO M) : gB M x 0 = 0 := rfl
theorem gB_apS (M : MixedComplex) (x : GO M) (m : Nat) : gB M x (m+1) = (M.B m).toFun (x m) := rfl
theorem gB_at (M : MixedComplex) (x : GO M) {m t : Nat} (h : m + 1 = t) :
    gB M x t = (abCast (F := M.obj) h).toFun ((M.B m).toFun (x m)) := by subst h; rfl

theorem gb_single (M : MixedComplex) (n : Nat) (x : (M.obj (n+1)).carrier) :
    gb M (Pi.single (n+1) x) = Pi.single n ((M.b n).toFun x) := by
  funext m; rw [gb_ap]
  by_cases h : m = n
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne h, hm_zero]

theorem gb_single0 (M : MixedComplex) (x : (M.obj 0).carrier) :
    gb M (Pi.single 0 x) = 0 := by
  funext m; rw [gb_ap, Pi.single_eq_of_ne (by omega), hm_zero]; rfl

theorem gB_single (M : MixedComplex) (n : Nat) (x : (M.obj n).carrier) :
    gB M (Pi.single n x) = Pi.single (n+1) ((M.B n).toFun x) := by
  funext m
  cases m with
  | zero => rw [gB_ap0, Pi.single_eq_of_ne (by omega)]
  | succ m =>
    rw [gB_apS]
    by_cases h : m = n
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), hm_zero]

section SDRmaps
variable {M N : MixedComplex} (sdr : ChainSDR M N)

def gp : GO M →+ GO N := Pi.addMonoidHom (fun m => (toAH (sdr.p m)).comp (evAt M m))
def gi : GO N →+ GO M := Pi.addMonoidHom (fun m => (toAH (sdr.i m)).comp (evAt N m))
def ghf : (m : Nat) → (GO M →+ (M.obj m).carrier)
  | 0 => 0
  | m+1 => (toAH (sdr.h m)).comp (evAt M m)
def gh : GO M →+ GO M := Pi.addMonoidHom (ghf sdr)

theorem gp_ap (x : GO M) (m : Nat) : gp sdr x m = (sdr.p m).toFun (x m) := rfl
theorem gi_ap (x : GO N) (m : Nat) : gi sdr x m = (sdr.i m).toFun (x m) := rfl
theorem gh_ap0 (x : GO M) : gh sdr x 0 = 0 := rfl
theorem gh_apS (x : GO M) (m : Nat) : gh sdr x (m+1) = (sdr.h m).toFun (x m) := rfl

theorem gp_single (n : Nat) (x : (M.obj n).carrier) :
    gp sdr (Pi.single n x) = Pi.single n ((sdr.p n).toFun x) := by
  funext m; rw [gp_ap]
  by_cases h : m = n
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, hm_zero]

theorem gi_single (n : Nat) (x : (N.obj n).carrier) :
    gi sdr (Pi.single n x) = Pi.single n ((sdr.i n).toFun x) := by
  funext m; rw [gi_ap]
  by_cases h : m = n
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, hm_zero]

theorem gh_single (n : Nat) (x : (M.obj n).carrier) :
    gh sdr (Pi.single n x) = Pi.single (n+1) ((sdr.h n).toFun x) := by
  funext m
  cases m with
  | zero => rw [gh_ap0, Pi.single_eq_of_ne (by omega)]
  | succ m =>
    rw [gh_apS]
    by_cases h : m = n
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), hm_zero]

end SDRmaps

section SHmaps
variable {M N : MixedComplex} (sh : SeriesMap N M)

def gsh (k : Nat) : GO N →+ GO M :=
  Pi.addMonoidHom (fun m => if hk : 2*k ≤ m then
    (toAH (abCast (F := M.obj) (Nat.sub_add_cancel hk))).comp
      ((toAH (sh k (m - 2*k))).comp (evAt N (m - 2*k))) else 0)

theorem gsh_aux (k r : Nat) (y : GO N) : ∀ (a : Nat) (ha : a = r) (hh : a + 2*k = r + 2*k),
    (abCast (F := M.obj) hh).toFun ((sh k a).toFun (y a)) = (sh k r).toFun (y r) := by
  intro a ha hh; subst ha; rfl

theorem gsh_at (k : Nat) (y : GO N) {r t : Nat} (h : r + 2*k = t) :
    gsh sh k y t = (abCast (F := M.obj) h).toFun ((sh k r).toFun (y r)) := by
  subst h
  have hk : 2*k ≤ r + 2*k := by omega
  show (if hk : 2*k ≤ r + 2*k then
    (toAH (abCast (F := M.obj) (Nat.sub_add_cancel hk))).comp
      ((toAH (sh k (r + 2*k - 2*k))).comp (evAt N (r + 2*k - 2*k))) else 0) y = _
  rw [dif_pos hk]
  exact gsh_aux sh k r y _ (by omega) _

theorem gsh_lt (k : Nat) (y : GO N) {t : Nat} (h : t < 2*k) : gsh sh k y t = 0 := by
  show (if hk : 2*k ≤ t then
    (toAH (abCast (F := M.obj) (Nat.sub_add_cancel hk))).comp
      ((toAH (sh k (t - 2*k))).comp (evAt N (t - 2*k))) else 0) y = _
  rw [dif_neg (by omega)]; rfl

theorem gsh_single (k n : Nat) (y : (N.obj n).carrier) :
    gsh sh k (Pi.single n y) = Pi.single (n + 2*k) ((sh k n).toFun y) := by
  funext t
  by_cases ht : 2*k ≤ t
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 2*k := ⟨t - 2*k, by omega⟩
    rw [gsh_at sh k _ rfl, abCast_rfl, abId_ap]
    by_cases h : r = n
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), hm_zero]
  · rw [gsh_lt sh k _ (by omega), Pi.single_eq_of_ne (by omega)]

end SHmaps

section Lifts
variable {M N : MixedComplex}

def LMM (f : GO M →+ GO M) : EndV M N := (AddMonoidHom.inl _ _).comp (f.comp (AddMonoidHom.fst _ _))
def LNN (f : GO N →+ GO N) : EndV M N := (AddMonoidHom.inr _ _).comp (f.comp (AddMonoidHom.snd _ _))
def LMN (f : GO M →+ GO N) : EndV M N := (AddMonoidHom.inr _ _).comp (f.comp (AddMonoidHom.fst _ _))
def LNM (f : GO N →+ GO M) : EndV M N := (AddMonoidHom.inl _ _).comp (f.comp (AddMonoidHom.snd _ _))

@[simp] theorem LMM_ap (f : GO M →+ GO M) (v : VV M N) : LMM f v = (f v.1, 0) := rfl
@[simp] theorem LNN_ap (f : GO N →+ GO N) (v : VV M N) : LNN f v = (0, f v.2) := rfl
@[simp] theorem LMN_ap (f : GO M →+ GO N) (v : VV M N) : LMN f v = (0, f v.1) := rfl
@[simp] theorem LNM_ap (f : GO N →+ GO M) (v : VV M N) : LNM f v = (f v.2, 0) := rfl

@[simp] theorem EndV_mul_ap (φ ψ : EndV M N) (v : VV M N) : (φ * ψ) v = φ (ψ v) := rfl
@[simp] theorem EndV_add_ap (φ ψ : EndV M N) (v : VV M N) : (φ + ψ) v = φ v + ψ v := rfl
@[simp] theorem EndV_sub_ap (φ ψ : EndV M N) (v : VV M N) : (φ - ψ) v = φ v - ψ v :=
  AddMonoidHom.sub_apply _ _ _
@[simp] theorem EndV_neg_ap (φ : EndV M N) (v : VV M N) : (-φ) v = - φ v :=
  AddMonoidHom.neg_apply _ _
@[simp] theorem EndV_one_ap (v : VV M N) : (1 : EndV M N) v = v := rfl
@[simp] theorem EndV_zero_ap (v : VV M N) : (0 : EndV M N) v = 0 := rfl

theorem EndV_ext {φ ψ : EndV M N} (h1 : ∀ v m, (φ v).1 m = (ψ v).1 m)
    (h2 : ∀ v m, (φ v).2 m = (ψ v).2 m) : φ = ψ :=
  AddMonoidHom.ext fun v => Prod.ext (funext (h1 v)) (funext (h2 v))

def ιM (n : Nat) (x : (M.obj n).carrier) : VV M N := (Pi.single n x, 0)
def ιN (n : Nat) (y : (N.obj n).carrier) : VV M N := (0, Pi.single n y)

end Lifts

section Elts
variable {M N : MixedComplex} (sdr : ChainSDR M N) (sh : SeriesMap N M)

def eb : EndV M N := LMM (gb M) + LNN (gb N)
def eBB : EndV M N := LMM (gB M) + LNN (gB N)
def ep : EndV M N := LMN (gp sdr)
def ei : EndV M N := LNM (gi sdr)
def eh : EndV M N := LMM (gh sdr)
def eM : EndV M N := LMM (AddMonoidHom.id _)
def eN : EndV M N := LNN (AddMonoidHom.id _)
def esh (k : Nat) : EndV M N := LNM (gsh sh k)

theorem eM_add_eN : (eM : EndV M N) + eN = 1 := by
  apply EndV_ext <;> intro v m <;> simp [eM, eN]
theorem eN_eN : (eN : EndV M N) * eN = eN := by
  apply EndV_ext <;> intro v m <;> simp [eN]
theorem eM_eN : (eM : EndV M N) * eN = 0 := by
  apply EndV_ext <;> intro v m <;> simp [eM, eN]
theorem eN_eM : (eN : EndV M N) * eM = 0 := by
  apply EndV_ext <;> intro v m <;> simp [eM, eN]
theorem eb_eM : (eb : EndV M N) * eM = eM * eb := by
  apply EndV_ext <;> intro v m <;> simp [eM, eb]
theorem eB_eM : (eBB : EndV M N) * eM = eM * eBB := by
  apply EndV_ext <;> intro v m <;> simp [eM, eBB]
theorem eB_eB : (eBB : EndV M N) * eBB = 0 := by
  apply EndV_ext <;> intro v m <;> simp only [eBB, EndV_mul_ap, EndV_add_ap, LMM_ap, LNN_ap,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, EndV_zero_ap, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    map_zero, add_zero, zero_add]
  · cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rw [gB_apS, gB_ap0, hm_zero]
      | succ m => rw [gB_apS, gB_apS]; exact ap_of (M.B_sq m) _
  · cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rw [gB_apS, gB_ap0, hm_zero]
      | succ m => rw [gB_apS, gB_apS]; exact ap_of (N.B_sq m) _

theorem bB_comp_ap (M : MixedComplex) (x : GO M) (m : Nat) :
    gb M (gB M x) m + gB M (gb M x) m = 0 := by
  cases m with
  | zero => rw [gb_ap, gB_apS, gB_ap0, add_zero]; exact ap_of M.bB_zero _
  | succ m => rw [gb_ap, gB_apS, gB_apS, gb_ap]; exact ap_of (M.bB_add_Bb m) _

theorem eb_eB : (eb : EndV M N) * eBB + eBB * eb = 0 := by
  apply EndV_ext <;> intro v m <;> simp only [eBB, eb, EndV_mul_ap, EndV_add_ap, LMM_ap, LNN_ap,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, EndV_zero_ap, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    map_zero, add_zero, zero_add]
  · exact bB_comp_ap M v.1 m
  · exact bB_comp_ap N v.2 m

theorem ep_eb : (ep sdr : EndV M N) * eb = eb * ep sdr := by
  apply EndV_ext <;> intro v m <;> simp only [ep, eb, EndV_mul_ap, EndV_add_ap, LMM_ap, LNN_ap, LMN_ap,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    map_zero, add_zero, zero_add]
  rw [gp_ap, gb_ap, gb_ap, gp_ap]; exact ap_of (sdr.p_b m).symm _

theorem hom_eq : (eb : EndV M N) * eh sdr + eh sdr * eb = eM - ei sdr * ep sdr := by
  apply EndV_ext <;> intro v m <;> simp only [eh, eb, eM, ei, ep, EndV_mul_ap, EndV_add_ap, EndV_sub_ap,
    LMM_ap, LNN_ap, LMN_ap, LNM_ap,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, add_zero, zero_add, sub_zero,
    AddMonoidHom.id_apply]
  · cases m with
    | zero =>
      rw [gb_ap, gh_apS, gh_ap0, add_zero, gi_ap, gp_ap]
      have := ap_of sdr.homotopy_zero (v.1 0)
      simp only [abSub_ap, abId_ap, abComp_ap] at this
      exact this.symm
    | succ m =>
      rw [gb_ap, gh_apS, gh_apS, gb_ap, gi_ap, gp_ap]
      have := ap_of (sdr.homotopy_succ m) (v.1 (m+1))
      simp only [abSub_ap, abId_ap, abComp_ap, abAdd_ap] at this
      exact this.symm

theorem ep_eh : (ep sdr : EndV M N) * eh sdr = 0 := by
  apply EndV_ext <;> intro v m <;> simp only [ep, eh, EndV_mul_ap, LMM_ap, LMN_ap, EndV_zero_ap,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
  cases m with
  | zero => rw [gp_ap, gh_ap0, hm_zero]
  | succ m => rw [gp_ap, gh_apS]; exact ap_of (sdr.p_h m) _

theorem eh_eh : (eh sdr : EndV M N) * eh sdr = 0 := by
  apply EndV_ext <;> intro v m <;> simp only [eh, EndV_mul_ap, LMM_ap, EndV_zero_ap,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rw [gh_apS, gh_ap0, hm_zero]
    | succ m => rw [gh_apS, gh_apS]; exact ap_of (sdr.h_h m) _

theorem eh_ei : (eh sdr : EndV M N) * ei sdr = 0 := by
  apply EndV_ext <;> intro v m <;> simp only [ei, eh, EndV_mul_ap, LMM_ap, LNM_ap, EndV_zero_ap,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
  cases m with
  | zero => rfl
  | succ m => rw [gh_apS, gi_ap]; exact ap_of (sdr.h_i m) _

theorem ep_ei : (ep sdr : EndV M N) * ei sdr = eN := by
  apply EndV_ext <;> intro v m <;> simp only [ei, ep, eN, EndV_mul_ap, LNN_ap, LMN_ap, LNM_ap,
    AddMonoidHom.id_apply]
  rw [gp_ap, gi_ap]; exact ap_of (sdr.p_i m) _

theorem eN_ep : (eN : EndV M N) * ep sdr = ep sdr := by
  apply EndV_ext <;> intro v m <;> simp [ep, eN]
theorem ep_eM : (ep sdr : EndV M N) * eM = ep sdr := by
  apply EndV_ext <;> intro v m <;> simp [ep, eM]
theorem ei_eN : (ei sdr : EndV M N) * eN = ei sdr := by
  apply EndV_ext <;> intro v m <;> simp [ei, eN]
theorem eh_eM : (eh sdr : EndV M N) * eM = eh sdr := by
  apply EndV_ext <;> intro v m <;> simp [eh, eM]
theorem eM_eh : (eM : EndV M N) * eh sdr = eh sdr := by
  apply EndV_ext <;> intro v m <;> simp [eh, eM]
theorem eM_esh (k : Nat) : (eM : EndV M N) * esh sh k = esh sh k := by
  apply EndV_ext <;> intro v m <;> simp [esh, eM]
theorem esh_eN (k : Nat) : (esh sh k : EndV M N) * eN = esh sh k := by
  apply EndV_ext <;> intro v m <;> simp [esh, eN]

theorem esh0 (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) : (esh sh 0 : EndV M N) = ei sdr := by
  apply EndV_ext <;> intro v m <;> simp only [esh, ei, LNM_ap]
  rw [gsh_at sh 0 v.2 (r := m) (t := m) (by omega), hsh0]; rfl

end Elts
end P3b
end OMA.S_mo_323065

namespace OMA.S_mo_323065
section P3c
variable {M N : MixedComplex}

theorem gB_zero_of (L : MixedComplex) (y : GO L) (t : Nat) (h : ∀ m, m + 1 = t → y m = 0) :
    gB L y t = 0 := by
  cases t with
  | zero => rfl
  | succ t => rw [gB_apS, h t rfl, hm_zero]

theorem shc0 (sh : SeriesMap N M) (hsh : IsMixedMorphism sh) :
    (eb : EndV M N) * esh sh 0 = esh sh 0 * eb := by
  apply EndV_ext <;> intro v m <;> simp only [esh, eb, EndV_mul_ap, EndV_add_ap, LMM_ap, LNN_ap,
    LNM_ap, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply, map_zero,
    add_zero, zero_add, Prod.fst_zero]
  rw [gb_ap, gsh_at sh 0 v.2 (r := m+1) (t := m+1) (by omega),
    gsh_at sh 0 (gb N v.2) (r := m) (t := m) (by omega), gb_ap]
  exact ap_of (hsh.1 m) _

theorem shcS (sh : SeriesMap N M) (hsh : IsMixedMorphism sh) (k : Nat) :
    (eb : EndV M N) * esh sh (k+1) + eBB * esh sh k = esh sh (k+1) * eb + esh sh k * eBB := by
  apply EndV_ext <;> intro v t <;> simp only [esh, eb, eBB, EndV_mul_ap, EndV_add_ap, LMM_ap,
    LNN_ap, LNM_ap, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply,
    map_zero, add_zero, zero_add, Prod.fst_zero]
  rcases (show t < 2*k ∨ t = 2*k ∨ t = 2*k+1 ∨ ∃ n, t = n + 2*(k+1) by
      rcases Nat.lt_or_ge t (2*k+2) with h | h
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨t - 2*(k+1), by omega⟩))) with h | h | h | ⟨n, rfl⟩
  · rw [gb_ap, gsh_lt sh (k+1) _ (by omega), hm_zero, gsh_lt sh (k+1) _ (by omega),
      gsh_lt sh k _ h, gB_zero_of M _ t (fun m hm => gsh_lt sh k _ (by omega))]
  · subst h
    rw [gb_ap, gsh_lt sh (k+1) _ (by omega), hm_zero, gsh_lt sh (k+1) _ (by omega),
      gB_zero_of M _ _ (fun m hm => gsh_lt sh k _ (by omega)),
      gsh_at sh k (gB N v.2) (r := 0) (t := 2*k) (by omega), gB_ap0, hm_zero, abCast_zero]
  · subst h
    rw [gb_ap, gsh_lt sh (k+1) (gb N v.2) (t := 2*k+1) (by omega), zero_add,
      gsh_at sh (k+1) v.2 (r := 0) (t := 2*k+1+1) (by omega), gB_apS,
      gsh_at sh k v.2 (r := 0) (t := 2*k) (by omega),
      gsh_at sh k (gB N v.2) (r := 1) (t := 2*k+1) (by omega), gB_apS]
    have := ap_of (hsh.2.1 k) (v.2 0)
    simp only [abComp_ap, abSub_ap] at this
    rw [← eq_sub_iff_add_eq]; exact this
  · rw [gb_ap, gsh_at sh (k+1) v.2 (r := n+1) (t := n + 2*(k+1) + 1) (by omega),
      gB_at M _ (m := (n+1) + 2*k) (by omega),
      gsh_at sh k v.2 (r := n+1) (t := (n+1) + 2*k) rfl, abCast_rfl, abId_ap,
      gsh_at sh (k+1) (gb N v.2) (r := n) (t := n + 2*(k+1)) rfl, abCast_rfl, abId_ap, gb_ap,
      gsh_at sh k (gB N v.2) (r := n+2) (t := n + 2*(k+1)) (by omega), gB_apS]
    have := ap_of (hsh.2.2 k n) (v.2 (n+1))
    simp only [abComp_ap, abSub_ap] at this
    rw [sub_eq_sub_iff_add_eq_add] at this
    exact this.trans (add_comm _ _)

/-! Homogeneity. -/

def Conc (z : ℤ) (v : VV M N) : Prop := ∀ m : Nat, (m : ℤ) ≠ z → v.1 m = 0 ∧ v.2 m = 0

def IsH (d : ℤ) (φ : EndV M N) : Prop := ∀ (z : ℤ) (v : VV M N), Conc z v → Conc (z + d) (φ v)

theorem Conc_zero (z : ℤ) : Conc z (0 : VV M N) := fun _ _ => ⟨rfl, rfl⟩

theorem Conc_add {z : ℤ} {v w : VV M N} (hv : Conc z v) (hw : Conc z w) : Conc z (v + w) :=
  fun m hm => by
    obtain ⟨a1, a2⟩ := hv m hm; obtain ⟨b1, b2⟩ := hw m hm
    exact ⟨by simp [a1, b1], by simp [a2, b2]⟩

theorem Conc_neg {z : ℤ} {v : VV M N} (hv : Conc z v) : Conc z (-v) :=
  fun m hm => by
    obtain ⟨a1, a2⟩ := hv m hm
    exact ⟨by simp [a1], by simp [a2]⟩

theorem IsH_mul {d d' : ℤ} {φ ψ : EndV M N} (h1 : IsH d φ) (h2 : IsH d' ψ) : IsH (d + d') (φ * ψ) := by
  intro z v hv
  have := h1 _ _ (h2 z v hv)
  rw [show z + (d + d') = z + d' + d by ring]; exact this

theorem IsH_congr {d d' : ℤ} {φ : EndV M N} (h : IsH d φ) (e : d = d') : IsH d' φ := e ▸ h

theorem IsH_add {d : ℤ} {φ ψ : EndV M N} (h1 : IsH d φ) (h2 : IsH d ψ) : IsH d (φ + ψ) :=
  fun z v hv => Conc_add (h1 z v hv) (h2 z v hv)

theorem IsH_neg {d : ℤ} {φ : EndV M N} (h1 : IsH d φ) : IsH d (-φ) :=
  fun z v hv => by rw [EndV_neg_ap]; exact Conc_neg (h1 z v hv)

theorem IsH_sub {d : ℤ} {φ ψ : EndV M N} (h1 : IsH d φ) (h2 : IsH d ψ) : IsH d (φ - ψ) := by
  rw [sub_eq_add_neg]; exact IsH_add h1 (IsH_neg h2)

theorem IsH_zero (d : ℤ) : IsH d (0 : EndV M N) := fun _ _ _ => Conc_zero _

theorem IsH_one : IsH 0 (1 : EndV M N) := fun z v hv => by rw [add_zero]; exact hv

theorem IsH_sum {ι : Type} (s : Finset ι) (d : ℤ) (f : ι → EndV M N) (h : ∀ i ∈ s, IsH d (f i)) :
    IsH d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsH_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IsH_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsH_pow {d : ℤ} {φ : EndV M N} (h : IsH d φ) (t : Nat) : IsH (t * d) (φ ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact IsH_congr IsH_one (by simp)
  | succ t ih => rw [pow_succ]; exact IsH_congr (IsH_mul ih h) (by push_cast; ring)

/-- a pull-type local operator criterion -/
theorem Conc_neg_eq_zero {z : ℤ} {v : VV M N} (hv : Conc z v) (hz : z < 0) : v = 0 := by
  ext m
  · exact (hv m (by omega)).1
  · exact (hv m (by omega)).2

end P3c
end OMA.S_mo_323065

namespace OMA.S_mo_323065
section P3d
variable {M N : MixedComplex}

theorem IsH_eb : IsH (-1) (eb : EndV M N) := by
  intro z v hv m hm
  simp only [eb, EndV_add_ap, LMM_ap, LNN_ap, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero, zero_add, gb_ap]
  obtain ⟨h1, h2⟩ := hv (m+1) (by push_cast; omega)
  simp [h1, h2]

theorem IsH_eB : IsH 1 (eBB : EndV M N) := by
  intro z v hv m hm
  simp only [eBB, EndV_add_ap, LMM_ap, LNN_ap, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero, zero_add]
  cases m with
  | zero => simp [gB_ap0]
  | succ m =>
    obtain ⟨h1, h2⟩ := hv m (by push_cast at hm; omega)
    simp [gB_apS, h1, h2]

theorem IsH_ep (sdr : ChainSDR M N) : IsH 0 (ep sdr) := by
  intro z v hv m hm
  simp only [ep, LMN_ap, Pi.zero_apply, gp_ap]
  obtain ⟨h1, _⟩ := hv m (by omega)
  simp [h1]

theorem IsH_ei (sdr : ChainSDR M N) : IsH 0 (ei sdr) := by
  intro z v hv m hm
  simp only [ei, LNM_ap, Pi.zero_apply, gi_ap]
  obtain ⟨_, h2⟩ := hv m (by omega)
  simp [h2]

theorem IsH_eM : IsH 0 (eM : EndV M N) := by
  intro z v hv m hm
  simp only [eM, LMM_ap, Pi.zero_apply, AddMonoidHom.id_apply]
  simp [(hv m (by omega)).1]

theorem IsH_eN : IsH 0 (eN : EndV M N) := by
  intro z v hv m hm
  simp only [eN, LNN_ap, Pi.zero_apply, AddMonoidHom.id_apply]
  simp [(hv m (by omega)).2]

theorem IsH_eh (sdr : ChainSDR M N) : IsH 1 (eh sdr) := by
  intro z v hv m hm
  simp only [eh, LMM_ap, Pi.zero_apply]
  cases m with
  | zero => simp [gh_ap0]
  | succ m =>
    obtain ⟨h1, _⟩ := hv m (by push_cast at hm; omega)
    simp [gh_apS, h1]

theorem IsH_esh (sh : SeriesMap N M) (k : Nat) : IsH (2 * (k:ℤ)) (esh sh k) := by
  intro z v hv t ht
  simp only [esh, LNM_ap, Pi.zero_apply, and_true]
  by_cases h : 2*k ≤ t
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 2*k := ⟨t - 2*k, by omega⟩
    rw [gsh_at sh k v.2 rfl, (hv r (by push_cast at ht; omega)).2, hm_zero, abCast_zero]
  · exact gsh_lt sh k _ (by omega)

/-! Geometric series in a noncommutative power series ring. -/

noncomputable def geoS {R : Type} [Ring R] (Y : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun k => ∑ t ∈ Finset.range (k+1), PowerSeries.coeff k (Y^t))

theorem coeff0_mul {R : Type} [Ring R] (φ ψ : PowerSeries R) :
    PowerSeries.coeff 0 (φ * ψ) = PowerSeries.coeff 0 φ * PowerSeries.coeff 0 ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

theorem coeff_pow_lt {R : Type} [Ring R] (Y : PowerSeries R) (hY : PowerSeries.coeff 0 Y = 0) :
    ∀ t k, k < t → PowerSeries.coeff k (Y^t) = 0 := by
  intro t
  induction t with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    rw [pow_succ', PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases ha : p.1 = 0
    · rw [ha, hY, zero_mul]
    · rw [ih p.2 (by omega), mul_zero]

theorem coeff_mul_geo {R : Type} [Ring R] (Y : PowerSeries R) (hY : PowerSeries.coeff 0 Y = 0) (k : Nat) :
    PowerSeries.coeff k (Y * geoS Y) = ∑ t ∈ Finset.range (k+1), PowerSeries.coeff k (Y^(t+1)) := by
  rw [PowerSeries.coeff_mul]
  have e1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff p.1 Y * PowerSeries.coeff p.2 (geoS Y) =
      ∑ t ∈ Finset.range (k+1), PowerSeries.coeff p.1 Y * PowerSeries.coeff p.2 (Y^t) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [geoS, PowerSeries.coeff_mk, Finset.mul_sum]
    apply Finset.sum_subset
    · intro t ht; simp only [Finset.mem_range] at ht ⊢; omega
    · intro t ht ht'
      simp only [Finset.mem_range] at ht ht'
      rw [coeff_pow_lt Y hY t p.2 (by omega), mul_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_succ', PowerSeries.coeff_mul]

theorem coeff_geo_mul {R : Type} [Ring R] (Y : PowerSeries R) (hY : PowerSeries.coeff 0 Y = 0) (k : Nat) :
    PowerSeries.coeff k (geoS Y * Y) = ∑ t ∈ Finset.range (k+1), PowerSeries.coeff k (Y^(t+1)) := by
  rw [PowerSeries.coeff_mul]
  have e1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff p.1 (geoS Y) * PowerSeries.coeff p.2 Y =
      ∑ t ∈ Finset.range (k+1), PowerSeries.coeff p.1 (Y^t) * PowerSeries.coeff p.2 Y := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [geoS, PowerSeries.coeff_mk, Finset.sum_mul]
    apply Finset.sum_subset
    · intro t ht; simp only [Finset.mem_range] at ht ⊢; omega
    · intro t ht ht'
      simp only [Finset.mem_range] at ht ht'
      rw [coeff_pow_lt Y hY t p.1 (by omega), zero_mul]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_succ, PowerSeries.coeff_mul]

theorem geo_spec {R : Type} [Ring R] (Y : PowerSeries R) (hY : PowerSeries.coeff 0 Y = 0) :
    (1 - Y) * geoS Y = 1 ∧ geoS Y * (1 - Y) = 1 := by
  constructor
  · ext k
    rw [sub_mul, one_mul, map_sub, coeff_mul_geo Y hY, geoS, PowerSeries.coeff_mk,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun t => PowerSeries.coeff k (Y^t)),
      coeff_pow_lt Y hY (k+1) k (by omega), pow_zero, sub_zero]
  · ext k
    rw [mul_sub, mul_one, map_sub, coeff_geo_mul Y hY, geoS, PowerSeries.coeff_mk,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun t => PowerSeries.coeff k (Y^t)),
      coeff_pow_lt Y hY (k+1) k (by omega), pow_zero, sub_zero]

/-! Homogeneous series. -/

abbrev SV (M N : MixedComplex) : Type := PowerSeries (EndV M N)

def HSer (c : ℤ) (σ : SV M N) : Prop := ∀ k : Nat, IsH (2 * (k:ℤ) + c) (PowerSeries.coeff k σ)

theorem HSer_C {c : ℤ} {φ : EndV M N} (h : IsH c φ) : HSer c (PowerSeries.C φ : SV M N) := by
  intro k
  rw [PowerSeries.coeff_C]
  split_ifs with hk
  · subst hk; exact IsH_congr h (by simp)
  · exact IsH_zero _

theorem HSer_X : HSer (-2) (PowerSeries.X : SV M N) := by
  intro k
  rw [PowerSeries.coeff_X]
  split_ifs with hk
  · subst hk; exact IsH_congr IsH_one (by simp)
  · exact IsH_zero _

theorem HSer_one : HSer 0 (1 : SV M N) := by
  rw [← map_one PowerSeries.C]; exact HSer_C IsH_one

theorem HSer_add {c : ℤ} {σ τ : SV M N} (h1 : HSer c σ) (h2 : HSer c τ) : HSer c (σ + τ) := by
  intro k; rw [map_add]; exact IsH_add (h1 k) (h2 k)

theorem HSer_sub {c : ℤ} {σ τ : SV M N} (h1 : HSer c σ) (h2 : HSer c τ) : HSer c (σ - τ) := by
  intro k; rw [map_sub]; exact IsH_sub (h1 k) (h2 k)

theorem HSer_neg {c : ℤ} {σ : SV M N} (h1 : HSer c σ) : HSer c (-σ) := by
  intro k; rw [map_neg]; exact IsH_neg (h1 k)

theorem HSer_congr {c c' : ℤ} {σ : SV M N} (h : HSer c σ) (e : c = c') : HSer c' σ := e ▸ h

theorem HSer_mul {c c' : ℤ} {σ τ : SV M N} (h1 : HSer c σ) (h2 : HSer c' τ) : HSer (c + c') (σ * τ) := by
  intro k
  rw [PowerSeries.coeff_mul]
  apply IsH_sum
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  refine IsH_congr (IsH_mul (h1 p.1) (h2 p.2)) ?_
  rw [← hp]; push_cast; ring

theorem HSer_mk {c : ℤ} (f : Nat → EndV M N) (h : ∀ k : Nat, IsH (2 * (k:ℤ) + c) (f k)) :
    HSer c (PowerSeries.mk f : SV M N) := by
  intro k; rw [PowerSeries.coeff_mk]; exact h k

theorem HSer_pow {σ : SV M N} (h : HSer 0 σ) (t : Nat) : HSer 0 (σ ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact HSer_one
  | succ t ih => rw [pow_succ]; exact HSer_congr (HSer_mul ih h) (by simp)

theorem HSer_geo {Y : SV M N} (h : HSer 0 Y) : HSer 0 (geoS Y) := by
  intro k
  rw [geoS, PowerSeries.coeff_mk]
  exact IsH_sum _ _ _ (fun t _ => HSer_pow h t k)

end P3d
end OMA.S_mo_323065

namespace OMA.S_mo_323065
section P3e
variable {M N : MixedComplex}

open PowerSeries in
theorem Dl0 (b B : EndV M N) (σ : SV M N) :
    coeff 0 ((C b + X * C B) * σ) = b * coeff 0 σ := by
  rw [add_mul, map_add, coeff_C_mul, mul_assoc, coeff_zero_X_mul, add_zero]

open PowerSeries in
theorem DlS (b B : EndV M N) (σ : SV M N) (k : Nat) :
    coeff (k+1) ((C b + X * C B) * σ) = b * coeff (k+1) σ + B * coeff k σ := by
  rw [add_mul, map_add, coeff_C_mul, mul_assoc, coeff_succ_X_mul, coeff_C_mul]

open PowerSeries in
theorem Dr0 (b B : EndV M N) (σ : SV M N) :
    coeff 0 (σ * (C b + X * C B)) = coeff 0 σ * b := by
  rw [mul_add, map_add, coeff_mul_C, ← mul_assoc, coeff_mul_C, coeff_zero_mul_X, zero_mul, add_zero]

open PowerSeries in
theorem DrS (b B : EndV M N) (σ : SV M N) (k : Nat) :
    coeff (k+1) (σ * (C b + X * C B)) = coeff (k+1) σ * b + coeff k σ * B := by
  rw [mul_add, map_add, coeff_mul_C, ← mul_assoc, coeff_mul_C, coeff_succ_mul_X]

variable (sdr : ChainSDR M N) (sh : SeriesMap N M)

noncomputable def PA : SV M N := PowerSeries.mk (fun k => (-(eBB * eh sdr))^k)
noncomputable def Ps : SV M N := PowerSeries.mk (esh sh)
noncomputable def PQ : SV M N :=
  PowerSeries.C eM + PowerSeries.C (ep sdr) * PA sdr * Ps sh
noncomputable def PG : SV M N := geoS (1 - PQ sdr sh)
noncomputable def Paw : SV M N :=
  PowerSeries.C eN * PG sdr sh * PowerSeries.C eN * PowerSeries.C (ep sdr) * PA sdr
noncomputable def PH : SV M N :=
  (PowerSeries.C eM - Ps sh * Paw sdr sh) * (PowerSeries.C (eh sdr) * PA sdr) *
    (PowerSeries.C eM - Ps sh * Paw sdr sh)

open PowerSeries in
theorem PA1 : PA sdr * (1 + X * C (eBB : EndV M N) * C (eh sdr)) = 1 := by
  rw [mul_assoc X, ← map_mul]
  refine PowerSeries.ext (fun k => ?_)
  cases k with
  | zero => rw [mul_add, mul_one, map_add, ← mul_assoc, coeff_mul_C, coeff_zero_mul_X, zero_mul,
      add_zero, PA, coeff_mk, pow_zero, coeff_one, if_pos rfl]
  | succ k =>
    rw [mul_add, mul_one, map_add, ← mul_assoc, coeff_mul_C, coeff_succ_mul_X, PA, coeff_mk,
      coeff_mk, coeff_one, if_neg (by omega), pow_succ, ← mul_add, neg_add_cancel, mul_zero]

open PowerSeries in
theorem PA2 : (1 + X * C (eBB : EndV M N) * C (eh sdr)) * PA sdr = 1 := by
  rw [mul_assoc X, ← map_mul]
  refine PowerSeries.ext (fun k => ?_)
  cases k with
  | zero => rw [add_mul, one_mul, map_add, mul_assoc, coeff_zero_X_mul,
      add_zero, PA, coeff_mk, pow_zero, coeff_one, if_pos rfl]
  | succ k =>
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_succ_X_mul, coeff_C_mul, PA, coeff_mk,
      coeff_mk, coeff_one, if_neg (by omega), pow_succ', ← add_mul, neg_add_cancel, zero_mul]

theorem PA_c0 : PowerSeries.coeff 0 (PA sdr) = 1 := by rw [PA, PowerSeries.coeff_mk, pow_zero]
theorem PA_c1 : PowerSeries.coeff 1 (PA sdr) = -(eBB * eh sdr) := by
  rw [PA, PowerSeries.coeff_mk, pow_one]

theorem PQ_c0 (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) : PowerSeries.coeff 0 (PQ sdr sh) = 1 := by
  rw [PQ, map_add, PowerSeries.coeff_C, if_pos rfl, coeff0_mul, coeff0_mul, PowerSeries.coeff_C,
    if_pos rfl, PA_c0, Ps, PowerSeries.coeff_mk, mul_one, esh0 sdr sh hsh0, ep_ei, eM_add_eN]

theorem PG_spec (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    PQ sdr sh * PG sdr sh = 1 ∧ PG sdr sh * PQ sdr sh = 1 := by
  have h0 : PowerSeries.coeff 0 (1 - PQ sdr sh) = 0 := by
    rw [map_sub, PQ_c0 sdr sh hsh0, PowerSeries.coeff_one, if_pos rfl, sub_self]
  have := geo_spec (1 - PQ sdr sh) h0
  rw [sub_sub_cancel] at this
  exact this

theorem PG_c0 : PowerSeries.coeff 0 (PG sdr sh) = 1 := by
  rw [PG, geoS, PowerSeries.coeff_mk, Finset.sum_range_one, pow_zero, PowerSeries.coeff_one, if_pos rfl]

theorem hDs_P (hsh : IsMixedMorphism sh) :
    (PowerSeries.C eb + PowerSeries.X * PowerSeries.C eBB) * Ps sh =
      Ps sh * (PowerSeries.C eb + PowerSeries.X * PowerSeries.C eBB) := by
  refine PowerSeries.ext (fun k => ?_)
  cases k with
  | zero => rw [Dl0, Dr0, Ps, PowerSeries.coeff_mk]; exact shc0 sh hsh
  | succ k => rw [DlS, DrS, Ps, PowerSeries.coeff_mk, PowerSeries.coeff_mk]; exact shcS sh hsh k

open PowerSeries in
theorem alg_inst (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    Paw sdr sh * Ps sh = C eN ∧
    (C eb + X * C eBB) * Paw sdr sh = Paw sdr sh * (C eb + X * C eBB) ∧
    C eM - Ps sh * Paw sdr sh = (C eb + X * C eBB) * PH sdr sh + PH sdr sh * (C eb + X * C eBB) ∧
    Paw sdr sh * PH sdr sh = 0 ∧ PH sdr sh * Ps sh = 0 ∧ PH sdr sh * PH sdr sh = 0 := by
  have hcomm : ∀ φ : EndV M N, (X : SV M N) * C φ = C φ * X := fun φ => X_mul
  have key := alg_p3 (C eM) (C eN) (C eb) (X * C eBB) (C (ep sdr)) (C (ei sdr)) (C (eh sdr))
    (Ps sh) (PA sdr) (PG sdr sh)
    (by rw [← map_add, eM_add_eN, map_one])
    (by rw [← map_mul, eN_eN])
    (by rw [← map_mul, eM_eN, map_zero])
    (by rw [← map_mul, eN_eM, map_zero])
    (by rw [← map_mul, eb_eM, map_mul])
    (by rw [mul_assoc, ← map_mul, eB_eM, map_mul, ← mul_assoc, hcomm, mul_assoc])
    (by rw [mul_assoc, ← mul_assoc (C eBB), ← hcomm, mul_assoc, ← map_mul, eB_eB, map_zero,
      mul_zero, mul_zero])
    (by rw [← mul_assoc, ← hcomm, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_add,
      ← map_add, eb_eB, map_zero, mul_zero])
    (by rw [← map_mul, ep_eb, map_mul])
    (by rw [← map_mul, ← map_mul, ← map_add, hom_eq, map_sub, map_mul])
    (by rw [← map_mul, ep_eh, map_zero])
    (by rw [← map_mul, eh_eh, map_zero])
    (by rw [← map_mul, eN_ep])
    (by rw [← map_mul, ep_eM])
    (by rw [← map_mul, ei_eN])
    (by rw [← map_mul, eh_eM])
    (by rw [← map_mul, eM_eh])
    (by refine PowerSeries.ext (fun k => ?_); rw [coeff_C_mul, Ps, coeff_mk, eM_esh])
    (by refine PowerSeries.ext (fun k => ?_); rw [coeff_mul_C, Ps, coeff_mk, esh_eN])
    (hDs_P sh hsh)
    (PA1 sdr) (PA2 sdr) (PG_spec sdr sh hsh0).1 (PG_spec sdr sh hsh0).2
  exact key

theorem HSer_Paw : HSer 0 (Paw sdr sh) := by
  have hA : HSer 0 (PA sdr) := HSer_mk _ (fun k => IsH_congr (IsH_pow (IsH_neg (IsH_mul IsH_eB (IsH_eh sdr))) k)
    (by push_cast; ring))
  have hs : HSer 0 (Ps sh) := HSer_mk _ (fun k => IsH_congr (IsH_esh sh k) (by ring))
  have hP : HSer 0 (PowerSeries.C (ep sdr) : SV M N) := HSer_C (IsH_ep sdr)
  have hpA : HSer 0 (PowerSeries.C (ep sdr) * PA sdr) := HSer_congr (HSer_mul hP hA) (by simp)
  have hpAs : HSer 0 (PowerSeries.C (ep sdr) * PA sdr * Ps sh) := HSer_congr (HSer_mul hpA hs) (by simp)
  have hQ : HSer 0 (PQ sdr sh) := HSer_add (HSer_C IsH_eM) hpAs
  have hG : HSer 0 (PG sdr sh) := HSer_geo (HSer_sub HSer_one hQ)
  have hN : HSer 0 (PowerSeries.C eN : SV M N) := HSer_C IsH_eN
  have h1 : HSer 0 (PowerSeries.C eN * PG sdr sh) := HSer_congr (HSer_mul hN hG) (by simp)
  have h2 : HSer 0 (PowerSeries.C eN * PG sdr sh * PowerSeries.C eN) := HSer_congr (HSer_mul h1 hN) (by simp)
  have h3 : HSer 0 (PowerSeries.C eN * PG sdr sh * PowerSeries.C eN * PowerSeries.C (ep sdr)) :=
    HSer_congr (HSer_mul h2 hP) (by simp)
  unfold Paw
  exact HSer_congr (HSer_mul h3 hA) (by simp)

theorem HSer_PH : HSer 1 (PH sdr sh) := by
  have hA : HSer 0 (PA sdr) := HSer_mk _ (fun k => IsH_congr (IsH_pow (IsH_neg (IsH_mul IsH_eB (IsH_eh sdr))) k)
    (by push_cast; ring))
  have hs : HSer 0 (Ps sh) := HSer_mk _ (fun k => IsH_congr (IsH_esh sh k) (by ring))
  have hsa : HSer 0 (Ps sh * Paw sdr sh) := HSer_congr (HSer_mul hs (HSer_Paw sdr sh)) (by simp)
  have hE : HSer 0 (PowerSeries.C eM - Ps sh * Paw sdr sh) := HSer_sub (HSer_C IsH_eM) hsa
  have hhA : HSer 1 (PowerSeries.C (eh sdr) * PA sdr) := HSer_congr (HSer_mul (HSer_C (IsH_eh sdr)) hA) (by simp)
  have h1 : HSer 1 ((PowerSeries.C eM - Ps sh * Paw sdr sh) * (PowerSeries.C (eh sdr) * PA sdr)) :=
    HSer_congr (HSer_mul hE hhA) (by simp)
  unfold PH
  exact HSer_congr (HSer_mul h1 hE) (by simp)

theorem HSer_Ps : HSer 0 (Ps sh) := HSer_mk _ (fun k => IsH_congr (IsH_esh sh k) (by ring))

theorem Paw_side (k : Nat) : PowerSeries.coeff k (Paw sdr sh) = eN * PowerSeries.coeff k (Paw sdr sh) := by
  have : Paw sdr sh = PowerSeries.C eN * Paw sdr sh := by
    unfold Paw; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, eN_eN]
  conv_lhs => rw [this]
  rw [PowerSeries.coeff_C_mul]

theorem PH_side (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (k : Nat) :
    PowerSeries.coeff k (PH sdr sh) = eM * PowerSeries.coeff k (PH sdr sh) := by
  have hes : PowerSeries.C eM * Ps sh = Ps sh := by
    refine PowerSeries.ext (fun k => ?_); rw [PowerSeries.coeff_C_mul, Ps, PowerSeries.coeff_mk, eM_esh]
  have hMM : (PowerSeries.C eM : SV M N) * PowerSeries.C eM = PowerSeries.C eM := by
    have e : (eM : EndV M N) * eM = eM := by
      apply EndV_ext <;> intro v m <;> simp [eM]
    rw [← map_mul, e]
  have hE : PowerSeries.C eM * (PowerSeries.C eM - Ps sh * Paw sdr sh) = PowerSeries.C eM - Ps sh * Paw sdr sh := by
    rw [mul_sub, hMM, ← mul_assoc, hes]
  have : PowerSeries.C eM * PH sdr sh = PH sdr sh := by
    unfold PH; rw [← mul_assoc, ← mul_assoc, hE]
  conv_lhs => rw [← this]
  rw [PowerSeries.coeff_C_mul]

end P3e
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3f
variable {M N : MixedComplex}

theorem cast_snd (v : VV M N) {a b : Nat} (h : a = b) :
    (abCast (F := N.obj) h).toFun (v.2 a) = v.2 b := by subst h; rfl
theorem cast_fst (v : VV M N) {a b : Nat} (h : a = b) :
    (abCast (F := M.obj) h).toFun (v.1 a) = v.1 b := by subst h; rfl

theorem ιM_add (n : Nat) (x y : (M.obj n).carrier) :
    (ιM n (x + y) : VV M N) = ιM n x + ιM n y := by simp [ιM, Pi.single_add]
theorem ιM_zero (n : Nat) : (ιM n (0 : (M.obj n).carrier) : VV M N) = 0 := by simp [ιM]
theorem ιN_add (n : Nat) (x y : (N.obj n).carrier) :
    (ιN n (x + y) : VV M N) = ιN n x + ιN n y := by simp [ιN, Pi.single_add]
theorem ιN_zero (n : Nat) : (ιN n (0 : (N.obj n).carrier) : VV M N) = 0 := by simp [ιN]

theorem Conc_ιM (n : Nat) (x : (M.obj n).carrier) : Conc (n : ℤ) (ιM n x : VV M N) := by
  intro m hm
  simp only [ιM, Prod.snd_zero, Pi.zero_apply, and_true]
  exact Pi.single_eq_of_ne (by omega) _

theorem conc_eq {m : Nat} {v : VV M N} (h : Conc (m : ℤ) v) :
    v = (Pi.single m (v.1 m), Pi.single m (v.2 m)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases hj : j = m
    · subst hj; simp
    · show v.1 j = (Pi.single m (v.1 m) : GO M) j
      rw [Pi.single_eq_of_ne hj]; exact (h j (by omega)).1
  · by_cases hj : j = m
    · subst hj; simp
    · show v.2 j = (Pi.single m (v.2 m) : GO N) j
      rw [Pi.single_eq_of_ne hj]; exact (h j (by omega)).2

theorem eb_ιM_succ (n : Nat) (x : (M.obj (n+1)).carrier) :
    (eb (ιM (n+1) x : VV M N)) = ιM n ((M.b n).toFun x) := by
  simp [eb, ιM, gb_single]
theorem eb_ιM_zero (x : (M.obj 0).carrier) : (eb (ιM 0 x : VV M N)) = 0 := by
  simp [eb, ιM, gb_single0]
theorem eB_ιM (n : Nat) (x : (M.obj n).carrier) :
    (eBB (ιM n x : VV M N)) = ιM (n+1) ((M.B n).toFun x) := by
  simp [eBB, ιM, gB_single]
theorem eb_ap2 (w : VV M N) (m : Nat) : (eb w).2 m = (N.b m).toFun (w.2 (m+1)) := by
  simp [eb, gb_ap]
theorem eb_ap1 (w : VV M N) (m : Nat) : (eb w).1 m = (M.b m).toFun (w.1 (m+1)) := by
  simp [eb, gb_ap]
theorem eB_ap2 (w : VV M N) (m : Nat) : (eBB w).2 (m+1) = (N.B m).toFun (w.2 m) := by
  simp [eBB, gB_apS]
theorem eB_ap1 (w : VV M N) (m : Nat) : (eBB w).1 (m+1) = (M.B m).toFun (w.1 m) := by
  simp [eBB, gB_apS]
theorem eB_at2 (w : VV M N) {m t : Nat} (h : m + 1 = t) :
    (eBB w).2 t = (abCast (F := N.obj) h).toFun ((N.B m).toFun (w.2 m)) := by
  subst h; exact eB_ap2 w m
theorem eB_at1 (w : VV M N) {m t : Nat} (h : m + 1 = t) :
    (eBB w).1 t = (abCast (F := M.obj) h).toFun ((M.B m).toFun (w.1 m)) := by
  subst h; exact eB_ap1 w m

theorem fin_sum_coeff (σ τ : SV M N) (k : Nat) (w : VV M N) :
    ∑ j : Fin (k+1), (PowerSeries.coeff j σ * PowerSeries.coeff (k - j) τ) w =
      (PowerSeries.coeff k (σ * τ)) w := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, End_sum_ap,
    ← Fin.sum_univ_eq_sum_range (fun j => (PowerSeries.coeff j σ * PowerSeries.coeff (k - j) τ) w)]

theorem sum_snd {ι : Type} (s : Finset ι) (v : ι → VV M N) (m : Nat) :
    (∑ i ∈ s, v i).2 m = ∑ i ∈ s, (v i).2 m := by
  rw [Prod.snd_sum, Finset.sum_apply]
theorem sum_fst {ι : Type} (s : Finset ι) (v : ι → VV M N) (m : Nat) :
    (∑ i ∈ s, v i).1 m = ∑ i ∈ s, (v i).1 m := by
  rw [Prod.fst_sum, Finset.sum_apply]

variable (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem esh_ιN (k n : Nat) (y : (N.obj n).carrier) :
    esh sh k (ιN n y : VV M N) = ιM (n + 2*k) ((sh k n).toFun y) := by
  simp [esh, ιN, ιM, gsh_single]
theorem ep_ιM (n : Nat) (x : (M.obj n).carrier) :
    ep sdr (ιM n x : VV M N) = ιN n ((sdr.p n).toFun x) := by
  simp [ep, ιM, ιN, gp_single]
theorem eh_ιM (n : Nat) (x : (M.obj n).carrier) :
    eh sdr (ιM n x : VV M N) = ιM (n+1) ((sdr.h n).toFun x) := by
  simp [eh, ιM, gh_single]
theorem ei_ιN (n : Nat) (x : (N.obj n).carrier) :
    ei sdr (ιN n x : VV M N) = ιM n ((sdr.i n).toFun x) := by
  simp [ei, ιM, ιN, gi_single]

noncomputable def awS : SeriesMap M N := fun k n =>
  { toFun := fun x => ((PowerSeries.coeff k (Paw sdr sh)) (ιM n x)).2 (n + 2*k)
    map_zero := by rw [ab_zero_eq, ab_zero_eq, ιM_zero, map_zero]; rfl
    map_add := fun x y => by rw [ab_add_eq, ab_add_eq, ιM_add, map_add]; rfl }

noncomputable def HS : SeriesHomotopy M M := fun k n =>
  { toFun := fun x => ((PowerSeries.coeff k (PH sdr sh)) (ιM n x)).1 (n + 2*k + 1)
    map_zero := by rw [ab_zero_eq, ab_zero_eq, ιM_zero, map_zero]; rfl
    map_add := fun x y => by rw [ab_add_eq, ab_add_eq, ιM_add, map_add]; rfl }

theorem awS_ap (k n : Nat) (x : (M.obj n).carrier) :
    (awS sdr sh k n).toFun x = ((PowerSeries.coeff k (Paw sdr sh)) (ιM n x)).2 (n + 2*k) := rfl
theorem HS_ap (k n : Nat) (x : (M.obj n).carrier) :
    (HS sdr sh k n).toFun x = ((PowerSeries.coeff k (PH sdr sh)) (ιM n x)).1 (n + 2*k + 1) := rfl

theorem aw_ιM (k n : Nat) (x : (M.obj n).carrier) :
    (PowerSeries.coeff k (Paw sdr sh)) (ιM n x) = ιN (n + 2*k) ((awS sdr sh k n).toFun x) := by
  have hc := HSer_Paw sdr sh k (n : ℤ) (ιM n x) (Conc_ιM n x)
  rw [show (n : ℤ) + (2 * (k : ℤ) + 0) = ((n + 2*k : Nat) : ℤ) by push_cast; ring] at hc
  rw [conc_eq hc]
  have h1 : ((PowerSeries.coeff k (Paw sdr sh)) (ιM n x)).1 = 0 := by
    rw [Paw_side]; simp [eN]
  rw [h1]; simp [ιN, awS_ap]

theorem H_ιM (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (k n : Nat)
    (x : (M.obj n).carrier) :
    (PowerSeries.coeff k (PH sdr sh)) (ιM n x) = ιM (n + 2*k + 1) ((HS sdr sh k n).toFun x) := by
  have hc := HSer_PH sdr sh k (n : ℤ) (ιM n x) (Conc_ιM n x)
  rw [show (n : ℤ) + (2 * (k : ℤ) + 1) = ((n + 2*k + 1 : Nat) : ℤ) by push_cast; ring] at hc
  rw [conc_eq hc]
  have h1 : ((PowerSeries.coeff k (PH sdr sh)) (ιM n x)).2 = 0 := by
    rw [PH_side sdr sh hsh hsh0]; simp [eM]
  rw [h1]; simp [ιM, HS_ap]

end P3f
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3g
variable {M N : MixedComplex} (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem single_at1 {a b : Nat} (h : a = b) (z : (M.obj a).carrier) :
    (Pi.single a z : GO M) b = (abCast (F := M.obj) h).toFun z := by subst h; simp
theorem single_at2 {a b : Nat} (h : a = b) (z : (N.obj a).carrier) :
    (Pi.single a z : GO N) b = (abCast (F := N.obj) h).toFun z := by subst h; simp

theorem Paw_c0 : PowerSeries.coeff 0 (Paw sdr sh) = ep sdr := by
  unfold Paw
  rw [coeff0_mul, coeff0_mul, coeff0_mul, coeff0_mul, PowerSeries.coeff_C, if_pos rfl,
    PowerSeries.coeff_C, if_pos rfl, PG_c0, PA_c0, mul_one,
    mul_one, eN_eN, eN_ep]

theorem awS_zero (n : Nat) : awS sdr sh 0 n = sdr.p n := by
  apply hom_ext; intro x
  rw [awS_ap, Paw_c0, ep_ιM]; simp [ιN]

theorem awS_morph (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    IsMixedMorphism (awS sdr sh) := by
  obtain ⟨-, T2, -⟩ := alg_inst sdr sh hsh hsh0
  have c0 := congrArg (PowerSeries.coeff 0) T2
  rw [Dl0, Dr0] at c0
  have cS : ∀ k : Nat, eb * PowerSeries.coeff (k+1) (Paw sdr sh) + eBB * PowerSeries.coeff k (Paw sdr sh) =
      PowerSeries.coeff (k+1) (Paw sdr sh) * eb + PowerSeries.coeff k (Paw sdr sh) * eBB := fun k => by
    have := congrArg (PowerSeries.coeff (k+1)) T2; rwa [DlS, DrS] at this
  refine ⟨fun n => ?_, fun k => ?_, fun k n => ?_⟩
  · apply hom_ext; intro x
    have := congrArg (fun φ : EndV M N => (φ (ιM (n+1) x)).2 n) c0
    simp only [EndV_mul_ap, eb_ιM_succ, eb_ap2] at this
    exact this
  · apply hom_ext; intro x
    have := congrArg (fun φ : EndV M N => (φ (ιM 0 x)).2 (2*k+1)) (cS k)
    simp only [EndV_mul_ap, EndV_add_ap, Prod.snd_add, Pi.add_apply, eb_ιM_zero, eB_ιM, map_zero,
      Prod.snd_zero, Pi.zero_apply, zero_add, eb_ap2, eB_ap2] at this
    simp only [abComp_ap, abSub_ap, awS_ap, cast_snd]
    exact eq_sub_of_add_eq this
  · apply hom_ext; intro x
    have := congrArg (fun φ : EndV M N => (φ (ιM (n+1) x)).2 (n + 2*(k+1))) (cS k)
    simp only [EndV_mul_ap, EndV_add_ap, Prod.snd_add, Pi.add_apply, eb_ιM_succ, eB_ιM,
      eb_ap2] at this
    rw [eB_at2 _ (m := (n+1) + 2*k) (by omega)] at this
    simp only [abComp_ap, abSub_ap, awS_ap, cast_snd]
    rw [sub_eq_sub_iff_add_eq_add]
    exact this.trans (add_comm _ _)

theorem awS_comp (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    seriesComp (awS sdr sh) sh = seriesId N := by
  obtain ⟨T1, -⟩ := alg_inst sdr sh hsh hsh0
  funext k n
  apply hom_ext; intro y
  have hterm : ∀ j : Fin (k+1),
      (abComp (abCast (F := N.obj) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt))))))))
        (abComp ((awS sdr sh) j.val (n + 2 * (k - j.val))) (sh (k - j.val) n))).toFun y =
      ((PowerSeries.coeff j.val (Paw sdr sh) * PowerSeries.coeff (k - j.val) (Ps sh)) (ιN n y)).2 (n + 2*k) := by
    intro j
    rw [abComp_ap, abComp_ap, awS_ap, cast_snd, EndV_mul_ap, Ps, PowerSeries.coeff_mk, esh_ιN]
  have hsum := fin_sum_coeff (Paw sdr sh) (Ps sh) k (ιN n y)
  rw [T1] at hsum
  have e2 := congrArg (fun v : VV M N => v.2 (n + 2*k)) hsum
  simp only [sum_snd] at e2
  unfold seriesComp
  rw [abFinSum_ap, Finset.sum_congr rfl (fun j _ => hterm j), e2, PowerSeries.coeff_C]
  cases k with
  | zero => simp [eN, ιN, seriesId]
  | succ k => simp [seriesId]

end P3g
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3h
variable {M N : MixedComplex} (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem side_aH (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (k n : Nat) :
    seriesCompMapHom (awS sdr sh) (HS sdr sh) k n = abZero (M.obj n) (N.obj (n + 2 * k + 1)) := by
  apply hom_ext; intro x
  obtain ⟨-, -, -, T4, -, -⟩ := alg_inst sdr sh hsh hsh0
  have hsum := fin_sum_coeff (Paw sdr sh) (PH sdr sh) k (ιM n x)
  rw [T4, map_zero, EndV_zero_ap] at hsum
  have e2 := congrArg (fun v : VV M N => v.2 (n + 2*k + 1)) hsum
  simp only [sum_snd, Prod.snd_zero, Pi.zero_apply] at e2
  unfold seriesCompMapHom
  rw [abFinSum_ap, abZero_ap]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans e2
  dsimp only
  rw [abComp_ap, abComp_ap, awS_ap, cast_snd, EndV_mul_ap, H_ιM sdr sh hsh hsh0]

theorem side_Hs (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (k n : Nat) :
    seriesCompHomMap (HS sdr sh) sh k n = abZero (N.obj n) (M.obj (n + 2 * k + 1)) := by
  apply hom_ext; intro y
  obtain ⟨-, -, -, -, T5, -⟩ := alg_inst sdr sh hsh hsh0
  have hsum := fin_sum_coeff (PH sdr sh) (Ps sh) k (ιN n y)
  rw [T5, map_zero, EndV_zero_ap] at hsum
  have e2 := congrArg (fun v : VV M N => v.1 (n + 2*k + 1)) hsum
  simp only [sum_fst, Prod.fst_zero, Pi.zero_apply] at e2
  unfold seriesCompHomMap
  rw [abFinSum_ap, abZero_ap]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans e2
  dsimp only
  rw [abComp_ap, abComp_ap, HS_ap, cast_fst, EndV_mul_ap, Ps, PowerSeries.coeff_mk, esh_ιN]

theorem side_HH (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (k n : Nat) :
    seriesCompHomHom (HS sdr sh) (HS sdr sh) k n = abZero (M.obj n) (M.obj (n + 2 * k + 2)) := by
  apply hom_ext; intro x
  obtain ⟨-, -, -, -, -, T6⟩ := alg_inst sdr sh hsh hsh0
  have hsum := fin_sum_coeff (PH sdr sh) (PH sdr sh) k (ιM n x)
  rw [T6, map_zero, EndV_zero_ap] at hsum
  have e2 := congrArg (fun v : VV M N => v.1 (n + 2*k + 2)) hsum
  simp only [sum_fst, Prod.fst_zero, Pi.zero_apply] at e2
  unfold seriesCompHomHom
  rw [abFinSum_ap, abZero_ap]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans e2
  dsimp only
  rw [abComp_ap, abComp_ap, HS_ap, cast_fst, EndV_mul_ap, H_ιM sdr sh hsh hsh0 (k - j) n x]

theorem shaw_eval (k n : Nat)
    (x : (M.obj n).carrier) :
    (seriesComp sh (awS sdr sh) k n).toFun x = ((PowerSeries.coeff k (Ps sh * Paw sdr sh)) (ιM n x)).1 (n + 2*k) := by
  have hsum := fin_sum_coeff (Ps sh) (Paw sdr sh) k (ιM n x)
  have e2 := congrArg (fun v : VV M N => v.1 (n + 2*k)) hsum
  simp only [sum_fst] at e2
  unfold seriesComp
  rw [abFinSum_ap]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans e2
  rw [abComp_ap, abComp_ap, EndV_mul_ap, aw_ιM, Ps, PowerSeries.coeff_mk, esh_ιN]
  simp only [ιM]
  rw [single_at1 (by have := j.isLt; omega)]

theorem eM_ιM (n : Nat) (x : (M.obj n).carrier) : (eM (ιM n x : VV M N)) = ιM n x := by
  simp [eM, ιM]

end P3h
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3i
variable {M N : MixedComplex} (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem ιM_fst (n : Nat) (x : (M.obj n).carrier) : (ιM n x : VV M N).1 n = x := by simp [ιM]

theorem HS_homot (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    IsMixedHomotopy (seriesId M) (seriesComp sh (awS sdr sh)) (HS sdr sh) := by
  obtain ⟨-, -, T3, -⟩ := alg_inst sdr sh hsh hsh0
  have d0 : eM - PowerSeries.coeff 0 (Ps sh * Paw sdr sh) =
      eb * PowerSeries.coeff 0 (PH sdr sh) + PowerSeries.coeff 0 (PH sdr sh) * eb := by
    have := congrArg (PowerSeries.coeff 0) T3
    rwa [map_sub, PowerSeries.coeff_C, if_pos rfl, map_add, Dl0, Dr0] at this
  have dS : ∀ k : Nat, -PowerSeries.coeff (k+1) (Ps sh * Paw sdr sh) =
      (eb * PowerSeries.coeff (k+1) (PH sdr sh) + eBB * PowerSeries.coeff k (PH sdr sh)) +
      (PowerSeries.coeff (k+1) (PH sdr sh) * eb + PowerSeries.coeff k (PH sdr sh) * eBB) := fun k => by
    have := congrArg (PowerSeries.coeff (k+1)) T3
    rwa [map_sub, PowerSeries.coeff_C, if_neg (by omega), zero_sub, map_add, DlS, DrS] at this
  refine ⟨?_, fun n => ?_, fun k => ?_, fun k n => ?_⟩
  · apply hom_ext; intro x
    have := congrArg (fun φ : EndV M N => (φ (ιM 0 x)).1 0) d0
    simp only [EndV_sub_ap, EndV_add_ap, EndV_mul_ap, Prod.fst_sub, Prod.fst_add, Pi.sub_apply,
      Pi.add_apply, eM_ιM, eb_ιM_zero, map_zero, Prod.fst_zero, Pi.zero_apply, add_zero, eb_ap1,
      ιM_fst] at this
    rw [abSub_ap, abComp_ap, shaw_eval]
    exact this
  · apply hom_ext; intro x
    have := congrArg (fun φ : EndV M N => (φ (ιM (n+1) x)).1 (n+1)) d0
    simp only [EndV_sub_ap, EndV_add_ap, EndV_mul_ap, Prod.fst_sub, Prod.fst_add, Pi.sub_apply,
      Pi.add_apply, eM_ιM, eb_ιM_succ, eb_ap1, ιM_fst] at this
    rw [abSub_ap, abAdd_ap, abComp_ap, abComp_ap, shaw_eval]
    exact this
  · apply hom_ext; intro x
    have eBx : ∀ w : VV M N, (eBB w).1 (2*k+2) = (M.B (2*k+1)).toFun (w.1 (2*k+1)) :=
      fun w => eB_ap1 w (2*k+1)
    have eB0 : eBB (ιM 0 x : VV M N) = ιM 1 ((M.B 0).toFun x) := eB_ιM 0 x
    have := congrArg (fun φ : EndV M N => (φ (ιM 0 x)).1 (2*k+2)) (dS k)
    simp only [EndV_neg_ap, EndV_add_ap, EndV_mul_ap, Prod.fst_neg, Prod.fst_add, Pi.neg_apply,
      Pi.add_apply, eb_ιM_zero, eB0, map_zero, Prod.fst_zero, Pi.zero_apply, zero_add, eb_ap1,
      eBx] at this
    simp only [abComp_ap, abAdd_ap, abSub_ap, shaw_eval, HS_ap, cast_fst]
    have hz : (seriesId M (k+1) 0).toFun x = 0 := rfl
    rw [hz, hm_sub, abCast_zero, cast_fst, zero_sub, this]
    abel
  · apply hom_ext; intro x
    have eB2 : eBB (ιM (n+1) x : VV M N) = ιM (n+2) ((M.B (n+1)).toFun x) := eB_ιM (n+1) x
    have := congrArg (fun φ : EndV M N => (φ (ιM (n+1) x)).1 (n + 2*k + 3)) (dS k)
    simp only [EndV_neg_ap, EndV_add_ap, EndV_mul_ap, Prod.fst_neg, Prod.fst_add, Pi.neg_apply,
      Pi.add_apply, eb_ιM_succ, eB2, eb_ap1] at this
    rw [eB_at1 _ (m := (n+1) + 2*k + 1) (by omega)] at this
    simp only [abComp_ap, abAdd_ap, abSub_ap, shaw_eval, HS_ap, cast_fst]
    have hz : (seriesId M (k+1) (n+1)).toFun x = 0 := rfl
    rw [hz, hm_sub, abCast_zero, cast_fst, zero_sub, this]
    abel

end P3i
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3j
variable {M N : MixedComplex} (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem coeff1_mul {R : Type} [Ring R] (φ ψ : PowerSeries R) :
    PowerSeries.coeff 1 (φ * ψ) = PowerSeries.coeff 0 φ * PowerSeries.coeff 1 ψ +
      PowerSeries.coeff 1 φ * PowerSeries.coeff 0 ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

theorem PG_c1 (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    PowerSeries.coeff 1 (PG sdr sh) = -(ep sdr * esh sh 1) := by
  have hQ : PowerSeries.coeff 1 (PQ sdr sh) = ep sdr * esh sh 1 := by
    rw [PQ, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add, mul_assoc,
      PowerSeries.coeff_C_mul, coeff1_mul, PA_c0, PA_c1, Ps, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, one_mul, esh0 sdr sh hsh0,
      show -(eBB * eh sdr) * ei sdr = (0 : EndV M N) by
        have h := neg_mul (eBB * eh sdr) (ei sdr)
        rw [mul_assoc, eh_ei, mul_zero, neg_zero] at h; exact h, add_zero]
  rw [PG, geoS, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, PowerSeries.coeff_one, if_neg (by omega), zero_add, map_sub, PowerSeries.coeff_one,
    if_neg (by omega), zero_sub, hQ]

theorem eN_ιN (n : Nat) (y : (N.obj n).carrier) : (eN (ιN n y : VV M N)) = ιN n y := by
  simp [eN, ιN]

theorem Paw_c1_ap (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (n : Nat) (x : (M.obj n).carrier) :
    ((PowerSeries.coeff 1 (Paw sdr sh)) (ιM n x)).2 (n + 2) =
      -(sdr.p (n+2)).toFun ((M.B (n+1)).toFun ((sdr.h n).toFun x)) -
        (sdr.p (n+2)).toFun ((sh 1 n).toFun ((sdr.p n).toFun x)) := by
  unfold Paw
  rw [coeff1_mul]
  simp only [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PG_c0, PA_c0, PA_c1, PG_c1 sdr sh hsh0]
  simp only [EndV_add_ap, EndV_mul_ap, EndV_neg_ap, EndV_one_ap, eh_ιM, eB_ιM, ep_ιM, esh_ιN, eN_ιN,
    map_neg]
  simp [ιN, sub_eq_add_neg]

theorem awS_one (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) (n : Nat) :
    awS sdr sh 1 n =
      abSub
        (abNeg (abComp (sdr.p (n + 2))
          (abComp (M.B (n + 1))
            (abComp (sdr.h n) (abSub (abId (M.obj n)) (abComp (sdr.i n) (sdr.p n)))))))
        (abComp (sdr.p (n + 2)) (abComp (sh 1 n) (sdr.p n))) := by
  apply hom_ext; intro x
  rw [awS_ap, Paw_c1_ap sdr sh hsh0]
  have hi : (sdr.h n).toFun ((sdr.i n).toFun ((sdr.p n).toFun x)) = 0 := ap_of (sdr.h_i n) _
  simp only [abSub_ap, abNeg_ap, abComp_ap, abId_ap, hm_sub, hi, sub_zero]

theorem esh_strict (hs : ∀ k n : Nat, sh (k + 1) n = abZero (N.obj n) (M.obj (n + 2 * (k + 1))))
    (k : Nat) : (esh sh (k+1) : EndV M N) = 0 := by
  apply EndV_ext <;> intro v t <;> simp only [esh, LNM_ap, EndV_zero_ap, Prod.fst_zero,
    Prod.snd_zero, Pi.zero_apply]
  by_cases h : 2*(k+1) ≤ t
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 2*(k+1) := ⟨t - 2*(k+1), by omega⟩
    rw [gsh_at sh (k+1) v.2 rfl, hs, abZero_ap, abCast_zero]
  · exact gsh_lt sh (k+1) _ (by omega)

theorem powc_ιM (k n : Nat) (x : (M.obj n).carrier) :
    (((-(eBB * eh sdr)) ^ k : EndV M N)) (ιM n x : VV M N) =
      ιM (n + 2*k) ((abSign k (bplBhIter sdr k n)).toFun x) := by
  induction k with
  | zero => simp [abSign_ap, bplBhIter]
  | succ k ih =>
    rw [pow_succ', EndV_mul_ap, ih, EndV_neg_ap, EndV_mul_ap, eh_ιM, eB_ιM]
    change -(ιM (n + 2*(k+1)) _) = ιM (n + 2*(k+1)) _
    simp only [abSign_ap, bplBhIter, abComp_ap, hm_zsmul, pow_succ, mul_neg_one, neg_smul]
    simp [ιM]
    exact (Pi.single_neg _ _).symm

theorem awS_strict (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n)
    (hs : ∀ k n : Nat, sh (k + 1) n = abZero (N.obj n) (M.obj (n + 2 * (k + 1)))) :
    awS sdr sh = bplRetract sdr := by
  have hPs : Ps sh = PowerSeries.C (ei sdr : EndV M N) := by
    refine PowerSeries.ext (fun k => ?_)
    rw [Ps, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    cases k with
    | zero => rw [if_pos rfl, esh0 sdr sh hsh0]
    | succ k => rw [if_neg (by omega), esh_strict sh hs k]
  have hAi : PA sdr * PowerSeries.C (ei sdr : EndV M N) = PowerSeries.C (ei sdr) := by
    refine PowerSeries.ext (fun k => ?_)
    rw [PowerSeries.coeff_mul_C, PA, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    cases k with
    | zero => rw [pow_zero, one_mul, if_pos rfl]
    | succ k => rw [if_neg (by omega), pow_succ, mul_assoc,
        show -(eBB * eh sdr) * ei sdr = (0 : EndV M N) by
          have h := neg_mul (eBB * eh sdr) (ei sdr)
          rw [mul_assoc, eh_ei, mul_zero, neg_zero] at h; exact h, mul_zero]
  have hQ : PQ sdr sh = 1 := by
    rw [PQ, hPs, mul_assoc, hAi, ← map_mul, ep_ei, ← map_add, eM_add_eN, map_one]
  have hG : PG sdr sh = 1 := by
    have := (PG_spec sdr sh hsh0).2
    rwa [hQ, mul_one] at this
  have hAw : Paw sdr sh = PowerSeries.C (ep sdr) * PA sdr := by
    rw [Paw, hG, mul_one, ← map_mul, eN_eN, ← map_mul, eN_ep]
  funext k n
  apply hom_ext; intro x
  rw [awS_ap, hAw, PowerSeries.coeff_C_mul, PA, PowerSeries.coeff_mk, EndV_mul_ap, powc_ιM, ep_ιM]
  simp [ιN, bplRetract, abSign_ap]

end P3j
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3k
variable {M N : MixedComplex}

noncomputable def act (σ : SV M N) (w : Nat → VV M N) (K : Nat) : VV M N :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, PowerSeries.coeff p.1 σ (w p.2)

theorem act_mul (σ τ : SV M N) (w : Nat → VV M N) : act (σ * τ) w = act σ (act τ w) := by
  funext K
  simp only [act, PowerSeries.coeff_mul, End_sum_ap, EndV_mul_ap, map_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) <;> aesop (add simp [add_assoc])

theorem act_add (σ τ : SV M N) (w : Nat → VV M N) : act (σ + τ) w = act σ w + act τ w := by
  funext K
  simp only [act, map_add, EndV_add_ap, Finset.sum_add_distrib, Pi.add_apply]

theorem act_sub (σ τ : SV M N) (w : Nat → VV M N) : act (σ - τ) w = act σ w - act τ w := by
  funext K
  simp only [act, map_sub, EndV_sub_ap, Finset.sum_sub_distrib, Pi.sub_apply]

theorem act_C (φ : EndV M N) (w : Nat → VV M N) (K : Nat) :
    act (PowerSeries.C φ) w K = φ (w K) := by
  unfold act
  rw [Finset.sum_eq_single (0, K)]
  · rw [PowerSeries.coeff_C, if_pos rfl]
  · intro p hp hne
    rw [PowerSeries.coeff_C, if_neg]
    · rfl
    · intro h0; apply hne; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; ext <;> simp_all
  · intro h; exfalso; exact h (by simp)

theorem act_XC (φ : EndV M N) (w : Nat → VV M N) (K : Nat) :
    act (PowerSeries.X * PowerSeries.C φ) w (K+1) = φ (w K) := by
  unfold act
  rw [Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_zero_X_mul, EndV_zero_ap, zero_add]
  simp only [PowerSeries.coeff_succ_X_mul]
  exact act_C φ w K

theorem act_XC0 (φ : EndV M N) (w : Nat → VV M N) :
    act (PowerSeries.X * PowerSeries.C φ) w 0 = 0 := by
  unfold act
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul, EndV_zero_ap]

end P3k
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3l
variable {M N : MixedComplex}

def wM (n : Nat) (x : NegCyclicChain M n) (c : Nat) : VV M N := ιM (n + 2*c) (x c)
def wN (n : Nat) (y : NegCyclicChain N n) (c : Nat) : VV M N := ιN (n + 2*c) (y c)

theorem ιM_congr {a b : Nat} (h : a = b) (z : (M.obj a).carrier) :
    (ιM a z : VV M N) = ιM b ((abCast (F := M.obj) h).toFun z) := by subst h; rfl
theorem ιN_congr {a b : Nat} (h : a = b) (z : (N.obj a).carrier) :
    (ιN a z : VV M N) = ιN b ((abCast (F := N.obj) h).toFun z) := by subst h; rfl

def ιMh (m : Nat) : (M.obj m).carrier →+ VV M N where
  toFun := ιM m
  map_zero' := ιM_zero m
  map_add' := ιM_add m
def ιNh (m : Nat) : (N.obj m).carrier →+ VV M N where
  toFun := ιN m
  map_zero' := ιN_zero m
  map_add' := ιN_add m

theorem ιM_sum (m : Nat) {ι : Type} (s : Finset ι) (g : ι → (M.obj m).carrier) :
    (ιM m (∑ i ∈ s, g i) : VV M N) = ∑ i ∈ s, ιM m (g i) := map_sum (ιMh m) g s
theorem ιN_sum (m : Nat) {ι : Type} (s : Finset ι) (g : ι → (N.obj m).carrier) :
    (ιN m (∑ i ∈ s, g i) : VV M N) = ∑ i ∈ s, ιN m (g i) := map_sum (ιNh m) g s

theorem ad_fin {V : Type} [AddCommMonoid V] (K : Nat) (f : Nat × Nat → V) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, f p = ∑ j : Fin (K+1), f (j.val, K - j.val) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range (fun j => f (j, K - j)) (K+1)).symm

theorem wM_inj {n : Nat} {x x' : NegCyclicChain M n} (h : (wM n x : Nat → VV M N) = wM n x') :
    x = x' := by
  funext K
  have := congrArg (fun w => (w K).1 (n + 2*K)) h
  simpa [wM, ιM] using this
theorem wN_inj {n : Nat} {y y' : NegCyclicChain N n} (h : (wN n y : Nat → VV M N) = wN n y') :
    y = y' := by
  funext K
  have := congrArg (fun w => (w K).2 (n + 2*K)) h
  simpa [wN, ιN] using this

theorem eb_ιN_succ (n : Nat) (x : (N.obj (n+1)).carrier) :
    (eb (ιN (n+1) x : VV M N)) = ιN n ((N.b n).toFun x) := by
  simp [eb, ιN, gb_single]
theorem eB_ιN (n : Nat) (x : (N.obj n).carrier) :
    (eBB (ιN n x : VV M N)) = ιN (n+1) ((N.B n).toFun x) := by
  simp [eBB, ιN, gB_single]

theorem act_D (b B : EndV M N) (w : Nat → VV M N) (K : Nat) :
    act (PowerSeries.C b + PowerSeries.X * PowerSeries.C B) w K =
      b (w K) + (match K with | 0 => 0 | K' + 1 => B (w K')) := by
  rw [act_add]
  cases K with
  | zero => rw [Pi.add_apply, act_C, act_XC0]
  | succ K => rw [Pi.add_apply, act_C, act_XC]

theorem act_D_wM (n : Nat) (x : NegCyclicChain M (n+1)) :
    act (PowerSeries.C eb + PowerSeries.X * PowerSeries.C eBB) (wM (N := N) (n+1) x) =
      wM n (negCyclicDiff M n x) := by
  funext K
  rw [act_D]
  cases K with
  | zero =>
    show eb (ιM (n+1) (x 0)) + 0 = ιM n ((M.b n).toFun (x 0))
    rw [eb_ιM_succ, add_zero]
  | succ K =>
    simp only [wM]
    rw [ιM_congr (show (n+1) + 2*(K+1) = n + 2*(K+1) + 1 by omega), eb_ιM_succ, eB_ιM,
      ιM_congr (show (n+1) + 2*K + 1 = n + 2*(K+1) by omega), ← ιM_add]
    rfl

theorem act_D_wN (n : Nat) (y : NegCyclicChain N (n+1)) :
    act (PowerSeries.C eb + PowerSeries.X * PowerSeries.C eBB) (wN (M := M) (n+1) y) =
      wN n (negCyclicDiff N n y) := by
  funext K
  rw [act_D]
  cases K with
  | zero =>
    show eb (ιN (n+1) (y 0)) + 0 = ιN n ((N.b n).toFun (y 0))
    rw [eb_ιN_succ, add_zero]
  | succ K =>
    simp only [wN]
    rw [ιN_congr (show (n+1) + 2*(K+1) = n + 2*(K+1) + 1 by omega), eb_ιN_succ, eB_ιN,
      ιN_congr (show (n+1) + 2*K + 1 = n + 2*(K+1) by omega), ← ιN_add]
    rfl

variable (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem act_Paw (n : Nat) (x : NegCyclicChain M n) :
    act (Paw sdr sh) (wM n x) = wN n (negCyclicMap (awS sdr sh) n x) := by
  funext K
  rw [act, ad_fin, wN, negCyclicMap, abElemFinSum_eq, ιN_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [wM, aw_ιM, ιN_congr (show n + 2*(K - j.val) + 2*j.val = n + 2*K by have := j.isLt; omega)]

theorem act_Ps (n : Nat) (y : NegCyclicChain N n) :
    act (Ps sh) (wN n y) = wM n (negCyclicMap sh n y) := by
  funext K
  rw [act, ad_fin, wM, negCyclicMap, abElemFinSum_eq, ιM_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [wN, Ps, PowerSeries.coeff_mk, esh_ιN,
    ιM_congr (show n + 2*(K - j.val) + 2*j.val = n + 2*K by have := j.isLt; omega)]

theorem act_PH (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n)
    (n : Nat) (x : NegCyclicChain M n) :
    act (PH sdr sh) (wM n x) = wM (n+1) (negCyclicHomotopyMap (HS sdr sh) n x) := by
  funext K
  rw [act, ad_fin, wM, negCyclicHomotopyMap, abElemFinSum_eq, ιM_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [wM, H_ιM sdr sh hsh hsh0,
    ιM_congr (show n + 2*(K - j.val) + 2*j.val + 1 = (n + 1) + 2*K by have := j.isLt; omega)]

end P3l
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P3m
variable {M N : MixedComplex} (sdr : ChainSDR M N) (sh : SeriesMap N M)

theorem wM_add (n : Nat) (a b : NegCyclicChain M n) :
    (wM n (fun k => a k + b k) : Nat → VV M N) = wM n a + wM n b := by
  funext K; simp only [wM, Pi.add_apply, ιM_add]
theorem wM_sub (n : Nat) (a b : NegCyclicChain M n) :
    (wM n (fun k => a k - b k) : Nat → VV M N) = wM n a - wM n b := by
  funext K; simp [wM, ιM, Pi.single_sub]

theorem cc1 (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n)
    (n : Nat) (x : NegCyclicChain M (n + 1)) :
    negCyclicDiff N n (negCyclicMap (awS sdr sh) (n + 1) x) =
      negCyclicMap (awS sdr sh) n (negCyclicDiff M n x) := by
  obtain ⟨-, T2, -⟩ := alg_inst sdr sh hsh hsh0
  apply wN_inj (M := M)
  rw [← act_D_wN, ← act_Paw, ← act_mul, T2, act_mul, act_D_wM, act_Paw]

theorem cc2 (hsh : IsMixedMorphism sh)
    (n : Nat) (y : NegCyclicChain N (n + 1)) :
    negCyclicDiff M n (negCyclicMap sh (n + 1) y) = negCyclicMap sh n (negCyclicDiff N n y) := by
  apply wM_inj (N := N)
  rw [← act_D_wM, ← act_Ps, ← act_mul, hDs_P sh hsh, act_mul, act_D_wN, act_Ps]

theorem cc3 (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n)
    (n : Nat) (y : NegCyclicChain N n) :
    negCyclicMap (awS sdr sh) n (negCyclicMap sh n y) = y := by
  obtain ⟨T1, -⟩ := alg_inst sdr sh hsh hsh0
  apply wN_inj (M := M)
  rw [← act_Paw, ← act_Ps, ← act_mul, T1]
  funext K
  rw [act_C, wN, eN_ιN]

theorem cc4 (hsh : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n)
    (n : Nat) (x : NegCyclicChain M (n + 1)) (k : Nat) :
    (M.obj ((n + 1) + 2 * k)).add (x k)
      ((M.obj ((n + 1) + 2 * k)).neg
        (negCyclicMap sh (n + 1) (negCyclicMap (awS sdr sh) (n + 1) x) k)) =
    (M.obj ((n + 1) + 2 * k)).add
      (negCyclicDiff M (n + 1) (negCyclicHomotopyMap (HS sdr sh) (n + 1) x) k)
      (negCyclicHomotopyMap (HS sdr sh) n (negCyclicDiff M n x) k) := by
  obtain ⟨-, -, T3, -⟩ := alg_inst sdr sh hsh hsh0
  have key : (fun k => x k - negCyclicMap sh (n + 1) (negCyclicMap (awS sdr sh) (n + 1) x) k) =
      (fun k => negCyclicDiff M (n + 1) (negCyclicHomotopyMap (HS sdr sh) (n + 1) x) k +
        negCyclicHomotopyMap (HS sdr sh) n (negCyclicDiff M n x) k) := by
    apply wM_inj (N := N)
    rw [wM_sub, wM_add, ← act_Ps, ← act_Paw, ← act_mul, ← act_D_wM, ← act_PH sdr sh hsh hsh0,
      ← act_PH sdr sh hsh hsh0, ← act_D_wM, ← act_mul, ← act_mul, ← act_add, ← T3, act_sub]
    congr 1
    funext K
    rw [act_C, wM, eM_ιM]
  have := congrArg (fun f => f k) key
  simp only at this
  rw [ab_add_eq, ab_add_eq, ab_neg_eq, ← sub_eq_add_neg]
  exact this

end P3m
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P2a
variable (X : CyclicAb)

abbrev GX : Type := (m : Nat) → (X.obj m).carrier

theorem Dh_out (n i : Nat) (h : n + 2 ≤ i) (x : (X.obj (n+1)).carrier) : Dh X n i x = 0 := by
  simp [Dh, show ¬ i < n + 2 by omega]

def Dgf (i : Nat) : (m : Nat) → (GX X →+ (X.obj m).carrier) :=
  fun m => (Dh X m i).comp (Pi.evalAddMonoidHom (fun m => (X.obj m).carrier) (m+1))

def Dg (i : Nat) : AddMonoid.End (GX X) := Pi.addMonoidHom (Dgf X i)

theorem Dg_ap (i : Nat) (v : GX X) (m : Nat) : Dg X i v m = Dh X m i (v (m+1)) := rfl

theorem Dg_single (i m : Nat) (y : (X.obj (m+1)).carrier) :
    Dg X i (Pi.single (m+1) y) = Pi.single m (Dh X m i y) := by
  funext t; rw [Dg_ap]
  by_cases h : t = m
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne h, map_zero]

theorem Dg_comm (i j : Nat) (hij : i < j) : Dg X i * Dg X j = Dg X (j-1) * Dg X i := by
  ext v m
  show Dh X m i (Dh X (m+1) j (v (m+1+1))) = Dh X m (j-1) (Dh X (m+1) i (v (m+1+1)))
  by_cases hj : j < m + 3
  · exact dd X m i j hij hj _
  · rw [Dh_out X (m+1) j (by omega), map_zero, Dh_out X m (j-1) (by omega)]

def BFg (p : Nat) : Nat → AddMonoid.End (GX X)
  | 0 => 1
  | k+1 => BFg p k * Dg X (p+k+1)

theorem bf_read (p k : Nat) (z : (X.obj (p+k)).carrier) :
    (backFace X p k).toFun z = (BFg X p k (Pi.single (p+k) z)) p := by
  induction k with
  | zero => simp [backFace, BFg]
  | succ k ih =>
    show (backFace X p k).toFun ((X.d (p+k) ⟨p+k+1, Nat.lt_succ_self _⟩).toFun z) = _
    rw [ih, ← Dh_of X (p+k) (p+k+1) (by omega), ← Dg_single]
    rfl

theorem ff_read (q k : Nat) (z : (X.obj (q+k)).carrier) :
    (frontFace X q k).toFun z = ((Dg X 0 ^ k) (Pi.single (q+k) z)) q := by
  induction k with
  | zero => simp [frontFace]
  | succ k ih =>
    show (frontFace X q k).toFun ((X.d (q+k) ⟨0, Nat.zero_lt_succ _⟩).toFun z) = _
    rw [ih, ← Dh_of X (q+k) 0 (by omega), ← Dg_single, pow_succ]
    rfl

theorem BF_X1 (p k i : Nat) (hi : i ≤ p) : Dg X i * BFg X (p+1) k = BFg X p k * Dg X i := by
  induction k with
  | zero => simp [BFg]
  | succ k ih =>
    show Dg X i * (BFg X (p+1) k * Dg X (p+1+k+1)) = BFg X p k * Dg X (p+k+1) * Dg X i
    rw [← mul_assoc, ih, mul_assoc, mul_assoc, Dg_comm X i (p+1+k+1) (by omega)]
    congr 3; omega

theorem BF_X2 (p k i : Nat) (h1 : p + 1 ≤ i) (h2 : i ≤ p + k + 1) :
    BFg X p k * Dg X i = BFg X p (k+1) := by
  induction k generalizing i with
  | zero => have : i = p + 1 := by omega
            subst this; simp [BFg]
  | succ k ih =>
    by_cases hi : i = p + (k+1) + 1
    · subst hi; rfl
    · show BFg X p k * Dg X (p+k+1) * Dg X i = BFg X p (k+1) * Dg X (p+(k+1)+1)
      have hc := Dg_comm X i (p+k+2) (by omega)
      rw [show p + k + 2 - 1 = p + k + 1 by omega] at hc
      rw [mul_assoc, ← hc, ← mul_assoc, ih i h1 (by omega)]
      congr 2

theorem BF_X3 (p k : Nat) : Dg X (p+1) * BFg X (p+1) k = BFg X p (k+1) := by
  induction k with
  | zero => simp [BFg]
  | succ k ih =>
    show Dg X (p+1) * (BFg X (p+1) k * Dg X (p+1+k+1)) = BFg X p (k+1) * Dg X (p+(k+1)+1)
    rw [← mul_assoc, ih]; congr 2; omega

theorem FF_Y1 (p i : Nat) (hi : i ≤ p) : Dg X 0 ^ p * Dg X i = Dg X 0 ^ (p+1) := by
  induction p generalizing i with
  | zero => have : i = 0 := by omega
            subst this; simp
  | succ p ih =>
    by_cases h0 : i = 0
    · subst h0; rw [← pow_succ]
    · rw [pow_succ, mul_assoc, Dg_comm X 0 i (by omega), ← mul_assoc, ih (i-1) (by omega),
        ← pow_succ]

theorem FF_Y2 (p i : Nat) (hi : p ≤ i) : Dg X 0 ^ p * Dg X i = Dg X (i-p) * Dg X 0 ^ p := by
  induction p generalizing i with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, mul_assoc, Dg_comm X 0 i (by omega), ← mul_assoc, ih (i-1) (by omega),
      mul_assoc, ← pow_succ, show i - 1 - p = i - (p+1) by omega]

end P2a
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P2b

def tmulL {A B : Ab} (b : B.carrier) : A.carrier →+ (AbTensor A B).carrier where
  toFun a := abTmul a b
  map_zero' := Quot.sound (TensorRel.zero_left b)
  map_add' a a' := Quot.sound (TensorRel.add_left a a' b)
def tmulR {A B : Ab} (a : A.carrier) : B.carrier →+ (AbTensor A B).carrier where
  toFun b := abTmul a b
  map_zero' := Quot.sound (TensorRel.zero_right a)
  map_add' b b' := Quot.sound (TensorRel.add_right a b b')

theorem tmul_sum_left {A B : Ab} (s : Finset Nat) (f : Nat → A.carrier) (b : B.carrier) :
    abTmul (∑ i ∈ s, f i) b = ∑ i ∈ s, abTmul (f i) b := map_sum (tmulL b) f s
theorem tmul_sum_right {A B : Ab} (s : Finset Nat) (a : A.carrier) (f : Nat → B.carrier) :
    abTmul a (∑ i ∈ s, f i) = ∑ i ∈ s, abTmul a (f i) := map_sum (tmulR a) f s
theorem tmul_zsmul_left {A B : Ab} (c : ℤ) (a : A.carrier) (b : B.carrier) :
    abTmul (c • a) b = c • abTmul a b := map_zsmul (tmulL b) c a
theorem tmul_zsmul_right {A B : Ab} (c : ℤ) (a : A.carrier) (b : B.carrier) :
    abTmul a (c • b) = c • abTmul a b := map_zsmul (tmulR a) c b

theorem bX_sum (X : CyclicAb) (m : Nat) (z : (X.obj (m+1)).carrier) :
    (cyclicBdry X m).toFun z = ∑ i ∈ Finset.range (m+2), ((-1:ℤ)^i) • Dh X m i z := by
  rw [bdry_eq]; unfold bb; rw [AddMonoidHom.finsetSum_apply]; rfl

def dT (X Y : CyclicAb) (n : Nat) (x : (X.obj n).carrier) (y : (Y.obj n).carrier) :
    (diagObj X Y n).carrier := abTmul x y

theorem diag_sum (X Y : CyclicAb) (n : Nat) (x : (X.obj (n+1)).carrier) (y : (Y.obj (n+1)).carrier) :
    (diagBdry X Y n).toFun (dT X Y (n+1) x y) =
      ∑ i ∈ Finset.range (n+2), ((-1:ℤ)^i) • dT X Y n (Dh X n i x) (Dh Y n i y) := by
  unfold diagBdry
  refine (abFinSum_ap _ _ _).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((-1:ℤ)^i) • dT X Y n (Dh X n i x) (Dh Y n i y))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abSign_ap, Dh_of X n i i.isLt, Dh_of Y n i i.isLt]
  rfl

theorem awp_sum (X Y : CyclicAb) (n p : Nat) (hp : p < n + 1) (s : Finset Nat)
    (u : Nat → (diagObj X Y n).carrier) :
    (alexWhitney X Y n).toFun (∑ i ∈ s, u i) ⟨p, hp⟩ =
      ∑ i ∈ s, (alexWhitney X Y n).toFun (u i) ⟨p, hp⟩ :=
  hm_sum (abComp (totProj X Y n ⟨p, hp⟩) (alexWhitney X Y n)) s u

theorem awp_zsmul (X Y : CyclicAb) (n p : Nat) (hp : p < n + 1) (c : ℤ)
    (u : (diagObj X Y n).carrier) :
    (alexWhitney X Y n).toFun (c • u) ⟨p, hp⟩ = c • (alexWhitney X Y n).toFun u ⟨p, hp⟩ :=
  hm_zsmul (abComp (totProj X Y n ⟨p, hp⟩) (alexWhitney X Y n)) c u

theorem single_cast {F : Nat → Ab} {a b : Nat} (h : a = b) (z : (F a).carrier) :
    (Pi.single b ((abCast (F := F) h).toFun z) : (m : Nat) → (F m).carrier) = Pi.single a z := by
  subst h; rfl

theorem aw_ap (X Y : CyclicAb) (n q : Nat) (hq : q < n + 1) (x : (X.obj n).carrier)
    (y : (Y.obj n).carrier) :
    (alexWhitney X Y n).toFun (dT X Y n x y) ⟨q, hq⟩ =
      abTmul ((BFg X q (n - q) (Pi.single n x)) q) (((Dg Y 0 ^ q) (Pi.single n y)) (n - q)) := by
  show abTmul ((backFace X q (n - q)).toFun
      ((abCast (F := X.obj) (show n = q + (n - q) by omega)).toFun x))
    ((frontFace Y (n - q) q).toFun ((abCast (F := Y.obj) (show n = (n - q) + q by omega)).toFun y)) = _
  rw [bf_read, ff_read, single_cast, single_cast]

theorem aw_chain (X Y : CyclicAb) (n : Nat) :
    abComp (totBdry X Y n) (alexWhitney X Y (n + 1)) =
      abComp (alexWhitney X Y n) (diagBdry X Y n) := by
  apply tensor_hom_ext; intro x y
  apply tot_ext; intro ⟨p, hp⟩
  show (totBdry X Y n).toFun ((alexWhitney X Y (n + 1)).toFun (dT X Y (n+1) x y)) ⟨p, hp⟩ =
    (alexWhitney X Y n).toFun ((diagBdry X Y n).toFun (dT X Y (n+1) x y)) ⟨p, hp⟩
  rw [totBdry_apV, diag_sum, awp_sum]
  simp only [awp_zsmul]
  rw [aw_ap, aw_ap, tmap_tmul, tmap_tmul, abId_ap, abComp_ap, cast_pi, cast_pi, bX_sum, bX_sum,
    tmul_sum_left, tmul_sum_right, Finset.smul_sum]
  simp only [aw_ap, tmul_zsmul_left, tmul_zsmul_right, ← Dg_single, ← Dg_ap, ← End_mul_ap]
  rw [show n + 1 - (p+1) = n - p by omega, show n + 1 - p = n - p + 1 by omega,
    Finset.sum_range_succ _ (p+1), Finset.sum_range_succ' _ (n - p + 1),
    show n + 2 = (p+1) + (n - p + 1) by omega, Finset.sum_range_add _ (p+1) (n - p + 1)]
  have h1 : ∀ i ∈ Finset.range (p+1),
      ((-1:ℤ) ^ i) • abTmul ((Dg X i * BFg X (p + 1) (n - p)) (Pi.single (n + 1) x) p)
        ((Dg Y 0 ^ (p + 1)) (Pi.single (n + 1) y) (n - p)) =
      ((-1:ℤ) ^ i) • abTmul ((BFg X p (n - p) * Dg X i) (Pi.single (n + 1) x) p)
        ((Dg Y 0 ^ p * Dg Y i) (Pi.single (n + 1) y) (n - p)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [BF_X1 X p (n - p) i (by omega), FF_Y1 Y p i (by omega)]
  have h2 : ∀ j ∈ Finset.range (n - p + 1),
      ((-1:ℤ) ^ p) • ((-1:ℤ) ^ (j+1)) • abTmul ((BFg X p (n - p + 1)) (Pi.single (n + 1) x) p)
        ((Dg Y (j+1) * Dg Y 0 ^ p) (Pi.single (n + 1) y) (n - p)) =
      ((-1:ℤ) ^ (p + 1 + j)) • abTmul ((BFg X p (n - p) * Dg X (p + 1 + j)) (Pi.single (n + 1) x) p)
        ((Dg Y 0 ^ p * Dg Y (p + 1 + j)) (Pi.single (n + 1) y) (n - p)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [BF_X2 X p (n - p) (p + 1 + j) (by omega) (by omega), FF_Y2 Y p (p + 1 + j) (by omega),
      show p + 1 + j - p = j + 1 by omega, smul_smul, ← pow_add, show p + (j + 1) = p + 1 + j by omega]
  have h3 : ((-1:ℤ) ^ (p + 1)) • abTmul ((Dg X (p + 1) * BFg X (p + 1) (n - p)) (Pi.single (n + 1) x) p)
        ((Dg Y 0 ^ (p + 1)) (Pi.single (n + 1) y) (n - p)) +
      ((-1:ℤ) ^ p) • ((-1:ℤ) ^ 0) • abTmul ((BFg X p (n - p + 1)) (Pi.single (n + 1) x) p)
        ((Dg Y 0 * Dg Y 0 ^ p) (Pi.single (n + 1) y) (n - p)) = 0 := by
    rw [BF_X3, ← pow_succ', pow_zero, one_smul, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, add_add_add_comm, h3, add_zero]

end P2b
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P2c

def abOf (G : Type) [AddCommGroup G] : Ab where
  carrier := G
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel

theorem abIter_id (A : Ab) (k : Nat) : abIter (abId A) k = abId A := by
  induction k with
  | zero => rfl
  | succ k ih => show abComp (abId A) (abIter (abId A) k) = abId A; rw [ih]; rfl

def cstZ : CyclicAb where
  obj _ := abOf ℤ
  d _ _ := abId _
  s _ _ := abId _
  t _ := abId _
  d_d := by intros; rfl
  s_s := by intros; rfl
  d_s_lt := by
    intro n i j hij
    cases n with
    | zero => exfalso; have := j.isLt; omega
    | succ m => rfl
  d_s_eq := by intros; rfl
  d_s_succ := by intros; rfl
  d_s_gt := by
    intro n i j hij
    cases n with
    | zero => exfalso; have := i.isLt; omega
    | succ m => rfl
  t_pow := fun n => abIter_id _ (n+1)
  d_zero_t := by intros; rfl
  d_succ_t := by intros; rfl
  s_zero_t := by intros; rfl
  s_succ_t := by intros; rfl

abbrev YT (n : Nat) : Type := (Fin (n+1) → Bool) →₀ ℤ

noncomputable def ymap {a b : Nat} (φ : Fin (b+1) → Fin (a+1)) : AbHom (abOf (YT a)) (abOf (YT b)) where
  toFun := Finsupp.mapDomain (fun x => x ∘ φ)
  map_zero := Finsupp.mapDomain_zero
  map_add := fun _ _ => Finsupp.mapDomain_add

theorem ymap_ap {a b : Nat} (φ : Fin (b+1) → Fin (a+1)) (v : YT a) :
    (ymap φ).toFun v = Finsupp.mapDomain (fun x => x ∘ φ) v := rfl

theorem ycomp {a b c : Nat} (ψ : Fin (b+1) → Fin (a+1)) (φ : Fin (c+1) → Fin (b+1)) :
    abComp (ymap φ) (ymap ψ) = ymap (ψ ∘ φ) := by
  apply hom_ext; intro v
  show Finsupp.mapDomain (fun x => x ∘ φ) (Finsupp.mapDomain (fun x => x ∘ ψ) v) =
    Finsupp.mapDomain (fun x => x ∘ (ψ ∘ φ)) v
  exact (Finsupp.mapDomain_comp (v := (v : YT a))).symm

theorem yid (a : Nat) : ymap (id : Fin (a+1) → Fin (a+1)) = abId (abOf (YT a)) := by
  apply hom_ext; intro v
  show Finsupp.mapDomain (fun x => x ∘ id) v = v
  exact Finsupp.mapDomain_id

theorem ymap_eq {a b : Nat} {φ φ' : Fin (b+1) → Fin (a+1)} (h : ∀ k, (φ k).val = (φ' k).val) :
    ymap φ = ymap φ' := by
  rw [show φ = φ' from funext fun k => Fin.ext (h k)]

def fI (n i : Nat) : Fin (n+1) → Fin (n+2) :=
  fun k => ⟨if k.val < i then k.val else k.val + 1, by split_ifs <;> first | omega | contradiction⟩
def sI (n : Nat) (i : Fin (n+1)) : Fin (n+2) → Fin (n+1) :=
  fun k => ⟨if k.val ≤ i.val then k.val else k.val - 1, by have := i.isLt; have := k.isLt; split_ifs <;> first | omega | contradiction⟩
def rI (n : Nat) : Fin (n+1) → Fin (n+1) :=
  fun k => ⟨if k.val = 0 then n else k.val - 1, by have := k.isLt; split_ifs <;> first | omega | contradiction⟩

theorem rI_iter (n j : Nat) (hj : j ≤ n + 1) (k : Fin (n+1)) :
    ((rI n)^[j] k).val = if j ≤ k.val then k.val - j else k.val + n + 1 - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', rI]
    simp only
    rw [ih (by omega)]
    have := k.isLt
    split_ifs <;> first | omega | contradiction

theorem yiter {a : Nat} (φ : Fin (a+1) → Fin (a+1)) (k : Nat) :
    abIter (ymap φ) k = ymap (φ^[k]) := by
  induction k with
  | zero => exact (yid a).symm
  | succ k ih =>
    show abComp (ymap φ) (abIter (ymap φ) k) = _
    rw [ih, ycomp, Function.iterate_succ]

noncomputable def cBar : CyclicAb where
  obj n := abOf (YT n)
  d n i := ymap (fI n i.val)
  s n i := ymap (sI n i)
  t n := ymap (rI n)
  d_d := by
    intro n i j hij
    rw [ycomp, ycomp]; apply ymap_eq; intro k
    simp only [Function.comp_apply, fI]
    split_ifs <;> first | omega | contradiction
  s_s := by
    intro n i j hij
    rw [ycomp, ycomp]; apply ymap_eq; intro k
    simp only [Function.comp_apply, sI]
    have := k.isLt
    split_ifs <;> first | omega | contradiction
  d_s_lt := by
    intro n i j hij
    cases n with
    | zero => exfalso; have := j.isLt; omega
    | succ m =>
      show abComp (ymap (fI (m+1) i.val)) (ymap (sI (m+1) j)) = abComp (ymap (sI m _)) (ymap (fI m _))
      rw [ycomp, ycomp]; apply ymap_eq; intro k
      simp only [Function.comp_apply, fI, sI]
      have := k.isLt
      split_ifs <;> first | omega | contradiction
  d_s_eq := by
    intro n j
    show abComp (ymap (fI n j.val)) (ymap (sI n j)) = abId _
    rw [ycomp, ← yid]; apply ymap_eq; intro k
    simp only [Function.comp_apply, fI, sI, id]
    split_ifs <;> first | omega | contradiction
  d_s_succ := by
    intro n j
    show abComp (ymap (fI n (j.val + 1))) (ymap (sI n j)) = abId _
    rw [ycomp, ← yid]; apply ymap_eq; intro k
    simp only [Function.comp_apply, fI, sI, id]
    split_ifs <;> first | omega | contradiction
  d_s_gt := by
    intro n i j hij
    cases n with
    | zero => exfalso; have := i.isLt; omega
    | succ m =>
      show abComp (ymap (fI (m+1) i.val)) (ymap (sI (m+1) j)) = abComp (ymap (sI m _)) (ymap (fI m _))
      rw [ycomp, ycomp]; apply ymap_eq; intro k
      simp only [Function.comp_apply, fI, sI]
      have := k.isLt
      split_ifs <;> first | omega | contradiction
  t_pow := by
    intro n
    show abIter (ymap (rI n)) (n+1) = abId _
    rw [yiter, ← yid]; apply ymap_eq; intro k
    rw [rI_iter n (n+1) le_rfl k]
    have := k.isLt
    simp only [id]
    split_ifs <;> first | omega | contradiction
  d_zero_t := by
    intro n
    show abComp (ymap (fI n 0)) (ymap (rI (n+1))) = ymap (fI n (n+1))
    rw [ycomp]; apply ymap_eq; intro k
    simp only [Function.comp_apply, fI, rI]
    have := k.isLt
    split_ifs <;> first | omega | contradiction
  d_succ_t := by
    intro n i
    have := i.isLt
    show abComp (ymap (fI n (i.val+1))) (ymap (rI (n+1))) = abComp (ymap (rI n)) (ymap (fI n i.val))
    rw [ycomp, ycomp]; apply ymap_eq; intro k
    simp only [Function.comp_apply, fI, rI]
    have := k.isLt
    split_ifs <;> first | omega | contradiction
  s_zero_t := by
    intro n
    show abComp (ymap (sI n ⟨0, _⟩)) (ymap (rI n)) =
      abComp (ymap (rI (n+1))) (abComp (ymap (rI (n+1))) (ymap (sI n ⟨n, _⟩)))
    rw [ycomp, ycomp, ycomp]; apply ymap_eq; intro k
    simp only [Function.comp_apply, sI, rI]
    have := k.isLt
    split_ifs <;> first | omega | contradiction
  s_succ_t := by
    intro n i
    have := i.isLt
    show abComp (ymap (sI n ⟨i.val+1, _⟩)) (ymap (rI n)) = abComp (ymap (rI (n+1))) (ymap (sI n ⟨i.val, _⟩))
    rw [ycomp, ycomp]; apply ymap_eq; intro k
    simp only [Function.comp_apply, sI, rI]
    have := k.isLt
    split_ifs <;> first | omega | contradiction

end P2c
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P2d

theorem tmul_sum_right' {A B : Ab} {ι : Type} (s : Finset ι) (a : A.carrier) (f : ι → B.carrier) :
    abTmul a (∑ i ∈ s, f i) = ∑ i ∈ s, abTmul a (f i) := map_sum (tmulR a) f s
theorem tmul_sub_right {A B : Ab} (a : A.carrier) (b b' : B.carrier) :
    abTmul a (b - b') = abTmul a b - abTmul a b' := map_sub (tmulR a) b b'

def cz (n : Nat) (a : ℤ) : (cstZ.obj n).carrier := a

theorem dT_sum (X Y : CyclicAb) (n : Nat) {ι : Type} (s : Finset ι) (a : (X.obj n).carrier)
    (f : ι → (Y.obj n).carrier) :
    dT X Y n a (∑ i ∈ s, f i) = ∑ i ∈ s, dT X Y n a (f i) := map_sum (tmulR a) f s
theorem dT_sub (X Y : CyclicAb) (n : Nat) (a : (X.obj n).carrier) (b b' : (Y.obj n).carrier) :
    dT X Y n a (b - b') = dT X Y n a b - dT X Y n a b' := map_sub (tmulR a) b b'
theorem dT_zsmul (X Y : CyclicAb) (n : Nat) (a : (X.obj n).carrier) (c : ℤ) (b : (Y.obj n).carrier) :
    dT X Y n a (c • b) = c • dT X Y n a b := map_zsmul (tmulR a) c b

theorem dT_iter (Y : CyclicAb) (n : Nat) (a : ℤ) (v : (Y.obj n).carrier) (j : Nat) :
    (abIter (abSign n (diagT cstZ Y n)) j).toFun (dT cstZ Y n (cz n a) v) =
      dT cstZ Y n (cz n a) ((abIter (cyclicSignedT Y n) j).toFun v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (abSign n (diagT cstZ Y n)).toFun ((abIter (abSign n (diagT cstZ Y n)) j).toFun (dT cstZ Y n (cz n a) v)) =
      dT cstZ Y n (cz n a) ((cyclicSignedT Y n).toFun ((abIter (cyclicSignedT Y n) j).toFun v))
    rw [ih, abSign_ap, cyclicSignedT, abSign_ap, dT_zsmul]
    rfl

theorem diagConnes_cst (Y : CyclicAb) (n : Nat) (a : ℤ) (v : (Y.obj n).carrier) :
    (diagConnes cstZ Y n).toFun (dT cstZ Y n (cz n a) v) =
      dT cstZ Y (n+1) (cz (n+1) a) ((cyclicConnes Y n).toFun v) := by
  unfold diagConnes cyclicConnes cyclicExtraS cyclicNorm
  simp only [abComp_ap, abSub_ap, abId_ap, abFinSum_ap, dT_iter]
  rw [← dT_sum]
  show dT cstZ Y (n+1) (cz (n+1) a) _ - (abSign (n+1) (diagT cstZ Y (n+1))).toFun (dT cstZ Y (n+1) (cz (n+1) a) _) = _
  rw [abSign_ap, show cyclicSignedT Y (n+1) = abSign (n+1) (Y.t (n+1)) from rfl, abSign_ap,
    dT_sub, dT_zsmul]
  rfl

theorem t0_id (Y : CyclicAb) (u : (Y.obj 0).carrier) : (Y.t 0).toFun u = u :=
  ap_of (Y.t_pow 0) u

theorem Dh_t (Y : CyclicAb) (n : Nat) (u : (Y.obj (n+1)).carrier) :
    Dh Y n 0 ((Y.t (n+1)).toFun u) = Dh Y n (n+1) u := by
  rw [Dh_of Y n 0 (by omega), Dh_of Y n (n+1) (by omega), ← abComp_ap, Y.d_zero_t]

theorem Dh_t' (Y : CyclicAb) (n i : Nat) (hi : i < n + 1) (u : (Y.obj (n+1)).carrier) :
    Dh Y n (i+1) ((Y.t (n+1)).toFun u) = (Y.t n).toFun (Dh Y n i u) := by
  rw [Dh_of Y n (i+1) (by omega), Dh_of Y n i (by omega), ← abComp_ap, ← abComp_ap,
    Y.d_succ_t n ⟨i, hi⟩]

theorem d0d0B1 (Y : CyclicAb) (y : (Y.obj 1).carrier) :
    Dh Y 0 0 (Dh Y 1 0 ((cyclicConnes Y 1).toFun y)) = (2:ℤ) • (Dh Y 0 0 y - Dh Y 0 1 y) := by
  rw [connes_eq]
  have hN : Nh Y 1 y = y - (Y.t 1).toFun y := by
    rw [Nh, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    show y + Th Y 1 y = _
    rw [Th_ap, pow_one, neg_one_smul, sub_eq_add_neg]
  have hT : ∀ u, Th Y 2 u = (Y.t 2).toFun u := fun u => by simp [Th_ap]
  rw [hN]
  set w := y - (Y.t 1).toFun y
  rw [End_sub_ap, End_one_ap, hT, map_sub, map_sub, S_d0, Dh_t, Sx_ap,
    Dh_t' Y 1 1 (by omega), Dh_of Y 1 1 (by omega), ← abComp_ap (Y.d 1 ⟨1, _⟩),
    show (⟨1, by omega⟩ : Fin 3) = ⟨(⟨1, by omega⟩ : Fin 2).val, by omega⟩ from rfl, Y.d_s_eq 1 ⟨1, by omega⟩,
    abId_ap, Dh_t]
  simp only [w, map_sub, Dh_t, Dh_t' Y 0 0 (by omega), t0_id]
  rw [two_smul]; abel

end P2d
end OMA.S_mo_323065
namespace OMA.S_mo_323065
section P2e

def y0 : Fin 2 → Bool := fun k => decide (k.val = 1)
def ptB : Fin 1 → Bool := fun _ => true

def yc (n : Nat) (v : YT n) : (cBar.obj n).carrier := v

noncomputable def zEx : (diagObj cstZ cBar 1).carrier :=
  dT cstZ cBar 1 (cz 1 1) (yc 1 (Finsupp.single y0 (1:ℤ)))

def phiF (a : (cstZ.obj 2).carrier) (w : (cBar.obj 0).carrier) : (abOf ℤ).carrier :=
  (show ℤ from a) * (show YT 0 from w) ptB

noncomputable def phiB : AbHom (AbTensor (cstZ.obj 2) (cBar.obj 0)) (abOf ℤ) :=
  abTensorLift (C := abOf ℤ) phiF
    (fun b => zero_mul ((show YT 0 from b) ptB))
    (fun a => mul_zero (show ℤ from a))
    (fun a1 a2 b => add_mul (show ℤ from a1) (show ℤ from a2) ((show YT 0 from b) ptB))
    (fun a b1 b2 => mul_add (show ℤ from a) ((show YT 0 from b1) ptB) ((show YT 0 from b2) ptB))

theorem cst_B1 (a : (cstZ.obj 1).carrier) : (cyclicConnes cstZ 1).toFun a = 0 := by
  rw [connes_eq]
  have : Nh cstZ 1 a = 0 := by
    rw [Nh, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    show a + Th cstZ 1 a = 0
    rw [Th_ap, pow_one, neg_one_smul]
    exact add_neg_cancel a
  rw [this, map_zero, map_zero]

def evB : AbHom (cBar.obj 0) (abOf ℤ) where
  toFun w := (show YT 0 from w) ptB
  map_zero := rfl
  map_add := fun _ _ => rfl

theorem phi_tmul (a : (cstZ.obj 2).carrier) (w : (cBar.obj 0).carrier) :
    phiB.toFun (abTmul a w) = phiF a w := rfl

theorem ev0 : evB.toFun (Dh cBar 0 0 (yc 1 (Finsupp.single y0 1))) = (1:ℤ) := by
  rw [Dh_of cBar 0 0 (by omega)]
  show (Finsupp.mapDomain (fun x => x ∘ fI 0 0) (Finsupp.single y0 (1:ℤ))) ptB = (1:ℤ)
  rw [Finsupp.mapDomain_single, show y0 ∘ fI 0 0 = ptB from funext (fun k => by fin_cases k; rfl),
    Finsupp.single_eq_same]

theorem ev1 : evB.toFun (Dh cBar 0 1 (yc 1 (Finsupp.single y0 1))) = (0:ℤ) := by
  rw [Dh_of cBar 0 1 (by omega)]
  show (Finsupp.mapDomain (fun x => x ∘ fI 0 1) (Finsupp.single y0 (1:ℤ))) ptB = (0:ℤ)
  rw [Finsupp.mapDomain_single, Finsupp.single_apply, if_neg]
  intro h
  have := congrFun h 0
  revert this
  decide

theorem part2b : ∃ (X Y : CyclicAb) (z : (diagObj X Y 1).carrier),
      (alexWhitney X Y 2).toFun ((diagConnes X Y 1).toFun z) ≠
        (totConnes X Y 1).toFun ((alexWhitney X Y 1).toFun z) := by
  refine ⟨cstZ, cBar, zEx, fun h => ?_⟩
  have h2 := congrArg (fun v => phiB.toFun (v ⟨2, by omega⟩)) h
  change phiB.toFun ((alexWhitney cstZ cBar 2).toFun ((diagConnes cstZ cBar 1).toFun zEx) ⟨2, by omega⟩) =
    phiB.toFun ((totConnes cstZ cBar 1).toFun ((alexWhitney cstZ cBar 1).toFun zEx) ⟨2, by omega⟩) at h2
  rw [zEx, diagConnes_cst, aw_ap, totConnes_apS cstZ cBar 1 1 _ (by omega), dif_neg (by omega),
    add_zero, aw_ap, tmap_tmul, abComp_ap, cst_B1, abCast_zero] at h2
  rw [phi_tmul, phi_tmul] at h2
  have e1 : (BFg cstZ 2 (2 - 2)) (Pi.single 2 (cz (1 + 1) 1)) 2 = (1 : ℤ) := rfl
  have e2 : (Dg cBar 0 ^ 2) (Pi.single 2 ((cyclicConnes cBar 1).toFun (yc 1 (Finsupp.single y0 1)))) (2 - 2) =
      Dh cBar 0 0 (Dh cBar 1 0 ((cyclicConnes cBar 1).toFun (yc 1 (Finsupp.single y0 1)))) := by
    rw [pow_two, End_mul_ap]
    erw [Dg_single cBar 0 1, Dg_single cBar 0 0]
    rfl
  have e3 : ∀ w, phiF 0 w = 0 := fun w => zero_mul ((show YT 0 from w) ptB)
  have e4 : ∀ w, phiF (cz 2 1) w = evB.toFun w := fun w => one_mul ((show YT 0 from w) ptB)
  rw [e3, e1, e2] at h2
  change phiF (cz 2 1) _ = 0 at h2
  rw [e4, d0d0B1, hm_zsmul, hm_sub, ev0, ev1] at h2
  have h3 : (2:ℤ) • ((1:ℤ) - 0) = 0 := h2
  norm_num at h3

end P2e
end OMA.S_mo_323065

theorem OMA.solution : type_of% @OMA.S_mo_323065.main := by
  refine ⟨OMA.S_mo_323065.part1.1, OMA.S_mo_323065.part1.2, OMA.S_mo_323065.aw_chain,
    OMA.S_mo_323065.part2b, ?_⟩
  intro M N sdr sh hsh hsh0
  exact ⟨OMA.S_mo_323065.awS sdr sh, OMA.S_mo_323065.HS sdr sh,
    OMA.S_mo_323065.awS_morph sdr sh hsh hsh0, OMA.S_mo_323065.awS_zero sdr sh,
    OMA.S_mo_323065.awS_comp sdr sh hsh hsh0, OMA.S_mo_323065.HS_homot sdr sh hsh hsh0,
    OMA.S_mo_323065.side_aH sdr sh hsh hsh0, OMA.S_mo_323065.side_Hs sdr sh hsh hsh0,
    OMA.S_mo_323065.side_HH sdr sh hsh hsh0, OMA.S_mo_323065.awS_one sdr sh hsh0,
    OMA.S_mo_323065.awS_strict sdr sh hsh hsh0, OMA.S_mo_323065.cc1 sdr sh hsh hsh0,
    OMA.S_mo_323065.cc2 sh hsh, OMA.S_mo_323065.cc3 sdr sh hsh hsh0,
    OMA.S_mo_323065.cc4 sdr sh hsh hsh0⟩

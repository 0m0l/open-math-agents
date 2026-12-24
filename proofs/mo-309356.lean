import OMAStatements.S_mo_309356
import Mathlib

open OMA.S_mo_309356
namespace Aux309
variable {K : Type}

class Fits (F : FieldData K) [Field K] : Prop where
  z : F.zero = 0
  o : F.one = 1
  m : F.mul = (· * ·)
  a : F.add = (· + ·)
  n : F.neg = Neg.neg

open Fits Finset
variable (F : FieldData K) [Field K] [Fits F] {d : ℕ}

lemma ks {n : ℕ} (f : Fin n → K) : kSum F f = ∑ i, f i := by
  suffices ∀ k (h : k ≤ n), kSumAux F k n h f =
      ∑ i : Fin k, f (Fin.castLE h i) from this n le_rfl
  intro k h
  induction k with
  | zero => simp [kSumAux, z]
  | succ k ih =>
    rw [kSumAux, a, ih, Fin.sum_univ_castSucc]
    rfl

lemma az (n : ℕ) : algZero F n = 0 := by ext; simp [algZero, z]
lemma aa (x y : Fin d → K) : algAdd F x y = x + y := by ext; simp [algAdd, a]
lemma sm (c : K) (x : Fin d → K) : algSmul F c x = c • x := by ext; simp [algSmul, m]
lemma am (A : FinAlg F d) (x y : Fin d → K) (k : Fin d) :
    algMul F A x y k = ∑ i, ∑ j, x i * y j * A.sc i j k := by simp [algMul, ks, m]

variable {F} (A : FinAlg F d)
lemma addL (x y t : Fin d → K) :
    algMul F A (x + y) t = algMul F A x t + algMul F A y t := by
  ext; simp [am, add_mul, sum_add_distrib]
lemma scaleL (c : K) (x y : Fin d → K) :
    algMul F A (c • x) y = c • algMul F A x y := by
  ext; simp [am, mul_sum, mul_assoc]
lemma basisMul (i j : Fin d) :
    algMul F A (stdVec F i) (stdVec F j) = A.sc i j := by
  ext; simp [am, stdVec, o, z, ite_mul]

lemma assoc (h : ∀ i j k l, (∑ r, A.sc i j r * A.sc r k l) =
    ∑ r, A.sc j k r * A.sc i r l) (x y t : Fin d → K) :
    algMul F A (algMul F A x y) t = algMul F A x (algMul F A y t) := by
  ext l
  simp only [am, sum_mul, mul_sum]
  conv_lhs =>
    arg 2; ext r
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_comm (f := fun r j => ∑ k, x i * (y j * t k * A.sc j k r) * A.sc i r l)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  convert congrArg (fun c => x i * y j * t k * c) (h i j k l) using 1 <;>
    simp only [mul_sum] <;> apply sum_congr rfl <;> intros <;> ring

lemma singleSum {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (hu : ∀ i j, P i → P j → i = j) :
    (∑ i, if P i then (1 : K) else 0) = by
      classical exact if ∃ i, P i then 1 else 0 := by
  classical
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [hi]
    · exact fun j _ hj => if_neg (fun h => hj (hu j i h hi))
    · simp
  next h => simp [show ∀ i, ¬ P i from not_exists.mp h]

lemma table (P : Fin d → Fin d → Fin d → Prop) (U : Fin d → Prop)
    [∀ i j, DecidablePred (P i j)] [DecidablePred U]
    (sc : ∀ i j k, A.sc i j k = if P i j k then 1 else 0)
    (un : ∀ i, A.one i = if U i then 1 else 0)
    (uniq : ∀ i j k l, P i j k → P i j l → k = l)
    (ha : ∀ i j k l, (∃ r, P i j r ∧ P r k l) ↔ ∃ r, P j k r ∧ P i r l)
    (hl : ∀ j, ∃ i, ∀ b k, U b ∧ P b j k ↔ b = i ∧ j = k)
    (hr : ∀ i, ∃ j, ∀ b k, U b ∧ P i b k ↔ b = j ∧ i = k) :
    IsAssocUnital F A := by
  classical
  refine ⟨assoc A ?_, ?_, ?_⟩
  · intro i j k l
    simp only [sc, ite_mul, one_mul, zero_mul, ← ite_and]
    rw [singleSum _ (fun r s h g => uniq i j r s h.1 g.1),
      singleSum _ (fun r s h g => uniq j k r s h.1 g.1)]
    by_cases h : ∃ r, P i j r ∧ P r k l
    · simp [h, (ha i j k l).mp h]
    · simp [h, mt (ha i j k l).mpr h]
  · intro x
    ext k
    rw [am, sum_comm]
    suffices ∀ j, (∑ i, A.one i * x j * A.sc i j k) = if j = k then x j else 0 by
      simp [this]
    intro j
    obtain ⟨i, hi⟩ := hl j
    simp [un, sc, ite_mul, mul_ite, ← ite_and, show ∀ p q, p ∧ U q ↔ U q ∧ p from fun _ _ => and_comm, hi]
    simp [ite_and]
  · intro x
    ext k
    rw [am]
    suffices ∀ i, (∑ j, x i * A.one j * A.sc i j k) = if i = k then x i else 0 by
      simp [this]
    intro i
    obtain ⟨j, hj⟩ := hr i
    simp [un, sc, mul_ite, ← ite_and, show ∀ p q, p ∧ U q ↔ U q ∧ p from fun _ _ => and_comm, hj]
    simp [ite_and]

lemma idem (hu : IsAssocUnital F A) (hl : IsLocalAlg F A)
    (e : Fin d → K) (he : IsIdempotent F A e) : e = algZero F d ∨ e = A.one := by
  obtain ⟨_, R, hn, h⟩ := hl
  change algMul F A e e = e at he
  by_cases u : IsUnitElem F A e
  · obtain ⟨b, hb, _⟩ := u
    right
    simpa only [hu.1, hb, hu.2.2] using congrArg (fun x => algMul F A x b) he
  have v : IsUnitElem F A (A.one + (-1 : K) • e) := by
    by_contra hv
    have hh := R.add_mem _ _ ((h _).mpr hv) ((h _).mpr u)
    simp [aa, hn] at hh
  obtain ⟨b, _, hb⟩ := v
  left
  rw [← hu.2.1 e, ← hb, hu.1, addL, scaleL, hu.2.1, he]
  ext
  simp [am, az]

lemma matMem (R : TwoSidedIdeal F A) {p q r : ℕ}
    (M : Fin p → Fin q → Fin d → K) (N : Fin q → Fin r → Fin d → K)
    (i : Fin p) (j : Fin r) (h : ∀ l, R.mem (algMul F A (M i l) (N l j))) :
    R.mem (algMatMul F A M N i j) := by
  suffices ∀ s : Finset (Fin q), R.mem (∑ l ∈ s, algMul F A (M i l) (N l j)) by
    convert this univ using 1
    ext; simp [algMatMul, ks, Finset.sum_apply]
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [az] using R.zero_mem
  | @insert l s hls ih => simpa [aa, hls] using R.add_mem _ _ (h l) ih

lemma concentration (R : TwoSidedIdeal F A) (hn : ¬ R.mem A.one)
    (C : FreeComplex F A) (hm : IsMinimalComplex F A R C) (hx : HasNoPosSelfExt F A C)
    (i j : ℕ) (hi : C.rank i > 0) (hj : C.rank j > 0) : i = j := by
  classical
  let S := (range (C.hi + 1)).filter fun t => C.rank t > 0
  have mem : ∀ t, C.rank t > 0 → t ∈ S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (by by_contra! h; have := C.bounded_hi t h; omega), ht⟩
  have ne : S.Nonempty := ⟨i, mem i hi⟩
  let l := S.min' ne
  let u := S.max' ne
  have bounds : ∀ t, C.rank t > 0 → l ≤ t ∧ t ≤ u :=
    fun t h => ⟨min'_le _ _ (mem t h), le_max' _ _ (mem t h)⟩
  have ll := (mem_filter.mp (S.min'_mem ne)).2
  have uu := (mem_filter.mp (S.max'_mem ne)).2
  change C.rank l > 0 at ll
  change C.rank u > 0 at uu
  have := bounds i hi
  have := bounds j hj
  by_contra hij
  let k := u - l
  have hk : k > 0 := by omega
  let f : ChainMapShift F A C k := {
    map := fun _ _ _ => A.one
    comm := by
      intro t
      funext r c
      have := bounds _ (Nat.zero_lt_of_lt r.isLt)
      have := bounds _ (Nat.zero_lt_of_lt c.isLt)
      omega }
  obtain ⟨h, h0, hs⟩ := hx k hk f
  apply hn
  let r : Fin (C.rank (k + l)) := ⟨0, by rwa [show k + l = u by omega]⟩
  let c : Fin (C.rank l) := ⟨0, ll⟩
  change R.mem (f.map l r c)
  clear_value r c
  generalize l = t at r c ⊢
  cases t with
  | zero =>
    rw [h0]
    exact matMem A R _ _ _ _ fun b => R.left_mul_mem _ _ (hm _ b c)
  | succ t =>
    rw [hs]
    apply R.add_mem
    · apply matMem
      intro b
      apply R.right_mul_mem
      unfold shiftDiff
      split
      · exact hm _ r b
      · convert R.smul_mem (-1 : K) _ (hm (k+t) r b) using 1
        ext; simp [algMatNeg, algSmul, m, n]
    · exact matMem A R _ _ _ _ fun b => R.left_mul_mem _ _ (hm _ b c)

variable (F)
lemma trunc (n : ℕ) (hn : n ≥ 1) :
    IsAssocUnital F (truncPolyAlg F n hn) ∧ IsLocalAlg F (truncPolyAlg F n hn) := by
  let T := truncPolyAlg F n hn
  let b : Fin n := ⟨0, hn⟩
  have ht : IsAssocUnital F T := by
    apply table T (fun i j k => i.val + j.val = k.val) (· = b)
    · simp [T, truncPolyAlg, o, z]
    · simp [T, truncPolyAlg, stdVec, b, o, z]
    · intros; omega
    · intro i j k l
      constructor
      · rintro ⟨r,h,g⟩
        exact ⟨⟨j.val+k.val, by omega⟩, rfl, by simp; omega⟩
      · rintro ⟨r,h,g⟩
        exact ⟨⟨i.val+j.val, by omega⟩, rfl, by simp; omega⟩
    · exact fun j => ⟨b, by simp [b, Fin.ext_iff]; grind⟩
    · exact fun i => ⟨b, by simp [b, Fin.ext_iff]; grind⟩
  have prod (x y : Fin n → K) (k : Fin n) (hy : ∀ i : Fin n, i < k → x i = 0) :
      algMul F T x y k = x k * y b := by
    rw [am, sum_eq_single k]
    · simp [T, truncPolyAlg, o, z, mul_ite, show ∀ i : Fin n, i.val = 0 ↔ i = b from fun i => ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩]
    · intro i _ h
      apply sum_eq_zero
      intro j _
      by_cases g : i < k
      · simp [hy i g]
      · simp [T, truncPolyAlg, show i.val + j.val ≠ k.val by omega, z]
    · simp
  have ct (x y : Fin n → K) : algMul F T x y b = x b * y b :=
    prod _ _ _ (by simp [b, Fin.lt_def])
  have one : T.one b = 1 := by simp [T, b, truncPolyAlg, stdVec, o]
  let R : TwoSidedIdeal F T := {
    mem := fun x => x b = 0
    zero_mem := by simp [az]
    add_mem := by intros; simp_all only [aa, Pi.add_apply, add_zero]
    smul_mem := by intros; simp_all only [sm, Pi.smul_apply, smul_zero]
    left_mul_mem := by intros; rw [ct]; simp_all
    right_mul_mem := by intros; rw [ct]; simp_all }
  refine ⟨ht, fun h => ?_, R, show T.one b ≠ 0 by simp [one], fun x => ?_⟩
  · have hh := congrFun h b
    change T.one b = _ at hh
    simp [one, az] at hh
  change x b = 0 ↔ ¬ IsUnitElem F T x
  constructor
  · rintro h ⟨y,hy,_⟩
    have := congrFun hy b
    simp [ct, one, h] at this
  intro h
  by_contra hb
  let L : (Fin n → K) →ₗ[K] (Fin n → K) := {
    toFun := fun y => algMul F T y x
    map_add' := fun y w => addL T y w x
    map_smul' := fun c y => scaleL T c y x }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro y hy
    ext k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have hh : algMul F T y x k = 0 := congrFun hy k
      rw [prod _ _ _ ih] at hh
      exact (mul_eq_zero.mp hh).resolve_right hb
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp inj) T.one
  change algMul F T y x = T.one at hy
  apply h
  refine ⟨y, inj ?_, hy⟩
  change algMul F T (algMul F T x y) x = algMul F T T.one x
  rw [ht.1, hy, ht.2.1, ht.2.2]

lemma extNon (n a : ℕ) (_ : n ≥ 2) (ha : 1 ≤ a) (h : a < n) :
    ¬ Ext1TruncPolyZero F n a := by
  intro e
  let i : Fin a := ⟨a-1, by omega⟩
  obtain ⟨y,hy⟩ := e (stdVec F i) (by
    ext k
    simp only [mulByXPower, stdVec, algZero, i]
    split <;> try rfl
    rw [if_neg (by simp only [Fin.ext_iff]; omega)])
  have := congrFun hy i
  simp [stdVec, mulByXPower, show ¬ a ≤ i.val by omega, o, z] at this

variable {F}
variable {p q s : ℕ}

lemma coordBasis (f : Fin p → Fin d) (hf : Function.Injective f)
    (P : (Fin d → K) → Prop)
    (hp : ∀ x, P x ↔ ∀ k, k ∉ Set.range f → x k = 0) :
    IsBasisOf F d p (fun i => stdVec F (f i)) P := by
  refine ⟨?_, ?_, ?_⟩
  · intro c h i
    simpa [ks, m, stdVec, o, z, hf.eq_iff, mul_ite] using h (f i)
  · intro i
    apply (hp _).mpr
    intro k hk
    simp [stdVec, z, show k ≠ f i from fun h => hk ⟨i,h.symm⟩]
  · intro x hx
    refine ⟨fun i => x (f i), fun k => ?_⟩
    by_cases h : k ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      simp [ks, m, stdVec, o, z, hf.eq_iff, mul_ite]
    · simp [ks, m, stdVec, z, (hp _).mp hx k h, show ∀ i, k ≠ f i from fun i g => h ⟨i,g.symm⟩]

lemma restrictSum (f : Fin s → Fin d) (hf : Function.Injective f)
    (g : Fin d → K) (h : ∀ i, i ∉ Set.range f → g i = 0) :
    ∑ i, g i = ∑ i, g (f i) := by
  rw [← sum_image hf.injOn]
  exact (sum_subset (subset_univ _) (by simpa [Set.mem_range] using h)).symm

set_option maxHeartbeats 1500000 in
lemma stepQ (B : FinAlg F s) (ha : IsAssocUnital F A) (hb : IsAssocUnital F B)
    (hq : IsQuasiHereditary F B)
    (f : Fin s → Fin d) (e : Fin d) (u : Fin p → Fin d) (v : Fin q → Fin d)
    (w : Fin p → Fin q → Fin d)
    (hf : Function.Injective f) (hu : Function.Injective u) (hv : Function.Injective v)
    (hw : ∀ i j k l, w i j = w k l → i = k ∧ j = l)
    (cover : ∀ k, k ∉ Set.range f ↔ ∃ i j, w i j = k)
    (he : e ∈ Set.range u)
    (both : ∀ k, k ∈ Set.range u → k ∈ Set.range v → k = e)
    (right : ∀ i k, A.sc i e k = by classical exact if i = k ∧ k ∈ Set.range u then 1 else 0)
    (left : ∀ i k, A.sc e i k = by classical exact if i = k ∧ k ∈ Set.range v then 1 else 0)
    (pair : ∀ i j, A.sc (u i) (v j) = stdVec F (w i j))
    (unit : ∀ i, A.one (f i) = B.one i)
    (proj : ∀ i j k, A.sc (f i) (f j) (f k) = B.sc i j k)
    (drop : ∀ i j k, A.sc i j (f k) ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f) :
    IsQuasiHereditary F A := by
  classical
  let E := stdVec F e
  have re (x : Fin d → K) (k) :
      algMul F A x E k = if k ∈ Set.range u then x k else 0 := by
    simp [am, E, stdVec, o, z, mul_ite, ite_mul, right, ite_and]
  have le (x : Fin d → K) (k) :
      algMul F A E x k = if k ∈ Set.range v then x k else 0 := by
    simp [am, E, stdVec, o, z, mul_ite, ite_mul, left, ite_and]
  let H : OMA.S_mo_309356.AlgHom F A B := {
    toFun := fun x i => x (f i)
    map_add := by intros; rfl
    map_smul := by intros; rfl
    map_one := funext unit
    map_mul := by
      intro x y
      funext k
      rw [am, am, restrictSum f hf]
      · apply sum_congr rfl
        intro i _
        rw [restrictSum f hf]
        · simp only [proj]
        · intro j hj
          rw [show A.sc (f i) j (f k) = 0 from Classical.byContradiction fun h => hj (drop _ _ _ h).2, mul_zero]
      · intro i hi
        apply sum_eq_zero
        intro j _
        rw [show A.sc i j (f k) = 0 from Classical.byContradiction fun h => hi (drop _ _ _ h).1, mul_zero] }
  let I : TwoSidedIdeal F A := {
    mem := fun x => H.toFun x = algZero F s
    zero_mem := rfl
    add_mem := by intro x y a b; rw [H.map_add, a, b, aa, az, add_zero]
    smul_mem := by intro c x h; rw [H.map_smul, h, sm, az, smul_zero]
    left_mul_mem := by intro a x h; rw [H.map_mul, h]; ext; simp [am, az]
    right_mul_mem := by intro x a h; rw [H.map_mul, h]; ext; simp [am, az] }
  refine .step A B I E ha hb ?_ ⟨H, ?_, fun _ => Iff.rfl⟩ hq
  · refine ⟨?_, ?_, ?_, p, q, (fun i => stdVec F (u i)), (fun j => stdVec F (v j)),
        coordBasis u hu _ ?_, coordBasis v hv _ ?_, ?_⟩
    · unfold IsIdempotent
      ext k
      rw [re]
      by_cases h : k = e
      · simp [h, he]
      · simp [E, stdVec, h, z]
    · intro h
      have := congrFun h e
      simp [E, stdVec, o, az] at this
    · intro x
      refine ⟨x e, ?_⟩
      ext k
      rw [re, le, sm]
      by_cases h : k = e
      · subst k
        have hve : e ∈ Set.range v := by
          by_contra hn
          have hh := le E e
          rw [re] at hh
          simp [he, hn, E, stdVec, o] at hh
        simp [he, hve, E, stdVec, o]
      · simp [E, stdVec, h, z]
        exact fun i hi j hj => (h (both k ⟨i,hi⟩ ⟨j,hj⟩)).elim
    · intro x
      constructor
      · rintro ⟨y,rfl⟩ k h
        simp [re,h]
      · exact fun h => ⟨x, funext fun k => by rw [re]; split; rfl; exact h k ‹_›⟩
    · intro x
      constructor
      · rintro ⟨y,rfl⟩ k h
        simp [le,h]
      · exact fun h => ⟨x, funext fun k => by rw [le]; split; rfl; exact h k ‹_›⟩
    · let g : Fin (p*q) → Fin d := fun i =>
        w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      have hg : Function.Injective g := by
        intro i j h
        exact finProdFinEquiv.symm.injective (Prod.ext (hw _ _ _ _ h).1 (hw _ _ _ _ h).2)
      simp only [basisMul, pair]
      apply coordBasis g hg
      intro x
      have eq (k) : k ∉ Set.range g ↔ k ∈ Set.range f := by
        rw [← not_iff_not, not_not, cover]
        constructor
        · exact fun ⟨i,h⟩ => ⟨_,_,h⟩
        · rintro ⟨i,j,rfl⟩
          exact ⟨finProdFinEquiv (i,j), by unfold g; rw [Equiv.symm_apply_apply]⟩
      change (fun i => x (f i)) = algZero F s ↔ _
      simp only [eq]
      simp [Set.mem_range, az, funext_iff]
  · intro y
    exact ⟨Function.extend f y 0, funext fun i => hf.extend_apply _ _ i⟩

abbrev Idx (n : ℕ) := Fin (auslanderDim n)
variable {n : ℕ}
def src (i : Idx n) := (auslanderTriple n i).1
def dst (i : Idx n) := (auslanderTriple n i).2.1
def ht (i : Idx n) := min (src i).val (dst i).val - (auslanderTriple n i).2.2
def keep (i : Idx n) : Idx (n+1) :=
  ⟨i.val, by rw [auslanderDim]; omega⟩
def last (j i : Fin (n+1)) : Idx (n+1) :=
  ⟨auslanderDim n + (finProdFinEquiv (i,j)).val, by rw [auslanderDim]; omega⟩

lemma old (i : Idx n) : src (keep i) = (src i).succ ∧ dst (keep i) = (dst i).succ ∧
    (auslanderTriple _ (keep i)).2.2 = (auslanderTriple n i).2.2 ∧ ht (keep i) = ht i + 1
      ∨ (auslanderTriple n i).2.2 > min (src i).val (dst i).val := by
  simp only [ht, src, dst, keep, auslanderTriple, i.isLt, ↓reduceDIte, Fin.eta, true_and, Fin.val_succ]
  exact (show ∀ x y t : ℕ, min (x+1) (y+1) - t = min x y - t + 1 ∨ t > min x y by
    intros; omega) _ _ _

lemma fresh (j i : Fin (n+1)) : src (last j i) = i ∧ dst (last j i) = j ∧
    (auslanderTriple _ (last j i)).2.2 = min i.val j.val ∧ ht (last j i) = 0 := by
  have h := finProdFinEquiv.symm_apply_apply (i,j)
  have hi : (finProdFinEquiv (i,j)).divNat = i := congrArg Prod.fst h
  have hj : (finProdFinEquiv (i,j)).modNat = j := congrArg Prod.snd h
  simp only [ht, src, dst, last, auslanderTriple, Nat.not_lt_of_ge (Nat.le_add_right _ _),
    ↓reduceDIte, Nat.add_sub_cancel_left]
  change (finProdFinEquiv (i,j)).divNat = i ∧ (finProdFinEquiv (i,j)).modNat = j ∧
    min (finProdFinEquiv (i,j)).divNat.val (finProdFinEquiv (i,j)).modNat.val = _ ∧ _
  rw [hi, hj]
  exact ⟨rfl,rfl,rfl,Nat.sub_self _⟩

lemma parts (k : Idx (n+1)) : (∃ i : Idx n, k = keep i) ∨ ∃ j i, k = last j i := by
  by_cases h : k.val < auslanderDim n
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  let t : Fin ((n+1)*(n+1)) := ⟨k.val - auslanderDim n, by
    have : k.val < auslanderDim (n+1) := k.isLt
    change k.val < auslanderDim n + (n+1)*(n+1) at this
    omega⟩
  right
  refine ⟨(finProdFinEquiv.symm t).2,(finProdFinEquiv.symm t).1,?_⟩
  simp [last, t, Nat.mod_add_div, Nat.add_sub_of_le (le_of_not_gt h)]

lemma valid (i : Idx n) : (auslanderTriple n i).2.2 ≤ min (src i).val (dst i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases parts i with ⟨k,rfl⟩ | ⟨j,k,rfl⟩
    · obtain ⟨a,b,c,_⟩ := (old k).resolve_right (not_lt.mpr (ih k))
      rw [a,b,c]; simp only [Fin.val_succ]; have := ih k; omega
    · obtain ⟨a,b,c,_⟩ := fresh j k
      rw [a,b,c]

lemma up (i : Idx n) : src (keep i) = (src i).succ ∧ dst (keep i) = (dst i).succ ∧
    ht (keep i) = ht i + 1 := by
  obtain ⟨a,b,_,c⟩ := (old i).resolve_right (not_lt.mpr (valid i))
  exact ⟨a,b,c⟩

lemma bound (i : Idx n) : ht i ≤ (src i).val ∧ ht i ≤ (dst i).val := by unfold ht; omega

lemma unique (i j : Idx n) (a : src i = src j) (b : dst i = dst j) (c : ht i = ht j) :
    i = j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases parts i with ⟨i,rfl⟩ | ⟨x,y,rfl⟩ <;> rcases parts j with ⟨j,rfl⟩ | ⟨r,s,rfl⟩
    · simp only [(up i).1, (up j).1, (up i).2.1, (up j).2.1, (up i).2.2, (up j).2.2,
        Fin.succ_inj, Nat.add_right_cancel_iff] at a b c
      rw [ih i j a b c]
    · rw [(up i).2.2, (fresh r s).2.2.2] at c; omega
    · rw [(up j).2.2, (fresh x y).2.2.2] at c; omega
    · rw [(fresh x y).1, (fresh r s).1] at a
      rw [(fresh x y).2.1, (fresh r s).2.1] at b
      rw [a,b]

lemma existsIdx (i j : Fin n) (t : ℕ) (a : t ≤ i.val) (b : t ≤ j.val) :
    ∃ k : Idx n, src k = i ∧ dst k = j ∧ ht k = t := by
  induction n generalizing t with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases t with
    | zero => exact ⟨last j i,(fresh j i).1,(fresh j i).2.1,(fresh j i).2.2.2⟩
    | succ t =>
      obtain ⟨k,r,s,h⟩ := ih ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ t (by simp; omega) (by simp; omega)
      refine ⟨keep k, ?_, ?_, by rw [(up k).2.2,h]⟩
      · rw [(up k).1,r]; ext; simp; omega
      · rw [(up k).2.1,s]; ext; simp; omega

def comp (i j k : Idx n) := src i = dst j ∧ src j = src k ∧ dst i = dst k ∧
  ht k + (src i).val = ht i + ht j
def vert (i : Idx n) := src i = dst i ∧ ht i = (src i).val

open scoped Classical in
lemma asc (F : FieldData K) [Fits F] (i j k : Idx n) :
    (auslanderTruncPoly F n).sc i j k = if comp i j k then 1 else 0 := by
  have vi := valid i
  have vj := valid j
  have vk := valid k
  simp only [auslanderTruncPoly, comp, ht, src, dst, o, z] at *
  congr 1
  apply propext
  simp only [Fin.ext_iff]
  exact (show ∀ a b c d e f x y t : ℕ, x ≤ min a b → y ≤ min c d → t ≤ min e f →
    (a = d ∧ c = e ∧ b = f ∧ a-c+y+(b-a)+x ≤ b ∧ a-c+y+(b-a)+x = b-c+t ↔
      a = d ∧ c = e ∧ b = f ∧ min e f - t + a = min a b - x + (min c d - y)) by
    intros; omega) _ _ _ _ _ _ _ _ _ vi vj vk

open scoped Classical in
lemma aun (F : FieldData K) [Fits F] (i : Idx n) :
    (auslanderTruncPoly F n).one i = if vert i then 1 else 0 := by
  simp only [auslanderTruncPoly, vert, ht, src, dst, o, z]
  congr 1
  apply propext
  simp only [Fin.ext_iff]
  have := valid i
  unfold src dst at this
  exact (show ∀ a b t : ℕ, t ≤ min a b → (a = b ∧ t = 0 ↔ a = b ∧ min a b - t = a) by
    intros; omega) _ _ _ this

lemma auAlg (F : FieldData K) [Fits F] (n : ℕ) :
    IsAssocUnital F (auslanderTruncPoly F n) := by
  classical
  apply table _ comp vert (asc F) (aun F)
  · unfold comp
    intro i j k l h g
    exact unique _ _ (h.2.1.symm.trans g.2.1) (h.2.2.1.symm.trans g.2.2.1) (by omega)
  · intro i j k l
    have := bound i
    have := bound j
    have := bound k
    unfold comp
    constructor
    · rintro ⟨r,⟨a,b,c,h⟩,d,e,f,g⟩
      obtain ⟨s,u,v,w⟩ := existsIdx (src k) (dst j) (ht j + ht k - (src j).val)
        (by omega) (by omega)
      exact ⟨s,⟨b.trans d,u.symm,v.symm,by omega⟩,a.trans v.symm,u.trans e,c.trans f,by omega⟩
    · rintro ⟨r,⟨a,b,c,h⟩,d,e,f,g⟩
      obtain ⟨s,u,v,w⟩ := existsIdx (src j) (dst i) (ht i + ht j - (src i).val)
        (by omega) (by omega)
      exact ⟨s,⟨d.trans c.symm,u.symm,v.symm,by omega⟩,u.trans a,b.trans e,v.trans f,by omega⟩
  · intro j
    obtain ⟨i,a,b,h⟩ := existsIdx (dst j) (dst j) (dst j).val le_rfl le_rfl
    refine ⟨i, fun r k => ?_⟩
    unfold vert comp
    constructor
    · rintro ⟨⟨p,q⟩,u,v,w,t⟩
      exact ⟨unique _ _ (by grind) (by grind) (by omega), unique _ _ v (by grind) (by omega)⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨by grind,by omega⟩,a,rfl,b,by omega⟩
  · intro i
    obtain ⟨j,a,b,h⟩ := existsIdx (src i) (src i) (src i).val le_rfl le_rfl
    refine ⟨j, fun r k => ?_⟩
    unfold vert comp
    constructor
    · rintro ⟨⟨p,q⟩,u,v,w,t⟩
      exact ⟨unique _ _ (by grind) (by grind) (by omega), unique _ _ (by grind) w (by omega)⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨by grind,by omega⟩,b.symm,a,rfl,by omega⟩

lemma kept (i : Idx (n+1)) : i ∈ Set.range (@keep n) ↔ 0 < ht i := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [(up j).2.2]; omega
  · intro h
    rcases parts i with ⟨j,rfl⟩ | ⟨j,k,rfl⟩
    · exact ⟨_,rfl⟩
    · rw [(fresh j k).2.2.2] at h; omega

lemma lastinj (i j k l : Fin (n+1)) (h : last i j = last k l) : i = k ∧ j = l := by
  exact ⟨by simpa only [(fresh i j).2.1,(fresh k l).2.1] using congrArg dst h,
    by simpa only [(fresh i j).1,(fresh k l).1] using congrArg src h⟩

set_option maxHeartbeats 1200000 in
lemma auQ (F : FieldData K) [Fits F] (n : ℕ) :
    IsQuasiHereditary F (auslanderTruncPoly F n) := by
  classical
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    have ru (k : Idx (n+1)) : k ∈ Set.range (fun i => last i 0) ↔ src k = 0 := by
      constructor
      · rintro ⟨i,rfl⟩; exact (fresh i 0).1
      · intro h
        refine ⟨dst k,unique _ _ ((fresh _ _).1.trans h.symm) (fresh _ _).2.1 ?_⟩
        rw [(fresh _ _).2.2.2]
        have := (bound k).1
        rw [h] at this
        exact Nat.eq_zero_of_le_zero this |>.symm
    have rv (k : Idx (n+1)) : k ∈ Set.range (last 0) ↔ dst k = 0 := by
      constructor
      · rintro ⟨i,rfl⟩; exact (fresh 0 i).2.1
      · intro h
        refine ⟨src k,unique _ _ (fresh _ _).1 ((fresh _ _).2.1.trans h.symm) ?_⟩
        rw [(fresh _ _).2.2.2]
        have := (bound k).2
        rw [h] at this
        exact Nat.eq_zero_of_le_zero this |>.symm
    refine stepQ _ _ (auAlg F _) (auAlg F _) ih keep (last 0 0)
      (fun i => last i 0) (last 0) last ?_ ?_ ?_ lastinj ?_ ⟨0,rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun i j h => Fin.ext (show (keep i).val = (keep j).val from congrArg Fin.val h)
    · exact fun i j h => (lastinj _ _ _ _ h).1
    · exact fun i j h => (lastinj _ _ _ _ h).2
    · intro k
      rw [kept]
      constructor
      · intro h
        rcases parts k with ⟨i,rfl⟩ | ⟨i,j,rfl⟩
        · rw [(up i).2.2] at h; omega
        · exact ⟨_,_,rfl⟩
      · rintro ⟨i,j,rfl⟩
        rw [(fresh i j).2.2.2]; omega
    · rintro k ⟨i,rfl⟩ ⟨j,h⟩
      rw [← (lastinj _ _ _ _ h).1]
    · intro i k
      rw [asc]
      congr 1
      apply propext
      simp only [comp, ru, (fresh (0 : Fin (n+1)) 0).1, (fresh (0 : Fin (n+1)) 0).2.1,
        (fresh (0 : Fin (n+1)) 0).2.2.2]
      constructor
      · rintro ⟨a,b,c,h⟩
        exact ⟨unique i k (a.trans b) c (by rw [a] at h; simpa using h.symm),b.symm⟩
      · rintro ⟨rfl,h⟩; simp [h]
    · intro i k
      rw [asc]
      congr 1
      apply propext
      simp only [comp, rv, (fresh (0 : Fin (n+1)) 0).1, (fresh (0 : Fin (n+1)) 0).2.1,
        (fresh (0 : Fin (n+1)) 0).2.2.2]
      constructor
      · rintro ⟨a,b,c,h⟩
        exact ⟨unique i k b (a.symm.trans c) (by simpa using h.symm),c.symm⟩
      · rintro ⟨rfl,h⟩; simp [h]
    · intro i j
      ext k
      rw [asc]
      simp only [stdVec, o, z]
      congr 1
      apply propext
      simp only [comp,(fresh i 0).1,(fresh i 0).2.1,(fresh i 0).2.2.2,
        (fresh 0 j).1,(fresh 0 j).2.1,(fresh 0 j).2.2.2]
      constructor
      · rintro ⟨_,a,b,c⟩
        exact unique _ _ (a.symm.trans (fresh i j).1.symm) (b.symm.trans (fresh i j).2.1.symm)
          (by simpa [(fresh i j).2.2.2] using c)
      · rintro rfl; simp [(fresh i j).1,(fresh i j).2.1,(fresh i j).2.2.2]
    · intro i
      rw [aun,aun]
      congr 1
      simp [vert,(up i).1,(up i).2.1,(up i).2.2]
    · intro i j k
      rw [asc,asc]
      congr 1
      apply propext
      simp [comp,(up i).1,(up i).2.1,(up i).2.2,(up j).1,(up j).2.1,(up j).2.2,
        (up k).1,(up k).2.1,(up k).2.2, ← Nat.add_assoc]
      omega
    · intro i j k h
      rw [asc] at h
      split at h
      next g =>
        rw [kept, kept]
        have := bound i
        have := bound j
        unfold comp at g
        rw [(up k).2.2] at g
        omega
      contradiction

structure Tab (d : ℕ) where
  mul : Fin d → Fin d → Fin d → Bool
  id : Fin d → Bool

def alg (F : FieldData K) (T : Tab d) : FinAlg F d :=
  ⟨fun i j k => if T.mul i j k then F.one else F.zero,
   fun i => if T.id i then F.one else F.zero⟩

def seven : Tab 7 :=
  ⟨fun i j k => decide (
    (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨
    (i.val = 1 ∧ j.val = 1 ∧ k.val = 1) ∨
    (i.val = 2 ∧ j.val = 2 ∧ k.val = 2) ∨
    (i.val = 2 ∧ j.val = 3 ∧ k.val = 3) ∨
    (i.val = 3 ∧ j.val = 0 ∧ k.val = 3) ∨
    (i.val = 1 ∧ j.val = 4 ∧ k.val = 4) ∨
    (i.val = 4 ∧ j.val = 2 ∧ k.val = 4) ∨
    (i.val = 0 ∧ j.val = 5 ∧ k.val = 5) ∨
    (i.val = 5 ∧ j.val = 1 ∧ k.val = 5) ∨
    (i.val = 1 ∧ j.val = 6 ∧ k.val = 6) ∨
    (i.val = 6 ∧ j.val = 0 ∧ k.val = 6) ∨
    (i.val = 4 ∧ j.val = 3 ∧ k.val = 6)),
   fun k => decide (k.val = 0 ∨ k.val = 1 ∨ k.val = 2)⟩
def three : Tab 3 :=
  ⟨fun i j k => decide ((i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1) ∨
    (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 2)), fun i => decide (i ≠ 2)⟩
def singleT : Tab 1 := ⟨fun _ _ _ => true, fun _ => true⟩
def emptyT : Tab 0 := ⟨fun _ _ _ => false, fun _ => false⟩

lemma testAlg (F : FieldData K) [Fits F] (T : Tab d)
    (u : ∀ i j k l, T.mul i j k → T.mul i j l → k = l)
    (h : ∀ i j k l, (∃ r, T.mul i j r ∧ T.mul r k l) ↔ ∃ r, T.mul j k r ∧ T.mul i r l)
    (l : ∀ j, ∃ i, ∀ b k, T.id b ∧ T.mul b j k ↔ b = i ∧ j = k)
    (r : ∀ i, ∃ j, ∀ b k, T.id b ∧ T.mul i b k ↔ b = j ∧ i = k) :
    IsAssocUnital F (alg F T) :=
  table _ (fun i j k => T.mul i j k) (fun i => T.id i)
    (by simp [alg,o,z]) (by simp [alg,o,z]) u h l r

lemma testQ (T : Tab d) (B : Tab s) (ha : IsAssocUnital F (alg F T))
    (hb : IsAssocUnital F (alg F B)) (hq : IsQuasiHereditary F (alg F B))
    (f : Fin s → Fin d) (e : Fin d) (u : Fin p → Fin d) (v : Fin q → Fin d)
    (w : Fin p → Fin q → Fin d)
    (hf : ∀ i j, f i = f j → i = j) (hu : ∀ i j, u i = u j → i = j)
    (hv : ∀ i j, v i = v j → i = j)
    (hw : ∀ i j k l, w i j = w k l → i = k ∧ j = l)
    (cover : ∀ k, (¬ ∃ i, f i = k) ↔ ∃ i j, w i j = k)
    (he : ∃ i, u i = e)
    (both : ∀ k, (∃ i, u i = k) → (∃ i, v i = k) → k = e)
    (right : ∀ i k, T.mul i e k ↔ i = k ∧ ∃ j, u j = k)
    (left : ∀ i k, T.mul e i k ↔ i = k ∧ ∃ j, v j = k)
    (pair : ∀ i j k, T.mul (u i) (v j) k ↔ k = w i j)
    (unit : ∀ i, T.id (f i) = B.id i)
    (proj : ∀ i j k, T.mul (f i) (f j) (f k) = B.mul i j k)
    (drop : ∀ i j k, T.mul i j (f k) → (∃ a, f a = i) ∧ ∃ b, f b = j) :
    IsQuasiHereditary F (alg F T) := by
  refine stepQ _ _ ha hb hq f e u v w (fun {_ _} => hf _ _) (fun {_ _} => hu _ _)
    (fun {_ _} => hv _ _) hw cover he both ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k; simp only [alg,o,z]; congr 1; exact propext (right i k)
  · intro i k; simp only [alg,o,z]; congr 1; exact propext (left i k)
  · intro i j; ext k; simp [alg, stdVec, pair]
  · simp [alg, unit]
  · simp [alg, proj]
  · intro i j k h
    exact drop i j k (by by_contra g; simp [alg,g,z] at h)

set_option maxHeartbeats 6000000 in
lemma cluster (F : FieldData K) [Fits F] :
    IsAssocUnital F (endClusterA2 F) ∧ IsQuasiHereditary F (endClusterA2 F) := by
  have eq : endClusterA2 F = alg F seven := by simp [endClusterA2, alg, seven]
  rw [eq]
  have h0 := testAlg F emptyT (by decide) (by decide) (by decide) (by decide)
  have h1 := testAlg F singleT (by decide) (by decide) (by decide) (by decide)
  have h3 := testAlg F three (by decide) (by decide) (by decide) (by decide)
  have h7 := testAlg F seven (by decide) (by decide) (by decide) (by decide)
  have q1 : IsQuasiHereditary F (alg F singleT) := by
    apply testQ _ _ h1 h0 (.zero _) Fin.elim0 0 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
      (fun _ _ => 0) <;> decide
  have q3 : IsQuasiHereditary F (alg F three) := by
    apply testQ _ _ h3 h1 q1 (fun _ => 1) 0 (fun _ : Fin 1 => 0) ![0,2]
      (fun _ => ![0,2]) <;> decide
  refine ⟨h7, ?_⟩
  apply testQ _ _ h7 h3 q3 ![0,1,5] 2 ![2,4] ![2,3] ![![2,3],![4,6]] <;> decide

lemma pure (I : TwoSidedIdeal F A) (e : Fin d → K) (h : IsPrimHeredityIdeal F A I e)
    (x y : Fin d → K) (hx : algMul F A x e = x) (hy : algMul F A e y = y)
    (hxy : algMul F A x y = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨_,_,_,p,q,u,v,hu,hv,hw⟩ := h
  obtain ⟨b,hb⟩ := hu.2.2 x ⟨x,hx.symm⟩
  obtain ⟨c,hc⟩ := hv.2.2 y ⟨y,hy.symm⟩
  simp only [ks,m] at hb hc
  let t (r : Fin (p*q)) := b (finProdFinEquiv.symm r).1 * c (finProdFinEquiv.symm r).2
  have ht := hw.1 t
  have hh : ∀ i j, b i * c j = 0 := by
    suffices ∀ r, t r = F.zero by
      intro i j
      have := this (finProdFinEquiv (i,j))
      unfold t at this
      rwa [Equiv.symm_apply_apply,z] at this
    apply ht
    intro k
    rw [ks, z, m]
    change (∑ r : Fin (p*q), t r * algMul F A (u (finProdFinEquiv.symm r).1)
      (v (finProdFinEquiv.symm r).2) k) = 0
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have eq := congrFun hxy k
    rw [← show algMul F A x y k = 0 from eq]
    simp only [t, Equiv.symm_apply_apply, am, hb, hc, sum_mul, mul_sum]
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs =>
      arg 2; ext j; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intros
    ring
  by_cases h : ∀ i, b i = 0
  · left; ext; simp [hb,h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hc0 (j) := (mul_eq_zero.mp (hh i j)).resolve_left hi
    right; ext; simp [hc,hc0]

variable (F)
lemma pm (x y : Fin 4 → K) : algMul F (preprojA2 F) x y =
    ![x 0*y 0, x 1*y 1, x 1*y 2+x 2*y 0, x 0*y 3+x 3*y 1] := by
  ext i
  fin_cases i <;> simp [am, preprojA2, Fin.sum_univ_succ, o, z, Fin.succ]

set_option maxHeartbeats 1500000 in
lemma pre : IsAssocUnital F (preprojA2 F) ∧ IsFrobeniusAlg F (preprojA2 F) := by
  have un : (preprojA2 F).one = ![1,1,0,0] := by
    ext i; fin_cases i <;> simp [preprojA2, o, z]
  have ha : IsAssocUnital F (preprojA2 F) := by
    refine ⟨?_,?_,?_⟩ <;> intros <;> simp only [pm,un] <;>
      ext i <;> fin_cases i <;> simp <;> (try ring)
  let β (x y : Fin 4 → K) := algMul F (preprojA2 F) x y 2 + algMul F (preprojA2 F) x y 3
  refine ⟨ha, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; simp [β,pm,aa,a]; ring
  · intros; simp [β,pm,sm,m]; ring
  · intros; simp [β,pm,aa,a]; ring
  · intros; simp [β,pm,sm,m]; ring
  · intros; unfold β; rw [ha.1]
  · intro x h
    have h0 := h ![1,0,0,0]
    have h1 := h ![0,1,0,0]
    have h2 := h ![0,0,1,0]
    have h3 := h ![0,0,0,1]
    simp [β,pm,z] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp [az,h0,h1,h2,h3]
  · intro y h
    have h0 := h ![1,0,0,0]
    have h1 := h ![0,1,0,0]
    have h2 := h ![0,0,1,0]
    have h3 := h ![0,0,0,1]
    simp [β,pm,z] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp [az,h0,h1,h2,h3]

lemma firstStep {K : Type} {F : FieldData K} {d : ℕ} (A : FinAlg F d)
    (hd : 0 < d) (h : IsQuasiHereditary F A) :
    ∃ I e, IsPrimHeredityIdeal F A I e := by
  cases h with
  | zero => omega
  | step _ _ I e _ _ he => exact ⟨I,e,he⟩

lemma noTrunc (n : ℕ) (hn : n ≥ 2) :
    ¬ IsQuasiHereditary F (truncPolyAlg F n (by omega)) := by
  intro h
  obtain ⟨I,e,he⟩ := firstStep _ (by omega) h
  obtain ⟨ha,hl⟩ := trunc F n (by omega)
  have eq := (idem _ ha hl e he.1).resolve_left he.2.1
  let i : Fin n := ⟨1,hn⟩
  obtain ⟨c,hc⟩ := he.2.2.1 (stdVec F i)
  rw [eq,ha.2.1,ha.2.2] at hc
  have hh := congrFun hc i
  simp [i,truncPolyAlg,stdVec,sm,o,z] at hh

set_option maxHeartbeats 1000000 in
lemma noPre : ¬ IsQuasiHereditary F (preprojA2 F) := by
  intro h
  obtain ⟨I,e,he⟩ := firstStep _ (by decide) h
  have hh := he.1
  unfold IsIdempotent at hh
  rw [pm] at hh
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  simp at h0 h1
  have dich (x : K) (h : x*x = x) : x = 0 ∨ x = 1 := by
    have := mul_eq_zero.mp (show x * (x-1) = 0 by rw [mul_sub,h,mul_one,sub_self])
    simpa [sub_eq_zero] using this
  let x : Fin 4 → K := ![0,0,1,0]
  let y : Fin 4 → K := ![0,0,0,1]
  have nx : x ≠ 0 := fun h => by simpa [x] using congrFun h 2
  have ny : y ≠ 0 := fun h => by simpa [y] using congrFun h 3
  rcases dich _ h0 with a|a
  · rcases dich _ h1 with b|b
    · apply he.2.1
      rw [← hh]
      ext i; fin_cases i <;> simp [a,b,az]
    · exact (pure _ I e he y x (by ext i; fin_cases i <;> simp [pm,y,b])
        (by ext i; fin_cases i <;> simp [pm,x,b])
        (by ext i; fin_cases i <;> simp [pm,x,y])).elim ny nx
  · exact (pure _ I e he x y (by ext i; fin_cases i <;> simp [pm,x,a])
      (by ext i; fin_cases i <;> simp [pm,y,a])
      (by ext i; fin_cases i <;> simp [pm,x,y])).elim nx ny

end Aux309
open Aux309

theorem OMA.solution : type_of% @OMA.S_mo_309356.main := by
  intro K F
  classical
  let _ : Add K := ⟨F.add⟩
  let _ : Mul K := ⟨F.mul⟩
  let _ : Neg K := ⟨F.neg⟩
  let _ : Zero K := ⟨F.zero⟩
  let _ : One K := ⟨F.one⟩
  let _ : Inv K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  let _ : Field K := Field.ofMinimalAxioms K F.add_assoc F.zero_add
    (fun x => (F.add_comm _ _).trans (F.add_neg_cancel x)) F.mul_assoc F.mul_comm F.one_mul
    (fun x h => by
      change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
      change x ≠ F.zero at h
      rw [if_neg h]; exact F.mul_inv_cancel _ h)
    (if_pos rfl) F.left_distrib ⟨_,_,F.zero_ne_one⟩
  let _ : Fits F := ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨fun A => idem A, fun A R _ => concentration A R, trunc F, extNon F,
    fun n => ⟨auAlg F n, auQ F n⟩, ⟨(pre F).1,(pre F).2,cluster F⟩,
    noTrunc F,noPre F⟩

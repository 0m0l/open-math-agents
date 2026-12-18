import OMAStatements.S_mo_144325

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

variable {p : ℕ} {C : Type} [Field C] [Algebra K C]

theorem charFactor (hp : p.Prime) (hne : p ≠ 3) : (p : K) * (p : K) = 1 := by
  have hn : (p : K) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
  generalize (p : K) = a at *
  revert hn
  exact (by decide : ∀ t : ZMod 3, t ≠ 0 → t * t = 1) a

omit [Algebra K C] in
theorem rootSum {z : C} (hz : IsPrimitiveRoot z p) (n : ℕ) :
    ∑ i : Fin p, (z ^ (i : ℕ)) ^ n = if p ∣ n then (p : C) else 0 := by
  simp_rw [← pow_mul, mul_comm _ n, pow_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z ^ n) ^ i)]
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd _).mpr h]
    simp
  · have hn : z ^ n ≠ 1 := mt (hz.pow_eq_one_iff_dvd _).mp h
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hn)
    rw [mul_geom_sum, ← pow_mul, mul_comm n, pow_mul, hz.pow_eq_one, one_pow, sub_self]

noncomputable def branch (hp : p ≠ 0) (z : C) (h : PowerSeries K) :
    Option (Fin p) → PowerSeries C
  | none => expand p hp (expand p hp (PowerSeries.map (algebraMap K C) h))
  | some i => rescale (z ^ (i : ℕ)) (PowerSeries.map (algebraMap K C) h)

theorem branchSum (hp : p.Prime) (hne : p ≠ 3) {z : C} (hz : IsPrimitiveRoot z p)
    (h : PowerSeries K) :
    expand p hp.ne_zero (PowerSeries.map (algebraMap K C) (T p h)) =
      p • ∑ i, branch hp.ne_zero z h i := by
  have hpp : (p : C) * (p : C) = 1 := by
    simpa using congrArg (algebraMap K C) (charFactor hp hne)
  rw [Fintype.sum_option]
  ext n
  simp only [branch, map_nsmul, map_add, map_sum, coeff_rescale, ← Finset.sum_mul, rootSum hz]
  by_cases hn : p ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_expand_mul, coeff_expand_mul, coeff_expand, if_pos (dvd_mul_right p m)]
    simp only [coeff_map, T, coeff_mk, map_add, map_mul, map_natCast, apply_ite, map_zero,
      nsmul_eq_mul]
    split_ifs <;> ring_nf <;> grind
  · rw [coeff_expand_of_not_dvd _ _ _ hn, coeff_expand_of_not_dvd _ _ _ hn, if_neg hn]
    simp

end Monsky

namespace Monsky
open Module

variable {k A B D : Type} [Field k] [Field A] [Field B] [Field D]
  [Algebra k A] [Algebra B D]

theorem changeScalars {ι : Type} [Fintype ι] (b : Basis ι k A) (c : Basis ι B D)
    (f : k →+* B) (g : A →+* D)
    (hs : ∀ a, g (algebraMap k A a) = algebraMap B D (f a))
    (hb : ∀ i, g (b i) = c i) (x : A) :
    Algebra.trace B D (g x) = f (Algebra.trace k A x) := by
  classical
  have hre (y : A) (i : ι) : c.repr (g y) i = f (b.repr y i) := by
    have eq : ∑ j, f (b.repr y j) • c j = g y := by
      calc
        _ = g (∑ j, b.repr y j • b j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, hs, hb]
        _ = _ := by rw [b.sum_repr]
    rw [← eq, map_sum, Finsupp.finsetSum_apply]
    simp [map_smul, Basis.repr_self, Finsupp.single_apply]
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace c,
    Matrix.trace, Matrix.trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← hb, ← map_mul, hre]

variable [Algebra k D] [Algebra k B] [Algebra A D]
  [IsScalarTower k A D] [IsScalarTower k B D]
  [FiniteDimensional k A] [FiniteDimensional k B]
  [FiniteDimensional A D] [FiniteDimensional B D]

theorem squareTrace {ι : Type} [Fintype ι] (b : Basis ι k A) (c : Basis ι B D)
    (f : k →+* B) (g : A →+* D)
    (hs : ∀ a, g (algebraMap k A a) = algebraMap B D (f a))
    (hb : ∀ i, g (b i) = c i) (x : A) :
    Algebra.trace k A (Algebra.trace A D (g x)) =
      Algebra.trace k B (f (Algebra.trace k A x)) := by
  rw [Algebra.trace_trace, ← Algebra.trace_trace (S := B),
    changeScalars b c f g hs hb]

end Monsky

namespace Monsky
open OMA.S_mo_144325

noncomputable abbrev baseRing (N : ℕ) := Algebra.adjoin K {(G N : L)}

noncomputable def incl (N : ℕ) : baseRing N →+* E1 N :=
  (algebraMap (E0 N) (E1 N)).comp
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K {(G N : L)})).toRingHom

noncomputable def generator (N : ℕ) : baseRing N :=
  ⟨(G N : L), Algebra.subset_adjoin (Set.mem_singleton _)⟩

theorem incl_val (N : ℕ) (x : baseRing N) : (incl N x : L) = (x : L) := rfl

variable {D : Type} [Field D]

theorem onAdjoin {A : Type} [Field A] [Algebra K A] (v : A)
    (f g : Algebra.adjoin K {v} →+* D)
    (h : f.IsIntegralElem (g ⟨v, Algebra.subset_adjoin (Set.mem_singleton _)⟩)) (x : Algebra.adjoin K {v}) :
    f.IsIntegralElem (g x) := by
  let : Algebra (Algebra.adjoin K {v}) D := f.toAlgebra
  change IsIntegral (Algebra.adjoin K {v}) (g x)
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact h
  | algebraMap r =>
    have eq : (⟨algebraMap K A r, (Algebra.adjoin K {v}).algebraMap_mem r⟩ : Algebra.adjoin K {v}) = r.val := by
      apply Subtype.ext
      change algebraMap K A r = (Algebra.adjoin K {v}).val r.val
      rw [map_natCast]
      rw [← map_natCast (algebraMap K A), ZMod.natCast_zmod_val]
    rw [eq, map_natCast]
    exact isIntegral_natCast _
  | add a b ha hb ia ib =>
    change IsIntegral (Algebra.adjoin K {v}) (g (⟨a, ha⟩ + ⟨b, hb⟩))
    rw [map_add]
    exact ia.add ib
  | mul a b ha hb ia ib =>
    change IsIntegral (Algebra.adjoin K {v}) (g (⟨a, ha⟩ * ⟨b, hb⟩))
    rw [map_mul]
    exact ia.mul ib

theorem onBase {N : ℕ} (f g : baseRing N →+* D)
    (h : f.IsIntegralElem (g (generator N))) (x : baseRing N) :
    f.IsIntegralElem (g x) := by
  exact onAdjoin (G N : L) f g h x

theorem integralTransfer {R A : Type} [CommRing R] [Field A] [Algebra A D]
    [FiniteDimensional A D] (i : R →+* A) (g : A →+* D)
    (hg : ∀ r, ((algebraMap A D).comp i).IsIntegralElem (g (i r)))
    (x : A) (hx : i.IsIntegralElem x) (m : ℕ) :
    i.IsIntegralElem (m • Algebra.trace A D (g x)) := by
  let : Algebra R A := i.toAlgebra
  let : Algebra R D := ((algebraMap A D).comp i).toAlgebra
  let : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' rfl
  let u : R →+* integralClosure R D :=
    (g.comp i).codRestrict (integralClosure R D).toSubring hg
  have hu : IsIntegral (integralClosure R D) (g x) :=
    IsIntegral.map_of_comp_eq u g rfl hx
  have ht : IsIntegral R (g x) := isIntegral_trans _ hu
  exact (Algebra.isIntegral_trace (L := A) ht).nsmul m

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

variable {W : Type} [Field W]

theorem agreeAdjoin {k : Type} [Field k] [Algebra k L] (a : L)
    (s t : IntermediateField.adjoin k {a} →+* W)
    (ha : s ⟨a, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩ =
      t ⟨a, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩)
    (hk : ∀ r, s (algebraMap k _ r) = t (algebraMap k _ r)) : s = t := by
  let : Algebra k W := (s.comp (algebraMap k _)).toAlgebra
  let u : IntermediateField.adjoin k {a} →ₐ[k] W := { s with commutes' := fun _ => rfl }
  let v : IntermediateField.adjoin k {a} →ₐ[k] W := { t with commutes' := fun r => (hk r).symm }
  have eq : u = v := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ha
  exact congrArg AlgHom.toRingHom eq

noncomputable def first (N : ℕ) : E1 N :=
  ⟨(F : L), IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

noncomputable def second (N : ℕ) : E1 N :=
  algebraMap (E0 N) (E1 N)
    ⟨(G N : L), IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

theorem agreeGenerators {N : ℕ} (s t : E1 N →+* W)
    (hf : s (first N) = t (first N)) (hg : s (second N) = t (second N)) : s = t := by
  apply agreeAdjoin (k := E0 N) (F : L) s t hf
  have eq := agreeAdjoin (k := K) (G N : L)
    (s.comp (algebraMap (E0 N) (E1 N))) (t.comp (algebraMap (E0 N) (E1 N))) hg
  have hc : ∀ r : K, (s.comp (algebraMap (E0 N) (E1 N))) (algebraMap K (E0 N) r) =
      (t.comp (algebraMap (E0 N) (E1 N))) (algebraMap K (E0 N) r) := by
    intro r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]
  exact fun r => DFunLike.congr_fun (eq hc) r

variable {C : Type} [Field C] [Algebra K C] {p : ℕ}

omit [Algebra K C] in
theorem expandInj (hp : p ≠ 0) : Function.Injective (expand (R := C) p hp) := by
  intro a b he
  ext n
  simpa using congrArg (coeff (p*n)) he

theorem branchLift (hp : p ≠ 0) {z : C} (hz : IsPrimitiveRoot z p)
    (w : PowerSeries C →+* W) (hw : Function.Injective w) (i : Option (Fin p)) :
    ∃ v : L →+* W, ∀ a : PowerSeries K, v (a : L) = w (branch hp z a i) := by
  let b : PowerSeries C →+* PowerSeries C :=
    match i with
    | none => (expand p hp).toRingHom.comp (expand p hp).toRingHom
    | some j => rescale (z ^ (j : ℕ))
  have bi : Function.Injective b := by
    cases i with
    | none => exact (expandInj hp).comp (expandInj hp)
    | some j => exact rescale_injective (pow_ne_zero _ (hz.ne_zero hp))
  let a := w.comp (b.comp (PowerSeries.map (algebraMap K C)))
  have ai : Function.Injective a :=
    hw.comp (bi.comp (PowerSeries.map_injective _ (algebraMap K C).injective))
  refine ⟨IsFractionRing.lift ai, fun h => ?_⟩
  change IsFractionRing.lift ai (algebraMap (PowerSeries K) L h) = _
  rw [IsFractionRing.lift_algebraMap]
  cases i <;> rfl

end Monsky

namespace Monsky
open OMA.S_mo_144325 PowerSeries Module

variable {N p : ℕ} {B D C W : Type} [Field B] [Field D] [Field C] [Field W]
    [Algebra K C] [IsAlgClosed W]
    [Algebra (E0 N) B] [Algebra (E0 N) D] [Algebra (E1 N) D] [Algebra B D]
    [IsScalarTower (E0 N) (E1 N) D] [IsScalarTower (E0 N) B D]
    [FiniteDimensional (E0 N) (E1 N)] [FiniteDimensional (E0 N) B]
    [FiniteDimensional (E1 N) D] [FiniteDimensional B D]
    [Algebra.IsSeparable (E1 N) D] [Algebra (E1 N) W]

set_option maxHeartbeats 800000 in
theorem stabilityFromSquare (hp : p.Prime) (hne : p ≠ 3)
    {ι : Type} [Fintype ι] (b : Basis ι (E0 N) (E1 N)) (c : Basis ι B D)
    (f : E0 N →+* B) (g : E1 N →+* D)
    (hs : ∀ a, g (algebraMap (E0 N) (E1 N) a) = algebraMap B D (f a))
    (hb : ∀ i, g (b i) = c i)
    (hg : ((algebraMap (E1 N) D).comp (incl N)).IsIntegralElem
      (g (incl N (generator N))))
    {z : C} (hz : IsPrimitiveRoot z p)
    (u : L →+* W) (w : PowerSeries C →+* W)
    (hu : ∀ a : E1 N, u a.val = algebraMap (E1 N) W a)
    (hw : ∀ a : PowerSeries K, u (a : L) =
      w (expand p hp.ne_zero (PowerSeries.map (algebraMap K C) a)))
    (e : Option (Fin p) ≃ (D →ₐ[E1 N] W))
    (wi : Function.Injective w)
    (ef : ∀ i, w (branch hp.ne_zero z F i) = e i (g (first N)))
    (eg : ∀ i, w (branch hp.ne_zero z (G N) i) = e i (g (second N)))
    (h : PowerSeries K) (hh : TraceZeroM N h) : TraceZeroM N (T p h) := by
  obtain ⟨hm, hi, ht⟩ := hh
  let x : E1 N := ⟨_, hm⟩
  let y := p • Algebra.trace (E1 N) D (g x)
  have hy : (T p h : L) = (y : L) := by
    apply u.injective
    rw [hu y, hw, branchSum hp hne hz, map_nsmul, map_sum]
    unfold y
    rw [map_nsmul, trace_eq_sum_embeddings W]
    apply congrArg (fun a : W => p • a)
    apply Fintype.sum_equiv e
    intro i
    obtain ⟨v, hv⟩ := branchLift hp.ne_zero hz w wi i
    have eq : v.comp (E1 N).val.toRingHom = (e i).toRingHom.comp g := by
      apply agreeGenerators
      · exact (hv F).trans (ef i)
      · exact (hv (G N)).trans (eg i)
    exact (hv h).symm.trans (DFunLike.congr_fun eq x)
  have hiy : (incl N).IsIntegralElem y := by
    apply integralTransfer (incl N) g _ x _ p
    · exact onBase _ (g.comp (incl N)) hg
    · exact RingHom.IsIntegralElem.of_map (g := (E1 N).val.toRingHom)
        (E1 N).val.injective hi
  have hty : Algebra.trace (E0 N) (E1 N) y = 0 := by
    change Algebra.trace (E0 N) (E1 N) x = 0 at ht
    unfold y
    rw [map_nsmul, squareTrace b c f g hs hb, ht, map_zero, map_zero, smul_zero]
  unfold TraceZeroM
  rw [hy]
  exact ⟨y.property, hiy.map (E1 N).val.toRingHom, hty⟩

end Monsky

end

section

namespace Monsky
open Finset PowerSeries

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def parts (n : ℕ) : Finset Quad :=
  ((antidiagonal n).sigma fun ij =>
    ij.1.divisorsAntidiagonal ×ˢ ij.2.divisorsAntidiagonal).image
      (fun t => (t.2.1.1, t.2.2.1, t.2.1.2, t.2.2.2))

theorem parts_iff {n a b x y : ℕ} :
    (a,b,x,y) ∈ parts n ↔ a*x + b*y = n ∧ 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y := by
  simp only [parts, mem_image, Sigma.exists, Prod.exists, mem_sigma, mem_product,
    Nat.mem_divisorsAntidiagonal, Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq]
  constructor
  · rintro ⟨i,j,a,x,b,y,⟨h,⟨rfl,hi⟩,rfl,hj⟩,rfl,rfl,rfl,rfl⟩
    simp only [ne_eq, mul_eq_zero, not_or] at hi hj
    exact ⟨h, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h,ha,hb,hx,hy⟩
    exact ⟨_,_,a,x,b,y,⟨h,⟨rfl,by positivity⟩,rfl,by positivity⟩,rfl,rfl,rfl,rfl⟩

noncomputable def sigZ (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : ℤ)^k

theorem sigZ_coeff (k n : ℕ) :
    coeff n (sigZ k) = ∑ d ∈ n.divisors, (d : ℤ)^k := coeff_mk _ _

theorem conv_parts (n : ℕ) :
    coeff n (sigZ 1 ^ 2) = ∑ t ∈ parts n, (t.1 : ℤ)*t.2.1 := by
  rw [pow_two, coeff_mul, parts, sum_image, sum_sigma]
  · refine sum_congr rfl fun ij _ => ?_
    rw [sum_product]
    simp only [sigZ_coeff, pow_one, sum_mul_sum]
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => ∑ b ∈ ij.2.divisorsAntidiagonal,
      (a : ℤ) * b.1)]
    exact sum_congr rfl fun a _ => (Nat.sum_divisorsAntidiagonal
      (fun b _ => (a : ℤ) * b) (n := ij.2)).symm
  · rintro ⟨⟨i,j⟩,⟨a,x⟩,⟨b,y⟩⟩ hi ⟨⟨k,l⟩,⟨c,z⟩,⟨d,w⟩⟩ hj he
    simp only [mem_coe, mem_sigma, mem_product, Nat.mem_divisorsAntidiagonal, Prod.mk.injEq]
      at hi hj he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    have : i = k := hi.2.1.1.symm.trans hj.2.1.1
    have : j = l := hi.2.2.1.symm.trans hj.2.2.1
    subst k l
    rfl

def wt (a b : ℕ) : ℤ := (a : ℤ)^2 + a*b + (b : ℤ)^2

def cost (t : Quad) := wt t.1 t.2.1

def tax (t : Quad) : ℤ := 2 * (t.1 : ℤ)*t.2.1

set_option maxHeartbeats 800000 in
theorem paired_cost (n : ℕ) :
    ∑ t ∈ (parts n).filter (fun t => t.2.2.1 ≠ t.2.2.2), cost t =
    ∑ t ∈ (parts n).filter (fun t => t.1 ≠ t.2.1), (cost t - tax t) := by
  refine sum_nbij'
    (fun (a,b,x,y) => if x > y then (a,a+b,x-y,y) else (a+b,b,x,y-x))
    (fun (a,b,x,y) => if a < b then (a,b-a,x+y,y) else (a-b,b,x,x+y))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ h
    simp only [mem_filter, parts_iff] at h
    dsimp only
    split <;> simp only [mem_filter, parts_iff] <;>
      refine ⟨⟨?_, by omega, by omega, by omega, by omega⟩, by omega⟩ <;>
      first
      | nlinarith [h.1.1, Nat.sub_add_cancel (show y ≤ x by omega)]
      | nlinarith [h.1.1, Nat.sub_add_cancel (show x ≤ y by omega)]
  · rintro ⟨a,b,x,y⟩ h
    simp only [mem_filter, parts_iff] at h
    dsimp only
    split <;> simp only [mem_filter, parts_iff] <;>
      refine ⟨⟨?_, by omega, by omega, by omega, by omega⟩, by omega⟩ <;>
      first
      | nlinarith [h.1.1, Nat.sub_add_cancel (show a ≤ b by omega)]
      | nlinarith [h.1.1, Nat.sub_add_cancel (show b ≤ a by omega)]
  · rintro ⟨a,b,x,y⟩ h
    simp only [mem_filter, parts_iff] at h
    dsimp only
    split <;> dsimp only <;> split <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega
  · rintro ⟨a,b,x,y⟩ h
    simp only [mem_filter, parts_iff] at h
    dsimp only
    split <;> dsimp only <;> split <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega
  · rintro ⟨a,b,x,y⟩ _
    dsimp only
    split <;> simp only [cost, tax, wt, Nat.cast_add] <;> ring

end Monsky

end

section

namespace Monsky
open PowerSeries Finset

theorem split_sum (d : ℕ) (hd : 0 < d) :
    6 * ∑ a ∈ Ico 1 d, wt a (d-a) = 5 * (d : ℤ)^3 + d - 6 * (d : ℤ)^2 := by
  have aux (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ d) :
      6 * ∑ a ∈ Ico 1 m, wt a (d-a) =
        (m : ℤ)*(m-1)*(2*m-1) - 3*d*m*(m-1) + 6*(m-1)*d^2 := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm, mul_add, ih (by omega), wt, Nat.cast_sub (by omega)]
      push_cast
      ring
  rw [aux d hd le_rfl]
  ring

theorem diagX (n : ℕ) :
    6 * ∑ t ∈ (parts n).filter (fun t => t.2.2.1 = t.2.2.2), cost t =
    ∑ d ∈ n.divisors, (5 * (d : ℤ)^3 + d - 6 * (d : ℤ)^2) := by
  let s := n.divisorsAntidiagonal.sigma fun t => Ico 1 t.1
  have e : ∑ t ∈ (parts n).filter (fun t => t.2.2.1 = t.2.2.2), cost t =
      ∑ t ∈ s, wt t.2 (t.1.1-t.2) := by
    refine sum_nbij' (fun (a,b,x,_) => ⟨(a+b,x),a⟩)
      (fun t => (t.2,t.1.1-t.2,t.1.2,t.1.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b,x,y⟩ h
      simp only [mem_filter, parts_iff] at h
      obtain ⟨⟨rfl,ha,hb,hx,_⟩,rfl⟩ := h
      simp only [s, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Ico]
      exact ⟨⟨add_mul _ _ _,by positivity⟩,ha,by omega⟩
    · rintro ⟨⟨d,x⟩,a⟩ h
      simp only [s, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Ico] at h
      have hne := h.1.2
      rw [← h.1.1, ne_eq, mul_eq_zero, not_or] at hne
      simp only [mem_filter, parts_iff]
      rw [← add_mul, Nat.add_sub_of_le h.2.2.le]
      exact ⟨⟨h.1.1, h.2.1,by omega,by omega,by omega⟩,trivial⟩
    · rintro ⟨a,b,x,y⟩ h
      simp only [mem_filter] at h
      simp [h.2]
    · rintro ⟨⟨d,x⟩,a⟩ h
      simp only [s, mem_sigma, mem_Ico] at h
      simp [Nat.add_sub_of_le h.2.2.le]
    · rintro ⟨a,b,x,y⟩ _
      simp [cost]
  rw [e, sum_sigma, mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ =>
    6 * ∑ a ∈ Ico 1 d, wt a (d-a))]
  exact sum_congr rfl fun d hd => split_sum d (Nat.pos_of_mem_divisors hd)

theorem diagA (n : ℕ) :
    6 * ∑ t ∈ (parts n).filter (fun t => t.1 = t.2.1), (cost t - tax t) =
    ∑ d ∈ n.divisors, (6 * (n : ℤ)*d - 6 * (d : ℤ)^2) := by
  let s := n.divisorsAntidiagonal.sigma fun t => Ico 1 t.2
  have e : ∑ t ∈ (parts n).filter (fun t => t.1 = t.2.1), (cost t - tax t) =
      ∑ t ∈ s, (t.1.1 : ℤ)^2 := by
    refine sum_nbij' (fun (a,_,x,y) => ⟨(a,x+y),x⟩)
      (fun t => (t.1.1,t.1.1,t.2,t.1.2-t.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b,x,y⟩ h
      simp only [mem_filter, parts_iff] at h
      obtain ⟨⟨rfl,ha,_,hx,hy⟩,rfl⟩ := h
      simp only [s, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Ico]
      exact ⟨⟨mul_add _ _ _,by positivity⟩,hx,by omega⟩
    · rintro ⟨⟨d,m⟩,x⟩ h
      simp only [s, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Ico] at h
      have hne := h.1.2
      rw [← h.1.1, ne_eq, mul_eq_zero, not_or] at hne
      simp only [mem_filter, parts_iff]
      rw [← mul_add, Nat.add_sub_of_le h.2.2.le]
      exact ⟨⟨h.1.1,by omega,by omega,h.2.1,by omega⟩,trivial⟩
    · rintro ⟨a,b,x,y⟩ h
      simp only [mem_filter] at h
      simp [h.2]
    · rintro ⟨⟨d,m⟩,x⟩ h
      simp only [s, mem_sigma, mem_Ico] at h
      simp [Nat.add_sub_of_le h.2.2.le]
    · rintro ⟨a,b,x,y⟩ h
      simp only [mem_filter] at h
      simp only [cost,tax,wt,h.2]
      ring
  rw [e, sum_sigma, mul_sum, Nat.sum_divisorsAntidiagonal (fun d m =>
    6 * ∑ _ ∈ Ico 1 m, (d : ℤ)^2)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
  have hm := Nat.mul_div_cancel' hd
  have hp : 1 ≤ n / d := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; exact hn hm.symm)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  have he : (d : ℤ) * (n/d : ℕ) = n := by exact_mod_cast hm
  linear_combination 6 * (d : ℤ) * he

theorem convolution (n : ℕ) :
    12 * coeff n (sigZ 1 ^ 2) =
      5 * coeff n (sigZ 3) + coeff n (sigZ 1) - 6 * n * coeff n (sigZ 1) := by
  have ex := sum_filter_add_sum_filter_not (parts n) (fun t => t.2.2.1 = t.2.2.2) cost
  have ea := sum_filter_add_sum_filter_not (parts n) (fun t => t.1 = t.2.1)
    (fun t => cost t - tax t)
  rw [← paired_cost, sum_sub_distrib (s := parts n)] at ea
  have eq : ∑ t ∈ parts n, tax t = 2 * coeff n (sigZ 1 ^ 2) := by
    rw [conv_parts, mul_sum]
    simp only [tax, mul_assoc]
  rw [eq, sum_sub_distrib] at ea
  have hx := diagX n
  have ha := diagA n
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hx ha
  rw [sigZ_coeff, sigZ_coeff]
  simp only [pow_one]
  linear_combination 6 * ea - 6 * ex + hx - ha

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 Finset PowerSeries

theorem chi_cast (d : ℕ) : chi d = (d : K) := by
  rw [chi, ← ZMod.natCast_mod d 3]
  have h : d % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize d % 3 = r at *
  interval_cases r <;> decide

theorem theta_eq (n : ℕ) : fCoeff n = (n : K) * coeff n
    (PowerSeries.map (Int.castRingHom K) (sigZ 1)) := by
  simp only [fCoeff, chi_cast, coeff_map, sigZ_coeff, map_sum, map_natCast, pow_one]
  by_cases hn : 3 ∣ n
  · rw [if_pos hn, (ZMod.natCast_eq_zero_iff _ _).mpr hn, zero_mul]
  rw [if_neg hn, mul_sum]
  conv_lhs => rw [← Nat.sum_div_divisors n (fun d => (d : K))]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd0 : (d : K) ≠ 0 := fun h => hn (dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp h) hd')
  have hd2 : (d : K) * d = 1 :=
    (by decide : ∀ x : K, x ≠ 0 → x * x = 1) _ hd0
  apply mul_right_cancel₀ hd0
  rw [mul_assoc, hd2, mul_one, ← Nat.cast_mul, Nat.div_mul_cancel hd']

theorem cube_expand (A : PowerSeries K) : A ^ 3 = expand 3 (by decide) A := by
  have h : frobenius K 3 = RingHom.id K := by
    ext x
    exact ZMod.pow_card x
  have e : PowerSeries.map (frobenius K 3) (expand 3 (by decide) A) = A ^ 3 :=
    MvPowerSeries.map_frobenius_expand 3 (by decide)
  rw [h] at e
  simpa using e.symm

theorem sigma_cube : PowerSeries.map (Int.castRingHom K) (sigZ 3) =
    PowerSeries.map (Int.castRingHom K) (sigZ 1) := by
  ext n
  simp only [coeff_map, sigZ_coeff, map_sum, map_pow, map_natCast, ZMod.pow_card, pow_one]

def part (d : ℕ) : ℤ := (5*(d : ℤ)^3 + 7*(d : ℤ)^5)/12

theorem part_spec (d : ℕ) : 12 * part d = 5*(d : ℤ)^3 + 7*(d : ℤ)^5 := by
  apply Int.mul_ediv_cancel_of_dvd
  change ((12 : ℕ) : ℤ) ∣ _
  rw [← CharP.intCast_eq_zero_iff (ZMod 12) 12]
  push_cast
  exact (by decide : ∀ x : ZMod 12, 5*x^3+7*x^5=0) d

def third (d : ℕ) : ℤ := if 3 ∣ d then ↑(d/3) else 0

theorem third_sum (n : ℕ) :
    ∑ d ∈ n.divisors, third d = coeff n (expand 3 (by decide) (sigZ 1)) := by
  rw [coeff_expand, sigZ_coeff]
  simp only [third, ← sum_filter, pow_one]
  split_ifs with h
  · refine sum_nbij' (fun d => d/3) (fun d => 3*d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hd3⟩ := mem_filter.mp hd
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
      rw [Nat.mem_divisors]
      obtain ⟨k,rfl⟩ := hd3
      obtain ⟨m,rfl⟩ := hd
      simp only [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at *
      exact ⟨dvd_mul_right _ _,fun e => hn (by rw [e,mul_zero])⟩
    · intro d hd
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
      rw [mem_filter, Nat.mem_divisors]
      exact ⟨⟨by simpa [Nat.mul_div_cancel' h] using Nat.mul_dvd_mul_left 3 hd,
        fun e => hn (by simp [e])⟩,dvd_mul_right _ _⟩
    · exact fun d hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
    · exact fun d _ => Nat.mul_div_cancel_left _ (by decide)
    · exact fun _ _ => rfl
  · refine sum_eq_zero fun d hd => ?_
    obtain ⟨hd,hd3⟩ := mem_filter.mp hd
    exact (h (dvd_trans hd3 (Nat.mem_divisors.mp hd).1)).elim

theorem residue18 (d : ℕ) :
    10*(d : ZMod 18)^3 + 7*(d : ZMod 18)^5 + d = 12*(third d : ZMod 18) := by
  unfold third
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    push_cast
    exact (by decide : ∀ x : ZMod 18, 10*(3*x)^3+7*(3*x)^5+3*x=12*x) m
  · rw [Int.cast_zero, mul_zero]
    have hn : ¬3 ∣ d % 18 := by omega
    rw [← ZMod.natCast_mod d 18]
    have hm := Nat.mod_lt d (by decide : 0 < 18)
    generalize d % 18 = m at *
    interval_cases m <;> first | decide | omega

end Monsky

end

section

namespace Monsky
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries PowerSeries

noncomputable def linearTerm : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, part d

noncomputable def deltaZ : PowerSeries ℤ :=
  linearTerm + 100 * sigZ 3 ^ 2 + 8000 * sigZ 3 ^ 3 - 147 * sigZ 5 ^ 2

theorem linearTerm_spec :
    12 * linearTerm = 5 * sigZ 3 + 7 * sigZ 5 := by
  ext n
  rw [show (12 : PowerSeries ℤ) = C (12 : ℤ) by simp,
      show (5 : PowerSeries ℤ) = C (5 : ℤ) by simp,
      show (7 : PowerSeries ℤ) = C (7 : ℤ) by simp]
  simp only [map_add, coeff_C_mul, linearTerm, coeff_mk, sigZ_coeff, Finset.mul_sum, part_spec,
    Finset.sum_add_distrib]

theorem deltaZ_identity :
    1728 * deltaZ = (1 + 240 * sigZ 3)^3 - (1 - 504 * sigZ 5)^2 := by
  unfold deltaZ
  linear_combination 144 * linearTerm_spec

noncomputable def complexLift := PowerSeries.map (Int.castRingHom ℂ)

theorem sig_complex (k n : ℕ) :
    coeff n (complexLift (sigZ k)) = ArithmeticFunction.sigma k n := by
  simp [complexLift, coeff_map, sigZ_coeff, ArithmeticFunction.sigma_apply]

theorem fourier4 : qExpansion 1 E₄ = 1 + 240 * complexLift (sigZ 3) := by
  ext n
  rw [show (240 : PowerSeries ℂ) = C (240 : ℂ) by rw [map_ofNat],
    map_add, coeff_C_mul, sig_complex, PowerSeries.coeff_one,
    E_qExpansion_coeff _ ⟨2,rfl⟩, show bernoulli 4 = -1/30 by decide +kernel]
  by_cases h : n = 0 <;> norm_num [h]

theorem fourier6 : qExpansion 1 E₆ = 1 - 504 * complexLift (sigZ 5) := by
  ext n
  rw [show (504 : PowerSeries ℂ) = C (504 : ℂ) by rw [map_ofNat],
    map_sub, coeff_C_mul, sig_complex, PowerSeries.coeff_one,
    E_qExpansion_coeff _ ⟨3,rfl⟩, show bernoulli 6 = 1/42 by decide +kernel]
  by_cases h : n = 0 <;> norm_num [h]

theorem fourierDelta : qExpansion 1 ModularForm.discriminant = complexLift deltaZ := by
  have he : (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) =
      (E₄.pow 3 : ℍ → ℂ) - (E₆.pow 2 : ℍ → ℂ) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant,
      discriminant_eq_E₄_cube_sub_E₆_sq, Pi.sub_apply, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have hh := congrArg (qExpansion 1) he
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      smul_eq_C_mul, fourier4, fourier6, CuspForm.coe_discriminant] at hh
  apply mul_left_cancel₀ (show C (1728 : ℂ) ≠ 0 by intro h; have hh := congrArg PowerSeries.constantCoeff h; norm_num at hh)
  have hi := congrArg complexLift deltaZ_identity
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at hi
  rw [map_ofNat] at hh ⊢
  exact hh.trans hi.symm

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 Finset PowerSeries UpperHalfPlane

theorem residue_sum (n : ℕ) :
    (10 : ZMod 18) * ↑(coeff n (sigZ 3)) + 7 * ↑(coeff n (sigZ 5)) + ↑(coeff n (sigZ 1)) =
    12 * ↑(coeff n (expand 3 (by decide) (sigZ 1))) := by
  rw [← third_sum]
  simp only [sigZ_coeff, Int.cast_sum, Int.cast_pow, Int.cast_natCast, pow_one, mul_sum,
    ← sum_add_distrib, residue18]

theorem integral_relation (n : ℕ) :
    18 ∣ 6 * (2 * coeff n linearTerm + 2 * coeff n (sigZ 1 ^ 2) +
      n * coeff n (sigZ 1) - 2 * coeff n (expand 3 (by decide) (sigZ 1))) := by
  have h : 12 * coeff n linearTerm = 5 * coeff n (sigZ 3) + 7 * coeff n (sigZ 5) := by
    simp only [linearTerm, coeff_mk, sigZ_coeff, mul_sum, part_spec, sum_add_distrib]
  have eq : 6 * (2 * coeff n linearTerm + 2 * coeff n (sigZ 1 ^ 2) +
      n * coeff n (sigZ 1) - 2 * coeff n (expand 3 (by decide) (sigZ 1))) =
      10 * coeff n (sigZ 3) + 7 * coeff n (sigZ 5) + coeff n (sigZ 1) -
      12 * coeff n (expand 3 (by decide) (sigZ 1)) := by
    linear_combination h + convolution n
  rw [eq]
  change ((18 : ℕ) : ℤ) ∣ _
  rw [← CharP.intCast_eq_zero_iff (ZMod 18) 18]
  push_cast
  exact sub_eq_zero.mpr (residue_sum n)

noncomputable def reduce3 := PowerSeries.map (Int.castRingHom K)

theorem reduced_linear (n : ℕ) :
    coeff n (reduce3 linearTerm) + coeff n (reduce3 (sigZ 1) ^ 2) =
      fCoeff n + coeff n (reduce3 (sigZ 1) ^ 3) := by
  have hd := integral_relation n
  rw [show (18 : ℤ) = 6 * 3 by decide, mul_dvd_mul_iff_left (by decide : (6 : ℤ) ≠ 0)] at hd
  change ((3 : ℕ) : ℤ) ∣ _ at hd
  rw [← CharP.intCast_eq_zero_iff K 3] at hd
  push_cast at hd
  rw [theta_eq, cube_expand, ← map_pow, reduce3, ← PowerSeries.map_expand]
  simp only [coeff_map, Int.coe_castRingHom]
  have hl : ∀ a b c d : K, 2*a+2*b+c-2*d=0 → a+b=c+d := by decide
  exact hl _ _ _ _ hd

theorem delta_mod_three : reduce3 deltaZ = F := by
  have t : (3 : PowerSeries K) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := K)) (show (3 : K) = 0 by decide)
  have h₁ : (100 : PowerSeries K) = 1 := by linear_combination 33 * t
  have h₂ : (8000 : PowerSeries K) = -1 := by linear_combination 2667 * t
  have h₃ : (147 : PowerSeries K) = 0 := by linear_combination 49 * t
  have hσ : reduce3 (sigZ 3) = reduce3 (sigZ 1) := sigma_cube
  simp only [deltaZ, map_add, map_sub, map_mul, map_pow, map_ofNat, hσ, h₁, h₂, h₃,
    one_mul, neg_one_mul, zero_mul, sub_zero]
  ext n
  rw [map_add, map_add, map_neg, reduced_linear, add_neg_cancel_right, F, coeff_mk]

theorem delta_coeff (n : ℕ) :
    coeff n (qExpansion 1 ModularForm.discriminant) = (↑(coeff n deltaZ) : ℂ) ∧
    fCoeff n = (↑(coeff n deltaZ) : K) := by
  constructor
  · rw [fourierDelta, complexLift, coeff_map]
    rfl
  · rw [← coeff_mk n fCoeff, ← show F = PowerSeries.mk fCoeff from rfl,
      ← delta_mod_three, reduce3, coeff_map]
    rfl

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

theorem coeff_F_zero : coeff 0 F = 0 := by rw [F, coeff_mk]; decide
theorem coeff_F_one : coeff 1 F = 1 := by rw [F, coeff_mk]; decide
theorem coeff_F_four : coeff 4 F = 1 := by rw [F, coeff_mk]; decide

theorem order_F : F.order = 1 := by
  rw [← Nat.cast_one (R := ℕ∞), order_eq_nat]
  exact ⟨coeff_F_one ▸ one_ne_zero, fun i hi => by
    rw [show i = 0 by omega, coeff_F_zero]⟩

theorem expand_F {p : ℕ} (hp : p ≠ 0) : expand p hp F = G p := by
  ext n
  rw [coeff_expand]
  simp only [G, F, coeff_mk]

theorem order_G {p : ℕ} (hp : p ≠ 0) : (G p).order = p := by
  rw [← expand_F hp, order_expand, order_F, nsmul_one]

theorem positive_trans {A : PowerSeries K} (ha : A ≠ 0) (h0 : constantCoeff A = 0) :
    Transcendental K (A : L) := by
  intro h
  let i := algebraMap (PowerSeries K) L
  have hi : Function.Injective i := IsFractionRing.injective (PowerSeries K) L
  apply minpoly.coeff_zero_ne_zero h.isIntegral (show (A : L) ≠ 0 from
    fun e => ha (hi (e.trans (map_zero i).symm)))
  have he' : Polynomial.aeval A (minpoly K (A : L)) = 0 := by
    apply hi
    have hc : i.comp (algebraMap K (PowerSeries K)) = algebraMap K L := by
      apply RingHom.ext
      intro r
      rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hc, map_zero, ← Polynomial.aeval_def]
    exact minpoly.aeval K (A : L)
  have he := congrArg (constantCoeff (R := K)) he'
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, h0, map_zero] at he
  have hc : (constantCoeff (R := K)).comp (algebraMap K (PowerSeries K)) = RingHom.id K := by
    apply RingHom.ext
    intro x
    exact constantCoeff_C x
  rw [hc] at he
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact he

theorem F_trans : Transcendental K (F : L) := by
  refine positive_trans ?_ (by rw [← coeff_zero_eq_constantCoeff, coeff_F_zero])
  intro h
  have e := coeff_F_one
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem G_trans {p : ℕ} (hp : p ≠ 0) : Transcendental K (G p : L) := by
  rw [← expand_F hp]
  refine positive_trans ?_ (by rw [constantCoeff_expand, ← coeff_zero_eq_constantCoeff, coeff_F_zero])
  intro h
  have e := coeff_expand_mul p hp F 1
  rw [h,map_zero,coeff_F_one] at e
  exact zero_ne_one e

variable {p : ℕ} {C : Type} [Field C] [Algebra K C] {z : C}

theorem branch_first (hp : p.Prime) (i : Option (Fin p)) :
    coeff 1 (branch hp.ne_zero z F i) = i.elim 0 (fun j => z ^ j.val) := by
  cases i with
  | none =>
    rw [branch, coeff_expand_of_not_dvd _ _ _ hp.not_dvd_one]
    rfl
  | some j =>
    rw [branch, coeff_rescale, coeff_map, coeff_F_one, pow_one, map_one, mul_one]
    rfl

theorem branch_injective (hp : p.Prime) (hz : IsPrimitiveRoot z p) :
    Function.Injective (branch hp.ne_zero z F) := by
  intro i j h
  have e := congrArg (coeff 1) h
  rw [branch_first hp, branch_first hp] at e
  cases i <;> cases j
  · rfl
  · exact False.elim (pow_ne_zero _ (hz.ne_zero hp.ne_zero) e.symm)
  · exact False.elim (pow_ne_zero _ (hz.ne_zero hp.ne_zero) e)
  · exact congrArg some (Fin.ext (hz.pow_inj (Fin.isLt _) (Fin.isLt _) e))

theorem roots_exist (hp : p.Prime) (hne : p ≠ 3) :
    ∃ z : AlgebraicClosure K, IsPrimitiveRoot z p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn : (p : AlgebraicClosure K) * p = 1 := by
    simpa using congrArg (algebraMap K (AlgebraicClosure K)) (charFactor hp hne)
  let : NeZero (p : AlgebraicClosure K) := ⟨fun h => by simp [h] at hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

end Monsky

end

section

namespace Monsky
open Polynomial

variable {p : ℕ} {E : Type} [Field E]

noncomputable def orbitPoly (r : Option (Fin p) → E) : Polynomial E :=
  ∏ i, (X - C (r i))

theorem orbit_monic (r : Option (Fin p) → E) : (orbitPoly r).Monic :=
  monic_prod_X_sub_C _ _

theorem orbit_degree (r : Option (Fin p) → E) : (orbitPoly r).natDegree = p+1 := by
  rw [orbitPoly, natDegree_finsetProd_X_sub_C_eq_card]
  simp

theorem orbit_root (r : Option (Fin p) → E) (x : E) :
    (orbitPoly r).IsRoot x ↔ ∃ i, x = r i := by
  classical
  rw [orbitPoly, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, Finset.mem_univ, true_and]

theorem orbit_separable {r : Option (Fin p) → E} (hr : Function.Injective r) :
    (orbitPoly r).Separable := separable_prod_X_sub_C_iff.mpr hr

theorem orbit_dichotomy {r : Option (Fin p) → E} (hr : Function.Injective r)
    {Q : Polynomial E} (hQ : Q ∣ orbitPoly r) (ha : Q.IsRoot (r none))
    (hc : ∀ i j, Q.IsRoot (r (some i)) → Q.IsRoot (r (some j))) :
    Q.natDegree = 1 ∨ Q.natDegree = p+1 := by
  classical
  have hn := (orbit_monic r).ne_zero
  have hq : Q ≠ 0 := ne_zero_of_dvd_ne_zero hn hQ
  have hs : (orbitPoly r).Splits := Splits.prod fun i _ => Splits.X_sub_C _
  have hd := (hs.of_dvd hn hQ).natDegree_eq_card_roots
  have hnd := nodup_roots ((orbit_separable hr).of_dvd hQ)
  have hm : r none ∈ Q.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hq).mpr ha)
  by_cases h : ∃ i, Q.IsRoot (r (some i))
  · right
    obtain ⟨i,hi⟩ := h
    apply le_antisymm ((natDegree_le_of_dvd hQ hn).trans (orbit_degree r).le)
    rw [hd, ← Multiset.toFinset_card_of_nodup hnd]
    have he : Finset.univ.image r ⊆ Q.roots.toFinset := by
      intro a ha'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha'
      cases j with
      | none => exact hm
      | some j => exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (hc i j hi))
    simpa [Finset.card_image_of_injective _ hr] using Finset.card_le_card he
  · left
    have he : Q.roots.toFinset = {r none} := by
      ext a
      rw [Finset.mem_singleton]
      refine ⟨fun h' => ?_,fun e => e.symm ▸ hm⟩
      have hmem := Multiset.mem_toFinset.mp h'
      obtain ⟨i,rfl⟩ := (orbit_root r a).mp
        ((mem_roots hn).mp (Multiset.subset_of_le (roots.le_of_dvd hn hQ) hmem))
      cases i with
      | none => rfl
      | some i => exact (h ⟨i,(mem_roots hq).mp hmem⟩).elim
    rw [hd, ← Multiset.toFinset_card_of_nodup hnd, he, Finset.card_singleton]

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

variable {p : ℕ} {C : Type} [Field C] [Algebra K C] {z : C}

noncomputable def ramify (C : Type) [Field C] [Algebra K C] (hp : p ≠ 0) :
    L →+* LaurentSeries C :=
  IsFractionRing.lift (show Function.Injective
    ((algebraMap (PowerSeries C) (LaurentSeries C)).comp
    ((expand p hp).toRingHom.comp (PowerSeries.map (algebraMap K C)))) from
      (IsFractionRing.injective _ _).comp
        ((expandInj hp).comp (PowerSeries.map_injective _ (algebraMap K C).injective)))

theorem ramify_series (hp : p ≠ 0) (a : PowerSeries K) :
    ramify C hp (a : L) = (expand p hp (PowerSeries.map (algebraMap K C) a) :
      PowerSeries C) := by
  exact IsFractionRing.lift_algebraMap _ a

noncomputable def rootList (hp : p ≠ 0) (z : C) (i : Option (Fin p)) : LaurentSeries C :=
  branch hp z F i

theorem rootList_none (hp : p ≠ 0) : rootList hp z none = ramify C hp (G p : L) := by
  rw [ramify_series, ← expand_F hp, PowerSeries.map_expand]
  rfl

theorem rootList_inj (hp : p.Prime) (hz : IsPrimitiveRoot z p) :
    Function.Injective (rootList hp.ne_zero z) :=
  (IsFractionRing.injective (PowerSeries C) (LaurentSeries C)).comp (branch_injective hp hz)

theorem rotate (hp : p.Prime) (hz : IsPrimitiveRoot z p) (i j : Fin p) :
    ∃ v : LaurentSeries C →+* LaurentSeries C,
      v.comp (ramify C hp.ne_zero) = ramify C hp.ne_zero ∧
      v (rootList hp.ne_zero z (some i)) = rootList hp.ne_zero z (some j) := by
  let c := z ^ j.val / z ^ i.val
  have hi := pow_ne_zero i.val (hz.ne_zero hp.ne_zero)
  have hn : c ≠ 0 := div_ne_zero (pow_ne_zero _ (hz.ne_zero hp.ne_zero)) hi
  have hc : c ^ p = 1 := by
    rw [show c = z ^ j.val / z ^ i.val from rfl, div_pow, ← pow_mul, ← pow_mul, mul_comm j.val, mul_comm i.val,
      pow_mul, pow_mul, hz.pow_eq_one, one_pow, one_pow, div_one]
  let v : LaurentSeries C →+* LaurentSeries C :=
    IsFractionRing.lift (show Function.Injective
      ((algebraMap (PowerSeries C) (LaurentSeries C)).comp (rescale c)) from
        (IsFractionRing.injective _ _).comp (rescale_injective hn))
  have hv (a : PowerSeries C) : v (a : LaurentSeries C) = (rescale c a : PowerSeries C) :=
    IsFractionRing.lift_algebraMap _ a
  refine ⟨v, ?_, ?_⟩
  · apply IsFractionRing.ringHom_ext (A := PowerSeries K)
    intro a
    change v (ramify C hp.ne_zero (a : L)) = ramify C hp.ne_zero (a : L)
    rw [ramify_series, hv]
    apply congrArg (algebraMap (PowerSeries C) (LaurentSeries C))
    ext n
    rw [coeff_rescale]
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      rw [pow_mul,hc,one_pow,one_mul]
    · rw [coeff_expand_of_not_dvd _ _ _ h, mul_zero]
  · unfold rootList
    rw [hv]
    apply congrArg (algebraMap (PowerSeries C) (LaurentSeries C))
    ext n
    simp only [branch, coeff_rescale, ← mul_assoc, ← mul_pow, c, div_mul_cancel₀ _ hi]

variable {E : Type} [Field E] [Algebra E L]

theorem degree_dichotomy (hp : p.Prime) (hz : IsPrimitiveRoot z p)
    (P : Polynomial E)
    (hs : P.map ((ramify C hp.ne_zero).comp (algebraMap E L)) =
      orbitPoly (rootList hp.ne_zero z)) :
    IsIntegral E (G p : L) ∧ IsSeparable E (G p : L) ∧
    ((G p : L) ∈ (algebraMap E L).range ∨
      Module.finrank E (IntermediateField.adjoin E {(G p : L)}) = p+1) := by
  let u := ramify C hp.ne_zero
  let f := u.comp (algebraMap E L)
  have hm : P.Monic := Polynomial.monic_map_iff.mp (hs.symm ▸ orbit_monic _)
  have he : Polynomial.aeval (G p : L) P = 0 := by
    apply u.injective
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, ← Polynomial.eval_map]
    change (P.map f).IsRoot (u (G p : L))
    rw [show P.map f = _ from hs]
    exact (orbit_root _ _).mpr ⟨none, (rootList_none _).symm⟩
  have hi : IsIntegral E (G p : L) := ⟨P,hm,he⟩
  have hd := minpoly.dvd E (G p : L) he
  have hsep : P.Separable := (Polynomial.separable_map f).mp
    (by rw [show P.map f = _ from hs]; exact orbit_separable (rootList_inj hp hz))
  refine ⟨hi,hsep.of_dvd hd,?_⟩
  rw [← minpoly.natDegree_eq_one_iff, IntermediateField.adjoin.finrank hi,
    ← Polynomial.natDegree_map f]
  apply orbit_dichotomy (rootList_inj hp hz)
  · rw [← hs]
    exact Polynomial.map_dvd _ hd
  · rw [rootList_none]
    change (Polynomial.map (u.comp _) _).IsRoot (u (G p : L))
    rw [← Polynomial.map_map, Polynomial.IsRoot.def, Polynomial.eval_map_apply,
      Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  · intro i j h
    obtain ⟨v,hv,hr⟩ := rotate hp hz i j
    have hvf : v.comp f = f := by
      rw [show f = (ramify C hp.ne_zero).comp (algebraMap E L) from rfl,
        ← RingHom.comp_assoc, hv]
    have hx := h.map (f := v)
    rw [Polynomial.map_map, hvf, hr] at hx
    exact hx

end Monsky

end

section

namespace Monsky
open PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups

variable {R : Type} [CommRing R]

theorem delta_divides {D H : PowerSeries R} (hd : constantCoeff D = 0)
    (hu : coeff 1 D = 1) (hh : constantCoeff H = 0) : D ∣ H := by
  obtain ⟨A,hA⟩ := PowerSeries.X_dvd_iff.mpr hd
  obtain ⟨B,hB⟩ := PowerSeries.X_dvd_iff.mpr hh
  have h₀ : constantCoeff A = 1 := by
    rw [hA] at hu
    rw [← coeff_zero_eq_constantCoeff, ← coeff_X_pow_mul A 1 0]
    simpa only [pow_one,zero_add] using hu
  exact ⟨invOfUnit A 1 * B, by rw [hA, hB, mul_assoc, ← mul_assoc A, mul_invOfUnit A 1 h₀,
    one_mul]⟩

theorem weight_step (ρ : R →+* ℂ)
    {D E : PowerSeries R} (hd : constantCoeff D = 0) (hu : coeff 1 D = 1)
    (he : constantCoeff E = 1)
    (hD : PowerSeries.map ρ D = qExpansion 1 ModularForm.discriminant)
    (hE : PowerSeries.map ρ E = (qExpansion 1 E₄)^3)
    (n : ℕ) (f : ModularForm 𝒮ℒ (12 * (n : ℤ))) {H : PowerSeries R}
    (hf : PowerSeries.map ρ H = qExpansion 1 f) :
    ∃ B : PowerSeries R, ∃ g : ModularForm 𝒮ℒ (12 * (n : ℤ) - 12),
      H = C (constantCoeff H) * E^n + D*B ∧ PowerSeries.map ρ B = qExpansion 1 g := by
  let a := constantCoeff H
  let A : ModularForm 𝒮ℒ (12 * (n : ℤ)) :=
    ModularForm.mcast (by push_cast; ring) (E₄.pow (3*n))
  let b := f - ρ a • A
  have hb : PowerSeries.map ρ (H - C a * E^n) = qExpansion 1 b := by
    change _ = qExpansion 1 ((f : ℍ → ℂ) - (⇑(ρ a • A)))
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (ρ a • A),
      map_sub, map_mul, map_pow, hf, hE, PowerSeries.map_C]
    change _ = _ - qExpansion 1 (ρ a • (A : ℍ → ℂ))
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, smul_eq_C_mul]
    simp only [A, ModularForm.coe_mcast, ModularForm.qExpansion_pow one_pos
      one_mem_strictPeriods_SL, pow_mul]
  have hc : constantCoeff (H - C a * E^n) = 0 := by simp [he,a]
  have h0 : coeff 0 (qExpansion 1 b) = 0 := by
    rw [← hb, coeff_map, coeff_zero_eq_constantCoeff, hc, map_zero]
  obtain ⟨B,hB⟩ := delta_divides hd hu hc
  refine ⟨B, (toCuspForm b h0).discriminantEquiv, (sub_eq_iff_eq_add'.mp hB), ?_⟩
  rw [hB, map_mul, hD, qExpansion_eq_qExpansion_discriminant_mul b h0] at hb
  have hne : qExpansion 1 ModularForm.discriminant ≠ 0 := by
    intro h
    have h1 := discriminant_qExpansion_coeff_one
    rw [h,map_zero] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne hb

theorem weight_basis (ρ : R →+* ℂ) (hi : Function.Injective ρ)
    {D E : PowerSeries R} (hd : constantCoeff D = 0) (hu : coeff 1 D = 1)
    (he : constantCoeff E = 1)
    (hD : PowerSeries.map ρ D = qExpansion 1 ModularForm.discriminant)
    (hE : PowerSeries.map ρ E = (qExpansion 1 E₄)^3)
    (n : ℕ) (f : ModularForm 𝒮ℒ (12 * (n : ℤ))) {H : PowerSeries R}
    (hf : PowerSeries.map ρ H = qExpansion 1 f) :
    ∃ a : ℕ → R, H = ∑ i ∈ Finset.range (n+1), C (a i) * D^i * E^(n-i) := by
  induction n generalizing H with
  | zero =>
    obtain ⟨B,g,hg,hB⟩ := weight_step ρ hd hu he hD hE 0 f hf
    have hb : B = 0 := by
      apply PowerSeries.map_injective ρ hi
      rw [hB, levelOne_neg_weight_eq_zero (by norm_num) g, UpperHalfPlane.qExpansion_zero, map_zero]
    exact ⟨fun _ => constantCoeff H, by simpa [hb] using hg⟩
  | succ n ih =>
    obtain ⟨B,g,hg,hB⟩ := weight_step ρ hd hu he hD hE _ f hf
    let g' : ModularForm 𝒮ℒ (12 * (n : ℤ)) := ModularForm.mcast (by push_cast; ring) g
    obtain ⟨a,ha⟩ := ih g' (H := B) (by simpa only [g', ModularForm.coe_mcast] using hB)
    refine ⟨fun i => Nat.casesOn i (constantCoeff H) a, ?_⟩
    rw [Finset.sum_range_succ']
    rw [ha] at hg
    refine hg.trans ?_
    rw [Finset.mul_sum, add_comm]
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 UpperHalfPlane ModularForm MatrixGroups PowerSeries

noncomputable def cubeZ : PowerSeries ℤ := (1 + 240 * sigZ 3)^3

theorem deltaZ_lead : constantCoeff deltaZ = 0 ∧ coeff 1 deltaZ = 1 := by
  have h0 := (delta_coeff 0).1
  have h1 := (delta_coeff 1).1
  have hh : coeff 0 (qExpansion 1 ModularForm.discriminant) = 0 :=
    coeff_of_lt_order _ (by rw [discriminant_qExpansion_order]; simp)
  rw [hh] at h0
  rw [discriminant_qExpansion_coeff_one] at h1
  rw [← coeff_zero_eq_constantCoeff]
  constructor
  · exact_mod_cast h0.symm
  · exact_mod_cast h1.symm

theorem cubeZ_lead : constantCoeff cubeZ = 1 := by
  have he : constantCoeff (sigZ 3) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, sigZ_coeff]
    simp
  simp [cubeZ, he]

theorem cubeZ_reduce : reduce3 cubeZ = 1 := by
  have he : (240 : PowerSeries K) = 0 := by
    have t : (3 : PowerSeries K) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R := K)) (show (3 : K) = 0 by decide)
    linear_combination 80 * t
  rw [cubeZ, map_pow, map_add, map_one, map_mul, map_ofNat, he, zero_mul, add_zero, one_pow]

theorem integral_basis (n : ℕ) (f : ModularForm 𝒮ℒ (12 * (n : ℤ))) {H : PowerSeries ℤ}
    (hf : complexLift H = qExpansion 1 f) :
    ∃ a : ℕ → ℤ, H = ∑ i ∈ Finset.range (n+1),
      C (a i) * deltaZ^i * cubeZ^(n-i) := by
  apply weight_basis (Int.castRingHom ℂ) (Int.cast_injective) deltaZ_lead.1
    deltaZ_lead.2 cubeZ_lead fourierDelta.symm _ n f hf
  change complexLift cubeZ = _
  rw [cubeZ, map_pow, map_add, map_one, map_mul, map_ofNat, fourier4]

theorem reduce_weight (n : ℕ) (f : ModularForm 𝒮ℒ (12 * (n : ℤ))) {H : PowerSeries ℤ}
    (hf : complexLift H = qExpansion 1 f) :
    ∃ P : Polynomial K, P.natDegree ≤ n ∧
      Polynomial.aeval (F : L) P = (reduce3 H : L) := by
  obtain ⟨a,ha⟩ := integral_basis n f hf
  let P := ∑ i ∈ Finset.range (n+1), Polynomial.C (a i : K) * Polynomial.X^i
  refine ⟨P, Polynomial.natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ i).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · change _ = algebraMap (PowerSeries K) L (reduce3 H)
    rw [ha, map_sum, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, cubeZ_reduce,
      one_pow, mul_one, delta_mod_three]
    have hc (x : K) : algebraMap K L x = algebraMap (PowerSeries K) L (C x) := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
    rw [hc, reduce3, PowerSeries.map_C]
    rfl

end Monsky

end

section

namespace Monsky
open Polynomial Finset

variable {p : ℕ}

theorem remainder_at_root (hp : p.Prime) {A : Type} [Field A] {z : A}
    (hz : IsPrimitiveRoot z p) (T : Polynomial ℤ) :
    Polynomial.aeval z (T %ₘ cyclotomic p ℤ) = Polynomial.aeval z T := by
  have hc : Polynomial.aeval z (cyclotomic p ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hz.isRoot_cyclotomic hp.pos
  have h := congrArg (Polynomial.aeval z) (modByMonic_add_div T (cyclotomic p ℤ))
  rwa [map_add, map_mul, hc, zero_mul, add_zero] at h

theorem cyclotomic_descent (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (T : Polynomial ℤ)
    (ht : ∀ i : ℕ, 1 ≤ i → i < p → Polynomial.aeval (ζ^i) T = Polynomial.aeval ζ T) :
    ∃ a : ℤ, ∀ (A : Type) [Field A] (z : A), IsPrimitiveRoot z p → Polynomial.aeval z T = a := by
  let R := T %ₘ cyclotomic p ℤ
  let f := algebraMap ℤ ℂ
  have hi : Set.InjOn (fun i : ℕ => ζ^i) (↑(Ico 1 p) : Set ℕ) :=
    fun _ ha _ hb he => hz.pow_inj (mem_Ico.mp ha).2 (mem_Ico.mp hb).2 he
  have hc : R.map f = Polynomial.C (Polynomial.aeval ζ T) := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Ico 1 p) hi ?_ ?_ ?_
    · apply lt_of_le_of_lt degree_map_le
      rw [Nat.card_Ico, ← Nat.totient_prime hp, ← degree_cyclotomic p ℤ]
      exact degree_modByMonic_lt _ (cyclotomic.monic _ _)
    · apply lt_of_le_of_lt degree_C_le
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
      have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₁ h₂)).symm
      rw [eval_C, ← ht i h₁ h₂, ← remainder_at_root hp (hz.pow_of_coprime i hcop)]
      rw [eval_map]
      rfl
  have he : R = Polynomial.C (R.coeff 0) := by
    apply Polynomial.map_injective f (Int.cast_injective)
    rw [Polynomial.map_C, ← Polynomial.coeff_map, hc, Polynomial.coeff_C_zero]
  refine ⟨R.coeff 0,fun A _ z h => ?_⟩
  rw [← remainder_at_root hp h]
  exact (congrArg (Polynomial.aeval z) he).trans (Polynomial.aeval_C _ _)

end Monsky

namespace Monsky
open PowerSeries

theorem prod_primitive_twists {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    {M : Type} [CommMonoid M] (f : ℂ → M) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) :
    ∏ j : Fin p, f ((ζ^i)^j.val) = ∏ j : Fin p, f (ζ^j.val) := by
  let u : Fin p → Fin p := fun j => ⟨i*j.val % p, Nat.mod_lt _ hp.pos⟩
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hip)
  have hu : Function.Injective u := by
    intro a b h
    have he : i*a.val ≡ i*b.val [MOD p] := congrArg Fin.val h
    have h' := Nat.ModEq.cancel_left_of_coprime hc he
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
      using h')
  apply Fintype.prod_bijective u (Finite.injective_iff_bijective.mp hu)
  intro j
  change f _ = f (ζ ^ (i*j.val % p))
  rw [← pow_mul]
  generalize i*j.val = m
  rw [hz.eq_orderOf, pow_mod_orderOf]

theorem descend_series {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (T : PowerSeries (Polynomial ℤ))
    (ht : ∀ i : ℕ, 1 ≤ i → i < p →
      PowerSeries.map (Polynomial.aeval (ζ^i)).toRingHom T =
      PowerSeries.map (Polynomial.aeval ζ).toRingHom T) :
    ∃ H : PowerSeries ℤ, ∀ (A : Type) [Field A] (z : A), IsPrimitiveRoot z p →
      PowerSeries.map (Polynomial.aeval z).toRingHom T = PowerSeries.map (Int.castRingHom A) H := by
  have aux (n : ℕ) := cyclotomic_descent hp hz (coeff n T) (by
    intro i hi hip
    have e := congrArg (coeff n) (ht i hi hip)
    rw [coeff_map, coeff_map] at e
    exact e)
  choose a ha using aux
  refine ⟨PowerSeries.mk a, fun A _ z h => ?_⟩
  ext n
  rw [coeff_map, coeff_map, coeff_mk]
  exact ha n A z h

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 UpperHalfPlane MatrixGroups Polynomial

variable {p : ℕ} {C : Type} [Field C] [Algebra K C] {z : C}

noncomputable def specF (C : Type) [Field C] [Algebra K C] (hp : p ≠ 0) :
    Polynomial K →+* LaurentSeries C :=
  (ramify C hp).comp (Polynomial.aeval (R := K) (F : L)).toRingHom

theorem specF_inj (hp : p ≠ 0) : Function.Injective (specF C hp) :=
  (ramify C hp).injective.comp (transcendental_iff_injective.mp F_trans)

theorem bounded_descent {A B : Type} [CommRing A] [CommRing B] [Nontrivial B]
    {f : A →+* B} (hi : Function.Injective f) {Q : Polynomial B} {n : ℕ}
    (hm : Q.Monic) (hd : Q.natDegree = n)
    (hb : ∀ i ≤ n, ∃ a : A, f a = Q.coeff i) :
    ∃ P : Polynomial A, P.Monic ∧ P.natDegree = n ∧ P.map f = Q := by
  classical
  let a := fun i => if h : i ≤ n then (hb i h).choose else 0
  let P := ∑ i ∈ Finset.range (n+1), Polynomial.C (a i) * X^i
  have he : P.map f = Q := by
    refine Eq.trans ?_ Q.as_sum_range_C_mul_X_pow.symm
    rw [hd]
    unfold P
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      show f (a i) = Q.coeff i by simpa only [a, dif_pos h] using (hb i h).choose_spec]
  have hd' := (natDegree_map_eq_of_injective hi P).symm.trans (congrArg natDegree he |>.trans hd)
  refine ⟨P,?_,hd',he⟩
  apply hi
  change f (P.coeff P.natDegree) = f 1
  rw [← Polynomial.coeff_map, he, hd', ← hd, map_one]
  exact hm

theorem polynomial_from_lifts (hp : p.Prime) (z : C)
    (hl : ∀ i ≤ p+1, ∃ H : PowerSeries ℤ,
      (∃ f : ModularForm 𝒮ℒ (12 * ((p+1 : ℕ) : ℤ)), complexLift H = qExpansion 1 f) ∧
      ramify C hp.ne_zero (reduce3 H : L) = (orbitPoly (rootList hp.ne_zero z)).coeff i) :
    ∃ P : Polynomial (Polynomial K), P.Monic ∧ P.natDegree = p+1 ∧
      (∀ i, (P.coeff i).natDegree ≤ p+1) ∧
      P.map (specF C hp.ne_zero) = orbitPoly (rootList hp.ne_zero z) := by
  have h (i : ℕ) (hi : i ≤ p+1) : ∃ a : Polynomial K,
      specF C hp.ne_zero a = (orbitPoly (rootList hp.ne_zero z)).coeff i ∧
        a.natDegree ≤ p+1 := by
    obtain ⟨H,⟨f,hf⟩,he⟩ := hl i hi
    obtain ⟨a,ha,hA⟩ := reduce_weight _ f hf
    exact ⟨a,(congrArg (ramify C hp.ne_zero) hA).trans he,ha⟩
  obtain ⟨P,hm,hd,he⟩ := bounded_descent (specF_inj (C := C) hp.ne_zero)
    (orbit_monic (rootList hp.ne_zero z)) (orbit_degree _) (fun i hi =>
      ⟨_,(h i hi).choose_spec.1⟩)
  refine ⟨P,hm,hd,fun i => ?_,he⟩
  by_cases hi : i ≤ p+1
  · obtain ⟨a,ha,hb⟩ := h i hi
    have h' : P.coeff i = a := specF_inj hp.ne_zero (C := C)
      (by rw [← Polynomial.coeff_map, he, ha])
    exact h' ▸ hb
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
    simp

end Monsky

namespace Monsky
open OMA.S_mo_144325 Polynomial

theorem degree_from_factorization {p : ℕ} (hp : p.Prime)
    {C : Type} [Field C] [Algebra K C] {z : C} (hz : IsPrimitiveRoot z p)
    {P : Polynomial (Polynomial K)}
    (he : P.map (specF C hp.ne_zero) = orbitPoly (rootList hp.ne_zero z))
    {E : Type} [Field E] [Algebra K E] [Algebra E L] (x : E)
    (hx : algebraMap E L x = (F : L)) :
    IsIntegral E (G p : L) ∧ IsSeparable E (G p : L) ∧
    ((G p : L) ∈ (algebraMap E L).range ∨
      Module.finrank E (IntermediateField.adjoin E {(G p : L)}) = p+1) := by
  apply degree_dichotomy hp hz (P.map (Polynomial.aeval (R := K) x).toRingHom)
  have h : (algebraMap E L).comp (Polynomial.aeval (R := K) x).toRingHom =
      (Polynomial.aeval (R := K) (F : L)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      change algebraMap E L (Polynomial.aeval x (Polynomial.C r)) =
        Polynomial.aeval (F : L) (Polynomial.C r)
      rw [Polynomial.aeval_C, Polynomial.aeval_C, ← ZMod.natCast_zmod_val r,
        map_natCast, map_natCast, map_natCast]
    · change algebraMap E L (Polynomial.aeval x Polynomial.X) =
        Polynomial.aeval (F : L) Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.aeval_X, hx]
  rw [Polynomial.map_map, RingHom.comp_assoc, h]
  exact he

end Monsky

end

section

namespace Monsky
open PowerSeries

variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

noncomputable def liftSeries (A : Type) [CommRing A] :=
  PowerSeries.map (Int.castRingHom A)

noncomputable def factorAt (D E : PowerSeries A) : Polynomial (PowerSeries A) :=
  Polynomial.C E * Polynomial.X - Polynomial.C D

noncomputable def smallAt (z : A) : Polynomial (PowerSeries A) :=
  factorAt (rescale z (liftSeries A deltaZ)) (rescale z (liftSeries A cubeZ))

noncomputable def bigAt (A : Type) [CommRing A] (hp : p ≠ 0) :
    Polynomial (PowerSeries A) :=
  let ψ := expand p hp (R := A)
  factorAt (ψ (ψ (liftSeries A deltaZ))) (ψ (ψ (liftSeries A cubeZ)))

noncomputable def twistProduct (hp : p ≠ 0) (z : A) : Polynomial (PowerSeries A) :=
  bigAt A hp * ∏ j : Fin p, smallAt (z ^ j.val)

theorem lift_map (φ : A →+* B) (s : PowerSeries ℤ) :
    PowerSeries.map φ (liftSeries A s) = liftSeries B s := by
  ext n
  simp only [liftSeries, coeff_map, Int.coe_castRingHom, map_intCast]

theorem twist_map (hp : p ≠ 0) (φ : A →+* B) (z : A) :
    (twistProduct hp z).map (PowerSeries.map φ) = twistProduct hp (φ z) := by
  unfold twistProduct
  rw [Polynomial.map_mul, Polynomial.map_prod]
  congr 1
  · simp only [bigAt, factorAt, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, PowerSeries.map_expand, lift_map]
  · apply Finset.prod_congr rfl
    intro j _
    simp only [smallAt, factorAt, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, ← rescale_map, map_pow, lift_map]

theorem twist_descent (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p) (i : ℕ) :
    ∃ H : PowerSeries ℤ, ∀ (A : Type) [Field A] (z : A), IsPrimitiveRoot z p →
      (twistProduct hp.ne_zero z).coeff i = liftSeries A H := by
  let T := (twistProduct hp.ne_zero (Polynomial.X : Polynomial ℤ)).coeff i
  have h (A : Type) [Field A] (z : A) :
      PowerSeries.map (Polynomial.aeval z).toRingHom T = (twistProduct hp.ne_zero z).coeff i := by
    unfold T
    rw [← Polynomial.coeff_map, twist_map, show (Polynomial.aeval z).toRingHom Polynomial.X = z from
      Polynomial.aeval_X _]
  have hi (a : ℕ) (ha : 1 ≤ a) (hap : a < p) :
      PowerSeries.map (Polynomial.aeval (ζ^a)).toRingHom T =
      PowerSeries.map (Polynomial.aeval ζ).toRingHom T := by
    rw [h, h, twistProduct, twistProduct, prod_primitive_twists hp hz smallAt ha hap]
  obtain ⟨H,hH⟩ := descend_series hp hz T hi
  exact ⟨H, fun A _ z h' => (h A z).symm.trans (hH A z h')⟩

theorem extract_integral (hp : p ≠ 0) {H : PowerSeries ℤ} {s : PowerSeries ℂ}
    (hs : liftSeries ℂ H = expand p hp s) :
    ∃ B : PowerSeries ℤ, H = expand p hp B ∧ liftSeries ℂ B = s := by
  let B := PowerSeries.mk fun n => coeff (p*n) H
  have hb : liftSeries ℂ B = s := by
    ext n
    have e := congrArg (coeff (p*n)) hs
    rw [coeff_expand_mul] at e
    simpa only [B,liftSeries,coeff_map,coeff_mk] using e
  refine ⟨B, ?_, hb⟩
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [PowerSeries.map_expand]
  change liftSeries ℂ H = expand p hp (liftSeries ℂ B)
  rw [hb]
  exact hs

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries UpperHalfPlane MatrixGroups

variable {p : ℕ} {A : Type} [Field A] [Algebra K A]

theorem lift_mod (a : PowerSeries ℤ) :
    liftSeries A a = PowerSeries.map (algebraMap K A) (reduce3 a) :=
  (lift_map (algebraMap K A) a).symm

theorem product_reduction (hp : p ≠ 0) (z : A) :
    (twistProduct hp z).map (algebraMap (PowerSeries A) (LaurentSeries A)) =
      orbitPoly (rootList hp z) := by
  rw [twistProduct, Polynomial.map_mul, Polynomial.map_prod, orbitPoly, Fintype.prod_option]
  have hd : liftSeries A deltaZ = PowerSeries.map (algebraMap K A) F := by
    rw [lift_mod, delta_mod_three]
  have he : liftSeries A cubeZ = 1 := by
    rw [lift_mod, cubeZ_reduce, map_one]
  congr 1
  · simp only [bigAt, factorAt, hd, he, map_one, one_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [smallAt, factorAt, hd, he, map_one, one_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl

theorem polynomial_from_modularity (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    {z : A} (h : IsPrimitiveRoot z p)
    (hm : ∀ i ≤ p+1, ∃ f : ModularForm 𝒮ℒ (12 * ((p+1 : ℕ) : ℤ)),
      (twistProduct hp.ne_zero ζ).coeff i = expand p hp.ne_zero (qExpansion 1 f)) :
    ∃ P : Polynomial (Polynomial K), P.Monic ∧ P.natDegree = p+1 ∧
      (∀ i, (P.coeff i).natDegree ≤ p+1) ∧
      P.map (specF A hp.ne_zero) = orbitPoly (rootList hp.ne_zero z) := by
  apply polynomial_from_lifts hp
  intro i hi
  obtain ⟨f,hf⟩ := hm i hi
  obtain ⟨H,hH⟩ := twist_descent hp hz i
  obtain ⟨B,hB,hb⟩ := extract_integral hp.ne_zero ((hH ℂ ζ hz).symm.trans hf)
  refine ⟨B,⟨f,hb⟩,?_⟩
  rw [← product_reduction, Polynomial.coeff_map, hH A z h, hB, liftSeries, map_expand,
    ramify_series]
  exact congrArg (algebraMap (PowerSeries A) (LaurentSeries A))
    (congrArg (expand p hp.ne_zero) (lift_mod B).symm)

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

theorem order_rem : (F-X).order = ↑(4 : ℕ) := by
  rw [order_eq_nat]
  constructor
  · rw [map_sub, coeff_F_four, coeff_X]
    decide
  · intro i hi
    rw [map_sub, F, coeff_mk, coeff_X]
    interval_cases i <;> decide

theorem order_power_rem {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    (F^p - X^p).order = ↑(p+3) := by
  obtain ⟨U,hU⟩ := PowerSeries.X_dvd_iff.mpr
    (show constantCoeff F = 0 by rw [← coeff_zero_eq_constantCoeff, coeff_F_zero])
  have hu : constantCoeff U = 1 := by
    rw [← coeff_zero_eq_constantCoeff, ← coeff_X_pow_mul U 1 0, pow_one, ← hU, zero_add]
    exact coeff_F_one
  have hm := order_rem
  rw [hU, show (X : PowerSeries K)*U - X = X*U - X*1 by ring, ← mul_sub, order_mul, order_X] at hm
  have ht : (U - 1).order = 3 := by
    apply ENat.add_right_injective_of_ne_top (show (1 : ℕ∞) ≠ ⊤ by simp)
    exact hm.trans (by decide)
  have hs : (∑ i ∈ Finset.range p, U^i).order = 0 := by
    by_contra h
    have he := order_ne_zero_iff_constCoeff_eq_zero.mp h
    simp [hu] at he
    have hc := charFactor hp hne
    rw [he,zero_mul] at hc
    exact zero_ne_one hc
  rw [hU, mul_pow, show (X : PowerSeries K)^p * U^p - X^p =
      X^p * (U^p-1) by ring, ← geom_sum_mul, order_mul, order_mul, order_pow, order_X, ht, hs]
  simp

theorem order_gap {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    (G p - F^p).order = ↑(p+3) := by
  have hb : (G p - X^p).order = ↑(p*4) := by
    rw [← expand_F hp.ne_zero, ← expand_X p hp.ne_zero, ← map_sub, order_expand, order_rem]
    simp [nsmul_eq_mul]
  have ha := order_power_rem hp hne
  have hlt : (-(F^p-X^p)).order < (G p-X^p).order := by
    rw [order_neg, ha, hb, Nat.cast_lt]
    have := hp.two_le
    omega
  rw [show G p - F^p = (G p-X^p) + -(F^p-X^p) by ring, order_add_of_order_ne _ _ hlt.ne',
    inf_eq_right.mpr hlt.le, order_neg, ha]

theorem order_eval_bound (P : Polynomial K) (hp : P ≠ 0) :
    (Polynomial.aeval F P).order ≤ P.natDegree := by
  induction P using Polynomial.degree_lt_wf.induction with
  | h P ih =>
    by_cases h : P.coeff 0 = 0
    · obtain ⟨Q,hQ⟩ := Polynomial.X_dvd_iff.mpr h
      have hq : Q ≠ 0 := by intro he; simp [he,hp] at hQ
      have hlt : Q.degree < P.degree := by
        rw [hQ, mul_comm]
        exact Polynomial.degree_lt_degree_mul_X hq
      have he := ih Q hlt hq
      rw [hQ, map_mul, Polynomial.aeval_X, order_mul, order_F, Polynomial.natDegree_X_mul hq,
        Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add_left he _
    · have he : constantCoeff (Polynomial.aeval F P) = P.coeff 0 := by
        have hc : (constantCoeff (R := K)).comp (algebraMap K (PowerSeries K)) = RingHom.id K := by
          apply RingHom.ext
          intro x
          exact constantCoeff_C x
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hc, ← coeff_zero_eq_constantCoeff,
          coeff_F_zero, Polynomial.coeff_zero_eq_eval_zero]
        rfl
      have ho := (not_iff_not.mpr order_ne_zero_iff_constCoeff_eq_zero).mpr
        (show constantCoeff (Polynomial.aeval F P) ≠ 0 by rwa [he])
      rw [not_not.mp ho]
      exact zero_le

theorem no_short_polynomial {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) (P : Polynomial K)
    (hd : P.natDegree ≤ p+1) : Polynomial.aeval F P ≠ G p := by
  intro he
  let Q := P - Polynomial.X^p
  have hq : (Polynomial.aeval F Q).order = ↑(p+3) := by
    rw [show Q = P - Polynomial.X^p from rfl, map_sub, map_pow, Polynomial.aeval_X, he, order_gap hp hne]
  have hn : Q ≠ 0 := by
    intro e
    rw [e,map_zero,order_zero] at hq
    exact ENat.natCast_ne_top _ hq.symm
  have hh := order_eval_bound Q hn
  rw [hq,Nat.cast_le] at hh
  have hu : Q.natDegree ≤ p+1 := Polynomial.natDegree_sub_le _ _ |>.trans
    (max_le hd (by simp))
  omega

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 Polynomial IntermediateField

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem integral_polynomial {x : L} (ht : Transcendental K x)
    {y : L} (hy : y ∈ IntermediateField.adjoin K {x})
    {P : Polynomial (Polynomial K)} (hm : P.Monic)
    (he : (P.map (Polynomial.aeval x).toRingHom).IsRoot y) :
    ∃ R : Polynomial K, Polynomial.aeval x R = y := by
  let B := Algebra.adjoin K {x}
  let E := IntermediateField.adjoin K {x}
  have hb : IsIntegrallyClosed B := by
    let e := AlgEquiv.ofInjective _ (transcendental_iff_injective.mp ht)
    exact IsIntegrallyClosed.of_equiv (e.trans (Subalgebra.equivOfEq _ B
      (Algebra.adjoin_singleton_eq_range_aeval K x).symm)).toRingEquiv
  let u : B := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  let v : E := ⟨y,hy⟩
  have hi : IsIntegral B y := by
    refine ⟨P.map (Polynomial.aeval u).toRingHom, hm.map _, ?_⟩
    have eq : (algebraMap B L).comp (Polynomial.aeval (R := K) u).toRingHom =
        (Polynomial.aeval (R := K) x).toRingHom := by
      apply RingHom.ext
      intro a
      exact (Polynomial.aeval_algHom_apply B.val u a).symm
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_map, eq]
    exact he
  have hv : IsIntegral B v := RingHom.IsIntegralElem.of_map
    (f := algebraMap B E) (g := E.val.toRingHom) E.val.injective hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hv
  have h : y ∈ Algebra.adjoin K {x} := by
    have eq : (a : L) = y := congrArg E.val ha
    exact eq ▸ a.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

variable {p : ℕ} {A : Type} [Field A] [Algebra K A] {z : A}
    {P : Polynomial (Polynomial K)}

theorem constant_bound {R : Polynomial K} (hr : P.IsRoot R) (hc : P.coeff 0 ≠ 0) :
    R.natDegree ≤ (P.coeff 0).natDegree := by
  apply Polynomial.natDegree_le_of_dvd _ hc
  obtain ⟨S,hS⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  rw [hS, Polynomial.coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _

theorem orbit_constant_ne (hp : p.Prime) (hz : IsPrimitiveRoot z p)
    (he : P.map (specF A hp.ne_zero) = orbitPoly (rootList hp.ne_zero z)) : P.coeff 0 ≠ 0 := by
  intro h
  have ho : (orbitPoly (rootList hp.ne_zero z)).IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, ← he, Polynomial.coeff_map, h, map_zero]
  obtain ⟨i,hi⟩ := (orbit_root _ _).mp ho
  have hn : branch hp.ne_zero z F i = 0 :=
    IsFractionRing.injective (PowerSeries A) (LaurentSeries A)
      (hi.symm.trans (map_zero _).symm)
  cases i with
  | none =>
    rw [rootList_none] at hi
    have hg : (G p : L) = 0 := (ramify A hp.ne_zero).injective (hi.symm.trans (map_zero _).symm)
    exact G_trans hp.ne_zero (hg.symm ▸ isAlgebraic_zero)
  | some i =>
    have e := branch_first hp (z := z) (some i)
    rw [hn,map_zero] at e
    exact pow_ne_zero i.val (hz.ne_zero hp.ne_zero) e.symm

theorem full_degree (hp : p.Prime) (hne : p ≠ 3) (hz : IsPrimitiveRoot z p)
    (hm : P.Monic) (hd : (P.coeff 0).natDegree ≤ p+1)
    (he : P.map (specF A hp.ne_zero) = orbitPoly (rootList hp.ne_zero z)) :
    Module.finrank (IntermediateField.adjoin K {(F : L)})
      (IntermediateField.adjoin (IntermediateField.adjoin K {(F : L)}) {(G p : L)}) = p+1 := by
  let E := IntermediateField.adjoin K {(F : L)}
  let x : E := ⟨F, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  refine (degree_from_factorization hp hz he x rfl).2.2.resolve_left ?_
  rintro ⟨y,hy⟩
  have hg : (G p : L) ∈ E := hy ▸ y.property
  have hr : (P.map (Polynomial.aeval (F : L)).toRingHom).IsRoot (G p : L) := by
    apply (ramify A hp.ne_zero).injective
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, map_zero]
    change (P.map (specF A hp.ne_zero)).IsRoot _
    rw [he]
    exact (orbit_root _ _).mpr ⟨none,(rootList_none _).symm⟩
  obtain ⟨R,hR⟩ := integral_polynomial F_trans hg hm hr
  have hpr : P.IsRoot R := by
    apply (transcendental_iff_injective.mp F_trans)
    change (Polynomial.aeval (R := K) (F : L)).toRingHom (eval R P) = _
    rw [← Polynomial.eval_map_apply, map_zero]
    exact (show (P.map (Polynomial.aeval (F : L)).toRingHom).IsRoot
      (Polynomial.aeval (F : L) R) by rw [hR]; exact hr)
  apply no_short_polynomial hp hne R ((constant_bound hpr (orbit_constant_ne hp hz he)).trans hd)
  apply IsFractionRing.injective (PowerSeries K) L
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hc : (algebraMap (PowerSeries K) L).comp (algebraMap K (PowerSeries K)) = algebraMap K L := by
    apply RingHom.ext
    intro r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]
  rw [hc]
  exact hR

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 Polynomial IntermediateField

variable {p : ℕ} {A : Type} [Field A] [Algebra K A] {z : A}
    {P : Polynomial (Polynomial K)}

noncomputable def shift (hp : p ≠ 0) : L →ₐ[K] L where
  __ := ramify K hp
  commutes' r := by
    change ramify K hp (algebraMap K L r) = algebraMap K L r
    rw [← ZMod.natCast_zmod_val r]
    simp only [map_natCast]

theorem shift_series (hp : p ≠ 0) (a : PowerSeries K) :
    shift hp (a : L) = (PowerSeries.expand p hp a : L) := by
  change ramify K hp (a : L) = _
  rw [ramify_series]
  simp

theorem shift_F (hp : p ≠ 0) : shift hp (F : L) = (G p : L) := by
  rw [shift_series, expand_F]

theorem forward_minpoly (hp : p.Prime) (hne : p ≠ 3) (hz : IsPrimitiveRoot z p)
    (hm : P.Monic) (hd : (P.coeff 0).natDegree ≤ p+1)
    (he : P.map (specF A hp.ne_zero) = orbitPoly (rootList hp.ne_zero z)) :
    P.map (Polynomial.aeval (AdjoinSimple.gen K (F : L))).toRingHom =
      minpoly (IntermediateField.adjoin K {(F : L)}) (G p : L) := by
  let E := IntermediateField.adjoin K {(F : L)}
  let x := AdjoinSimple.gen K (F : L)
  have hi := (degree_from_factorization hp hz he x rfl).1
  have hdeg := full_degree hp hne hz hm hd he
  rw [IntermediateField.adjoin.finrank hi] at hdeg
  have hP : P.natDegree = p+1 := by rw [← hm.natDegree_map (specF A hp.ne_zero), he, orbit_degree]
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (hm.map _)
  · apply minpoly.dvd
    apply (ramify A hp.ne_zero).injective
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_map]
    have hc : ((ramify A hp.ne_zero).comp (algebraMap E L)).comp
        (Polynomial.aeval (R := K) x).toRingHom = specF A hp.ne_zero := by
      apply RingHom.ext
      intro a
      exact congrArg (ramify A hp.ne_zero) (Polynomial.aeval_algHom_apply E.val x a).symm
    rw [hc,he]
    exact (orbit_root _ _).mpr ⟨none,(rootList_none _).symm⟩
  · rw [hm.natDegree_map, hP, hdeg]

theorem reverse_degree (hp : p.Prime) (hne : p ≠ 3) (hz : IsPrimitiveRoot z p)
    (hm : P.Monic) (hd : (P.coeff 0).natDegree ≤ p+1)
    (he : P.map (specF A hp.ne_zero) = orbitPoly (rootList hp.ne_zero z)) :
    IsIntegral (E0 p) (F : L) ∧ IsSeparable (E0 p) (F : L) ∧
      Module.finrank (E0 p) (E1 p) = p+1 := by
  let E := IntermediateField.adjoin K {(F : L)}
  let x := AdjoinSimple.gen K (F : L)
  let u := shift hp.ne_zero
  have hE : E.map u = E0 p := by
    rw [show E = IntermediateField.adjoin K {(F : L)} from rfl, IntermediateField.adjoin_map,
      Set.image_singleton, show u (F : L) = (G p : L) from shift_F _]
    rfl
  let e : E ≃ₐ[K] E0 p := (E.equivMap u).trans (IntermediateField.equivOfEq hE)
  let Q := (P.map (Polynomial.aeval x).toRingHom).map e.toRingEquiv.toRingHom
  have hir : Irreducible Q := by
    apply (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).mpr
    rw [forward_minpoly hp hne hz hm hd he]
    exact minpoly.irreducible (degree_from_factorization hp hz he x rfl).1
  have hqm : Q.Monic := (hm.map _).map _
  have hqd : Q.natDegree = p+1 := by
    unfold Q
    rw [(hm.map _).natDegree_map, hm.natDegree_map, ← hm.natDegree_map (specF A hp.ne_zero),
      he, orbit_degree]
  let i : L →+* LaurentSeries A :=
    IsFractionRing.lift (show Function.Injective
      ((algebraMap (PowerSeries A) (LaurentSeries A)).comp (PowerSeries.map (algebraMap K A))) from
      (IsFractionRing.injective (PowerSeries A) (LaurentSeries A)).comp (PowerSeries.map_injective _ (algebraMap K A).injective))
  have hi (a : PowerSeries K) : i (a : L) = (PowerSeries.map (algebraMap K A) a : LaurentSeries A) :=
    IsFractionRing.lift_algebraMap _ _
  let v := i.comp (algebraMap (E0 p) L)
  have hv : (v.comp e.toRingEquiv.toRingHom).comp (Polynomial.aeval (R := K) x).toRingHom =
      specF A hp.ne_zero := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]
    · change i ((e (Polynomial.aeval (R := K) x Polynomial.X)).val) =
        ramify A hp.ne_zero (Polynomial.aeval (R := K) (F : L) Polynomial.X)
      rw [Polynomial.aeval_X, Polynomial.aeval_X]
      change i (u (F : L)) = _
      rw [show u (F : L) = (G p : L) from shift_F _, hi, ramify_series, ← expand_F hp.ne_zero,
        PowerSeries.map_expand]
  have hmap : Q.map v = orbitPoly (rootList hp.ne_zero z) := by
    unfold Q
    rw [Polynomial.map_map, Polynomial.map_map, hv, he]
  have hr : Polynomial.aeval (F : L) Q = 0 := by
    apply i.injective
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, Polynomial.eval₂_eq_eval_map]
    change (Q.map v).IsRoot (i (F : L))
    rw [hmap, hi]
    refine (orbit_root _ _).mpr ⟨some ⟨0,hp.pos⟩, ?_⟩
    simp [rootList, branch, PowerSeries.rescale_one]
  have hmin := minpoly.eq_of_irreducible_of_monic hir hr hqm
  have hi' : IsIntegral (E0 p) (F : L) := ⟨Q,hqm,hr⟩
  refine ⟨hi',?_,?_⟩
  · change (minpoly (E0 p) (F : L)).Separable
    rw [← hmin, ← Polynomial.separable_map v, hmap]
    exact orbit_separable (rootList_inj hp hz)
  · unfold E1
    rw [IntermediateField.adjoin.finrank hi', ← hmin, hqd]

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 IntermediateField Module

noncomputable abbrev ground := IntermediateField.adjoin K {(F : L)}
noncomputable abbrev edge (p : ℕ) := IntermediateField.adjoin ground {(G p : L)}
noncomputable abbrev square (N p : ℕ) := IntermediateField.adjoin (edge N) {(G p : L)}

def HasRelation (p : ℕ) : Prop :=
  ∃ (hp : p.Prime) (_ : p ≠ 3) (A : Type) (_fa : Field A) (_al : Algebra K A)
    (z : A) (_ : IsPrimitiveRoot z p) (P : Polynomial (Polynomial K)),
    P.Monic ∧ (P.coeff 0).natDegree ≤ p+1 ∧
    P.map (specF A hp.ne_zero) = orbitPoly (rootList hp.ne_zero z)

variable {N p : ℕ}

theorem edge_degree (h : HasRelation p) :
    IsIntegral ground (G p : L) ∧ finrank ground (edge p) = p+1 := by
  obtain ⟨hp,hne,A,_,_,z,hz,P,hm,hd,he⟩ := h
  exact ⟨(degree_from_factorization hp hz he (AdjoinSimple.gen K (F : L)) rfl).1,
    full_degree hp hne hz hm hd he⟩

theorem edge_extension (h : HasRelation p) (B : IntermediateField ground L) :
    IsIntegral B (G p : L) ∧ IsSeparable B (G p : L) ∧
    ((G p : L) ∈ B ∨ finrank B (IntermediateField.adjoin B {(G p : L)}) = p+1) := by
  obtain ⟨hp,hne,A,_,_,z,hz,P,hm,hd,he⟩ := h
  let : Algebra K B := ((algebraMap ground B).comp (algebraMap K ground)).toAlgebra
  let x : B := algebraMap ground B (AdjoinSimple.gen K (F : L))
  obtain ⟨hi,hs,hd'⟩ := degree_from_factorization hp hz he x rfl
  refine ⟨hi,hs,hd'.imp_left ?_⟩
  rintro ⟨y,hy⟩
  exact hy ▸ y.property

theorem sorted_extension (hN : HasRelation N) (hp : HasRelation p) (hnp : N < p) :
    finrank (edge N) (square N p) = p+1 := by
  have := IntermediateField.adjoin.finiteDimensional (edge_degree hN).1
  refine (edge_extension hp (edge N)).2.2.resolve_left fun hm => ?_
  have he : edge p ≤ edge N := IntermediateField.adjoin_simple_le_iff.mpr hm
  have hle := IntermediateField.finrank_le_of_le_right he
  rw [(edge_degree hp).2, (edge_degree hN).2] at hle
  omega

theorem tower_mul {k M : Type} [Field k] [Field M] [Algebra k M]
    (B : IntermediateField k M) (D : IntermediateField B M) :
    finrank k (D.restrictScalars k) = finrank k B * finrank B D := by
  exact (Module.finrank_mul_finrank k B D).symm

theorem square_mul (N p : ℕ) :
    finrank ground ((square N p).restrictScalars ground) =
      finrank ground (edge N) * finrank (edge N) (square N p) := by
  exact tower_mul (edge N) (square N p)

theorem total_degree (hN : HasRelation N) (hp : HasRelation p) (hne : N ≠ p) :
    finrank ground ((square N p).restrictScalars ground) = (N+1)*(p+1) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [square_mul, (edge_degree hN).2, sorted_extension hN hp h]
  · have e : (square N p).restrictScalars ground = (square p N).restrictScalars ground :=
      IntermediateField.adjoin_simple_comm ground (G N : L) (G p : L)
    rw [e, square_mul, (edge_degree hp).2, sorted_extension hp hN h, mul_comm]

theorem relative_degree (hN : HasRelation N) (hp : HasRelation p) (hne : N ≠ p) :
    IsIntegral (edge N) (G p : L) ∧ IsSeparable (edge N) (G p : L) ∧
    finrank (edge N) (square N p) = p+1 := by
  have ht := total_degree hN hp hne
  rw [square_mul, (edge_degree hN).2] at ht
  exact ⟨(edge_extension hp (edge N)).1, (edge_extension hp (edge N)).2.1,
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) ht⟩

end Monsky

end

section

namespace Monsky
open Polynomial

variable {E V W : Type} [Field E] [Field V] [Field W] [Algebra E V]
    {p q : ℕ}

theorem root_after_map {x : V} {P : Polynomial E} (u : V →+* W) :
    (P.map (u.comp (algebraMap E V))).IsRoot (u x) ↔ Polynomial.aeval x P = 0 := by
  rw [Polynomial.IsRoot.def, ← Polynomial.map_map, Polynomial.eval_map_apply,
    Polynomial.eval_map, ← Polynomial.aeval_def, map_eq_zero_iff _ u.injective]

theorem common_root_descends (u : V →+* W) (x : V)
    {P Q : Polynomial E} {r : Option (Fin p) → W} {s : Option (Fin q) → W}
    (hr : Function.Injective r)
    (hP : P.map (u.comp (algebraMap E V)) = orbitPoly r)
    (hQ : Q.map (u.comp (algebraMap E V)) = orbitPoly s)
    (hx : ∃ i, u x = r i) (hy : ∃ j, u x = s j)
    (huniq : ∀ i j, r i = s j → r i = u x) :
    x ∈ (algebraMap E V).range := by
  classical
  let f := u.comp (algebraMap E V)
  have hp := minpoly.dvd E x (p := P)
    ((root_after_map u).mp (by rw [hP]; exact (orbit_root _ _).mpr hx))
  have hq := minpoly.dvd E x (p := Q)
    ((root_after_map u).mp (by rw [hQ]; exact (orbit_root _ _).mpr hy))
  let m := (minpoly E x).map f
  have he : m ∣ orbitPoly r := hP ▸ Polynomial.map_dvd f hp
  have he' : m ∣ orbitPoly s := hQ ▸ Polynomial.map_dvd f hq
  have hn := (orbit_monic r).ne_zero
  have hm := ne_zero_of_dvd_ne_zero hn he
  have hs : (orbitPoly r).Splits := Splits.prod fun _ _ => Splits.X_sub_C _
  have hd := (hs.of_dvd hn he).natDegree_eq_card_roots
  have hnd := nodup_roots ((orbit_separable hr).of_dvd he)
  have hx' : m.IsRoot (u x) := (root_after_map u).mpr (minpoly.aeval E x)
  have hset : m.roots.toFinset = {u x} := by
    ext y
    rw [Finset.mem_singleton, Multiset.mem_toFinset]
    refine ⟨fun h => ?_,fun h => h.symm ▸ (mem_roots hm).mpr hx'⟩
    obtain ⟨i,hi⟩ := (orbit_root r y).mp
      ((mem_roots hn).mp (Multiset.subset_of_le (roots.le_of_dvd hn he) h))
    obtain ⟨j,hj⟩ := (orbit_root s y).mp
      ((mem_roots (orbit_monic s).ne_zero).mp
        (Multiset.subset_of_le (roots.le_of_dvd (orbit_monic s).ne_zero he') h))
    exact hi.trans (huniq i j (hi.symm.trans hj))
  rw [← minpoly.natDegree_eq_one_iff, ← Polynomial.natDegree_map f, hd,
    ← Multiset.toFinset_card_of_nodup hnd, hset, Finset.card_singleton]

theorem common_root_transport
    {P Q : Polynomial E} (x : E) (hP : P.IsRoot x) (hQ : Q.IsRoot x)
    (v : E →+* W) (y : W)
    (hy : (P.map v).IsRoot y) (hy' : (Q.map v).IsRoot y)
    (hu : ∀ a b : W, (P.map v).IsRoot a → (Q.map v).IsRoot a →
      (P.map v).IsRoot b → (Q.map v).IsRoot b → a = b) : v x = y := by
  exact hu _ _ (hP.map (f := v)) (hQ.map (f := v)) hy hy'

end Monsky

end

section

namespace Monsky
open UpperHalfPlane ModularGroup MatrixGroups SlashInvariantForm ModularForm

variable {p : ℕ}

noncomputable def high (hp : p ≠ 0) (τ : ℍ) : ℍ :=
  ⟨(p : ℂ) * τ, by simp [Complex.mul_im]; exact mul_pos (by positivity) τ.im_pos⟩

noncomputable def low (hp : p ≠ 0) (i : ℕ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + i) / p, by
    rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im]
    simpa using div_pos τ.im_pos (show (0:ℝ) < p by positivity)⟩

noncomputable def dForm : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
noncomputable def eForm : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

noncomputable def linearAt (τ : ℍ) : Polynomial ℂ :=
  Polynomial.C (eForm τ) * Polynomial.X - Polynomial.C (dForm τ)

noncomputable def transProd (hp : p ≠ 0) (τ : ℍ) : Polynomial ℂ :=
  linearAt (high hp τ) * ∏ i : Fin p, linearAt (low hp i.val τ)

theorem linear_transform (γ : SL(2, ℤ)) (τ : ℍ) :
    linearAt (γ • τ) = Polynomial.C (denom γ τ ^ (12 : ℕ)) * linearAt τ := by
  have tr (f : ModularForm 𝒮ℒ 12) : f (γ • τ) = denom γ τ ^ (12 : ℕ) * f τ := by
    have h := slash_action_eqn'' f (γ := (γ : GL (Fin 2) ℝ))
      (MonoidHom.mem_range.mpr ⟨γ,rfl⟩) τ
    exact h
  rw [linearAt, tr, tr, map_mul, map_mul, linearAt]
  ring

theorem denom_T (τ : ℍ) : denom T τ = 1 := by
  change (((0 : ℤ) : ℝ) : ℂ) * τ + (((1 : ℤ) : ℝ) : ℂ) = 1
  simp

theorem linear_period (τ : ℍ) (n : ℕ) :
    linearAt ((n : ℝ) +ᵥ τ) = linearAt τ := by
  have h (t : ℍ) : linearAt ((1 : ℝ) +ᵥ t) = linearAt t := by
    rw [← modular_T_smul, linear_transform, denom_T, one_pow, map_one, one_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_comm, add_vadd, h, ih]

set_option maxHeartbeats 800000 in
theorem trans_T (hp : p ≠ 0) (τ : ℍ) : transProd hp (T • τ) = transProd hp τ := by
  have hh : high hp (T • τ) = (p : ℝ) +ᵥ high hp τ := by
    rw [UpperHalfPlane.ext_iff, modular_T_smul, coe_vadd]
    simp [high]; ring
  have hl (i : ℕ) : low hp i (T • τ) = low hp (i+1) τ := by
    rw [UpperHalfPlane.ext_iff, modular_T_smul]
    simp [low]; ring
  have hw : low hp p τ = (1 : ℝ) +ᵥ low hp 0 τ := by
    rw [UpperHalfPlane.ext_iff, coe_vadd]
    simp [low, add_div, hp, add_comm]
  unfold transProd
  rw [hh, linear_period]
  apply congrArg (linearAt (high hp τ) * ·)
  simp only [hl]
  rw [Fin.prod_univ_eq_prod_range (fun i => linearAt (low hp (i+1) τ)),
    Fin.prod_univ_eq_prod_range (fun i => linearAt (low hp i τ))]
  have cycle (f : ℕ → Polynomial ℂ) (n : ℕ) (hn : n ≠ 0) (he : f n = f 0) :
      ∏ i ∈ Finset.range n, f (i+1) = ∏ i ∈ Finset.range n, f i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Finset.prod_range_succ, Finset.prod_range_succ' f, he]
  apply cycle (fun i => linearAt (low hp i τ)) p hp
  rw [hw, ← Nat.cast_one (R := ℝ), linear_period]

end Monsky

end

section

namespace Monsky
open UpperHalfPlane ModularGroup MatrixGroups SlashInvariantForm ModularForm

variable {p : ℕ}

theorem linear_inverse (hp : p ≠ 0) (τ : ℍ) (i j : ℕ) (h : p ∣ i*j+1) :
    linearAt (low hp i (S • τ)) =
      Polynomial.C ((τ : ℂ)^12) * linearAt (low hp j τ) := by
  obtain ⟨a,ha⟩ := h
  let γ : SL(2, ℤ) := ⟨!![(i : ℤ), -(a : ℤ); (p : ℤ), -(j : ℤ)], by
    have H : (i:ℤ)*j + 1 = p*a := by exact_mod_cast ha
    simp [Matrix.det_fin_two]
    linarith⟩
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hd : (p : ℂ) * (low hp j τ : ℂ) + -(j : ℂ) = τ := by
    change (p : ℂ) * ((τ+j)/p) + -(j : ℂ) = τ
    field_simp
    ring
  have he : low hp i (S • τ) = γ • low hp j τ := by
    rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, modular_S_smul]
    simp [γ]
    rw [hd]
    have H : (i:ℂ)*j + 1 = p*a := by exact_mod_cast ha
    have hn := τ.ne_zero
    simp only [low, UpperHalfPlane.coe_mk]
    field_simp
    linear_combination -H
  rw [he, linear_transform]
  have hd' : denom γ (low hp j τ) = (τ : ℂ) := by
    rw [ModularGroup.denom_apply]
    simpa [γ] using hd
  rw [hd']

theorem inverse_index (hp : p.Prime) :
    ∃ e : Fin p ≃ Fin p, (∀ i, i.val = 0 ↔ (e i).val = 0) ∧
      ∀ i, i.val ≠ 0 → p ∣ i.val * (e i).val + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let e (i : Fin p) : Fin p :=
    ⟨(-((i.val : ZMod p)⁻¹)).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = -((i.val : ZMod p)⁻¹) :=
    ZMod.natCast_zmod_val _
  have hz (i : Fin p) : (i.val : ZMod p) = 0 ↔ i.val = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt i.isLt]
  have hi : Function.Involutive e := by
    intro i
    apply Fin.ext
    have h := he (e i)
    rw [he i, inv_neg, inv_inv, neg_neg] at h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (e (e i)).isLt,
      Nat.mod_eq_of_lt i.isLt] using congrArg ZMod.val h
  refine ⟨hi.toPerm, ?_, ?_⟩
  · intro i
    change i.val = 0 ↔ (e i).val = 0
    rw [← hz, ← hz, he, neg_eq_zero, inv_eq_zero]
  · intro i hn
    change p ∣ i.val * (e i).val + 1
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul, he, mul_neg,
      mul_inv_cancel₀ (mt (hz i).mp hn), neg_add_cancel]

end Monsky

end

section

namespace Monsky
open UpperHalfPlane ModularGroup MatrixGroups SlashInvariantForm ModularForm Polynomial

variable {p : ℕ}

theorem trans_S (hp : p.Prime) (τ : ℍ) :
    transProd hp.ne_zero (S • τ) =
      C (((τ : ℂ)^12)^(p+1)) * transProd hp.ne_zero τ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let a := C ((τ : ℂ)^12)
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht := τ.ne_zero
  have hb : high hp.ne_zero (S • τ) = S • low hp.ne_zero 0 τ := by
    rw [UpperHalfPlane.ext_iff, modular_S_smul, modular_S_smul]
    simp [high, low, div_eq_mul_inv]
  have hs : low hp.ne_zero 0 (S • τ) = S • high hp.ne_zero τ := by
    rw [UpperHalfPlane.ext_iff, modular_S_smul, modular_S_smul]
    simp [high, low, div_eq_mul_inv, mul_comm]
  let L (t : ℍ) (i : Fin p) := linearAt (low hp.ne_zero i.val t)
  have h0 : linearAt (high hp.ne_zero (S • τ)) * L (S • τ) 0 =
      a * a * (linearAt (high hp.ne_zero τ) * L τ 0) := by
    simp only [L, Fin.val_zero, hb, hs, linear_transform, denom_S]
    have h : (low hp.ne_zero 0 τ : ℂ) * (high hp.ne_zero τ : ℂ) = τ * (τ:ℂ) := by
      simp [high, low]; field_simp
    rw [mul_mul_mul_comm, ← map_mul, ← mul_pow, h, mul_pow, map_mul]
    unfold a
    ring
  let s := Finset.univ.erase (0 : Fin p)
  obtain ⟨e,he,hm⟩ := inverse_index hp
  have h1 : ∏ i ∈ s, L (S • τ) i = ∏ i ∈ s, a * L τ i := by
    apply Finset.prod_equiv e
    · intro i
      simp only [s, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      apply not_congr
      constructor
      · intro h
        exact Fin.ext ((he i).mp (congrArg Fin.val h))
      · intro h
        exact Fin.ext ((he i).mpr (congrArg Fin.val h))
    · intro i hi
      exact linear_inverse hp.ne_zero τ _ _ (hm i (fun h =>
        (Finset.mem_erase.mp hi).1 (Fin.ext h)))
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  have hc : s.card = p-1 := by simp [s]
  have tr (t : ℍ) : transProd hp.ne_zero t =
      linearAt (high hp.ne_zero t) * L t 0 * ∏ i ∈ s, L t i := by
    rw [mul_assoc, show s = Finset.univ.erase (0 : Fin p) from rfl, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    rfl
  rw [tr, tr, h0, h1, hc, map_pow]
  change _ = a^(p+1) * _
  rw [show p+1 = 1+1+(p-1) by have := hp.pos; omega, pow_add, pow_add, pow_one]
  ring

theorem trans_slash (hp : p.Prime) (i : ℕ) (γ : SL(2, ℤ)) :
    (fun τ => (transProd hp.ne_zero τ).coeff i) ∣[12 * ((p+1 : ℕ) : ℤ)] γ =
      fun τ => (transProd hp.ne_zero τ).coeff i := by
  apply slash_action_generators_SL2Z
  · funext τ
    rw [SL_slash_apply, trans_S hp, coeff_C_mul, denom_S, zpow_neg, zpow_mul,
      zpow_natCast, show (τ : ℂ) ^ (12 : ℤ) = (τ : ℂ) ^ (12 : ℕ) from rfl]
    rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ τ.ne_zero)), one_mul]
  · funext τ
    rw [SL_slash_apply, trans_T, denom_T, one_zpow, mul_one]

end Monsky

end

section

namespace Monsky
open UpperHalfPlane Function PowerSeries MatrixGroups Filter
open scoped Manifold

noncomputable def fourierRing (h : ℝ) : Subring (ℍ → ℂ) where
  carrier := {f | Periodic (f ∘ ofComplex) (h : ℂ) ∧ MDiff f ∧ BoundedAtFilter atImInfty f}
  zero_mem' := ⟨fun _ => rfl, mdifferentiable_const, const_boundedAtFilter _ 0⟩
  one_mem' := ⟨fun _ => rfl, mdifferentiable_const, const_boundedAtFilter _ 1⟩
  add_mem' := by
    rintro f g ⟨hf,df,bf⟩ ⟨hg,dg,bg⟩
    exact ⟨fun z => congrArg₂ (· + ·) (hf z) (hg z), df.add dg, bf.add bg⟩
  mul_mem' := by
    rintro f g ⟨hf,df,bf⟩ ⟨hg,dg,bg⟩
    exact ⟨fun z => congrArg₂ (· * ·) (hf z) (hg z), df.mul dg, bf.mul bg⟩
  neg_mem' := by
    rintro f ⟨hf,df,bf⟩
    exact ⟨fun z => congrArg Neg.neg (hf z), df.neg, bf.neg⟩

variable {h : ℝ} {p : ℕ}

theorem fr_analytic (hh : 0 < h) (f : fourierRing h) :
    AnalyticAt ℂ (cuspFunction h f.val) 0 :=
  analyticAt_cuspFunction_zero hh f.property.1 f.property.2.1 f.property.2.2

noncomputable def fr_q (hh : 0 < h) : fourierRing h →+* PowerSeries ℂ where
  toFun f := qExpansion h f.val
  map_one' := qExpansion_one _
  map_zero' := qExpansion_zero _
  map_add' f g := qExpansion_add (fr_analytic hh f) (fr_analytic hh g)
  map_mul' f g := qExpansion_mul (fr_analytic hh f) (fr_analytic hh g)

def Represents (h : ℝ) (f : ℍ → ℂ) (s : PowerSeries ℂ) :=
  ∀ τ : ℍ, HasSum (fun n => coeff n s * Periodic.qParam h τ ^ n) (f τ)

theorem represents_mem (hh : 0 < h) {f : ℍ → ℂ} {s : PowerSeries ℂ}
    (hf : MDiff f) (hs : Represents h f s) : f ∈ fourierRing h := by
  refine ⟨?_, hf, isBoundedAtImInfty_of_hasSum_qExpansion (c := fun n => coeff n s) hh hs⟩
  intro w
  by_cases hw : 0 < w.im
  · have ha : 0 < (w + h).im := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos ha]
    have eq : Periodic.qParam h (w+h) = Periodic.qParam h w := by
      unfold Periodic.qParam
      rw [mul_add, add_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'),
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    apply (hs ⟨w+h,ha⟩).unique
    simp only [eq]
    exact hs ⟨w,hw⟩
  · have ha : (w + h).im ≤ 0 := by simpa using le_of_not_gt hw
    simp [ofComplex_apply_of_im_nonpos ha, ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

set_option maxHeartbeats 1200000 in
theorem represents_eq (hh : 0 < h) {f : fourierRing h} {s : PowerSeries ℂ}
    (hs : Represents h f.val s) : fr_q hh f = s := by
  ext n
  change coeff n (qExpansion h f.val) = coeff n s
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (⟨f.val,f.property.2.1.continuous⟩ : ContinuousMap ℍ ℂ) (c := fun m => coeff m s) hh (fr_analytic hh f) ?_ n
  intro τ
  simp only [smul_eq_mul]
  exact hs τ

theorem sum_expand (hp : p ≠ 0) {s : PowerSeries ℂ} {x y : ℂ}
    (hs : HasSum (fun n => coeff n s * (x ^ p)^n) y) :
    HasSum (fun n => coeff n (expand p hp s) * x^n) y := by
  have hi : Injective (fun n : ℕ => p*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left (by omega) e
  refine (hi.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩), zero_mul]
  · simpa only [comp_def, coeff_expand_mul, pow_mul] using hs

end Monsky

end

section

namespace Monsky
open UpperHalfPlane Function PowerSeries MatrixGroups ModularForm
open scoped Manifold

variable {p : ℕ}

noncomputable def phase (p : ℕ) := Complex.exp (2 * Real.pi * Complex.I / p)

theorem width_pow (hp : p ≠ 0) (τ : ℍ) :
    Periodic.qParam p τ ^ p = Periodic.qParam 1 τ := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_natCast, Complex.ofReal_one,
    div_one, mul_div_cancel₀ _ (show (p : ℂ) ≠ 0 by exact_mod_cast hp)]

theorem fr_width (hp : p ≠ 0) (hh : 0 < (p : ℝ)) {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (g : fourierRing p) (h : g.val = ⇑f) :
    fr_q hh g = expand p hp (qExpansion 1 f) := by
  apply represents_eq
  intro τ
  rw [h]
  apply sum_expand
  rw [width_pow hp]
  exact ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ

theorem rep_high (hp : p ≠ 0) (f : ModularForm 𝒮ℒ 12) :
    Represents p (f ∘ high hp) (expand p hp (expand p hp (qExpansion 1 f))) := by
  intro τ
  apply sum_expand hp
  apply sum_expand hp
  have e : (Periodic.qParam p τ ^ p) ^ p = Periodic.qParam 1 (high hp τ) := by
    rw [width_pow hp]
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, high, UpperHalfPlane.coe_mk, Complex.ofReal_one, div_one]
    congr 1
    ring
  rw [e]
  exact ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL _

theorem rep_low (hp : p ≠ 0) (f : ModularForm 𝒮ℒ 12) (i : ℕ) :
    Represents p (f ∘ low hp i) (rescale (phase p ^ i) (qExpansion 1 f)) := by
  intro τ
  have e : Periodic.qParam 1 (low hp i τ) = phase p ^ i * Periodic.qParam p τ := by
    simp only [Periodic.qParam, phase, ← Complex.exp_nat_mul, low, UpperHalfPlane.coe_mk, Complex.ofReal_one,
      Complex.ofReal_natCast, div_one, ← Complex.exp_add]
    congr 1
    ring
  have h := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL (low hp i τ)
  simpa only [coeff_rescale, e, mul_pow, mul_assoc, mul_left_comm, mul_comm] using! h

theorem high_holo (hp : p ≠ 0) : MDiff (high hp) := by
  have he : high hp = ofComplex ∘ (fun τ : ℍ => (p : ℂ) * τ) := by
    funext τ
    exact (ofComplex_apply (high hp τ)).symm
  rw [he]
  intro τ
  exact (mdifferentiableAt_ofComplex (high hp τ).im_pos).comp τ
    (mdifferentiableAt_const.mul (mdifferentiable_coe τ))

theorem low_holo (hp : p ≠ 0) (i : ℕ) : MDiff (low hp i) := by
  have he : low hp i = ofComplex ∘ (fun τ : ℍ => ((τ : ℂ) + i) * (p : ℂ)⁻¹) := by
    funext τ
    simp only [comp_apply, ← div_eq_mul_inv]
    exact (ofComplex_apply (low hp i τ)).symm
  rw [he]
  intro τ
  exact (mdifferentiableAt_ofComplex (low hp i τ).im_pos).comp τ
    (((mdifferentiable_coe τ).add mdifferentiableAt_const).mul mdifferentiableAt_const)

end Monsky

end

section

namespace Monsky
open scoped Manifold
open UpperHalfPlane MatrixGroups ModularForm PowerSeries

variable {p : ℕ}

theorem expansions_DE :
    qExpansion 1 dForm = liftSeries ℂ deltaZ ∧
    qExpansion 1 eForm = liftSeries ℂ cubeZ := by
  refine ⟨fourierDelta,?_⟩
  simp only [eForm, ModularForm.coe_mcast, ModularForm.qExpansion_pow one_pos
    one_mem_strictPeriods_SL]
  change _ = complexLift cubeZ
  rw [cubeZ, map_pow, map_add, map_one, map_mul, map_ofNat, fourier4]

noncomputable def highForm (hp : p ≠ 0) (f : ModularForm 𝒮ℒ 12) : fourierRing p :=
  ⟨f ∘ high hp, represents_mem (by positivity) ((ModularFormClass.holo f).comp
    (high_holo hp)) (rep_high hp f)⟩

noncomputable def lowForm (hp : p ≠ 0) (i : ℕ) (f : ModularForm 𝒮ℒ 12) : fourierRing p :=
  ⟨f ∘ low hp i, represents_mem (by positivity) ((ModularFormClass.holo f).comp
    (low_holo hp i)) (rep_low hp f i)⟩

noncomputable def formProd (hp : p ≠ 0) : Polynomial (fourierRing p) :=
  (Polynomial.C (highForm hp eForm) * Polynomial.X - Polynomial.C (highForm hp dForm)) *
    ∏ i : Fin p, (Polynomial.C (lowForm hp i.val eForm) * Polynomial.X -
      Polynomial.C (lowForm hp i.val dForm))

theorem form_value (hp : p ≠ 0) (i : ℕ) :
    ((formProd hp).coeff i).val = fun τ => (transProd hp τ).coeff i := by
  funext τ
  let v := (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (fourierRing p).subtype
  change v ((formProd hp).coeff i) = _
  rw [← Polynomial.coeff_map]
  have vh (f : ModularForm 𝒮ℒ 12) : v (highForm hp f) = f (high hp τ) := rfl
  have vl (j : ℕ) (f : ModularForm 𝒮ℒ 12) : v (lowForm hp j f) = f (low hp j τ) := rfl
  simp only [formProd, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_prod, vh, vl, transProd, linearAt]

theorem form_series (hp : p ≠ 0) (hh : 0 < (p : ℝ)) :
    (formProd hp).map (fr_q hh) = twistProduct hp (phase p) := by
  have hi (f : ModularForm 𝒮ℒ 12) : fr_q hh (highForm hp f) =
      expand p hp (expand p hp (qExpansion 1 f)) := represents_eq hh (f := highForm hp f) (rep_high hp f)
  have lo (i : ℕ) (f : ModularForm 𝒮ℒ 12) : fr_q hh (lowForm hp i f) =
      rescale (phase p ^ i) (qExpansion 1 f) := represents_eq hh (f := lowForm hp i f) (rep_low hp f i)
  simp only [formProd, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_prod, hi, lo, expansions_DE.1, expansions_DE.2,
    twistProduct, bigAt, smallAt, factorAt]

noncomputable def coeffForm (hp : p.Prime) (i : ℕ) :
    ModularForm 𝒮ℒ (12 * ((p+1 : ℕ) : ℤ)) where
  toFun τ := (transProd hp.ne_zero τ).coeff i
  slash_action_eq' := by
    rintro _ ⟨γ,rfl⟩
    exact trans_slash hp i γ
  holo' := by
    have h : MDiff ((formProd hp.ne_zero).coeff i).val :=
      ((formProd hp.ne_zero).coeff i).property.2.1
    rw [form_value] at h
    exact h
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [trans_slash hp i γ, ← form_value]
    exact ((formProd hp.ne_zero).coeff i).property.2.2

theorem twist_modularity (hp : p.Prime) (i : ℕ) :
    (twistProduct hp.ne_zero (phase p)).coeff i =
    expand p hp.ne_zero (qExpansion 1 (coeffForm hp i)) := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← form_series hp.ne_zero h, Polynomial.coeff_map]
  exact fr_width hp.ne_zero h (coeffForm hp i) _ (form_value _ _)

theorem relation_exists (hp : p.Prime) (hne : p ≠ 3) : HasRelation p := by
  obtain ⟨z,hz⟩ := roots_exist hp hne
  have hr : IsPrimitiveRoot (phase p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨P,hm,_,hd,he⟩ := polynomial_from_modularity hp hr
    hz (fun i _ => ⟨coeffForm hp i,twist_modularity hp i⟩)
  exact ⟨hp,hne,AlgebraicClosure OMA.S_mo_144325.K,inferInstance,inferInstance,z,hz,P,hm,hd 0,he⟩

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 Polynomial PowerSeries

abbrev Constants := AlgebraicClosure K
abbrev Ambient := LaurentSeries Constants

structure Curve (p : ℕ) where
  prime : p.Prime
  away : p ≠ 3
  z : Constants
  primitive : IsPrimitiveRoot z p
  P : Polynomial (Polynomial K)
  monic : P.Monic
  bd : (P.coeff 0).natDegree ≤ p+1
  equation : P.map (specF Constants prime.ne_zero) = orbitPoly (rootList prime.ne_zero z)

variable {p N : ℕ}

theorem Curve.rel (a : Curve p) : HasRelation p :=
  ⟨a.prime,a.away,Constants,inferInstance,inferInstance,a.z,a.primitive,a.P,
    a.monic,a.bd,a.equation⟩

theorem Curve.rev (a : Curve p) :
    IsIntegral (E0 p) (F : L) ∧ IsSeparable (E0 p) (F : L) ∧
      Module.finrank (E0 p) (E1 p) = p+1 :=
  reverse_degree a.prime a.away a.primitive a.monic a.bd a.equation

noncomputable def Curve.atX (a : Curve p) {R : Type} [CommRing R] [Algebra K R]
    (x : R) := a.P.map (Polynomial.aeval x).toRingHom

theorem Curve.at_map (a : Curve p) {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (v : R →+* S) (x : R) :
    (a.atX x).map v = a.atX (v x) := by
  unfold atX
  rw [Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]
  · change v (Polynomial.aeval (R := K) x Polynomial.X) =
      Polynomial.aeval (R := K) (v x) Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]

noncomputable def dilate {A : Type} [Field A] {n : ℕ} (hn : n ≠ 0) :
    LaurentSeries A →+* LaurentSeries A :=
  IsFractionRing.lift (show Function.Injective
    ((algebraMap (PowerSeries A) (LaurentSeries A)).comp (PowerSeries.expand n hn).toRingHom)
    from (IsFractionRing.injective _ _).comp (expandInj hn))

theorem dilate_series {A : Type} [Field A] {n : ℕ} (hn : n ≠ 0) (s : PowerSeries A) :
    dilate hn (s : LaurentSeries A) = (PowerSeries.expand n hn s : PowerSeries A) :=
  IsFractionRing.lift_algebraMap _ _

theorem expand_G (hN : N ≠ 0) (hp : p ≠ 0) :
    PowerSeries.expand N hN (G p) = G (N*p) := by
  rw [← expand_F hp, ← PowerSeries.expand_mul, expand_F]

theorem shift_G (hN : N ≠ 0) (hp : p ≠ 0) :
    shift hN (G p : L) = (G (N*p) : L) := by rw [shift_series, expand_G hN hp]

theorem Curve.roots (a : Curve p) :
    a.atX (ramify Constants a.prime.ne_zero (F : L)) =
      orbitPoly (rootList a.prime.ne_zero a.z) := by
  rw [← a.at_map, atX, Polynomial.map_map]
  exact a.equation

theorem Curve.forward (a : Curve p) : (a.atX (F : L)).IsRoot (G p : L) := by
  apply (ramify Constants a.prime.ne_zero).injective
  rw [← Polynomial.eval_map_apply, map_zero, at_map, roots]
  exact (orbit_root _ _).mpr ⟨none,(rootList_none _).symm⟩

theorem Curve.shifted (a : Curve p) (hN : N ≠ 0) :
    (a.atX (G N : L)).IsRoot (G (N*p) : L) := by
  have h := a.forward.map (f := (shift hN).toRingHom)
  rw [at_map] at h
  change (a.atX (shift hN (F : L))).IsRoot (shift hN (G p : L)) at h
  rwa [shift_F, shift_G hN a.prime.ne_zero] at h

theorem orbit_map {R S : Type} [Field R] [Field S] (u : R →+* S)
    (r : Option (Fin p) → R) :
    (orbitPoly r).map u = orbitPoly (u ∘ r) := by
  simp only [orbitPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Function.comp_apply]

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

variable {p N : ℕ}

theorem Curve.branch_order (a : Curve p) (i : Option (Fin p)) :
    (branch a.prime.ne_zero a.z F i).order =
      ((i.elim (p*p) (fun _ => 1) : ℕ) : ℕ∞) := by
  cases i with
  | none =>
    have h : (PowerSeries.map (algebraMap K Constants) F).order = (1 : ℕ∞) := by
      rw [← Nat.cast_one (R := ℕ∞), order_eq_nat]
      refine ⟨by simp [coeff_F_one],fun i hi => ?_⟩
      rw [show i = 0 by omega, coeff_map, coeff_F_zero, map_zero]
    rw [branch, order_expand, order_expand, h, nsmul_one, nsmul_eq_mul]
    simp
  | some i =>
    rw [order_eq_nat]
    constructor
    · rw [Option.elim, branch_first a.prime]
      exact pow_ne_zero _ (a.primitive.ne_zero a.prime.ne_zero)
    · intro n hn
      change n < 1 at hn
      rw [show n = 0 by omega, branch, coeff_rescale, coeff_map, coeff_F_zero, map_zero, mul_zero]

theorem Curve.intersection (a : Curve p) (b : Curve N) (hne : p ≠ N)
    (i : Option (Fin p)) (j : Option (Fin N))
    (h : rootList a.prime.ne_zero a.z i = rootList b.prime.ne_zero b.z j) :
    rootList a.prime.ne_zero a.z i = ramify Constants one_ne_zero (F : L) := by
  have eq : branch a.prime.ne_zero a.z F i = branch b.prime.ne_zero b.z F j :=
    IsFractionRing.injective (PowerSeries Constants) Ambient h
  have ho := congrArg PowerSeries.order eq
  rw [a.branch_order, b.branch_order, Nat.cast_inj] at ho
  have ha := a.prime.two_le
  have hb := b.prime.two_le
  cases i with
  | none =>
    cases j <;> simp only [Option.elim] at ho
    · exact False.elim (hne (by nlinarith))
    · exfalso; nlinarith
  | some i =>
    cases j with
    | none => simp only [Option.elim] at ho; exfalso; nlinarith
    | some j =>
      have hc := congrArg (coeff 1) eq
      rw [branch_first a.prime, branch_first b.prime] at hc
      change a.z^i.val = b.z^j.val at hc
      have he : a.z^i.val = 1 := by
        apply orderOf_eq_one_iff.mp
        apply Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes a.prime b.prime).mpr hne)
        · apply orderOf_dvd_of_pow_eq_one
          rw [← pow_mul, mul_comm, pow_mul, a.primitive.pow_eq_one, one_pow]
        · apply orderOf_dvd_of_pow_eq_one
          rw [hc, ← pow_mul, mul_comm, pow_mul, b.primitive.pow_eq_one, one_pow]
      simp [rootList, branch, ramify_series, he, PowerSeries.rescale_one]

noncomputable def Curve.scaled (a : Curve p) (hN : N ≠ 0) :
    Option (Fin p) → Ambient :=
  dilate (mul_ne_zero hN hN) ∘ rootList a.prime.ne_zero a.z

theorem Curve.scaled_intersection (a : Curve p) (b : Curve N) (hne : p ≠ N)
    (i : Option (Fin p)) (j : Option (Fin N))
    (h : a.scaled b.prime.ne_zero i = b.scaled a.prime.ne_zero j) : i = none := by
  have eq : expand (N*N) (mul_ne_zero b.prime.ne_zero b.prime.ne_zero)
      (branch a.prime.ne_zero a.z F i) =
      expand (p*p) (mul_ne_zero a.prime.ne_zero a.prime.ne_zero)
        (branch b.prime.ne_zero b.z F j) := by
    apply IsFractionRing.injective (PowerSeries Constants) Ambient
    simpa only [scaled, Function.comp_apply, rootList, dilate_series] using! h
  have ho := congrArg PowerSeries.order eq
  rw [order_expand, order_expand, a.branch_order, b.branch_order, nsmul_eq_mul, nsmul_eq_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at ho
  have ha := a.prime.two_le
  have hb := b.prime.two_le
  cases i with
  | none => rfl
  | some i =>
    cases j <;> simp only [Option.elim, mul_one] at ho
    · have hh : 1 = p*p := Nat.eq_of_mul_eq_mul_right (show 0 < N*N by positivity)
        (by rw [one_mul]; exact ho)
      exfalso; nlinarith
    · exact False.elim (hne (by nlinarith))

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 PowerSeries

variable {p N : ℕ}

theorem Curve.origin_roots (a : Curve p) :
    a.atX (ramify Constants one_ne_zero (G p : L)) =
      orbitPoly (rootList a.prime.ne_zero a.z) := by
  rw [← a.roots, ramify_series, ramify_series, ← expand_F a.prime.ne_zero, map_expand,
    expand_one_apply]

theorem Curve.origin_zero (a : Curve p) :
    ∃ i, ramify Constants one_ne_zero (F : L) = rootList a.prime.ne_zero a.z i := by
  refine ⟨some ⟨0,a.prime.pos⟩,?_⟩
  simp [rootList, ramify_series, branch, rescale_one]

theorem Curve.far_roots (a : Curve p) (hN : N ≠ 0) {m : ℕ} (hm : m ≠ 0) (e : m = N*p) :
    a.atX (ramify Constants hm (G N : L)) = orbitPoly (a.scaled hN) := by
  have h : ramify Constants hm (G N : L) =
      dilate (mul_ne_zero hN hN) (ramify Constants a.prime.ne_zero (F : L)) := by
    rw [ramify_series, ramify_series, dilate_series, ← expand_F hN, map_expand,
      ← expand_mul, ← expand_mul]
    subst m
    simp only [mul_comm, mul_left_comm]
  rw [h, ← a.at_map, a.roots, orbit_map]
  rfl

theorem Curve.far_zero (a : Curve p) (hN : N ≠ 0) {m : ℕ} (hm : m ≠ 0) (e : m = N*p) :
    ramify Constants hm (G m : L) = a.scaled hN none := by
  rw [scaled, Function.comp_apply, rootList_none, ramify_series, ramify_series, dilate_series,
    ← expand_F hm, ← expand_F a.prime.ne_zero, map_expand, map_expand, ← expand_mul,
    ← expand_mul, ← expand_mul]
  subst m
  simp only [mul_comm, mul_left_comm]

variable {R : Type} [Field R] [Algebra K R] [Algebra R L]

theorem origin_descends (a : Curve p) (b : Curve N) (hne : p ≠ N) (v w : R)
    (hv : algebraMap R L v = (G N : L)) (hw : algebraMap R L w = (G p : L)) :
    (F : L) ∈ (algebraMap R L).range := by
  let u := ramify Constants one_ne_zero
  refine common_root_descends u _ (P := a.atX w) (Q := b.atX v)
    (rootList_inj a.prime a.primitive) ?_ ?_ a.origin_zero b.origin_zero (a.intersection b hne)
  · rw [a.at_map, RingHom.comp_apply, hw]; exact a.origin_roots
  · rw [b.at_map, RingHom.comp_apply, hv]; exact b.origin_roots

theorem far_descends (a : Curve p) (b : Curve N) (hne : p ≠ N) (v w : R)
    (hv : algebraMap R L v = (G N : L)) (hw : algebraMap R L w = (G p : L)) :
    (G (N*p) : L) ∈ (algebraMap R L).range := by
  let hm := mul_ne_zero b.prime.ne_zero a.prime.ne_zero
  let u := ramify Constants hm
  have hi : Function.Injective (a.scaled b.prime.ne_zero) :=
    (dilate (A := Constants) (mul_ne_zero b.prime.ne_zero b.prime.ne_zero)).injective.comp
      (rootList_inj a.prime a.primitive)
  refine common_root_descends u _ (P := a.atX v) (Q := b.atX w) hi ?_ ?_
    ⟨none,a.far_zero b.prime.ne_zero hm rfl⟩
    ⟨none,b.far_zero a.prime.ne_zero hm (mul_comm _ _)⟩ ?_
  · rw [a.at_map, RingHom.comp_apply, hv]
    exact a.far_roots b.prime.ne_zero hm rfl
  · rw [b.at_map, RingHom.comp_apply, hw]
    exact b.far_roots a.prime.ne_zero hm (mul_comm _ _)
  · intro i j h
    rw [a.scaled_intersection b hne i j h]
    exact (a.far_zero b.prime.ne_zero hm rfl).symm

end Monsky

end

section

namespace Monsky
open Polynomial OMA.S_mo_144325

variable {D W V : Type} [Field D] [Field W] [Field V] {p N : ℕ}

theorem unique_after_map (u : D →+* V) (x : D) {P Q : Polynomial D}
    {r : Option (Fin p) → V} {s : Option (Fin N) → V}
    (hr : Function.Injective r) (hP : P.map u = orbitPoly r) (hQ : Q.map u = orbitPoly s)
    (huniq : ∀ i j, r i = s j → r i = u x)
    (v : D →+* W) (y : W) (hy : (P.map v).IsRoot y) (hy' : (Q.map v).IsRoot y) :
    v x = y := by
  classical
  let d := EuclideanDomain.gcd P Q
  have h : d ∣ X - C x := by
    apply (Polynomial.map_dvd_map' u).mp
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have he : d.map u ∣ orbitPoly r := by
      rw [← hP]
      exact Polynomial.map_dvd u (EuclideanDomain.gcd_dvd_left P Q)
    have he' : d.map u ∣ orbitPoly s := by
      rw [← hQ]
      exact Polynomial.map_dvd u (EuclideanDomain.gcd_dvd_right P Q)
    have hn := (orbit_monic r).ne_zero
    have hm := ne_zero_of_dvd_ne_zero hn he
    have hs : (orbitPoly r).Splits := Splits.prod fun _ _ => Splits.X_sub_C _
    apply (hs.of_dvd hn he).dvd_of_roots_le_roots hm
    apply (Multiset.le_iff_subset (nodup_roots ((orbit_separable hr).of_dvd he))).mpr
    intro t ht
    obtain ⟨i,hi⟩ := (orbit_root r t).mp
      ((mem_roots hn).mp (Multiset.subset_of_le (roots.le_of_dvd hn he) ht))
    obtain ⟨j,hj⟩ := (orbit_root s t).mp
      ((mem_roots (orbit_monic s).ne_zero).mp
        (Multiset.subset_of_le (roots.le_of_dvd (orbit_monic s).ne_zero he') ht))
    simpa using hi.trans (huniq i j (hi.symm.trans hj))
  have hd : X - C y ∣ d.map v := by
    unfold d
    rw [← Polynomial.gcd_map]
    exact EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr hy) (dvd_iff_isRoot.mpr hy')
  have he := dvd_iff_isRoot.mp (hd.trans (Polynomial.map_dvd v h))
  symm
  simpa [IsRoot.def, sub_eq_zero] using he

theorem far_rigid [Algebra K D] (a : Curve p) (b : Curve N) (hne : p ≠ N)
    (u : D →+* L) (v w x : D) (hv : u v = (G N : L)) (hw : u w = (G p : L))
    (hx : u x = (G (N*p) : L)) (e : D →+* W) (y : W)
    (hy : ((a.atX v).map e).IsRoot y) (hy' : ((b.atX w).map e).IsRoot y) :
    e x = y := by
  let hm := mul_ne_zero b.prime.ne_zero a.prime.ne_zero
  have hi : Function.Injective (a.scaled b.prime.ne_zero) :=
    (dilate (A := Constants) (mul_ne_zero b.prime.ne_zero b.prime.ne_zero)).injective.comp
      (rootList_inj a.prime a.primitive)
  refine unique_after_map ((ramify Constants hm).comp u) x
    (s := b.scaled a.prime.ne_zero) hi ?_ ?_ ?_ e y hy hy'
  · rw [a.at_map, RingHom.comp_apply, hv]
    exact a.far_roots b.prime.ne_zero hm rfl
  · rw [b.at_map, RingHom.comp_apply, hw]
    exact b.far_roots a.prime.ne_zero hm (mul_comm _ _)
  · intro i j h
    rw [a.scaled_intersection b hne i j h, RingHom.comp_apply, hx]
    exact (a.far_zero b.prime.ne_zero hm rfl).symm

end Monsky

namespace Monsky
open OMA.S_mo_144325 PowerSeries

variable {p N : ℕ}

theorem rescale_expand_eq {C : Type} [Field C] (hN : N ≠ 0) (z : C) (s : PowerSeries C) :
    rescale z (expand N hN s) = expand N hN (rescale (z^N) s) := by
  ext n
  rw [coeff_rescale]
  by_cases h : N ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, coeff_rescale, pow_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h, mul_zero]

theorem Curve.branch_shift (a : Curve p) (hN : N ≠ 0) (i : Option (Fin p)) :
    ∃ j, (branch a.prime.ne_zero a.z (G N) i : Ambient) =
      dilate hN (rootList a.prime.ne_zero a.z j) := by
  cases i with
  | none =>
    refine ⟨none,?_⟩
    rw [rootList, dilate_series, branch, branch, ← expand_F hN, map_expand]
    simp only [← expand_mul, mul_left_comm, mul_comm]
  | some i =>
    refine ⟨some ⟨(i.val*N)%p,Nat.mod_lt _ a.prime.pos⟩,?_⟩
    rw [rootList, dilate_series, branch, branch, ← expand_F hN, map_expand,
      rescale_expand_eq, ← pow_mul]
    have hz : a.z ^ ((i.val*N)%p) = a.z ^ (i.val*N) := by
      conv_rhs => rw [← Nat.mod_add_div (i.val*N) p, pow_add, pow_mul,
        a.primitive.pow_eq_one, one_pow, mul_one]
    rw [hz]

theorem Curve.shift_branch_root (a : Curve p) (hN : N ≠ 0) (i : Option (Fin p)) :
    (a.atX (ramify Constants a.prime.ne_zero (G N : L))).IsRoot
      (branch a.prime.ne_zero a.z (G N) i : Ambient) := by
  have eq : ramify Constants a.prime.ne_zero (G N : L) =
      dilate hN (ramify Constants a.prime.ne_zero (F : L)) := by
    rw [ramify_series, ramify_series, dilate_series, ← expand_F hN, map_expand,
      ← expand_mul, ← expand_mul]
    simp only [mul_comm]
  obtain ⟨j,hj⟩ := a.branch_shift hN i
  rw [hj, eq, ← a.at_map, a.roots]
  exact ((orbit_root _ _).mpr ⟨j,rfl⟩).map (f := dilate hN)

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 IntermediateField Module

noncomputable abbrev east (N p : ℕ) := IntermediateField.adjoin (E0 N) {(G (N*p) : L)}
noncomputable abbrev topField (N p : ℕ) := IntermediateField.adjoin (E1 N) {(G p : L)}
noncomputable abbrev sideField (N p : ℕ) := IntermediateField.adjoin (east N p) {(G p : L)}

variable {p N : ℕ}

theorem top_degree (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    IsIntegral (E1 N) (G p : L) ∧ IsSeparable (E1 N) (G p : L) ∧
    finrank (E1 N) (topField N p) = p+1 := by
  have h : (E1 N).restrictScalars K = (edge N).restrictScalars K :=
    IntermediateField.adjoin_simple_comm K (G N : L) (F : L)
  let T (R : IntermediateField K L) := IsIntegral R (G p : L) ∧
    IsSeparable R (G p : L) ∧ finrank R (IntermediateField.adjoin R {(G p : L)}) = p+1
  change T ((E1 N).restrictScalars K)
  rw [h]
  exact relative_degree b.rel a.rel hne.symm

theorem east_degree (a : Curve p) (b : Curve N) :
    finrank (E0 N) (east N p) = p+1 := by
  let u := shift b.prime.ne_zero
  have h : ground.map u = E0 N := by
    unfold ground E0
    rw [adjoin_map, Set.image_singleton, show u (F : L) = (G N : L) from shift_F _]
  let e := (ground.equivMap u).trans (equivOfEq h)
  let x : ground := AdjoinSimple.gen K (F : L)
  let v : E0 N := AdjoinSimple.gen K (G N : L)
  have he : e.toRingEquiv.toRingHom x = v := by
    apply Subtype.ext
    exact shift_F b.prime.ne_zero
  have hir : Irreducible (a.atX v) := by
    rw [← he, ← a.at_map e.toRingEquiv.toRingHom x]
    apply (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).mpr
    unfold Curve.atX x
    rw [forward_minpoly a.prime a.away a.primitive a.monic a.bd a.equation]
    exact minpoly.irreducible (edge_degree a.rel).1
  have hr : Polynomial.aeval (G (N*p) : L) (a.atX v) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, a.at_map]
    exact a.shifted b.prime.ne_zero
  have hm : (a.atX v).Monic := a.monic.map _
  have hi : IsIntegral (E0 N) (G (N*p) : L) := ⟨_,hm,hr⟩
  unfold east
  rw [IntermediateField.adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic hir hr hm,
    Curve.atX, a.monic.natDegree_map, ← a.monic.natDegree_map (specF Constants a.prime.ne_zero),
    a.equation, orbit_degree]

theorem far_mem (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    (G (N*p) : L) ∈ topField N p := by
  let T := topField N p
  let v := algebraMap (E0 N) T (AdjoinSimple.gen K (G N : L))
  let w : T := AdjoinSimple.gen (E1 N) (G p : L)
  let : Algebra K T := ((algebraMap (E0 N) T).comp (algebraMap K (E0 N))).toAlgebra
  obtain ⟨x,hx⟩ := far_descends a b hne v w rfl rfl
  rw [← hx]
  exact x.property

theorem origin_mem (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    (F : L) ∈ sideField N p := by
  let T := sideField N p
  let v := algebraMap (E0 N) T (AdjoinSimple.gen K (G N : L))
  let w : T := AdjoinSimple.gen (east N p) (G p : L)
  let : Algebra K T := ((algebraMap (E0 N) T).comp (algebraMap K (E0 N))).toAlgebra
  obtain ⟨x,hx⟩ := origin_descends a b hne v w rfl rfl
  rw [← hx]
  exact x.property

theorem same_adjoin {k M : Type} [Field k] [Field M] [Algebra k M]
    (x y z : M)
    (hx : x ∈ IntermediateField.adjoin (IntermediateField.adjoin k {z}) {y})
    (hz : z ∈ IntermediateField.adjoin (IntermediateField.adjoin k {x}) {y}) :
    (IntermediateField.adjoin (IntermediateField.adjoin k {x}) {y}).restrictScalars k =
      (IntermediateField.adjoin (IntermediateField.adjoin k {z}) {y}).restrictScalars k := by
  apply le_antisymm
  · rw [adjoin_adjoin_left, adjoin_union, sup_le_iff, adjoin_simple_le_iff, adjoin_simple_le_iff,
      mem_restrictScalars, mem_restrictScalars]
    exact ⟨hx,mem_adjoin_simple_self (IntermediateField.adjoin k {z}) y⟩
  · rw [adjoin_adjoin_left, adjoin_union, sup_le_iff, adjoin_simple_le_iff, adjoin_simple_le_iff,
      mem_restrictScalars, mem_restrictScalars]
    exact ⟨hz,mem_adjoin_simple_self (IntermediateField.adjoin k {x}) y⟩

theorem top_side (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    (topField N p).restrictScalars (E0 N) = (sideField N p).restrictScalars (E0 N) :=
  same_adjoin (k := E0 N) (F : L) (G p : L) (G (N*p) : L)
    (origin_mem a b hne) (far_mem a b hne)

theorem side_degree (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    finrank (east N p) (sideField N p) = N+1 := by
  have h := tower_mul (E1 N) (topField N p)
  rw [top_side a b hne, tower_mul, east_degree a b, b.rev.2.2, (top_degree a b hne).2.2,
    mul_comm (N+1)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 IntermediateField

variable {p N : ℕ}

noncomputable def onFields {k k' : Type} [Field k] [Field k'] [Algebra k L] [Algebra k' L]
    (S : IntermediateField k L) (T : IntermediateField k' L)
    (u : L →ₐ[K] L) (h : ∀ x : S, u x.val ∈ T) : S →+* T where
  toFun x := ⟨u x.val,h x⟩
  map_one' := Subtype.ext (map_one u)
  map_zero' := Subtype.ext (map_zero u)
  map_add' x y := Subtype.ext (map_add u x.val y.val)
  map_mul' x y := Subtype.ext (map_mul u x.val y.val)

theorem provides_shift (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    ∃ (f : E0 N →+* east N p) (g : E1 N →+* topField N p),
      (∀ x, (f x : L) = shift a.prime.ne_zero (x : L)) ∧
      (∀ x, (g x : L) = shift a.prime.ne_zero (x : L)) := by
  let u := shift a.prime.ne_zero
  have hV : u (G N : L) = (G (N*p) : L) := by
    unfold u
    rw [shift_G a.prime.ne_zero b.prime.ne_zero, mul_comm]
  let B := (east N p).restrictScalars K
  let D := ((topField N p).restrictScalars (E0 N)).restrictScalars K
  have hb : (E0 N).map u ≤ B := by
    unfold E0 B
    rw [adjoin_map, Set.image_singleton, hV, adjoin_simple_le_iff, mem_restrictScalars]
    exact mem_adjoin_simple_self (E0 N) (G (N*p) : L)
  have hd : ((E1 N).restrictScalars K).map u ≤ D := by
    unfold E1 E0 D
    rw [adjoin_adjoin_left, adjoin_map, Set.image_union, Set.image_singleton, Set.image_singleton,
      hV, show u (F : L) = (G p : L) from shift_F _, adjoin_union, sup_le_iff,
      adjoin_simple_le_iff, adjoin_simple_le_iff]
    simp only [mem_restrictScalars]
    exact ⟨far_mem a b hne, mem_adjoin_simple_self (E1 N) (G p : L)⟩
  refine ⟨onFields (E0 N) (east N p) u ?_, onFields (E1 N) (topField N p) u ?_,
    fun _ => rfl, fun _ => rfl⟩
  · exact fun x => hb (show u x.val ∈ (E0 N).map u from ⟨x.val,x.property,rfl⟩)
  · exact fun x => hd (show u x.val ∈ ((E1 N).restrictScalars K).map u from ⟨x.val,x.property,rfl⟩)

theorem shift_integral (a : Curve p) (b : Curve N)
    (g : E1 N →+* topField N p) (hg : ∀ x, (g x : L) = shift a.prime.ne_zero (x : L)) :
    ((algebraMap (E1 N) (topField N p)).comp (incl N)).IsIntegralElem
      (g (incl N (generator N))) := by
  apply RingHom.IsIntegralElem.of_map (g := (topField N p).val.toRingHom)
    (topField N p).val.injective
  change (algebraMap (baseRing N) L).IsIntegralElem (g (incl N (generator N)) : L)
  rw [hg, incl_val]
  change IsIntegral (baseRing N) (shift a.prime.ne_zero (G N : L))
  rw [shift_G a.prime.ne_zero b.prime.ne_zero, mul_comm]
  refine ⟨a.atX (generator N), a.monic.map _, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, a.at_map]
  exact a.shifted b.prime.ne_zero

theorem powers_basis {k : Type} [Field k] [Algebra k L] {x : L} {n : ℕ}
    (hf : Module.finrank k (IntermediateField.adjoin k {x}) = n+1) :
    ∃ b : Module.Basis (Fin (n+1)) k (IntermediateField.adjoin k {x}),
      ∀ i, (b i : L) = x ^ i.val := by
  have : FiniteDimensional k (IntermediateField.adjoin k {x}) :=
    Module.finite_of_finrank_pos (hf.symm ▸ Nat.succ_pos n)
  have hi : IsIntegral k x :=
    (IsIntegral.map (IntermediateField.adjoin k {x}).val
      (IsIntegral.of_finite k (AdjoinSimple.gen k x)))
  let B := IntermediateField.adjoin.powerBasis hi
  have he : B.dim = n+1 := B.finrank.symm.trans hf
  refine ⟨B.basis.reindex (finCongr he), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  exact map_pow (IntermediateField.adjoin k {x}).val B.gen _

end Monsky

namespace Monsky
open OMA.S_mo_144325 IntermediateField Module

variable {p N : ℕ}

def HasPowerTower (k B D : Type) [Field k] [Field B] [Field D]
    [Algebra k B] [Algebra k D] (i : B →+* L) (j : D →+* L) (x : L) (n : ℕ) : Prop :=
  ∃ _ : Algebra B D, IsScalarTower k B D ∧
    (∀ y : B, j (algebraMap B D y) = i y) ∧
    (∃ c : Basis (Fin (n+1)) B D, ∀ l, j (c l) = x ^ l.val)

theorem side_transport {k : Type} [Field k] [Algebra k L] (B D : IntermediateField k L)
    (x : L) (h : D = (IntermediateField.adjoin B {x}).restrictScalars k)
    (hd : finrank B (IntermediateField.adjoin B {x}) = N+1) :
    HasPowerTower k B D B.val.toRingHom D.val.toRingHom x N := by
  subst D
  let T := IntermediateField.adjoin B {x}
  refine ⟨(inferInstance : Algebra B T), ?_, fun _ => rfl, ?_⟩
  · have st : IsScalarTower k B T := IsScalarTower.of_algebraMap_eq' rfl
    exact st
  · obtain ⟨c,hc⟩ := powers_basis hd
    exact ⟨c,hc⟩

theorem powers_restrict {k : Type} [Field k] [Algebra k L]
    (A B : IntermediateField k L) (D : IntermediateField A L)
    (x : L) (h : D.restrictScalars k = (IntermediateField.adjoin B {x}).restrictScalars k)
    (hd : finrank B (IntermediateField.adjoin B {x}) = N+1) :
    HasPowerTower k B D B.val.toRingHom D.val.toRingHom x N :=
  side_transport B (D.restrictScalars k) x h hd

theorem top_powers (a : Curve p) (b : Curve N) (hne : p ≠ N) :
    HasPowerTower (E0 N) (east N p) (topField N p)
      (east N p).val.toRingHom (topField N p).val.toRingHom (G p : L) N :=
  powers_restrict (E1 N) (east N p) (topField N p) (G p : L)
    (top_side a b hne) (side_degree a b hne)

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 IntermediateField PowerSeries

variable {p N : ℕ} {W : Type} [Field W] [IsAlgClosed W]
    [Algebra (E1 N) W] [FiniteDimensional (E1 N) (topField N p)]
    [Algebra.IsSeparable (E1 N) (topField N p)]

theorem enumerate_W (a : Curve p) (b : Curve N) (hne : p ≠ N)
    (u : Ambient →+* W)
    (hu : ∀ x : E1 N, u (ramify Constants a.prime.ne_zero x.val) = algebraMap (E1 N) W x) :
    ∃ e : Option (Fin p) ≃ (topField N p →ₐ[E1 N] W),
      ∀ i, e i (AdjoinSimple.gen (E1 N) (G p : L)) =
        u (rootList a.prime.ne_zero a.z i) := by
  let A := E1 N
  let D := topField N p
  let w : D := AdjoinSimple.gen A (G p : L)
  let : Algebra K A := ((algebraMap (E0 N) A).comp (algebraMap K (E0 N))).toAlgebra
  let P := a.atX (first N)
  have hP : Polynomial.aeval w P = 0 := by
    apply D.val.injective
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero,
      Polynomial.eval₂_eq_eval_map]
    unfold P
    rw [a.at_map]
    exact a.forward
  have hR : P.map (algebraMap A W) = orbitPoly (u ∘ rootList a.prime.ne_zero a.z) := by
    have eq : algebraMap A W = u.comp ((ramify Constants a.prime.ne_zero).comp A.val.toRingHom) :=
      RingHom.ext fun x => (hu x).symm
    rw [eq, ← Polynomial.map_map, ← orbit_map, ← a.roots]
    exact congrArg (Polynomial.map u) (a.at_map _ _)
  have h (v : D →ₐ[A] W) : ∃ i, v w = u (rootList a.prime.ne_zero a.z i) := by
    apply (orbit_root (u ∘ rootList a.prime.ne_zero a.z) _).mp
    rw [← hR, Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algHom_apply, hP, map_zero]
  choose t ht using h
  have hi : Function.Injective t := by
    intro v v' e
    apply (IntermediateField.adjoin.powerBasis (top_degree a b hne).1).algHom_ext
    change v w = v' w
    rw [ht,ht,e]
  have hc : Fintype.card (D →ₐ[A] W) = Fintype.card (Option (Fin p)) := by
    rw [AlgHom.card, Fintype.card_option, Fintype.card_fin]
    exact (top_degree a b hne).2.2
  let E := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hi,hc⟩)
  refine ⟨E.symm,fun i => ?_⟩
  exact (ht (E.symm i)).trans (congrArg (u ∘ rootList a.prime.ne_zero a.z) (E.apply_symm_apply i))

end Monsky

namespace Monsky
open OMA.S_mo_144325 IntermediateField PowerSeries

variable {p N : ℕ} {W : Type} [Field W] [Algebra (E1 N) W]

theorem match_images (a : Curve p) (b : Curve N) (hne : p ≠ N)
    (u : Ambient →+* W)
    (hu : ∀ x : E1 N, u (ramify Constants a.prime.ne_zero x.val) = algebraMap (E1 N) W x)
    (g : E1 N →+* topField N p) (hg : ∀ x, (g x : L) = shift a.prime.ne_zero (x : L))
    (e : topField N p →ₐ[E1 N] W) (i : Option (Fin p))
    (hi : e (AdjoinSimple.gen (E1 N) (G p : L)) = u (rootList a.prime.ne_zero a.z i)) :
    u (rootList a.prime.ne_zero a.z i) = e (g (first N)) ∧
    u (branch a.prime.ne_zero a.z (G N) i : Ambient) = e (g (second N)) := by
  let D := topField N p
  let v : D := algebraMap (E1 N) D (second N)
  let w : D := AdjoinSimple.gen (E1 N) (G p : L)
  have hw : g (first N) = w := by
    apply Subtype.ext
    rw [hg]
    exact shift_F _
  refine ⟨by rw [hw]; exact hi.symm,?_⟩
  have hv : e v = u (ramify Constants a.prime.ne_zero (G N : L)) :=
    (e.commutes (second N)).trans (hu _).symm
  have hx : (g (second N) : L) = (G (N*p) : L) := by
    rw [hg]
    change shift a.prime.ne_zero (G N : L) = _
    rw [shift_G a.prime.ne_zero b.prime.ne_zero, mul_comm]
  let : Algebra K D := ((algebraMap (E0 N) D).comp (algebraMap K (E0 N))).toAlgebra
  let : Algebra K W := (u.comp (algebraMap K Ambient)).toAlgebra
  symm
  refine far_rigid a b hne D.val.toRingHom v w (g (second N)) rfl rfl hx
    e.toRingHom _ ?_ ?_
  · rw [a.at_map, show e.toRingHom v = _ from hv, ← a.at_map]
    exact (a.shift_branch_root b.prime.ne_zero i).map (f := u)
  · let t := u.comp (algebraMap (PowerSeries Constants) Ambient)
    have ht : Function.Injective t := u.injective.comp (IsFractionRing.injective _ _)
    obtain ⟨k,hk⟩ := branchLift a.prime.ne_zero a.primitive t ht i
    have hf : e.toRingHom w = k (F : L) := hi.trans (hk F).symm
    rw [b.at_map, hf, ← b.at_map]
    change ((b.atX (F : L)).map k).IsRoot (t (branch a.prime.ne_zero a.z (G N) i))
    rw [← hk]
    exact b.forward.map (f := k)

end Monsky

end

section

namespace Monsky
open OMA.S_mo_144325 IntermediateField PowerSeries

theorem curve_exists {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) : Nonempty (Curve p) := by
  obtain ⟨z,hz⟩ := roots_exist hp hne
  have hr : IsPrimitiveRoot (phase p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨P,hm,_,hd,he⟩ := polynomial_from_modularity hp hr
    hz (fun i _ => ⟨coeffForm hp i,twist_modularity hp i⟩)
  exact ⟨⟨hp,hne,z,hz,P,hm,hd 0,he⟩⟩

theorem transfer_basis {k : Type} [Field k] [Algebra k L]
    (A B : IntermediateField k L) (D : IntermediateField A L) [Algebra B D]
    (u : L →ₐ[K] L) (f : k →+* B) (g : A →+* D)
    (hf : ∀ x, (f x : L) = u (algebraMap k L x))
    (hg : ∀ x, (g x : L) = u x.val)
    (hv : ∀ y : B, D.val.toRingHom (algebraMap B D y) = B.val.toRingHom y)
    {n : ℕ} (d : Fin n → A) (c : Fin n → D)
    (x y : L) (hx : u x = y) (hd : ∀ i, (d i : L) = x ^ i.val)
    (hc : ∀ i, D.val.toRingHom (c i) = y ^ i.val) :
    (∀ t, g (algebraMap k A t) = algebraMap B D (f t)) ∧
    (∀ i, g (d i) = c i) := by
  constructor
  · intro t
    apply Subtype.ext
    exact (hg _).trans (((hv (f t)).trans (hf t)).symm)
  · intro i
    apply Subtype.ext
    rw [hg,hd,map_pow,hx]
    exact (hc i).symm

set_option maxHeartbeats 1600000 in
theorem all_primes {N p : ℕ} (a : Curve p) (b : Curve N) (hne : p ≠ N)
    (h : PowerSeries K) (hh : TraceZeroM N h) : TraceZeroM N (T p h) := by
  obtain ⟨f,g,hf,hg⟩ := provides_shift a b hne
  obtain ⟨d,hd⟩ := powers_basis (k := E0 N) (x := (F : L)) b.rev.2.2
  obtain ⟨alg,tower,hval,c,hc⟩ := top_powers a b hne
  let : Module (east N p) (topField N p) := Algebra.toModule
  obtain ⟨hs,hb⟩ := transfer_basis (E1 N) (east N p) (topField N p)
    (shift a.prime.ne_zero) f g hf hg hval d c (F : L) (G p : L)
    (shift_F a.prime.ne_zero) hd hc
  let D := topField N p
  let B := east N p
  let W := AlgebraicClosure Ambient
  let u := algebraMap Ambient W
  let v := u.comp (ramify Constants a.prime.ne_zero)
  let w := u.comp (algebraMap (PowerSeries Constants) Ambient)
  let : Algebra (E1 N) W := (v.comp (E1 N).val.toRingHom).toAlgebra
  have : FiniteDimensional (E0 N) (E1 N) := adjoin.finiteDimensional b.rev.1
  have : FiniteDimensional (E0 N) B :=
    Module.finite_of_finrank_pos ((east_degree a b).symm ▸ Nat.succ_pos p)
  have : FiniteDimensional (E1 N) D := adjoin.finiteDimensional (top_degree a b hne).1
  have : FiniteDimensional B D := Module.Finite.of_basis c
  have : Algebra.IsSeparable (E1 N) D :=
    (isSeparable_adjoin_simple_iff_isSeparable (E1 N) L).mpr (top_degree a b hne).2.1
  have hu : ∀ x : E1 N, u (ramify Constants a.prime.ne_zero x.val) =
      algebraMap (E1 N) W x := fun _ => rfl
  obtain ⟨e,he⟩ := enumerate_W a b hne u hu
  refine stabilityFromSquare a.prime a.away d c f g hs hb (shift_integral a b g hg)
    a.primitive v w (fun _ => rfl) ?_ e
    (u.injective.comp (IsFractionRing.injective (PowerSeries Constants) Ambient)) ?_ ?_ h hh
  · intro t
    exact congrArg u (ramify_series a.prime.ne_zero t)
  · intro i
    exact (match_images a b hne u hu g hg (e i) i (he i)).1
  · intro i
    exact (match_images a b hne u hu g hg (e i) i (he i)).2

end Monsky

theorem OMA.solution : type_of% @OMA.S_mo_144325.main := by
  intro N hN h3 p hp hp3 hne h hh
  obtain ⟨a⟩ := Monsky.curve_exists hp hp3
  obtain ⟨b⟩ := Monsky.curve_exists hN h3
  exact Monsky.all_primes a b hne h hh

end
